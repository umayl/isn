//! A stdio LSP adapter. Language results come exclusively from the shared API.
use isn::api::{Request, respond};
use serde_json::{Value, json};
use std::collections::HashMap;
use std::io::{self, BufRead, Read, Write};
use std::process::ExitCode;

const MAX_MESSAGE: usize = 16 * 1024 * 1024;
const MAX_HEADER: usize = 8192;
const HOVER_BUDGET: u64 = 10_000;
const TOKEN_TYPES: &[&str] = &[
    "stream",
    "anchor",
    "valueInput",
    "freeName",
    "blockKey",
    "undefined",
    "native",
    "builtin",
    "number",
    "operator",
    "keyword",
];
const TOKEN_MODIFIERS: &[&str] = &["declaration", "shadowedNative", "neverWins", "blockKey"];

struct Document {
    text: String,
    version: i64,
    max_version: i64,
    synchronized: bool,
}

#[derive(Default)]
struct Server {
    initialized: bool,
    shutdown: bool,
    related_information: bool,
    versioned_edits: bool,
    hover_coordinate: Option<String>,
    invalid_coordinate_warned: bool,
    documents: HashMap<String, Document>,
}

pub fn run() -> ExitCode {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let (mut input, mut output) = (stdin.lock(), stdout.lock());
    let mut server = Server::default();
    loop {
        let body = match read_frame(&mut input) {
            Ok(Some(body)) => body,
            Ok(None) => return ExitCode::from(1),
            Err(e) => {
                eprintln!("LSP framing error: {e}");
                return ExitCode::from(1);
            }
        };
        let message: Value = match serde_json::from_slice(&body) {
            Ok(message) => message,
            Err(_) => {
                if send(&mut output, &error(Value::Null, -32700, "Parse error")).is_err() {
                    return ExitCode::from(1);
                }
                continue;
            }
        };
        let (responses, exit) = server.handle(message);
        for response in responses {
            if send(&mut output, &response).is_err() {
                return ExitCode::from(1);
            }
        }
        if let Some(ok) = exit {
            return if ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            };
        }
    }
}

fn read_frame(input: &mut impl BufRead) -> io::Result<Option<Vec<u8>>> {
    let mut length = None;
    let mut total = 0;
    loop {
        let mut line = Vec::new();
        let n = input
            .take((MAX_HEADER + 1) as u64)
            .read_until(b'\n', &mut line)?;
        if n == 0 && total == 0 {
            return Ok(None);
        }
        total += n;
        if n == 0 || total > MAX_HEADER || !line.ends_with(b"\r\n") {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid header"));
        }
        if line == b"\r\n" {
            break;
        }
        let line = std::str::from_utf8(&line[..line.len() - 2])
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "non-ASCII header"))?;
        let (name, value) = line
            .split_once(':')
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "invalid header"))?;
        if name.eq_ignore_ascii_case("content-length") {
            if length.is_some() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "duplicate Content-Length",
                ));
            }
            let value = value.trim();
            if value.is_empty() || !value.bytes().all(|b| b.is_ascii_digit()) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid Content-Length",
                ));
            }
            length = Some(value.parse::<usize>().map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidData, "invalid Content-Length")
            })?);
        }
    }
    let length = length.filter(|n| *n <= MAX_MESSAGE).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            "missing or excessive Content-Length",
        )
    })?;
    let mut body = vec![0; length];
    input.read_exact(&mut body)?;
    Ok(Some(body))
}

fn send(output: &mut impl Write, value: &Value) -> io::Result<()> {
    let body = serde_json::to_vec(value)?;
    write!(output, "Content-Length: {}\r\n\r\n", body.len())?;
    output.write_all(&body)?;
    output.flush()
}

fn error(id: Value, code: i32, message: &str) -> Value {
    json!({"jsonrpc":"2.0", "id":id, "error":{"code":code, "message":message}})
}

fn success(id: Value, result: Value) -> Value {
    json!({"jsonrpc":"2.0", "id":id, "result":result})
}

impl Server {
    fn handle(&mut self, message: Value) -> (Vec<Value>, Option<bool>) {
        let Some(obj) = message.as_object() else {
            return (vec![error(Value::Null, -32600, "Invalid Request")], None);
        };
        let id = obj.get("id").cloned();
        if obj.get("jsonrpc").and_then(Value::as_str) != Some("2.0")
            || !matches!(
                id.as_ref(),
                None | Some(Value::Null | Value::String(_) | Value::Number(_))
            )
            || obj.get("method").and_then(Value::as_str).is_none()
        {
            return (vec![error(Value::Null, -32600, "Invalid Request")], None);
        }
        let method = obj["method"].as_str().unwrap();
        let params = obj.get("params").unwrap_or(&Value::Null);
        if method == "exit" && id.is_none() {
            return (vec![], Some(self.shutdown));
        }
        if !self.initialized && method != "initialize" {
            return (
                id.map(|id| error(id, -32002, "Server not initialized"))
                    .into_iter()
                    .collect(),
                None,
            );
        }
        if self.shutdown {
            return (
                id.map(|id| error(id, -32600, "Server has shut down"))
                    .into_iter()
                    .collect(),
                None,
            );
        }
        let mut notifications = Vec::new();
        let result: Result<Value, (i32, &str)> = match method {
            "initialize" if id.is_some() && !self.initialized && params.is_object() => {
                self.initialized = true;
                if let Some(value) = params.pointer("/initializationOptions/hoverCoordinate")
                    && !self.set_hover_coordinate(value) {
                        notifications.push(Self::coordinate_warning(
                            "The ISN hover coordinate must be a string or null.",
                        ));
                    }
                self.related_information = params
                    .pointer("/capabilities/textDocument/publishDiagnostics/relatedInformation")
                    .and_then(Value::as_bool)
                    .unwrap_or(false);
                self.versioned_edits = params
                    .pointer("/capabilities/workspace/workspaceEdit/documentChanges")
                    .and_then(Value::as_bool)
                    .unwrap_or(false)
                    && params.pointer("/capabilities/textDocument/codeAction/codeActionLiteralSupport/codeActionKind/valueSet")
                        .and_then(Value::as_array)
                        .is_some_and(|kinds| kinds.iter().any(|kind| matches!(kind.as_str(), Some("" | "quickfix"))));
                let mut capabilities = json!({"positionEncoding":"utf-16","textDocumentSync":{"openClose":true,"change":2}});
                if self.versioned_edits {
                    capabilities["codeActionProvider"] = json!({"codeActionKinds":["quickfix"]});
                }
                if optional_api(
                    json!({"source":"","hover":{"line":0,"character":0,"at":"0"}}),
                    "hover",
                )
                .is_some()
                {
                    capabilities["hoverProvider"] = json!(true);
                }
                if optional_api(
                    json!({"source":"","definition":{"line":0,"character":0}}),
                    "definition",
                )
                .is_some()
                {
                    capabilities["definitionProvider"] = json!(true);
                }
                if optional_api(
                    json!({"source":"","semantic_tokens":true}),
                    "semantic_tokens",
                )
                .is_some()
                {
                    capabilities["semanticTokensProvider"] = json!({"legend":{"tokenTypes":TOKEN_TYPES,"tokenModifiers":TOKEN_MODIFIERS},"full":true});
                }
                Ok(json!({"capabilities":capabilities,
                    "serverInfo":{"name":"isn","version":env!("CARGO_PKG_VERSION")}}))
            }
            "initialize" => Err((-32600, "Invalid initialize request")),
            "shutdown" if id.is_some() => {
                self.shutdown = true;
                Ok(Value::Null)
            }
            "initialized" | "$/cancelRequest" | "$/setTrace" => Ok(Value::Null),
            "workspace/didChangeConfiguration" if id.is_none() => {
                if let Some(value) = params.pointer("/settings/isn/hoverCoordinate") {
                    if !self.set_hover_coordinate(value) {
                        notifications.push(Self::coordinate_warning(
                            "The ISN hover coordinate must be a string or null.",
                        ));
                    } else if self.invalid_for_all_open_documents() {
                        self.invalid_coordinate_warned = true;
                        notifications.push(Self::coordinate_warning("The ISN hover coordinate could not be evaluated to a number in any open document (invalid or step limit reached)."));
                    }
                }
                Ok(Value::Null)
            }
            "textDocument/didOpen" if id.is_none() => {
                if let Some((uri, text, version)) = open_params(params) {
                    if !self.documents.contains_key(uri) {
                        self.documents.insert(
                            uri.to_string(),
                            Document {
                                text: text.to_string(),
                                version,
                                max_version: version,
                                synchronized: true,
                            },
                        );
                        notifications.push(self.diagnostics(uri));
                        if !self.invalid_coordinate_warned && self.invalid_for_all_open_documents()
                        {
                            self.invalid_coordinate_warned = true;
                            notifications.push(Self::coordinate_warning("The ISN hover coordinate could not be evaluated to a number in any open document (invalid or step limit reached)."));
                        }
                    } else {
                        self.documents.get_mut(uri).unwrap().synchronized = false;
                        eprintln!("LSP: ignored duplicate didOpen");
                    }
                } else {
                    eprintln!("LSP: ignored invalid didOpen");
                }
                Ok(Value::Null)
            }
            "textDocument/didChange" if id.is_none() => {
                if let Some((uri, version, changes)) = change_params(params) {
                    if let Some(doc) = self.documents.get_mut(uri) {
                        if version > doc.max_version {
                            doc.max_version = version;
                            let mut text = doc.text.clone();
                            if changes.iter().all(|c| apply_change(&mut text, c).is_some()) {
                                if changes.first().is_some_and(|c| c.get("range").is_none()) {
                                    doc.synchronized = true;
                                }
                                doc.text = text;
                                doc.version = version;
                                notifications.push(self.diagnostics(uri));
                            } else {
                                doc.synchronized = false;
                                eprintln!("LSP: ignored invalid didChange edits");
                            }
                        } else {
                            doc.synchronized = false;
                            eprintln!("LSP: ignored stale didChange version");
                        }
                    } else {
                        eprintln!("LSP: ignored didChange for unopened document");
                    }
                } else {
                    match params.pointer("/textDocument/uri").and_then(Value::as_str) {
                        Some(uri) => {
                            if let Some(doc) = self.documents.get_mut(uri) {
                                doc.synchronized = false;
                                if let Some(version) = params.pointer("/textDocument/version").and_then(Value::as_i64) {
                                    doc.max_version = doc.max_version.max(version);
                                }
                            }
                        }
                        None => self.documents.values_mut().for_each(|doc| doc.synchronized = false),
                    }
                    eprintln!("LSP: ignored invalid didChange");
                }
                Ok(Value::Null)
            }
            "textDocument/didClose" if id.is_none() => {
                if let Some(uri) = params.pointer("/textDocument/uri").and_then(Value::as_str)
                    && self.documents.remove(uri).is_some() {
                        notifications.push(json!({"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{"uri":uri,"diagnostics":[]}}));
                    }
                Ok(Value::Null)
            }
            "textDocument/hover" if id.is_some() => {
                if optional_api(
                    json!({"source":"","hover":{"line":0,"character":0,"at":"0"}}),
                    "hover",
                )
                .is_some()
                {
                    match self.hover(params) {
                        Some((result, invalid_coordinate)) => {
                            if invalid_coordinate && !self.invalid_coordinate_warned {
                                self.invalid_coordinate_warned = true;
                                notifications.push(Self::coordinate_warning("The ISN hover coordinate could not be evaluated to a number in this document (invalid or step limit reached)."));
                            }
                            Ok(result)
                        }
                        None => Err((-32602, "Invalid params")),
                    }
                } else {
                    Err((-32601, "Method not found"))
                }
            }
            "textDocument/definition" if id.is_some() => {
                if optional_api(
                    json!({"source":"","definition":{"line":0,"character":0}}),
                    "definition",
                )
                .is_some()
                {
                    self.definition(params).ok_or((-32602, "Invalid params"))
                } else {
                    Err((-32601, "Method not found"))
                }
            }
            "textDocument/semanticTokens/full" if id.is_some() => {
                if optional_api(
                    json!({"source":"","semantic_tokens":true}),
                    "semantic_tokens",
                )
                .is_some()
                {
                    self.semantic_tokens(params)
                        .ok_or((-32602, "Invalid params"))
                } else {
                    Err((-32601, "Method not found"))
                }
            }
            "textDocument/codeAction" if id.is_some() => {
                self.code_actions(params).ok_or((-32602, "Invalid params"))
            }
            _ => Err((-32601, "Method not found")),
        };
        if let Some(id) = id {
            notifications.insert(
                0,
                match result {
                    Ok(result) => success(id, result),
                    Err((code, message)) => error(id, code, message),
                },
            );
        }
        (notifications, None)
    }

    fn set_hover_coordinate(&mut self, value: &Value) -> bool {
        self.invalid_coordinate_warned = false;
        match value {
            Value::Null => self.hover_coordinate = None,
            Value::String(value) => {
                let value = value.trim();
                self.hover_coordinate = (!value.is_empty()).then(|| value.to_owned());
            }
            _ => {
                self.hover_coordinate = None;
                return false;
            }
        }
        true
    }

    fn invalid_for_all_open_documents(&self) -> bool {
        self.hover_coordinate.as_ref().is_some_and(|coordinate| {
            !self.documents.is_empty()
                && self
                    .documents
                    .values()
                    .all(|doc| !valid_coordinate(&doc.text, coordinate))
        })
    }

    fn hover(&self, params: &Value) -> Option<(Value, bool)> {
        let uri = params.pointer("/textDocument/uri")?.as_str()?;
        let doc = self.documents.get(uri)?;
        let position = params.get("position")?;
        let byte = offset(&doc.text, position)?;
        let Some(position) = core_position(&doc.text, &position_at(&doc.text, byte)) else {
            return Some((Value::Null, false));
        };
        let Some(coordinate) = &self.hover_coordinate else {
            return Some((Value::Null, false));
        };
        if !valid_coordinate(&doc.text, coordinate) {
            return Some((Value::Null, true));
        }
        let response = optional_api(
            json!({"source":core_text(&doc.text),"budget":HOVER_BUDGET,"hover":{"line":position.get("line")?,
            "character":position.get("character")?,"at":coordinate}}),
            "hover",
        )?;
        let hover = &response["hover"];
        if hover.is_null() {
            return Some((Value::Null, false));
        }
        let range = json_span_range(&doc.text, hover.get("range")?)?;
        let display = hover.get("display")?.as_str()?;
        Some((
            json!({"contents":{"kind":"plaintext","value":format!("At {coordinate}: {display}")},"range":range}),
            false,
        ))
    }

    fn coordinate_warning(message: &str) -> Value {
        json!({"jsonrpc":"2.0","method":"window/showMessage","params":{"type":2,"message":message}})
    }

    fn definition(&self, params: &Value) -> Option<Value> {
        let uri = params.pointer("/textDocument/uri")?.as_str()?;
        let doc = self.documents.get(uri)?;
        let position = params.get("position")?;
        let byte = offset(&doc.text, position)?;
        let Some(position) = core_position(&doc.text, &position_at(&doc.text, byte)) else {
            return Some(Value::Null);
        };
        let response = optional_api(
            json!({"source":core_text(&doc.text),"definition":{"line":position.get("line")?,
                "character":position.get("character")?}}),
            "definition",
        )?;
        let definition = &response["definition"];
        if definition.is_null() {
            Some(Value::Null)
        } else {
            Some(json!({"uri":uri,"range":json_span_range(&doc.text, definition)?}))
        }
    }

    fn semantic_tokens(&self, params: &Value) -> Option<Value> {
        let uri = params.pointer("/textDocument/uri")?.as_str()?;
        let doc = self.documents.get(uri)?;
        let response = optional_api(
            json!({"source":core_text(&doc.text),"semantic_tokens":true}),
            "semantic_tokens",
        )?;
        let mut data = Vec::new();
        let (mut previous_line, mut previous_character) = (0u64, 0u64);
        for token in response.get("semantic_tokens")?.as_array()? {
            let start = token.pointer("/span/start")?;
            let end = token.pointer("/span/end")?;
            let line = start.get("line")?.as_u64()?;
            let character = start.get("character")?.as_u64()?
                + u64::from(line == 0 && doc.text.starts_with('\u{feff}'));
            let end_line = end.get("line")?.as_u64()?;
            let end_character = end.get("character")?.as_u64()?
                + u64::from(end_line == 0 && doc.text.starts_with('\u{feff}'));
            if line != end_line
                || end_character <= character
                || line < previous_line
                || (line == previous_line && character < previous_character)
                || !valid_token_position(&doc.text, line, character)
                || !valid_token_position(&doc.text, end_line, end_character)
            {
                return None;
            }
            let kind = TOKEN_TYPES
                .iter()
                .position(|k| Some(*k) == token.get("kind").and_then(Value::as_str))?;
            let mut modifiers = 0u64;
            for modifier in token.get("modifiers")?.as_array()? {
                let index = TOKEN_MODIFIERS
                    .iter()
                    .position(|m| Some(*m) == modifier.as_str())?;
                modifiers |= 1 << index;
            }
            data.extend([
                line - previous_line,
                if line == previous_line {
                    character - previous_character
                } else {
                    character
                },
                end_character - character,
                kind as u64,
                modifiers,
            ]);
            previous_line = line;
            previous_character = character;
        }
        Some(json!({"data":data}))
    }

    fn code_actions(&self, params: &Value) -> Option<Value> {
        let uri = params.pointer("/textDocument/uri")?.as_str()?;
        let doc = self.documents.get(uri)?;
        let range = params.get("range")?;
        let start = offset(&doc.text, range.get("start")?)?;
        let end = offset(&doc.text, range.get("end")?)?;
        if start > end {
            return None;
        }
        let context = params.get("context")?.as_object()?;
        if let Some(only) = context.get("only") {
            let only = only.as_array()?;
            if !only.iter().any(|kind| matches!(kind.as_str(), Some("" | "quickfix"))) {
                return Some(json!([]));
            }
        }
        if !self.versioned_edits || !doc.synchronized {
            return Some(json!([]));
        }
        let response = respond(&Request {
            source: core_text(&doc.text).to_owned(),
            ..Default::default()
        });
        let prefix = doc.text.len() - core_text(&doc.text).len();
        let mut actions = Vec::new();
        for diagnostic in response.diagnostics {
            for fix in diagnostic.fixes {
                if fix.span.origin != isn::api::Origin::Source {
                    continue;
                }
                let fix_start = fix.span.start + prefix;
                let fix_end = fix.span.end + prefix;
                let intersects = if start == end {
                    fix_start <= start && start <= fix_end
                } else {
                    fix_start < end && start < fix_end
                };
                if intersects {
                    actions.push(json!({
                        "title":format!("Replace with `{}`", fix.replacement),
                        "kind":"quickfix",
                        "edit":{"documentChanges":[{"textDocument":{"uri":uri,"version":doc.version},
                            "edits":[{"range":span_range(&doc.text, &fix.span),"newText":fix.replacement}]}]}
                    }));
                }
            }
        }
        Some(json!(actions))
    }

    fn diagnostics(&self, uri: &str) -> Value {
        let doc = &self.documents[uri];
        let request = Request {
            source: core_text(&doc.text).to_string(),
            ..Default::default()
        };
        let response = respond(&request);
        let diagnostics: Vec<_> = response.diagnostics.iter().map(|d| {
            let primary = d.labels.iter().find(|l| l.primary).or_else(|| d.labels.first());
            let range = primary.map(|l| span_range(&doc.text, &l.span)).unwrap_or_else(|| json!({"start":{"line":0,"character":0},"end":{"line":0,"character":0}}));
            let mut message = d.message.clone();
            if let Some(label) = primary.filter(|l| !l.text.is_empty()) {
                message.push_str(&format!("\n{}", label.text));
            }
            for note in &d.notes { message.push_str(&format!("\n{note}")); }
            if !self.related_information {
                for label in d.labels.iter().filter(|l| Some(*l) != primary && !l.text.is_empty()) {
                    message.push_str(&format!("\n{}", label.text));
                }
            }
            let related: Vec<_> = d.labels.iter().filter(|l| Some(*l) != primary && !l.text.is_empty())
                .map(|l| json!({"location":{"uri":uri,"range":span_range(&doc.text, &l.span)},"message":l.text})).collect();
            let severity = match d.severity {
                isn::api::Severity::Error => 1,
                isn::api::Severity::Warning => 2,
                isn::api::Severity::Info => 3,
                isn::api::Severity::Hint => 4,
            };
            let mut result = json!({"range":range,"severity":severity,"code":d.code,"source":"isn","message":message});
            if self.related_information && !related.is_empty() { result["relatedInformation"] = json!(related); }
            result
        }).collect();
        json!({"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{"uri":uri,"version":doc.version,"diagnostics":diagnostics}})
    }
}

fn optional_api(request: Value, field: &str) -> Option<Value> {
    let request: Request = serde_json::from_value(request).ok()?;
    let response = serde_json::to_value(respond(&request)).ok()?;
    response.get(field)?;
    Some(response)
}

fn core_text(text: &str) -> &str {
    text.strip_prefix('\u{feff}').unwrap_or(text)
}

fn valid_coordinate(text: &str, coordinate: &str) -> bool {
    let validation = Request {
        source: core_text(text).to_owned(),
        query: Some("0".to_owned()),
        at: Some(coordinate.to_owned()),
        budget: Some(HOVER_BUDGET),
        ..Default::default()
    };
    respond(&validation).reading.is_some()
}

fn valid_token_position(text: &str, line: u64, character: u64) -> bool {
    let position = json!({"line":line,"character":character});
    offset(text, &position).is_some_and(|byte| position_at(text, byte) == position)
}

fn core_position(text: &str, position: &Value) -> Option<Value> {
    let line = position.get("line")?.as_u64()?;
    let character = position.get("character")?.as_u64()?;
    let character = if line == 0 && text.starts_with('\u{feff}') {
        character.checked_sub(1)?
    } else {
        character
    };
    Some(json!({"line":line,"character":character}))
}

fn json_span_range(text: &str, span: &Value) -> Option<Value> {
    let prefix = text.len() - core_text(text).len();
    let start = usize::try_from(span.get("start")?.as_u64()?)
        .ok()?
        .checked_add(prefix)?;
    let end = usize::try_from(span.get("end")?.as_u64()?)
        .ok()?
        .checked_add(prefix)?;
    if start > end || !text.is_char_boundary(start) || !text.is_char_boundary(end) {
        return None;
    }
    Some(json!({"start":position_at(text, start),"end":position_at(text, end)}))
}

fn span_range(text: &str, span: &isn::api::Span) -> Value {
    let prefix = text.len() - core_text(text).len();
    json!({"start":position_at(text, span.start + prefix),"end":position_at(text, span.end + prefix)})
}

fn position_at(text: &str, byte: usize) -> Value {
    let mut line = 0;
    let mut character = 0;
    let mut chars = text[..byte.min(text.len())].chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\r' => {
                if chars.peek() == Some(&'\n') {
                    chars.next();
                }
                line += 1;
                character = 0;
            }
            '\n' => {
                line += 1;
                character = 0;
            }
            _ => character += c.len_utf16(),
        }
    }
    json!({"line":line,"character":character})
}

fn open_params(params: &Value) -> Option<(&str, &str, i64)> {
    let doc = params.get("textDocument")?;
    Some((
        doc.get("uri")?.as_str()?,
        doc.get("text")?.as_str()?,
        doc.get("version")?.as_i64()?,
    ))
}

fn change_params(params: &Value) -> Option<(&str, i64, &Vec<Value>)> {
    let doc = params.get("textDocument")?;
    Some((
        doc.get("uri")?.as_str()?,
        doc.get("version")?.as_i64()?,
        params.get("contentChanges")?.as_array()?,
    ))
}

fn offset(text: &str, pos: &Value) -> Option<usize> {
    let line = usize::try_from(pos.get("line")?.as_u64()?).ok()?;
    let character = usize::try_from(pos.get("character")?.as_u64()?).ok()?;
    let mut start = 0;
    for _ in 0..line {
        let next = text[start..].find(['\r', '\n'])? + start;
        start = next + 1;
        if text.as_bytes()[next] == b'\r' && text.as_bytes().get(start) == Some(&b'\n') {
            start += 1;
        }
    }
    let tail = &text[start..];
    let end = tail.find(['\r', '\n']).unwrap_or(tail.len());
    let mut units = 0;
    for (i, c) in tail[..end].char_indices() {
        if units == character {
            return Some(start + i);
        }
        units += c.len_utf16();
        if units > character {
            return None;
        }
    }
    Some(start + end)
}

fn apply_change(text: &mut String, change: &Value) -> Option<()> {
    let replacement = change.get("text")?.as_str()?;
    match change.get("range") {
        None => *text = replacement.to_string(),
        Some(range) => {
            let start = offset(text, range.get("start")?)?;
            let end = offset(text, range.get("end")?)?;
            if start > end {
                return None;
            }
            if let Some(length) = change.get("rangeLength")
                && length.as_u64()? != text[start..end].encode_utf16().count() as u64 {
                    return None;
                }
            text.replace_range(start..end, replacement);
        }
    }
    Some(())
}
