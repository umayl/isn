//! ISN: one notation for continuous and discrete change. The reference reader and checker.

pub mod api;
pub mod ast;
pub mod desugar;
pub mod diag;
pub mod lex;
pub mod num;
pub mod parse;
pub mod read;
pub mod sym;

/// Runs the Rust example of docs/json.md as a doctest.
#[cfg(doctest)]
#[doc = include_str!("../docs/json.md")]
pub struct JsonDoc;
