use isn::api::{Coordinate, Model, Number, Query, Reading, Value};

pub const SOURCE: &str =
    "sample(anchor_t) { [=>]: (anchor + 1/3) * (anchor - 2/5) / (anchor + 7/3) + 1/7 }\n";

// Each seed denotes the same exactly representable mathematical anchor as its ratio.
pub const COORDINATES: [(i64, i64, &str, &str); 4] = [
    (-1, 1, "-sqrt(1)", "59/70"),
    (1, 2, "sqrt(1)/2", "41/238"),
    (1, 1, "sqrt(1)", "67/175"),
    (2, 1, "sqrt(4)", "457/455"),
];

pub struct Case {
    pub exact_query: Query,
    pub approximate_query: Query,
    pub exact_coordinate: Coordinate,
    pub approximate_coordinate: Coordinate,
    pub seed: &'static str,
    pub expected: &'static str,
}

pub fn setup() -> Vec<Case> {
    let model = Model::compile(SOURCE);
    assert!(model.diagnostics().is_empty(), "{:?}", model.diagnostics());
    COORDINATES
        .iter()
        .map(|&(numer, denom, seed, expected)| Case {
            exact_query: model
                .query(&format!("sample(({numer}/{denom})_t)"))
                .expect("exact-anchor query must parse"),
            approximate_query: model
                .query(&format!("sample(({seed})_t)"))
                .expect("approximate-anchor query must parse"),
            exact_coordinate: Coordinate::ratio(numer, denom).unwrap(),
            approximate_coordinate: model
                .coordinate(seed, None)
                .expect("approximate coordinate must read"),
            seed,
            expected,
        })
        .collect()
}

pub fn number(reading: Reading) -> Number {
    match reading {
        Reading::Value {
            value: Value::Number(number),
            ..
        } => number,
        other => panic!("expected numeric reading, got {other:?}"),
    }
}
