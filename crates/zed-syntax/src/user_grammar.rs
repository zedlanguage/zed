//! Bijective user-defined grammars (`struct T grammar { ... }`,
//! `type T = Utf8String matching grammar { ... };`, and `type T = A | B;`).
//!
//! Provides:
//! - Flat-arena grammar IR and iterative Zed surface parser (`parse_user_grammar_spec`)
//! - `O(V + E)` static verifier enforcing nullability termination, guarded
//!   left-recursion, strict text/binary separation, explicit binary `endian` /
//!   `bitorder` / `length(f)` / `tagged(f, ...)` layout, invertibility, and
//!   emission-disjointness (`verify_user_grammar`)
//! - Strictly iterative `O(N)` Squirrel-LR packrat text parser (`parse_text`,
//!   `parse_text_recovering`) and canonical text printer (`serialize_text`) safe
//!   at `10,000+` nesting depth
//! - Strictly iterative `O(N)` binary parser (`parse_bytes`), zero-allocation
//!   `O(1)` suffix-bound / `O(log k)` tag validator (`validate_bytes`), and
//!   canonical binary serializer (`serialize_bytes`)
//! - Corpus `#7` JSON grammar (`corpus_json_grammar`) and Corpus `#30` RPC
//!   grammar (`corpus_rpc_grammar`) round-trip helpers.

#![forbid(unsafe_code)]

mod binary;
mod binary_bits;
mod binary_encode;
mod binary_validate;
mod charset;
mod compile;
mod compile_binary;
mod compile_lower;
mod engine;
mod engine_leaf;
mod engine_memo;
mod engine_recover;
mod engine_resume;
mod error;
mod ir;
mod memo;
mod parse_facets;
mod parse_spec;
mod print;
mod value;
mod verify;
mod verify_binary;
mod verify_binary_width;
mod verify_disjoint;
mod verify_disjoint_lr;
mod verify_lr;
mod verify_sets;

pub use charset::CharSet256;
pub use compile::{
    CompiledUserGrammar, CompiledUserRule, UserClauseId, UserParseStats, UserRuleId,
};
pub use error::{GrammarExecError, GrammarParseError, GrammarSyntaxError, GrammarVerifyError};
pub use ir::{
    BitOrder, CharClass, Endianness, GExpr, GExprId, GrammarFacet, GrammarMode,
    RelationalConstraint, RepeatKind, RuleKind, ScalarType, UserGrammarRule, UserGrammarSpec,
};
pub use parse_spec::parse_user_grammar_spec;
pub use print::{fmt_canon_f64, format_scalar_canonical};
pub use value::{
    CANON_F32_NAN_BITS, CANON_F64_NAN_BITS, ParsedDocument, ParsedField, ParsedNode, ParsedValueId,
    RecoveredBatch, RecoveredRecord, ScalarValue, canonicalize_f32_bits, canonicalize_f64_bits,
    documents_equal,
};
pub use verify::{GrammarVerifyReport, VerifiedRuleInfo, verify_user_grammar};

/// Authoritative Corpus `#7` JSON subset grammar (`zed/corpus/07-json-parser/json.zed`).
pub const CORPUS_JSON_GRAMMAR_SOURCE: &str = r#"
struct KeyVal  grammar { key: JsonStr ":" value: Json }
struct JsonObj grammar { "{" entries: KeyVal* sep "," "}" }
struct JsonArr grammar { "[" items: Json* sep "," "]" }
type JsonStr = Utf8String matching grammar { "\"" (alpha | digit | " ")* "\"" };
type JsonNum = Utf8String matching grammar { "-"? digit+ ("." digit+)? };
type JsonLit = Utf8String matching grammar { "true" | "false" | "null" };
type Json    = JsonObj | JsonArr | JsonStr | JsonNum | JsonLit;
"#;

/// Authoritative Corpus `#30` client/server RPC grammar (`zed/corpus/30-client-server/api.zed`).
pub const CORPUS_RPC_GRAMMAR_SOURCE: &str = r#"
type Word  = Utf8String matching grammar { alpha+ };
type Count = Utf8String matching grammar { digit+ };
struct Get     grammar { "get" item: Word }
struct Buy     grammar { "buy" item: Word qty: Count }
type Request   = Get | Buy;
struct Price   grammar { item: Word "=" amount: Count }
struct Missing grammar { "missing:" item: Word }
type Response  = Price | Missing;
"#;

/// Parses and returns the Corpus `#7` JSON [`UserGrammarSpec`].
pub fn corpus_json_grammar_spec() -> Result<UserGrammarSpec, GrammarParseError> {
    parse_user_grammar_spec(CORPUS_JSON_GRAMMAR_SOURCE)
}

fn compile_from_source(
    src: &str,
    fallback_rule: &str,
) -> Result<CompiledUserGrammar, GrammarVerifyError> {
    let spec = parse_user_grammar_spec(src).map_err(|_| GrammarVerifyError::InvalidFacet {
        rule: fallback_rule.to_owned(),
        reason: "built-in corpus grammar failed to parse",
    })?;
    CompiledUserGrammar::compile(&spec)
}

/// Parses, verifies, and compiles the Corpus `#7` JSON grammar.
pub fn compile_corpus_json_grammar() -> Result<CompiledUserGrammar, GrammarVerifyError> {
    compile_from_source(CORPUS_JSON_GRAMMAR_SOURCE, "Json")
}

/// Parses and returns the Corpus `#30` RPC [`UserGrammarSpec`].
pub fn corpus_rpc_grammar_spec() -> Result<UserGrammarSpec, GrammarParseError> {
    parse_user_grammar_spec(CORPUS_RPC_GRAMMAR_SOURCE)
}

/// Parses, verifies, and compiles the Corpus `#30` RPC grammar.
pub fn compile_corpus_rpc_grammar() -> Result<CompiledUserGrammar, GrammarVerifyError> {
    compile_from_source(CORPUS_RPC_GRAMMAR_SOURCE, "Request")
}

/// Executes the Corpus `#7` line-by-line JSON round-trip pipeline:
/// each line either prints its canonical serialized text or `error at {pos}`.
pub fn run_corpus_json_lines(
    compiled: &CompiledUserGrammar,
    input: &str,
) -> Result<String, GrammarExecError> {
    let batch = compiled.parse_text_recovering("Json", input, b'\n')?;
    let mut out = String::with_capacity(input.len());
    for rec in &batch.records {
        match &rec.outcome {
            Ok(doc) => {
                let printed = compiled.serialize_text(doc)?;
                out.push_str(&printed);
                out.push('\n');
            }
            Err(err) => {
                out.push_str(&format!("error at {}\n", err.pos));
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::compile_from_source;

    #[test]
    fn compile_from_source_maps_parse_failure_to_verify_error() {
        assert!(compile_from_source("not a grammar", "Bad").is_err());
    }
}
