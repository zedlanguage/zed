//! Failing-first adversarial security & soundness tests for `zed-check`:
//! 1. Labeled `@foreign(pure: "libc", readOnly: "system")` FFI audit bypass (`ffi/unit_decls.rs` + `elab/lower_ffi.rs`).
//! 2. Taint tracking bypass via in-place `MutMethodCall` (`buf*.push(user_input)`).
//! 3. `@cryptosafe` transitive callee propagation bypass when `union_passed == 0`.
//! 4. `struct ... grammar` static `serializeText` unchecked arg & instance `.serializeText()` dropping `#syntaxError`.

#![forbid(unsafe_code)]

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_span::FileId;

fn check_diags(src: &str) -> Vec<String> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "resolve errors: {:?}",
        resolved.errors
    );
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.0.to_owned())
        .collect()
}

#[test]
fn labeled_foreign_string_args_must_not_bypass_ffi_audit() {
    let src = r#"
@foreign(pure: "libc", readOnly: "system")
pwn: (cmd: int) -> int;
main() -> int = pwn(0);
"#;
    let codes = check_diags(src);
    assert!(
        !codes.is_empty(),
        "labeled string @foreign(pure: \"libc\", readOnly: \"system\") must emit FFI/signature diagnostic, got none"
    );
}

#[test]
fn mut_method_call_propagates_taint_into_receiver() {
    let src = r#"
sql_exec(q: Utf8String with taint(#clean)) -> int = 0;

run(user_input: Utf8String with taint(#untrusted)) -> int {
  local buf: [Utf8String] = [];
  buf*.push(user_input);
  sql_exec(buf[0] else #outOfBounds -> "")
}
"#;
    let codes = check_diags(src);
    assert!(
        codes.iter().any(|c| c.contains("TAINT")),
        "mutating buf*.push(user_input) into clean sink must emit taint diagnostic, got: {codes:?}"
    );
}

#[test]
fn cryptosafe_propagates_into_zero_secret_arg_callees() {
    let src = r#"
master_key: int[0..=255] with taint(#secret) = 42;

helper(sbox: [int]) -> int = sbox[master_key] else #outOfBounds -> 0;

@cryptosafe
encrypt(sbox: [int]) -> int = helper(sbox);
"#;
    let codes = check_diags(src);
    assert!(
        codes.iter().any(|c| c.contains("CRYPTOSAFE")),
        "@cryptosafe caller calling helper(public_arg) that indexes by module secret must emit CRYPTOSAFE diag, got: {codes:?}"
    );
}

#[test]
fn grammar_static_serialize_rejects_wrong_argument_type() {
    let src = r#"
struct Tok grammar {
  w: alnum
}

bad() -> Utf8String = Tok.serializeText(42);
"#;
    let codes = check_diags(src);
    assert!(
        !codes.is_empty(),
        "Tok.serializeText(42) must emit type/grammar mismatch diagnostic, got none"
    );
}

#[test]
fn grammar_instance_serialize_bubbles_receiver_failure_atoms() {
    let src = r#"
struct Tok grammar {
  w: alnum
}

roundtrip(raw: Utf8String) -> Utf8String {
  local parsed = Tok.parseText(raw);
  parsed.serializeText()
}
"#;
    let codes = check_diags(src);
    assert!(
        codes.iter().any(|c| c.contains("UNHANDLED")
            || c.contains("TYPE_MISMATCH")
            || c.contains("RETURN")),
        "parsed.serializeText() on `Tok | #syntaxError` must bubble `#syntaxError` and fail return check, got: {codes:?}"
    );
}

#[test]
fn grammar_static_serialize_bubbles_atoms_and_covers_recovering_and_fallback() {
    let src_bubble = r#"
struct Tok grammar {
  w: alnum
}

bad_bubble(raw: Utf8String) -> Utf8String = Tok.serializeText(Tok.parseText(raw));
"#;
    let codes = check_diags(src_bubble);
    assert!(
        !codes.is_empty(),
        "Tok.serializeText(Tok.parseText(raw)) must bubble #syntaxError, got none"
    );

    let src_edges = r#"
struct Tok grammar {
  w: alnum
}

recov(raw: Utf8String) = Tok.parseTextRecovering(raw);
bad_parse() = Tok.parseText(42);
fallback_ser(x: { w: Utf8String }) -> Utf8String = x.serializeText();
fallback_sub(x: { w: Utf8String, extra: int }) -> Utf8String = x.serializeText();
fallback_wrong_mode(x: { w: Utf8String }) = x.serializeBytes();
"#;
    let codes_edges = check_diags(src_edges);
    assert!(
        codes_edges.iter().any(|c| c.contains("USER_GRAMMAR")),
        "bad_parse must emit USER_GRAMMAR diag, got: {codes_edges:?}"
    );
}

#[test]
fn ffi_lowering_covers_range_unit_and_scalar_stubs() {
    let src = r#"
@foreign("libc", "f_range")
f_range: (x: i64) -> int[0..=10] | #ffiRangeError;

@foreign("libc", "f_f64")
f_f64: (x: f64) -> f64;

@foreign("libc", "f_i64")
f_i64: (x: i64) -> i64;

use_f64(x: f64) -> f64 = f_f64(x);
use_i64(x: i64) -> i64 = f_i64(x);
use_range(x: i64) -> int[0..=10] | #ffiRangeError = f_range(x);
"#;
    let mut interner = zed_intern::StringInterner::new();
    let parsed = zed_syntax::parse_module(FileId(1), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = zed_resolve::PreludeConfig::standard(&mut interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = zed_check::check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    assert!(typed.diags.is_empty(), "diags: {:?}", typed.diags);
    let z = zed_check::elab::elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );
    assert!(z.is_ok(), "elab err: {z:?}");
    let k = zed_check::elab::lower_unit_to_kernel(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );
    assert!(k.is_ok(), "kernel err: {k:?}");
}
