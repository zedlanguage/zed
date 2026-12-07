//! Regression tests for remap soundness:
//! - Punned arguments preserve slot alignment in `.rekey`, `reindex`,
//!   and `discard` (never silently certifying the trailing value callback).
//! - `TypeNode::Range` guarantee is `never`, so dynamic `(0..<n).map(..)[i]`
//!   cannot fabricate a total lookup.
//! - Scoped `@injective` / `@unique` witness extraction preserves
//!   certification precision without cloning module-wide tables.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::check_module_source;
use zed_intern::Interner;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

fn check_diags(src: &str) -> Vec<(String, String)> {
    let mut interner = Interner::new();
    let (_, res, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(res.errors.is_empty(), "resolve errors: {:?}", res.errors);
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| {
            let mut full = d.headline.clone();
            for n in &d.notes {
                full.push(' ');
                full.push_str(n);
            }
            for l in &d.labels {
                full.push(' ');
                full.push_str(&l.message);
            }
            (d.code.to_string(), full)
        })
        .collect()
}

#[test]
fn punned_rekey_arg_cannot_bypass_injectivity_via_value_callback() -> TestRes {
    // Method form: `f:` is punned and maps every key to `0`; the second argument
    // `(v: int) -> v` MUST NOT be shifted into slot 0 and certified as Identity.
    let method_src = r#"
bad_method(m: Map(int, int)) = {
    local f = (k: int) -> 0;
    m.rekey(f:, (v: int) -> v)
};
"#;
    let m_diags = check_diags(method_src);
    assert!(
        m_diags
            .iter()
            .any(|(c, h)| c == "E_REMAP_UNPROVED_INJECTIVE" && h.contains("punned")),
        "punned method-form rekey must be refused as punned, got: {m_diags:?}"
    );

    // Calculus call form with punned receiver AND punned key callback.
    let call_bad_src = r#"
bad_call(m: Map(int, int)) = {
    local f = (k: int) -> 0;
    reindex(m:, f:, (v: int) -> v)
};
"#;
    let c_diags = check_diags(call_bad_src);
    assert!(
        c_diags
            .iter()
            .any(|(c, h)| c == "E_REMAP_UNPROVED_INJECTIVE" && h.contains("punned")),
        "punned call-form reindex must refuse punned key arg, got: {c_diags:?}"
    );

    // Positive controls: punned receiver `m:` in `reindex` and `discard` keeps
    // argument slot alignment intact (passing a constant value callback `(v: int) -> 0`
    // proves the old `filter_map` shift into slot 0 is gone!).
    let ok_src = r#"
ok_reindex_pun_recv(m: Map(int, int)) -> Map(int, int) =
    reindex(m:, (k: int) -> k + 1, (v: int) -> 0);

ok_discard_pun_recv(m: Map(int, int | Utf8String)) -> Map(int, int) =
    discard(m:, v -> v is int);
"#;
    let ok_diags = check_diags(ok_src);
    assert!(
        ok_diags.is_empty(),
        "punned receiver in reindex/discard must preserve arg alignment: {ok_diags:?}"
    );
    Ok(())
}

#[test]
fn dynamic_range_map_and_rekey_do_not_over_guarantee_keys() -> TestRes {
    let bad_map_idx = r#"
bad_range_map(n: int) -> int = (0..<n).map(x -> x * 2)[50];
"#;
    let map_diags = check_diags(bad_map_idx);
    assert!(
        map_diags.iter().any(|(c, _)| c == "E_UNHANDLED_FAILURE"),
        "unhandled dynamic range map index must fail with E_UNHANDLED_FAILURE: {map_diags:?}"
    );

    let bad_rekey_idx = r#"
bad_range_rekey(n: int) -> int = (0..<n).rekey(k -> k + 1)[50];
"#;
    let rk_diags = check_diags(bad_rekey_idx);
    assert!(
        rk_diags.iter().any(|(c, _)| c == "E_UNHANDLED_FAILURE"),
        "unhandled dynamic range rekey index must fail with E_UNHANDLED_FAILURE: {rk_diags:?}"
    );

    let ok_range = r#"
ok_range_map_atom(n: int) -> int | #notFound = (0..<n).map(x -> x * 2)[50];
ok_range_map_else(n: int) -> int = (0..<n).map(x -> x * 2)[50] else #notFound -> 0;
ok_range_rekey_else(n: int) -> int = (0..<n).rekey(k -> k + 1)[50] else #notFound -> 0;
"#;
    let ok_diags = check_diags(ok_range);
    assert!(
        ok_diags.is_empty(),
        "handling #notFound on mapped/rekeyed dynamic range must succeed: {ok_diags:?}"
    );
    Ok(())
}

#[test]
fn scoped_witness_tables_preserve_injective_and_unique_precision() -> TestRes {
    let ok_src = r#"
@injective
inj_a(k: int) -> int = k + 10;

@injective
inj_b(k: int) -> int = k * 2 + 1;

@unique(id, #transactional)
struct User { id: int, name: Utf8String }

@unique(code, #transactional)
struct Other { code: int }

ok_scoped(m: Map(int, int), users: Map(User, int)) -> int = {
    local r1 = m.rekey(k -> inj_a(k));
    local r2 = m.rekey(k -> {
        local t = inj_b(k);
        t
    });
    local r3 = users.rekey(u -> u.id) else #collision -> Map();
    _ = (r1, r2, r3);
    0
};
"#;
    let ok_diags = check_diags(ok_src);
    assert!(
        ok_diags.is_empty(),
        "scoped witness extraction must certify @injective and @unique(#transactional): {ok_diags:?}"
    );

    // Negative control: bare non-transactional `@unique` cannot silently drop `#collision`.
    let bare_unique_src = r#"
@unique(id)
struct User { id: int, name: Utf8String }
bad_unique(users: Map(User, int)) = users.rekey(u -> u.id);
"#;
    let bare_diags = check_diags(bare_unique_src);
    assert!(
        bare_diags
            .iter()
            .any(|(c, _)| c == "E_REMAP_UNPROVED_INJECTIVE"),
        "bare non-transactional @unique must be refused: {bare_diags:?}"
    );

    // Negative control: unannotated helper is still refused.
    let bad_src = r#"
@injective
inj_ok(k: int) -> int = k + 1;

unannotated(k: int) -> int = k * k;

bad_scoped(m: Map(int, int)) = m.rekey(k -> unannotated(k));
"#;
    let bad_diags = check_diags(bad_src);
    assert!(
        bad_diags
            .iter()
            .any(|(c, _)| c == "E_REMAP_UNPROVED_INJECTIVE"),
        "unannotated helper must still be refused: {bad_diags:?}"
    );
    Ok(())
}
