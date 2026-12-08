//! Soundness regression suite for Batch 1 (`S4-01`, `S4-02`, `S4-04`, `S4-05`,
//! `S4-06`, `S4-07`, `S3-01`, and `S2-07` in `zed-check`).

use std::error::Error;

use zed_check::diag::E_INVALID_ELSE_PAT;
use zed_check::{check_module_source, elaborate_module_source};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;
use zed_zir::{ConstVal, NodeKind, PrimOp, RegionKind, ZirType, plan_module_rc, verify_rc_balance};

type TestRes = Result<(), Box<dyn Error>>;

fn has_code(diags: &zed_diag::DiagBag, code: &str) -> bool {
    diags.as_slice().iter().any(|d| d.code == code)
}

#[test]
fn s4_01_and_s4_05_reject_refutable_and_invalid_else_patterns() -> TestRes {
    let mut interner = Interner::new();
    // S4-01a: nested `#outer(#inner(v))` against `#outer(#inner(int)) | #outer(#other(Utf8String))`
    let nested_src = r#"
g(b: bool) -> int | #outer(#inner(int)) | #outer(#other(Utf8String)) =
    if b { #outer(#inner(1)) } else { #outer(#other("s")) };
f(b: bool) -> int = g(b) else #outer(#inner(v)) -> v;
"#;
    let (_, _, ty_nested) = check_module_source(FileId(0), nested_src, &mut interner);
    assert!(
        has_code(&ty_nested.diags, E_INVALID_ELSE_PAT),
        "refutable nested atom payload in `else` must fail: {:?}",
        ty_nested.diags
    );

    // S4-01b: literal payload `else #err(0) -> 1` against `#err(int)`
    let lit_pay_src = r#"
g() -> int | #err(int) = #err(5);
f() -> int = g() else #err(0) -> 1;
"#;
    let (_, _, ty_lit) = check_module_source(FileId(0), lit_pay_src, &mut interner);
    assert!(
        has_code(&ty_lit.diags, E_INVALID_ELSE_PAT),
        "refutable literal payload in `else` must fail"
    );

    // S4-01c: mismatched tuple payload arity and refutable nested tuple in `else`
    let bad_arity_src = r#"
g() -> int | #err(int) = #err(5);
f1() -> int = g() else #err(a, b) -> a;
f2() -> int = g() else #err((a, b)) -> a;
"#;
    let (_, _, ty_arity) = check_module_source(FileId(0), bad_arity_src, &mut interner);
    assert!(has_code(&ty_arity.diags, E_INVALID_ELSE_PAT));

    // S4-05: unsupported non-atom patterns, named payload fields, and duplicate tags in `else`
    // must all emit `E_INVALID_ELSE_PAT` and NEVER discharge atoms.
    let invalid_else_src = r#"
g() -> int | #err = #err;
f1() -> int = g() else (0) -> 1;
f2() -> int = g() else (p, q) -> 1;
"#;
    let (_, _, ty_inv) = check_module_source(FileId(0), invalid_else_src, &mut interner);
    assert!(has_code(&ty_inv.diags, E_INVALID_ELSE_PAT));

    let field_and_dup_src = r#"
g_rec() -> int | #err({ msg: Utf8String }) = #err({ msg: "x" });
f_named() -> int = g_rec() else #err(msg: x) -> len(x);
f_short() -> int = g_rec() else #err(msg:) -> 0;
g_int() -> int | #err(int) = #err(1);
f_dup() -> int = g_int() else (#err(a) | #err(b)) -> 0;
"#;
    let (_, _, ty_fd) = check_module_source(FileId(0), field_and_dup_src, &mut interner);
    let fd_err_count = ty_fd
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_INVALID_ELSE_PAT)
        .count();
    assert!(
        fd_err_count >= 3,
        "named fields, shorthand fields, and duplicate tags in `else` must emit E_INVALID_ELSE_PAT: {:?}",
        ty_fd.diags
    );

    // Payload binder on bare `#err` or mixed `#err | #err(int)` MUST emit `E_INVALID_ELSE_PAT`
    // and MUST NOT discharge `#err`.
    let bare_or_mixed_src = r#"
g_bare() -> int | #err = #err;
f_bare() -> int = g_bare() else #err(v) -> 0;
g_mixed(b: bool) -> int | #err | #err(int) = if b { #err } else { #err(5) };
f_mixed(b: bool) -> int = g_mixed(b) else #err(v) -> v + 1;
"#;
    let (_, _, ty_bm) = check_module_source(FileId(0), bare_or_mixed_src, &mut interner);
    let bm_err_count = ty_bm
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_INVALID_ELSE_PAT)
        .count();
    assert!(
        bm_err_count >= 2,
        "payload binder on bare or mixed `#err` must emit E_INVALID_ELSE_PAT: {:?}",
        ty_bm.diags
    );

    // Positive: irrefutable nested tuple payload `else #pair((a, b))` IS allowed and works.
    let ok_nested_tup = r#"
g() -> int | #pair(int, Utf8String) = #pair(10, "abcd");
main() -> int = g() else #pair((a, b)) -> a + len(b);
"#;
    let (_, _, _, elab) = elaborate_module_source(FileId(0), ok_nested_tup, &mut interner)?;
    assert_eq!(
        elab.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(14)))
    );
    Ok(())
}

#[test]
fn s4_02_multi_binder_else_projects_tuple_elements() -> TestRes {
    let mut interner = Interner::new();
    // Treating `a` as the full `(int, Utf8String)` tuple MUST be rejected!
    let bad_src = r#"
g() -> int | #pair(int, Utf8String) = #pair(10, "abcd");
f() -> int = g() else #pair(a, b) -> len(a.1);
"#;
    let (_, _, ty_bad) = check_module_source(FileId(0), bad_src, &mut interner);
    assert!(
        ty_bad.has_errors(),
        "`else #pair(a, b) -> len(a.1)` must fail because `a: int`"
    );

    // Valid element projection `a: int`, `b: Utf8String` MUST pass and evaluate accurately!
    let ok_src = r#"
g() -> int | #pair(int, Utf8String) = #pair(10, "abcd");
main() -> int = g() else #pair(a, b) -> a + len(b);
"#;
    let (_, _, _, elab) = elaborate_module_source(FileId(0), ok_src, &mut interner)?;
    assert_eq!(
        elab.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(14)))
    );
    Ok(())
}

#[test]
fn s4_04_literal_pattern_installs_not_atom_guard_on_multi_carrier_union() -> TestRes {
    let mut interner = Interner::new();
    let src = r#"
classify(x: int | Utf8String | #none) -> int = match x {
    5 -> 10,
    _ -> 2,
};
main() -> (int, int, int) = (classify(5), classify("hi"), classify(#none));
"#;
    let (_, _, _, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    assert!(
        elab.module
            .nodes
            .as_slice()
            .iter()
            .any(|n| matches!(n.kind, NodeKind::Prim(PrimOp::IsAnyAtom))),
        "literal `5` over `int | Utf8String | #none` must emit `IsAnyAtom` guard in ZIR"
    );
    assert_eq!(
        elab.kernel.eval_entry(&mut interner)?,
        Some(Value::Tuple(vec![
            Value::Int(Int::from(10)),
            Value::Int(Int::from(2)),
            Value::Int(Int::from(2)),
        ]))
    );
    Ok(())
}

#[test]
fn s4_06_and_s4_07_f32_pattern_and_payload_else_rc_typing() -> TestRes {
    let mut interner = Interner::new();
    // S4-06: `f32` literal pattern preserves `ConstVal::F32` / `ZirType::F32` in ZIR.
    let f32_src = r#"
check_f32(x: f32) -> int = match x {
    0.5f32 -> 1,
    _ -> 0,
};
main() -> int = check_f32(0.5f32);
"#;
    let (_, _, _, elab_f32) = elaborate_module_source(FileId(0), f32_src, &mut interner)?;
    let has_f32_const = elab_f32
        .module
        .consts
        .as_slice()
        .iter()
        .any(|c| matches!(c, ConstVal::F32(_)));
    assert!(
        has_f32_const,
        "f32 match pattern must emit `ConstVal::F32` in ZIR"
    );

    // S4-07: `else #err -> 0` on `#err(Utf8String)` types handler param as boxed `ZirType::Atom(None)`,
    // while bare `else #bare -> 0` keeps unboxed `ZirType::Atom(Some(#bare))`.
    let rc_src = r#"
fail_str(flag: bool) -> int | #err(Utf8String) =
    if flag { #err("owned-heap-string") } else { 7 };
fail_bare(flag: bool) -> int | #bare =
    if flag { #bare } else { 7 };
handle_owned(flag: bool) -> int = fail_str(flag) else #err -> 0;
handle_bare(flag: bool) -> int = fail_bare(flag) else #bare -> 0;
main() -> int = handle_owned(true) + handle_bare(true);
"#;
    let (_, _, _, elab_rc) = elaborate_module_source(FileId(0), rc_src, &mut interner)?;
    let rc_plan = plan_module_rc(&elab_rc.module)?;
    verify_rc_balance(&elab_rc.module, &rc_plan)?;
    let handler_tys: Vec<ZirType> = elab_rc
        .module
        .regions
        .as_slice()
        .iter()
        .filter(|r| r.kind == RegionKind::ElseHandler)
        .filter_map(|r| r.params.first())
        .filter_map(|&vid| elab_rc.module.edge_facts.get(vid.0 as usize))
        .map(|f| f.ty.clone())
        .collect();
    assert!(
        handler_tys.contains(&ZirType::Atom(None)),
        "payload-carrying `#err` handler must receive boxed `ZirType::Atom(None)`: {handler_tys:?}"
    );
    let bare_sym = interner.intern("bare");
    assert!(
        handler_tys.contains(&ZirType::Atom(Some(bare_sym))),
        "payloadless `#bare` handler keeps unboxed `ZirType::Atom(Some(#bare))`: {handler_tys:?}"
    );
    assert_eq!(
        elab_rc.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(0)))
    );
    Ok(())
}

#[test]
fn s3_01_ieee_float_narrowing_zero_nan_and_self_eq() -> TestRes {
    let mut interner = Interner::new();
    // 1. `-0.0 == +0.0` MUST stay reachable (so `10 / 0` inside the `if` branch is still caught!).
    let neg_pos_zero = r#"
f(a: f64[-0.0..=-0.0], b: f64[0.0..=0.0]) -> int = if a == b { 10 / 0 } else { 0 };
"#;
    let (_, _, ty_z) = check_module_source(FileId(0), neg_pos_zero, &mut interner);
    assert!(
        ty_z.has_errors(),
        "`if -0.0 == +0.0` branch is reachable and must still report `#divByZero`"
    );

    // 2. `NaN != NaN`: `if x != x` on `f64` MUST stay reachable!
    let nan_ne = r#"
f(x: f64) -> int = if x != x { 10 / 0 } else { 0 };
"#;
    let (_, _, ty_nan) = check_module_source(FileId(0), nan_ne, &mut interner);
    assert!(
        ty_nan.has_errors(),
        "`if x != x` on `f64` is reachable for NaN and must still report `#divByZero`"
    );

    // 3. `x == x` clears `may_nan`, making `x` a valid non-NaN `Map` key (and rejecting unguarded `x`).
    let unguarded_key = r#"
bad(x: f64) -> int = { local m = Map((x, 42)); m[x] else #notFound -> 0 };
"#;
    let (_, _, ty_bad_key) = check_module_source(FileId(0), unguarded_key, &mut interner);
    assert!(ty_bad_key.has_errors(), "unguarded `f64` key must fail");

    let guarded_key = r#"
good(x: f64) -> int = if x == x {
    local m = Map((x, 42));
    m[x] else #notFound -> 0
} else {
    0
};
good32(x: f32) -> int = if x == x {
    local m = Map((x, 7));
    m[x] else #notFound -> 0
} else {
    0
};
good16(x: f16) -> int = if x == x { 1 } else { 0 };
goodbf(x: bf16) -> int = if x == x { 1 } else { 0 };
main() -> int = good(1.5) + good(0.0 / 0.0);
"#;
    let (_, _, _, elab) = elaborate_module_source(FileId(0), guarded_key, &mut interner)?;
    assert_eq!(
        elab.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(42)))
    );
    Ok(())
}

#[test]
fn s2_07_euclidean_div_and_positive_mod_typechecking() -> TestRes {
    let mut interner = Interner::new();
    // Exact Euclidean division bounds on negative divisors + positive-modulus `mod`.
    let ok_src = r#"
d1() -> -3 = 7 div -2;
d2() -> 4 = -7 div -2;
d3() -> -1 = -1 div 4;
m_pos(x: int) -> int = if x > 0 { 7 mod x } else { 0 };
m_neg() -> int = (7 mod -2) else #divByZero -> 99;
main() -> int = d1() + d2() + d3() + m_pos(4) + m_neg();
"#;
    let (_, _, _, elab) = elaborate_module_source(FileId(0), ok_src, &mut interner)?;
    // -3 + 4 + (-1) + 3 + 99 = 102
    assert_eq!(
        elab.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(102)))
    );

    // `x != 0` is NOT sufficient for `a mod x` (negative `x` raises `#divByZero`!).
    let bad_nonzero_mod = r#"
bad(x: int) -> int = if x != 0 { 7 mod x } else { 0 };
"#;
    let (_, _, ty_nz) = check_module_source(FileId(0), bad_nonzero_mod, &mut interner);
    assert!(
        ty_nz.has_errors(),
        "`x != 0` must NOT discharge `#divByZero` for `7 mod x`"
    );

    // Literal negative modulus `7 mod -2` MUST require `#divByZero` handling.
    let bad_lit_mod = "bad() -> int = 7 mod -2;\n";
    let (_, _, ty_lm) = check_module_source(FileId(0), bad_lit_mod, &mut interner);
    assert!(ty_lm.has_errors(), "`7 mod -2` must require `#divByZero`");

    // Call expression in comparison (`if k() == 5`) or `match k()` must NOT narrow function `k`!
    let bad_call_narrow = r#"
k() -> int = 2 + 3;
bad() -> int = if k() == 5 { "not an int" } else { 0 };
"#;
    let (_, _, ty_cn) = check_module_source(FileId(0), bad_call_narrow, &mut interner);
    assert!(
        ty_cn.has_errors(),
        "`if k() == 5` must NOT mark live `then` branch unreachable"
    );
    let ok_match_call = r#"
k() -> int = 2 + 3;
main() -> int = match k() {
    5 -> k() + 1,
    _ -> 0,
};
"#;
    let (_, _, _, elab_mc) = elaborate_module_source(FileId(0), ok_match_call, &mut interner)?;
    assert_eq!(
        elab_mc.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(6)))
    );
    Ok(())
}
