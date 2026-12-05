//! Regression and coverage suite for `R45-CHK-CONV`:
//! - `DefId`-resolved verified `@monotone` callables and clamped-branch polarity,
//! - Overflow-free `i64::MIN` hyperplane wavefront solver and exact `Int` dot verification,
//! - `O(w log w)` interval-vs-residue modular sweeps, modulus-diversity fail-closed guard,
//!   block-exit deferred piecewise disjointness, and 3-tier multi-dim disjointness,
//! - `O(|body|)` SCC-topological and worklist loop-carrier fixpoint pre-convergence,
//! - Complete `ports.rs` contract coverage (`via_codec`, `with_wire_type`, key-witness purity).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_check::codec::{CodecClass, CodecProofRoute, CodecSpec};
use zed_check::fix_check::{
    E_FIX_NON_MONOTONE, FixDomainKind, IterationOrder, classify_loop_iteration_order,
};
use zed_check::gen_check::E_GEN_PIECEWISE_COLLISION;
use zed_check::gen_check::boundary::hyperplane::{
    HyperplaneOutcome, solve_hyperplane_wavefront, verify_normal,
};
use zed_check::gen_check::disjoint::{
    DisjointnessProof, E_GEN_UNPROVED_DISJOINTNESS, ExclusiveArm, PiecewiseDomain, PiecewiseWriter,
    check_piecewise_disjointness, check_piecewise_disjointness_paths,
};
use zed_check::gen_check::disjoint_ast::E_GEN_NON_INJECTIVE_MUT_KEY;
use zed_check::ports::{
    Commutes, PortCommitStrength, PortDirection, PortFailureAction, PortKind, PortOverflowPolicy,
    PortSpec, PureRegionKind, PushAckCheck, check_port_descriptor, check_port_purity,
    check_port_purity_with_key_witness, check_push_ack_bubbling, check_retry_or_hedge_allowed,
};
use zed_check::{TypedUnit, check_module_source};
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{Expr, ExprId};
use zed_types::{TypeArena, TypeNode, is_subtype};

type TestRes = Result<(), Box<dyn Error>>;

fn sp(i: u32) -> Span {
    Span::new(FileId(0), BytePos(i), BytePos(i + 1))
}

fn check_src(src: &str) -> (Interner, zed_syntax::ParseOutput, ResolvedUnit, TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors for:\n{src}\n{:?}",
        parsed.errors
    );
    (interner, parsed, resolved, typed)
}

fn first_loop_id(ast: &zed_syntax::ast::AstArena) -> Result<ExprId, String> {
    for raw in 0..ast.expr_count() {
        let id = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        if matches!(ast.expr(id), Some(Expr::Loop { .. })) {
            return Ok(id);
        }
    }
    Err("expected at least one `loop` expression".to_owned())
}

fn find_def(resolved: &ResolvedUnit, interner: &Interner, name: &str) -> Result<DefId, String> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("symbol `{name}` not interned"))?;
    for (def_id, info) in resolved.defs.iter_enumerated() {
        if info.name == sym {
            return Ok(def_id);
        }
    }
    Err(format!("definition `{name}` not found"))
}

fn loop_order_of(src: &str) -> Result<(TypedUnit, IterationOrder), String> {
    let (_interner, parsed, _resolved, typed) = check_src(src);
    let lid = first_loop_id(&parsed.arena)?;
    let order = typed
        .loop_classification(lid)
        .map(|c| c.order)
        .ok_or_else(|| "missing loop_classification entry".to_owned())?;
    Ok((typed, order))
}

#[test]
fn unverified_monotone_callable_emits_diag_and_downgrades_to_gen() -> TestRes {
    let src = r#"
@monotone bad(x: Set(bool)) -> Set(bool) = if x.contains(true) { Set() } else { { false } };
f() = loop {
    initial s: Set(bool) = Set();
    s' = s.union(bad(s));
    until s' == s;
};
"#;
    let (interner, parsed, resolved, typed) = check_src(src);
    let lid = first_loop_id(&parsed.arena)?;
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_FIX_NON_MONOTONE),
        "expected `{E_FIX_NON_MONOTONE}` for antitone `@monotone bad`, got: {:?}",
        typed.diags.as_slice()
    );
    assert_eq!(
        typed.loop_classification(lid).map(|c| c.order),
        Some(IterationOrder::Gen),
        "antitone `@monotone` callable must downgrade loop to IterationOrder::Gen"
    );

    let env = zed_check::TypeEnv::new(&resolved, &mut Interner::new());
    let direct = classify_loop_iteration_order(&env, &parsed.arena, &resolved, &interner, lid);
    assert_eq!(direct.order, IterationOrder::Gen);
    Ok(())
}

#[test]
fn monotone_def_id_isolation_methods_transitive_and_clamped_branches() -> TestRes {
    // 1. Local non-monotone shadow of verified top-level `@monotone` fn must NOT inherit trust.
    let shadowed_src = r#"
@monotone helper(x: Set(bool)) -> Set(bool) = x.union({ true });
f() = {
    local helper(x: Set(bool)) -> Set(bool) = if x.contains(true) { Set() } else { { false } };
    loop {
        initial s: Set(bool) = Set();
        s' = s.union(helper(s));
        until s' == s;
    }
};
"#;
    let (typed_sh, order_sh) = loop_order_of(shadowed_src)?;
    assert!(
        !typed_sh
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_FIX_NON_MONOTONE)
    );
    assert_eq!(order_sh, IterationOrder::Gen);

    // 2. Transitive verified `@monotone` call chain + valid clamped integer branches stay Fix(Lattice).
    for ok_src in [
        "@monotone step1(x: Set(bool)) -> Set(bool) = x.union({ true });\n@monotone step2(x: Set(bool)) -> Set(bool) = step1(x);\nf() = loop { initial s: Set(bool) = Set(); s' = s.union(step2(s)); until s' == s; };",
        "@monotone clamp_lt(n: int[0..=100]) -> int[0..=100] = if n < 100 { n + 1 } else { 100 };\nf() = loop { initial n: int[0..=100] = 0; n' = max(n, clamp_lt(n)); until n' == n; };",
        "@monotone clamp_gt_flip(n: int[0..=100]) -> int[0..=100] = if 100 > n { n + 1 } else { 100 };\nf() = loop { initial n: int[0..=100] = 0; n' = max(n, clamp_gt_flip(n)); until n' == n; };",
        "@monotone clamp_ge(n: int[0..=100]) -> int[0..=100] = if n >= 100 { 100 } else { n + 1 };\nf() = loop { initial n: int[0..=100] = 0; n' = max(n, clamp_ge(n)); until n' == n; };",
        "@monotone clamp_lower(n: int[0..=100]) -> int[0..=100] = if n > 0 { n - 1 } else { 0 };\nf() = loop { initial n: int[0..=100] = 0; n' = max(n, clamp_lower(n)); until n' == n; };",
        "@monotone clamp_le_low(n: int[0..=100]) -> int[0..=100] = if n <= 0 { 0 } else { n - 1 };\nf() = loop { initial n: int[0..=100] = 0; n' = max(n, clamp_le_low(n)); until n' == n; };",
        "@monotone clamp_const_left(n: int[0..=100]) -> int[0..=100] = if 0 <= n { n } else { 0 };\nf() = loop { initial n: int[0..=100] = 0; n' = max(n, clamp_const_left(n)); until n' == n; };",
        "@pure @monotone clamp_add_lhs(n: int[0..=100]) -> int[0..=100] = if n < 100 { 1 + n } else { 100 };\n@monotone const_val = 1;\nf() = loop { initial n: int[0..=100] = 0; n' = max(n, clamp_add_lhs(n)); until n' == n; };",
        "@monotone step_inv(x: Set(bool)) -> Set(bool) = x.union({ true });\nf() = loop { initial s: Set(bool) = Set(); s' = s.union(step_inv({ true })); until s' == s; };",
        "f() = loop { initial n: int[0..=10] = 0; n' = n.max(1); until n' == n; };",
        "f() = loop { initial n: int[0..=10] = 0; n' = max(n, max(n.max(1), 0.max(1))); until n' == n; };",
        "@monotone clamp_lt_flip(n: int[0..=100]) -> int[0..=100] = if 0 < n { n } else { 0 };\nf() = loop { initial n: int[0..=100] = 0; n' = max(n, clamp_lt_flip(n)); until n' == n; };",
        "@monotone clamp_ge_flip(n: int[0..=100]) -> int[0..=100] = if 100 >= n { n } else { 100 };\nf() = loop { initial n: int[0..=100] = 0; n' = max(n, clamp_ge_flip(n)); until n' == n; };",
        "f() = loop { initial n: int[0..=100] = 0; n' = max(n, if n < 100 { n } else { 100 }); until n' == n; };",
        "f() = loop { initial x: int[0..=15] = 0; x' = bitOr(x, bitOr(x, 2)); until x' == x; };",
    ] {
        let (t, ord) = loop_order_of(ok_src)?;
        assert!(
            !t.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_FIX_NON_MONOTONE),
            "unexpected E_FIX_NON_MONOTONE for:\n{ok_src}\n{:?}",
            t.diags.as_slice()
        );
        assert_eq!(
            ord,
            IterationOrder::Fix(FixDomainKind::Lattice),
            "verified monotone loop must be Fix(Lattice):\n{ok_src}"
        );
    }

    // 3. Non-monotone clamped jumps & user-shadowed `max` fail closed to Gen.
    for bad_src in [
        "@monotone bad_jump(n: int[0..=100]) -> int[0..=100] = if n < 100 { n + 2 } else { 100 };\nf() = loop { initial n: int[0..=100] = 0; n' = max(n, bad_jump(n)); until n' == n; };",
        "@monotone bad_le(n: int[0..=100]) -> int[0..=100] = if n <= 100 { n + 1 } else { 100 };\nf() = loop { initial n: int[0..=100] = 0; n' = max(n, bad_le(n)); until n' == n; };",
        "@monotone bad_low_jump(n: int[0..=100]) -> int[0..=100] = if n > 0 { n - 2 } else { 0 };\nf() = loop { initial n: int[0..=100] = 0; n' = max(n, bad_low_jump(n)); until n' == n; };",
        "max(a: int[0..=10], b: int[0..=10]) -> int[0..=10] = 10 - a;\nf() = loop { initial n: int[0..=10] = 0; n' = max(n, 1); until n' == n; };",
        "f() = { local max = (a: int, b: int) -> a; loop { initial n: int[0..=10] = 0; n' = max(n, 1); until n' == n; } };",
        "@monotone bad_eq(n: int[0..=10]) -> int[0..=10] = if n == 0 { n } else { 0 };\nf() = loop { initial n: int[0..=10] = 0; n' = max(n, bad_eq(n)); until n' == n; };",
        "@monotone bad_const_cmp(n: int[0..=10]) -> int[0..=10] = if (n + 1) < (n + 2) { n } else { 0 };\nf() = loop { initial n: int[0..=10] = 0; n' = max(n, bad_const_cmp(n)); until n' == n; };",
        "@monotone step_m(x: Set(bool)) -> Set(bool) = x.union({ true });\nf() = loop { initial s: Set(bool) = Set(); s' = s.union(step_m(if s.contains(true) { Set() } else { { false } })); until s' == s; };",
        "f() = loop { initial n: int[0..=100] = 0; n' = max(n, if n < 100 { n + 1 } else { 100 }); until n' == n; };",
        "struct S { v: int }\nS.union(other: int) -> int = 10 - other;\nf(x: S) = loop { initial n: int[0..=10] = 0; n' = max(n, x.union(n)); until n' == n; };",
        "@monotone bad_flip_eq(n: int[0..=10]) -> int[0..=10] = if 100 == n { n } else { 0 };\nf() = loop { initial n: int[0..=10] = 0; n' = max(n, bad_flip_eq(n)); until n' == n; };",
        "@monotone bad_mul(n: int[0..=10]) -> int[0..=10] = if n < 10 { n * 2 } else { 10 };\nf() = loop { initial n: int[0..=10] = 0; n' = max(n, bad_mul(n)); until n' == n; };",
        "@monotone bad_nested_add(n: int[0..=10]) -> int[0..=10] = if n < 10 { (n + 1) + 1 } else { 10 };\nf() = loop { initial n: int[0..=10] = 0; n' = max(n, bad_nested_add(n)); until n' == n; };",
        "f() = loop { initial n: int[0..=10] = 0; n' = max(n, max(10 - n, 1)); until n' == n; };",
        "f() = loop { initial n: int[0..=10] = 0; n' = max(n, n.max(10 - n)); until n' == n; };",
        "f() = loop { initial n: int[0..=10] = 0; n' = max(n, (10 - n).max(1)); until n' == n; };",
        "f() = loop { initial n: int[0..=10] = 0; n' = max(n, n.max(1, 2)); until n' == n; };",
        "f() = loop { initial n: int[0..=10] = 0; n' = max(n, max(n, 1, 2)); until n' == n; };",
        "f() = loop { initial n: int[0..=10] = 0; n' = max(n, max(if n == 0 { 1 } else { 0 }, 1)); until n' == n; };",
        "f() = loop { initial n: int[0..=10] = 0; n' = max(n, max(1, if n == 0 { 1 } else { 0 })); until n' == n; };",
        "f() = loop { initial n: int[0..=10] = 0; n' = max(n, (if n == 0 { 1 } else { 0 }).max(1)); until n' == n; };",
        "f() = loop { initial n: int[0..=10] = 0; n' = max(n, n.max(if n == 0 { 1 } else { 0 })); until n' == n; };",
        "@monotone bad_sub_rhs(n: int[0..=10]) -> int[0..=10] = if n < 10 { 10 - n } else { 10 };\nf() = loop { initial n: int[0..=10] = 0; n' = max(n, bad_sub_rhs(n)); until n' == n; };",
        "bitOr(a: int[0..=15], b: int[0..=15]) -> int[0..=15] = 15 - a;\nf() = loop { initial x: int[0..=15] = 0; x' = bitOr(x, bitOr(x, 2)); until x' == x; };",
    ] {
        let (_t, ord) = loop_order_of(bad_src)?;
        assert_eq!(
            ord,
            IterationOrder::Gen,
            "non-monotone clamped jump / shadowed builtin must downgrade to Gen:\n{bad_src}"
        );
    }

    // 4. Verified `@monotone` method (with gen & invariant args) vs non-monotone method.
    let method_ok = "struct BoxInt { v: int[0..=10] }\n@monotone BoxInt.bump(k: int[0..=10]) -> int[0..=10] = max(k, 1);\nf(b: BoxInt) = loop { initial n: int[0..=10] = 0; n' = max(n, max(b.bump(n), b.bump(1))); until n' == n; };";
    let (tm_ok, om_ok) = loop_order_of(method_ok)?;
    assert!(
        !tm_ok
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_FIX_NON_MONOTONE)
    );
    assert_eq!(om_ok, IterationOrder::Fix(FixDomainKind::Lattice));

    let method_bad = "struct BoxInt { v: int[0..=10] }\n@monotone BoxInt.flip(k: int[0..=10]) -> int[0..=10] = 10 - k;\nf(b: BoxInt) = loop { initial n: int[0..=10] = 0; n' = max(n, b.flip(n)); until n' == n; };";
    let (tm_bad, om_bad) = loop_order_of(method_bad)?;
    assert!(
        tm_bad
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_FIX_NON_MONOTONE)
    );
    assert_eq!(om_bad, IterationOrder::Gen);
    Ok(())
}

#[test]
fn monotone_method_receiver_order_isolation_and_scc_cycles() -> TestRes {
    // 1. P0 soundness: `@monotone int.bump()` is monotone under `<=`, NOT `<=_bit` / `>=_bit` / `>=`.
    for bad_recv in [
        "@monotone int.bump() -> int = this + 1;\nf() = loop { initial x: int[0..=15] = 0; initial y: int[0..=15] = 0; x' = bitOr(x, 2); y' = bitOr(y, x.bump()); until x' == x && y' == y; };",
        "@monotone int.bump() -> int = this + 1;\nf() = loop { initial x: int[0..=15] = 7; initial y: int[0..=15] = 7; x' = bitAnd(x, 3); y' = bitAnd(y, x.bump()); until x' == x && y' == y; };",
        "@monotone int.bump() -> int = this + 1;\nf() = loop { initial x: int[0..=15] = 5; initial y: int[0..=15] = 5; x' = min(x, 1); y' = min(y, x.bump()); until x' == x && y' == y; };",
    ] {
        let (t, ord) = loop_order_of(bad_recv)?;
        assert!(
            !t.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_FIX_NON_MONOTONE),
            "int.bump is monotone under <=, unexpected diag: {:?}",
            t.diags.as_slice()
        );
        assert_eq!(
            ord,
            IterationOrder::Gen,
            "non-Asc receiver polarity must NOT leak through `@monotone` method:\n{bad_recv}"
        );
    }

    // 2. Positive reverse-declared `@monotone` fn + method SCC chain & Asc receiver stay Fix(Lattice).
    for ok_rev in [
        "struct BoxSet { v: int }\n@monotone m0(b: BoxSet, s: Set(bool)) -> Set(bool) = m1(b, s);\n@monotone m1(b: BoxSet, s: Set(bool)) -> Set(bool) = b.add_outer(s);\n@monotone BoxSet.add_outer(s: Set(bool)) -> Set(bool) = this.add_inner(s);\n@monotone BoxSet.add_inner(s: Set(bool)) -> Set(bool) = s.union({ true });\nf(b: BoxSet) = loop { initial s: Set(bool) = Set(); s' = s.union(m0(b, s)); until s' == s; };",
        "@monotone bool.or_true() -> bool = this || true;\nf() = loop { initial b = false; b' = b || b.or_true(); until b' == b; };",
    ] {
        let (t_rev, o_rev) = loop_order_of(ok_rev)?;
        assert!(
            !t_rev
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_FIX_NON_MONOTONE),
            "reverse-declared `@monotone` chain must verify: {:?}",
            t_rev.diags.as_slice()
        );
        assert_eq!(o_rev, IterationOrder::Fix(FixDomainKind::Lattice));
    }

    // 3. Self-recursive & mutually recursive `@monotone` SCCs fail closed with E_FIX_NON_MONOTONE.
    for cyc_src in [
        "@monotone self_rec(s: Set(bool)) -> Set(bool) = self_rec(s);\nf() = loop { initial s: Set(bool) = Set(); s' = s.union(self_rec(s)); until s' == s; };",
        "@monotone ca(s: Set(bool)) -> Set(bool) = cb(s);\n@monotone cb(s: Set(bool)) -> Set(bool) = ca(s);\nf() = loop { initial s: Set(bool) = Set(); s' = s.union(ca(s)); until s' == s; };",
    ] {
        let (t_cyc, o_cyc) = loop_order_of(cyc_src)?;
        assert!(
            t_cyc
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_FIX_NON_MONOTONE),
            "cyclic `@monotone` SCC must emit E_FIX_NON_MONOTONE:\n{cyc_src}"
        );
        assert_eq!(o_cyc, IterationOrder::Gen);
    }
    Ok(())
}

#[test]
fn hyperplane_wavefront_extreme_i64_min_zero_overflow_and_exact_fallback() {
    let extreme_2d = vec![vec![i64::MIN, i64::MIN], vec![i64::MIN, i64::MIN]];
    let out = solve_hyperplane_wavefront(2, &extreme_2d);
    assert!(
        matches!(out, HyperplaneOutcome::Acyclic(ref w) if verify_normal(&w.normal, &extreme_2d)),
        "expected Acyclic on duplicate [i64::MIN, i64::MIN], got {out:?}"
    );

    assert!(verify_normal(
        &[i64::MIN, i64::MIN],
        &[vec![i64::MIN, i64::MIN]]
    ));
    assert!(!verify_normal(
        &[i64::MIN, i64::MIN],
        &[vec![i64::MAX, i64::MAX]]
    ));
    assert!(!verify_normal(&[1, 0], &[vec![1, 2, 3]]));
    assert!(verify_normal(
        &[i64::MIN, i64::MIN, i64::MIN],
        &[vec![i64::MIN, i64::MIN, i64::MIN]]
    ));
    assert!(matches!(
        solve_hyperplane_wavefront(
            2,
            &[vec![i64::MIN + 1, i64::MIN + 1], vec![i64::MAX, i64::MAX]]
        ),
        HyperplaneOutcome::Infeasible { .. }
    ));

    let cone_min = vec![vec![i64::MIN, 0], vec![0, i64::MIN]];
    assert!(matches!(
        solve_hyperplane_wavefront(2, &cone_min),
        HyperplaneOutcome::Acyclic(ref w) if verify_normal(&w.normal, &cone_min)
    ));
    let extreme_3d = vec![
        vec![i64::MIN, i64::MIN, 0],
        vec![i64::MIN, 0, i64::MIN],
        vec![0, i64::MIN, i64::MIN],
    ];
    assert!(matches!(
        solve_hyperplane_wavefront(3, &extreme_3d),
        HyperplaneOutcome::Acyclic(ref w) if verify_normal(&w.normal, &extreme_3d)
    ));

    let oblique_3d = vec![
        vec![2, -1, 0],
        vec![4, -2, 0],
        vec![0, 2, -1],
        vec![-1, 0, 2],
    ];
    assert!(matches!(
        solve_hyperplane_wavefront(3, &oblique_3d),
        HyperplaneOutcome::Acyclic(ref w) if verify_normal(&w.normal, &oblique_3d)
    ));
    let infeasible_3d = vec![vec![1, -1, 0], vec![0, 1, -1], vec![-1, 0, 1]];
    assert!(matches!(
        solve_hyperplane_wavefront(3, &infeasible_3d),
        HyperplaneOutcome::Infeasible { .. }
    ));
    let tied_3d = vec![
        vec![2, -1, -1],
        vec![-1, 2, -1],
        vec![-1, -1, 3],
        vec![3, -1, -1],
        vec![-1, 3, -1],
    ];
    assert!(matches!(
        solve_hyperplane_wavefront(3, &tied_3d),
        HyperplaneOutcome::Acyclic(ref w) if verify_normal(&w.normal, &tied_3d)
    ));
}

#[test]
fn interval_vs_residue_wide_narrow_wrapping_and_exclusive_arms() {
    let mut odd_even = Vec::new();
    for k in 0..32i64 {
        let u = u32::try_from(k).unwrap_or(0);
        odd_even.push(PiecewiseDomain::Interval {
            lo: 2 * k + 1,
            hi: 2 * k + 1,
            span: sp(u),
            arm: None,
        });
        odd_even.push(PiecewiseDomain::Residue {
            modulus: 2,
            rem: 0,
            lo: Some(2 * k),
            hi: Some(2 * k),
            span: sp(100 + u),
            arm: None,
        });
    }
    assert_eq!(
        check_piecewise_disjointness(&odd_even, false),
        DisjointnessProof::Disjoint
    );

    // Wide interval Pass 1 (`lo <= re.lo <= hi`) and Pass 2 (`re.lo < lo <= re.hi`).
    let wide_p1 = [
        PiecewiseDomain::Interval {
            lo: 0,
            hi: 10,
            span: sp(1),
            arm: None,
        },
        PiecewiseDomain::Residue {
            modulus: 5,
            rem: 2,
            lo: Some(7),
            hi: Some(22),
            span: sp(2),
            arm: None,
        },
    ];
    assert!(matches!(
        check_piecewise_disjointness(&wide_p1, false),
        DisjointnessProof::Collision(ref c) if c[0].witness == Some(7)
    ));

    let wide_p2 = [
        PiecewiseDomain::Interval {
            lo: 12,
            hi: 18,
            span: sp(1),
            arm: None,
        },
        PiecewiseDomain::Residue {
            modulus: 5,
            rem: 4,
            lo: Some(0),
            hi: Some(20),
            span: sp(2),
            arm: None,
        },
        PiecewiseDomain::Residue {
            modulus: 5,
            rem: 3,
            lo: Some(13),
            hi: Some(25),
            span: sp(3),
            arm: None,
        },
    ];
    assert!(matches!(
        check_piecewise_disjointness(&wide_p2, false),
        DisjointnessProof::Collision(ref c) if c.iter().any(|x| x.witness == Some(14))
    ));

    // Narrow wrapping negative intervals (`[-3, 2]` and `[-13, -8]` mod 10) & `i64::MIN`.
    let wrap_hit_1 = [
        PiecewiseDomain::Interval {
            lo: -3,
            hi: 2,
            span: sp(1),
            arm: None,
        },
        PiecewiseDomain::Residue {
            modulus: 10,
            rem: 8,
            lo: Some(-20),
            hi: Some(20),
            span: sp(2),
            arm: None,
        },
    ];
    assert!(matches!(
        check_piecewise_disjointness(&wrap_hit_1, false),
        DisjointnessProof::Collision(ref c) if c[0].witness == Some(-2)
    ));

    let wrap_hit_2 = [
        PiecewiseDomain::Interval {
            lo: -13,
            hi: -8,
            span: sp(1),
            arm: None,
        },
        PiecewiseDomain::Residue {
            modulus: 10,
            rem: 2,
            lo: Some(-30),
            hi: Some(0),
            span: sp(2),
            arm: None,
        },
    ];
    assert!(matches!(
        check_piecewise_disjointness(&wrap_hit_2, false),
        DisjointnessProof::Collision(ref c) if c[0].witness == Some(-8)
    ));

    let wrap_disjoint = [
        PiecewiseDomain::Interval {
            lo: -3,
            hi: 2,
            span: sp(1),
            arm: None,
        },
        PiecewiseDomain::Residue {
            modulus: 10,
            rem: 5,
            lo: Some(-20),
            hi: Some(20),
            span: sp(2),
            arm: None,
        },
    ];
    assert_eq!(
        check_piecewise_disjointness(&wrap_disjoint, false),
        DisjointnessProof::Disjoint
    );

    let min_hit = [
        PiecewiseDomain::Interval {
            lo: i64::MIN,
            hi: i64::MIN + 5,
            span: sp(1),
            arm: None,
        },
        PiecewiseDomain::Residue {
            modulus: 10,
            rem: i64::MIN.rem_euclid(10),
            lo: Some(i64::MIN),
            hi: Some(i64::MIN + 20),
            span: sp(2),
            arm: None,
        },
    ];
    assert!(matches!(
        check_piecewise_disjointness(&min_hit, false),
        DisjointnessProof::Collision(ref cols) if cols[0].witness == Some(i64::MIN)
    ));

    // Exclusive-arm wide AND narrow intervals vs residues -> Disjoint.
    let arm0 = [ExclusiveArm {
        branch_id: 7,
        arm_idx: 0,
    }];
    let arm1 = [ExclusiveArm {
        branch_id: 7,
        arm_idx: 1,
    }];
    let arm2 = [ExclusiveArm {
        branch_id: 7,
        arm_idx: 2,
    }];
    let excl_writers = [
        PiecewiseWriter {
            domain: PiecewiseDomain::Interval {
                lo: 0,
                hi: 100,
                span: sp(1),
                arm: None,
            },
            branch_path: &arm0,
        },
        PiecewiseWriter {
            domain: PiecewiseDomain::Interval {
                lo: 4,
                hi: 6,
                span: sp(2),
                arm: None,
            },
            branch_path: &arm2,
        },
        PiecewiseWriter {
            domain: PiecewiseDomain::Residue {
                modulus: 10,
                rem: 5,
                lo: Some(0),
                hi: Some(100),
                span: sp(3),
                arm: None,
            },
            branch_path: &arm1,
        },
    ];
    assert_eq!(
        check_piecewise_disjointness_paths(&excl_writers, false),
        DisjointnessProof::Disjoint
    );

    // Multi-remainder narrow segment-tree query hitting both `l & 1 == 1` and `r & 1 == 1`
    // where `rem = 6` sorts earlier in `res_q` (`q_lo = -1`) so right child beats `best`.
    let mut multi_rem: Vec<PiecewiseDomain> = (0..8i64)
        .map(|rem| PiecewiseDomain::Residue {
            modulus: 10,
            rem,
            lo: Some(if rem == 6 { -10 } else { 0 }),
            hi: Some(50),
            span: sp(u32::try_from(rem + 1).unwrap_or(1)),
            arm: None,
        })
        .collect();
    multi_rem.push(PiecewiseDomain::Interval {
        lo: 1,
        hi: 6,
        span: sp(50),
        arm: None,
    });
    assert!(matches!(
        check_piecewise_disjointness(&multi_rem, false),
        DisjointnessProof::Collision(ref cols) if cols[0].witness == Some(6)
    ));
}

#[test]
fn modulus_diversity_guard_fail_closed_exclusive_and_same_mod_collision() {
    let mut mixed_mods = Vec::new();
    for k in 0..20i64 {
        let u = u32::try_from(k).unwrap_or(0);
        mixed_mods.push(PiecewiseDomain::Residue {
            modulus: 2 * k + 3,
            rem: 1,
            lo: Some(0),
            hi: Some(1_000),
            span: sp(u),
            arm: None,
        });
    }
    mixed_mods.push(PiecewiseDomain::Interval {
        lo: 0,
        hi: 10,
        span: sp(99),
        arm: None,
    });
    assert!(matches!(
        check_piecewise_disjointness(&mixed_mods, false),
        DisjointnessProof::RequiresAssertEmpty(ref obs) if !obs.is_empty()
    ));

    let mut excl_mods = Vec::new();
    for k in 0..20u32 {
        excl_mods.push(PiecewiseDomain::Residue {
            modulus: i64::from(2 * k + 3),
            rem: 1,
            lo: Some(0),
            hi: Some(1_000),
            span: sp(k),
            arm: Some(ExclusiveArm {
                branch_id: 99,
                arm_idx: k,
            }),
        });
    }
    excl_mods.push(PiecewiseDomain::Interval {
        lo: 0,
        hi: 10,
        span: sp(200),
        arm: Some(ExclusiveArm {
            branch_id: 99,
            arm_idx: 200,
        }),
    });
    assert_eq!(
        check_piecewise_disjointness(&excl_mods, false),
        DisjointnessProof::Disjoint
    );

    mixed_mods.push(PiecewiseDomain::Residue {
        modulus: 3,
        rem: 1,
        lo: Some(0),
        hi: Some(100),
        span: sp(250),
        arm: None,
    });
    assert!(matches!(
        check_piecewise_disjointness(&mixed_mods, false),
        DisjointnessProof::Collision(ref cols) if !cols.is_empty()
    ));
}

#[test]
fn block_exit_and_multidim_piecewise_disjointness_and_loop_trial_rollback() {
    let grid_ok = "grid_ok() = {\n\tlocal g[i in 0..=1][j in 0..=1] = i + j;\n\tlocal g[i in 0..=1][j in 2..=3] = i + j;\n\tlocal g[i in 2..=3][j in 0..=1] = i + j;\n\tlocal g[i in 2..=3][j in 2..=3] = i + j;\n\tg\n};";
    let (_, _, _, t_ok) = check_src(grid_ok);
    assert!(!t_ok.has_errors(), "{:?}", t_ok.diags.as_slice());

    let grid_bad = "grid_bad() = {\n\tlocal g[i in 0..=2][j in 0..=2] = i + j;\n\tlocal g[i in 2..=4][j in 2..=4] = i + j;\n\tg\n};";
    let (_, _, _, t_bad) = check_src(grid_bad);
    assert!(
        t_bad
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_GEN_PIECEWISE_COLLISION)
    );

    let tier1_ok = "tier1_ok() = {\n\tlocal g[i in 0..=1][j in 0..=5] = i + j;\n\tlocal g[i in 2..=3][j in 0..=5] = i + j;\n\tlocal g[i in 5..=4][j in 0..=5] = i + j;\n\tg\n};";
    let (_, _, _, t_t1) = check_src(tier1_ok);
    assert!(!t_t1.has_errors(), "{:?}", t_t1.diags.as_slice());

    let mix_disj = "mix_disj(n: int) = {\n\tlocal g[i in 0..<n][j in 0..=1] = i + j;\n\tlocal g[i in n..<n + 4][j in 0..=1] = i + j;\n\tlocal g[i in 0..<n][j in 2..=3] = i + j;\n\tg\n};";
    let (_, _, _, t_md) = check_src(mix_disj);
    assert!(!t_md.has_errors(), "{:?}", t_md.diags.as_slice());

    let mix_col = "mix_col(n: int) = {\n\tlocal g[i in 0..<n][j in 0..=2] = i + j;\n\tlocal g[i in 0..<n][j in 2..=4] = i + j;\n\tg\n};";
    let (_, _, _, t_mc) = check_src(mix_col);
    assert!(
        t_mc.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_GEN_PIECEWISE_COLLISION)
    );

    let mix_unproved = "mix_unproved(xs: [int], ys: [int]) = {\n\tlocal g[i in xs][j in ys] = i + j;\n\tlocal g[i in ys][j in xs] = i + j;\n\tg\n};";
    let (_, _, _, t_mu) = check_src(mix_unproved);
    assert!(
        t_mu.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_GEN_UNPROVED_DISJOINTNESS),
        "expected 2D arbitrary unproved disjointness, got {:?}",
        t_mu.diags.as_slice()
    );

    let mut big_mix = String::from("big_mix(n: int) = {\n");
    for k in 0..70usize {
        let _ = writeln!(big_mix, "\tlocal g[i in 0..<n][j in {k}..={k}] = i + j;");
    }
    big_mix.push_str("\tg\n};\n");
    let (_, _, _, t_t1_big) = check_src(&big_mix);
    assert!(!t_t1_big.has_errors(), "{:?}", t_t1_big.diags.as_slice());

    let mut big_cap = String::from("big_cap(n: int) = {\n");
    for k in 0..70usize {
        let lo = k % 35;
        let _ = writeln!(big_cap, "\tlocal g[i in 0..<n][j in {lo}..={lo}] = i + j;");
    }
    big_cap.push_str("\tg\n};\n");
    let (_, _, _, t_cap) = check_src(&big_cap);
    assert!(
        t_cap
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_GEN_UNPROVED_DISJOINTNESS)
    );

    let top_col = "arr[i in 0..=3] = i;\narr[i in 2..=5] = i + 1;\n";
    let (_, _, _, t_top) = check_src(top_col);
    assert!(
        t_top
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_GEN_PIECEWISE_COLLISION)
    );

    let loop_rollback = "f() = loop t {\n\twhile t < 3;\n\tinitial acc = 0;\n\tp[i in 0..=0] = 0;\n\tp[i in 1..=1] = 1;\n\tp[i in 2..=2] = acc;\n\tacc' = true;\n};";
    let (_, _, _, t_lr) = check_src(loop_rollback);
    assert!(!t_lr.has_errors(), "{:?}", t_lr.diags.as_slice());

    // Self-recursive 2D piece preceded by prior 2D piece, mixed 1D/2D dims, `with reducer`,
    // outer-block dirty read, and typed-interval key domain extraction.
    let extra_pw = r#"
md_prior() = {
    local dp[i in 0..=0][j in 0..=2] = j;
    local dp[i in 1..=2][j in 0..=2] = dp[i - 1][j] + 1;
    dp
};
mixed_dims() = {
    local m[i in 0..=2] = i;
    local m[i in 2..=3][j in 0..=1] = i + j;
    m
};
reduced() = {
    local r[i in 0..=2] = i with reducer((+));
    local r[i in 1..=3] = i;
    r
};
outer_dirty() = {
    local a[i in 0..=0] = 0;
    local a[i in 2..=2] = 2;
    { a[0] }
};
typed_key(k: int[0..=2]) = {
    local t[k] = 1;
    local t[k] = 2;
    t
};
"#;
    let (_, _, _, t_ex) = check_src(extra_pw);
    assert!(
        t_ex.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_GEN_PIECEWISE_COLLISION)
    );
}

#[test]
fn loop_carrier_preconvergence_chains_locals_rings_frames_and_nested_for() -> TestRes {
    let mut src = String::from(
        "rev_chain() = {\n\tlocal sim = loop t {\n\t\twhile t < 30;\n\t\tinitial v0 = 0;\n",
    );
    for i in 1..20usize {
        let _ = writeln!(src, "\t\tinitial v{i} = 0;");
    }
    for i in (1..20usize).rev() {
        let prev = i - 1;
        let _ = writeln!(src, "\t\tlocal tmp{i} = v{prev};\n\t\tv{i}' = tmp{i};");
    }
    src.push_str(
        "\t\tv0' = true;\n\t};\n\tsim.v19\n};\n\
ring_widen() = { local sim = loop t { while t < 10; initial a = 0; initial b = 0; initial c = 0; local tmp = a; a' = if t == 0 { true } else if t == 1 { \"s\" } else { c }; b' = tmp; c' = b; }; sim.c };\n\
frame_lookback() = { local sim = loop t { while t < 6; initial x = 0; initial y = 0; local lx: int = t; x' = true; y' = sim::frames[t - 1].x; _ = lx; }; sim.y };\n\
keyed_push_carrier() = { local sim = loop t { while t < 4; initial m: Map(int, int) = Map(); m'[t] <- t; }; sim.m };\n",
    );
    let (interner, _parsed, resolved, mut typed) = check_src(&src);
    assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
    let int_bool = typed.arena.union([typed.arena.int_ty, typed.arena.bool_ty]);
    for fn_name in ["rev_chain", "ring_widen", "frame_lookback"] {
        let did = find_def(&resolved, &interner, fn_name)?;
        let def_ty = typed
            .def_types
            .get(did)
            .copied()
            .ok_or_else(|| format!("missing def type for `{fn_name}`"))?;
        let Some(TypeNode::Fn { ret, .. }) = typed.arena.get(def_ty).cloned() else {
            return Err(format!("expected Fn type for `{fn_name}`").into());
        };
        assert!(is_subtype(&typed.arena, int_bool, ret).unwrap_or(false));
    }

    let nested_src = "f(grid: [int]) = for i in 0..<8 { _ = loop k { while k < 2; _ = grid[i mod 2]*.relax(); }; };";
    let (_, _, _, t_nested) = check_src(nested_src);
    assert!(
        t_nested
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_GEN_NON_INJECTIVE_MUT_KEY)
    );
    Ok(())
}

#[test]
fn ports_via_codec_wire_type_key_witness_and_all_descriptor_edges() -> TestRes {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let span = sp(1);

    let out_port = PortSpec {
        name: interner.intern("stream_out"),
        direction: PortDirection::OutStream,
        kind: PortKind::Output,
        commit_strength: PortCommitStrength::Idempotent,
        commutes: Commutes::DistinctKeys,
        overflow: Some(PortOverflowPolicy::Full),
        bound: Some(16),
        has_coalesce: false,
        has_timeout: false,
        nonblocking: true,
        failure_action: PortFailureAction::Bubble,
        is_log: false,
        span,
    };

    let stream_ty = out_port.with_wire_type(arena.bytes_ty);
    assert_eq!(stream_ty.wire_ty, arena.bytes_ty);
    let codec_name = interner.intern("utf8_codec");
    let codec = CodecSpec::new(
        codec_name,
        CodecClass::CanonicalCodec,
        CodecProofRoute::PreludeLibraryProof,
        arena.bytes_ty,
        arena.str_ty,
        &arena,
        span,
    );
    let via_ok = out_port
        .via_codec(
            arena.bytes_ty,
            &codec,
            Some(CodecClass::Codec),
            &mut arena,
            &mut interner,
            span,
        )
        .map_err(|ds| format!("expected via_codec Ok, got {ds:?}"))?;
    assert_eq!(via_ok.element_ty, arena.str_ty);
    assert!(
        out_port
            .via_codec(
                arena.int_ty,
                &codec,
                Some(CodecClass::CanonicalCodec),
                &mut arena,
                &mut interner,
                span,
            )
            .is_err()
    );

    for region in [
        PureRegionKind::Fam,
        PureRegionKind::Reindex,
        PureRegionKind::Discard,
    ] {
        assert!(
            check_port_purity_with_key_witness(&out_port, &[region], true, true, span, &interner)
                .is_ok()
        );
        let err = check_port_purity(&out_port, &[region], false, span, &interner)
            .expect_err("DistinctKeys without witness must fail closed");
        assert!(err.notes.iter().any(|n| n.contains("Law 23")));
    }
    for region in [PureRegionKind::Fold, PureRegionKind::Fix] {
        assert!(
            check_port_purity_with_key_witness(&out_port, &[region], true, true, span, &interner)
                .is_err()
        );
    }

    assert!(PortCommitStrength::Idempotent.allows_retry_or_hedge());
    assert!(check_retry_or_hedge_allowed(&out_port, span, &interner).is_ok());
    assert!(PortKind::Output.permits_overflow(PortOverflowPolicy::DropOldest));
    assert!(!PortKind::Signals.permits_overflow(PortOverflowPolicy::Block));
    assert_eq!(
        PortKind::Listen.default_overflow(),
        Some(PortOverflowPolicy::Block)
    );
    assert_eq!(
        PortKind::Call.default_overflow(),
        Some(PortOverflowPolicy::Block)
    );
    assert!(PortKind::PausableInput.permits_coalesce());
    assert!(PortKind::NonPausingSource.permits_coalesce());

    let non_blocking_ok = PortSpec {
        direction: PortDirection::InStream,
        kind: PortKind::NonPausingSource,
        overflow: Some(PortOverflowPolicy::DropOldest),
        has_coalesce: true,
        nonblocking: true,
        ..out_port
    };
    assert!(check_port_descriptor(&non_blocking_ok, true, &interner).is_empty());

    let bad_coalesce_kind = PortSpec {
        direction: PortDirection::InStream,
        kind: PortKind::Signals,
        overflow: None,
        has_coalesce: true,
        nonblocking: false,
        ..out_port
    };
    assert!(
        check_port_descriptor(&bad_coalesce_kind, false, &interner)
            .iter()
            .any(|d| d.headline.contains("coalesce"))
    );

    let full_sym = interner.intern("full");
    let partial_err = check_push_ack_bubbling(
        &PushAckCheck {
            port: out_port,
            ack_is_read: false,
            handled_atoms: vec![full_sym],
            declared_return_atoms: Vec::new(),
            push_span: span,
        },
        &mut interner,
    )
    .expect_err("unhandled #ioError must still bubble");
    assert!(partial_err.headline.contains("#ioError"));
    assert!(!partial_err.headline.contains("#full"));
    Ok(())
}
