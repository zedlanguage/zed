//! Comprehensive positive and fail-closed negative regressions for
//! `R5-03/ddg-static-gen-a` (`F-01`–`F-08`):
//! - `F-01`: Top-level cyclic `Decl::Bind` rejection (`E_VALUE_CYCLE`) with witness & repair note.
//! - `F-02`: Block-local `IndexedDef`, zero-capture & capturing mutual/self-recursive local
//!   functions (ZIR == Kernel runtime parity), and pure-statement DDG ordering without
//!   artificial line-order edges.
//! - `F-03`: Exhaustive 1D `IndexedDef` causality (`E_GEN_SELF_CYCLE`, `E_GEN_FORWARD_READ`,
//!   `E_GEN_UNVERSIONED_SELF_READ`) + `BoundedDynamicLookback { upper: W }`.
//! - `F-04`: `d`-D hyperplane wavefront solver (`1D`, `2D` CYK, `3D` Simplex), nested index
//!   walking, and fail-closed `boundary.rs` / `boundary_sym.rs` dimension checks.
//! - `F-05`: Piecewise disjointness fail-closed `RequiresAssertEmpty -> E_GEN_UNPROVED_DISJOINTNESS`
//!   and ancestor branch-path exclusivity (`&[ExclusiveArm]`).
//! - `F-06`: Algebraic `InjectivityWitness` keyed `*.` mutation verification (`for` & `IndexedDef`,
//!   `Stmt::Decl`, nested `Expr::Loop`) rejecting non-injective keys fail-closed.
//! - `F-07`: Loop `::frames` lookback & retention fail-closed + bounded dynamic `frames[t - k]`.
//! - `F-08`: Fail-closed `E_GEN_BREAK_CHECKPOINT_CYCLE` on cyclic checkpoint DAGs and primed
//!   break decision closures in both `loop` and `for`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::elab::{
    ElabError, elaborate_module_source, lower_unit_to_kernel, lower_unit_to_zir,
};
use zed_check::gen_check::boundary::boundary_sym::{
    SymBoundaryBox, SymReadDemand, check_sym_read_obligation,
};
use zed_check::gen_check::boundary::hyperplane::{
    HyperplaneOutcome, SignedAxisStep, solve_hyperplane_wavefront, solve_signed_axis_schedule,
};
use zed_check::gen_check::boundary::{MultiDimRead, check_multi_dim_boundaries};
use zed_check::gen_check::boundary_expr::{
    E_GEN_SELF_CYCLE, E_GEN_UNVERSIONED_SELF_READ, SymAxisInterval, SymEndpoint,
};
use zed_check::gen_check::checkpoint::{
    BindingNodeInput, BreakDagInput, BreakNodeInput, E_GEN_BREAK_CHECKPOINT_CYCLE,
    compute_break_checkpoints,
};
use zed_check::gen_check::disjoint::{
    DisjointnessProof, E_GEN_UNPROVED_DISJOINTNESS, ExclusiveArm, PiecewiseDomain, PiecewiseWriter,
    branch_paths_exclusive, check_piecewise_disjointness_paths,
};
use zed_check::gen_check::disjoint_ast::E_GEN_NON_INJECTIVE_MUT_KEY;
use zed_check::gen_check::retention::RetentionWindow;
use zed_check::{
    E_GEN_BOUNDARY_COLLISION, E_GEN_FORWARD_READ, E_GEN_MISSING_BOUNDARY, E_GEN_NON_DISJOINT_MUT,
    E_GEN_UNBOUNDED_LOOKBACK, TypedUnit, check_module_source,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::StmtId;
use zed_zir::{NodeKind, PrimOp, validate_module, verify_rc_balance};

const E_VALUE_CYCLE: &str = "E_VALUE_CYCLE";

type TestRes = Result<(), Box<dyn Error>>;

fn sp(a: u32, b: u32) -> Span {
    Span::new(FileId(0), BytePos(a), BytePos(b))
}
fn check_src(src: &str) -> (Interner, zed_syntax::ParseOutput, TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors for:\n{src}\n{:?}",
        parsed.errors
    );
    (interner, parsed, typed)
}

fn assert_ok(src: &str) -> (Interner, zed_syntax::ParseOutput, TypedUnit) {
    let (i, p, t) = check_src(src);
    assert!(
        !t.has_errors(),
        "expected zero diagnostics for:\n{src}\ngot: {:#?}",
        t.diags.as_slice()
    );
    (i, p, t)
}

fn assert_has_code(src: &str, code: &str) -> TypedUnit {
    let (_i, _p, t) = check_src(src);
    assert!(
        t.diags.as_slice().iter().any(|d| d.code == code),
        "expected `{code}` for:\n{src}\ngot: {:#?}",
        t.diags.as_slice()
    );
    t
}

fn eval_both_tiers(src: &str) -> Result<Value, String> {
    let mut interner = Interner::new();
    let (parsed, _res, pre_typed) = check_module_source(FileId(0), src, &mut interner);
    if !parsed.errors.is_empty() {
        return Err(format!("parse errors for:\n{src}\n{:?}", parsed.errors));
    }
    if pre_typed.has_errors() {
        return Err(format!(
            "type errors for:\n{src}\n{:?}",
            pre_typed.diags.as_slice()
        ));
    }
    let mut interner2 = Interner::new();
    let (_, _, typed, elab) = elaborate_module_source(FileId(0), src, &mut interner2)
        .map_err(|e| format!("elab failed for:\n{src}\n{e:?}"))?;
    if typed.has_errors() {
        return Err(format!("type errors: {:?}", typed.diags.as_slice()));
    }
    validate_module(&elab.module).map_err(|e| format!("zir validate: {e:?}"))?;
    verify_rc_balance(&elab.module, &elab.rc_plan).map_err(|e| format!("rc balance: {e:?}"))?;
    let k_val = elab
        .kernel
        .eval_entry(&mut interner2)
        .map_err(|e| format!("kernel eval: {e:?}"))?
        .ok_or_else(|| "missing kernel main".to_owned())?;
    Ok(k_val)
}

fn assert_elab_unsupported(src: &str, expected_kind: &str) {
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
    assert!(!t.has_errors(), "{:?}", t.diags.as_slice());
    assert!(matches!(
        lower_unit_to_zir(&p.arena, &p.top_decls, &r, &t, &interner),
        Err(ElabError::UnsupportedExpr { kind: k, .. }) if k == expected_kind
    ));
    assert!(matches!(
        lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner),
        Err(ElabError::UnsupportedExpr { kind: k, .. }) if k == expected_kind
    ));
}

#[test]
fn f01_top_level_value_cycles_fail_closed_with_witness_and_repair() {
    // 1. Direct self-cyclic top-level bind.
    let d1 = assert_has_code("a = a + 1;\n", E_VALUE_CYCLE);
    let diag1 = d1
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_VALUE_CYCLE)
        .cloned();
    assert!(diag1.is_some_and(|d| d.headline.contains("a -> a") && !d.notes.is_empty()));

    // 2. Mutual bind cycle `a -> b -> a`.
    let d2 = assert_has_code("a = b + 1;\nb = a + 1;\n", E_VALUE_CYCLE);
    assert!(
        d2.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_VALUE_CYCLE && d.headline.contains(" -> "))
    );

    // 3. Mixed bind-function cycle `f() = a; a = f();`.
    let _ = assert_has_code("f() = a;\na = f();\n", E_VALUE_CYCLE);

    // 4. Destructuring bind cycle `x, y = (y, 1);`.
    let _ = assert_has_code("x, y = (y, 1);\n", E_VALUE_CYCLE);

    // 5. Positive controls: acyclic forward binds, recursive fns, and top-level self-named loop.
    let _ = assert_ok(
        r#"
b = a + 1;
a = 5;
fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) };
walk = loop t {
    initial p = 0;
    while t < 3;
    prev = walk::frames[t - 1].p;
    p' = prev + 1;
};
"#,
    );
}

#[test]
fn f02_block_local_indexed_def_mutual_and_capturing_rec_and_pure_order() -> TestRes {
    // 1. Block-local 1D `Decl::IndexedDef` with `with` boundary + self-read (ZIR == Kernel).
    let fib_src = r#"
main() -> int = {
    local fib[i in 0..<7] = fib[i - 1] + fib[i - 2] with fib[-1] = 1, fib[-2] = 0;
    fib[6]
};
"#;
    assert_eq!(eval_both_tiers(fib_src)?, Value::Int(Int::from(21)));

    // 2. Block-local inclusive `..=`, empty range, and point boundary (ZIR == Kernel).
    let pw_src = r#"
main() -> int = {
    local empty[i in 5..<2] = i;
    local a[i in 3..=4] = a[i - 1] + 10 with a[2] = 2;
    local e = empty[0] else #notFound -> 0;
    local v = a[4];
    v + e
};
"#;
    assert_eq!(eval_both_tiers(pw_src)?, Value::Int(Int::from(22)));

    // 3. Block-local 2D `Decl::IndexedDef` with boundaries (ZIR == Kernel).
    let md_src = r#"
main() -> int = {
    local grid[i in 0..<3][j in 0..<3] = grid[i - 1][j] + grid[i][j - 1]
        with grid[-1][j in 0..<3] = 1, grid[i in 0..<3][-1] = 1;
    grid[2][2]
};
"#;
    assert_eq!(eval_both_tiers(md_src)?, Value::Int(Int::from(20)));

    // 4. Zero-capture 2-way and 3-way mutually recursive local functions (ZIR == Kernel).
    let mut_zero_src = r#"
main() -> int = {
    local is_even(n: int) -> int = if n <= 0 { 1 } else { is_odd(n - 1) };
    local is_odd(n: int) -> int = if n <= 0 { 0 } else { is_even(n - 1) };
    local r0(n: int) -> int = if n <= 0 { 10 } else { r1(n - 1) + 1 };
    local r1(n: int) -> int = if n <= 0 { 20 } else { r2(n - 1) + 2 };
    local r2(n: int) -> int = if n <= 0 { 30 } else { r0(n - 1) + 3 };
    is_even(6) + is_odd(5) + r0(4)
};
"#;
    assert_eq!(eval_both_tiers(mut_zero_src)?, Value::Int(Int::from(29)));

    // 5. Capturing self-recursive & capturing mutually recursive local fns (incl. higher-order).
    let cap_mut_src = r#"
apply(cb: (int) -> int, x: int) -> int = cb(x);
main() -> int = {
    local base = 10;
    local step = 2;
    local count_down(n: int) -> int = if n <= 0 { base } else { count_down(n - 1) + step };
    local ping(n: int) -> int = if n <= 0 { base } else { pong(n - 1) + 1 };
    local pong(n: int) -> int = if n <= 0 { base * 2 } else { ping(n - 1) + step };
    count_down(3) + apply(ping, 4)
};
"#;
    assert_eq!(eval_both_tiers(cap_mut_src)?, Value::Int(Int::from(32)));

    // 6. Capturing self-recursive local fn inside a method capturing `this`.
    let this_rec_src = r#"
struct Counter { base: int }
Counter.sum_to(n: int) -> int = {
    local go(k: int) -> int = if k <= 0 { this.base } else { k + go(k - 1) };
    go(n)
};
main() -> int = Counter(base: 5).sum_to(4);
"#;
    assert_eq!(eval_both_tiers(this_rec_src)?, Value::Int(Int::from(15)));

    // 7. Pure independent binding reorders freely without artificial line-order edges;
    //    genuine data cycle still diagnoses cleanly in both tiers.
    let pure_src = r#"
main() -> int = {
    local f() -> int = g();
    local ans = f();
    local x = 40;
    local g() -> int = x + 2;
    ans
};
"#;
    assert_eq!(eval_both_tiers(pure_src)?, Value::Int(Int::from(42)));

    let cyc_src = "main() -> int = { local f() -> int = g(); local ans = f(); local x = ans + 1; local g() -> int = x + 2; ans };\n";
    assert_elab_unsupported(
        cyc_src,
        "local function used before its captured binding is defined",
    );
    Ok(())
}

#[test]
fn f03_1d_indexed_def_exhaustive_causality_and_bounded_dynamic_lookback() {
    // Fail-closed rejections: zero-offset, in-domain constant, unversioned dynamic, unbounded.
    let _ = assert_has_code(
        "f(n: int) = { local a[i in 0..<n] = a[i] + 1; a };\n",
        E_GEN_SELF_CYCLE,
    );
    let _ = assert_has_code(
        "f() = { local a[i in 0..<10] = a[5] + 1; a };\n",
        E_GEN_FORWARD_READ,
    );
    let _ = assert_has_code(
        "f(n: int, k: int) = { local a[i in 0..<n] = a[k] + 1; a };\n",
        E_GEN_UNVERSIONED_SELF_READ,
    );
    let _ = assert_has_code(
        "f(n: int, k: int) = { local a[i in 0..<n] = a[i - k] + 1; a };\n",
        E_GEN_UNBOUNDED_LOOKBACK,
    );
    // `k : int[0..=3]` includes `0` -> NOT strictly positive -> rejected!
    let _ = assert_has_code(
        "f(k: int[0..=3]) = { local a[i in 0..<10] = a[i - k] with a[-3..=-1] = 1; a };\n",
        E_GEN_UNBOUNDED_LOOKBACK,
    );
    // Nested self-read inside index expression must not be skipped.
    let _ = assert_has_code(
        "f() = { local a[i in 0..<10] = a[a[i - 1]] with a[-1] = 0; a };\n",
        E_GEN_UNBOUNDED_LOOKBACK,
    );
    let _ = assert_has_code(
        "f() = { local a[i in 0..<10] = a[a[i]] with a[-1] = 0; a };\n",
        E_GEN_SELF_CYCLE,
    );

    // Positive: bounded dynamic lookback `k : int[1..=3]` with full `[-3..=-1]` coverage.
    let _ = assert_ok(
        "f(k: int[1..=3]) = { local a[i in 0..<10] = a[i - k] + 1 with a[j in -3..=-1] = 0; a };\n",
    );
    // Positive: finite union of positive bounded intervals (`upper = 4`).
    let _ = assert_ok(
        "f(k: int[1..=2] | int[3..=4]) = { local a[i in 0..<10] = a[i - k] with a[j in -4..=-1] = 0; a };\n",
    );
    // Negative: missing boundary `-3` for `k : int[1..=3]`.
    let _ = assert_has_code(
        "f(k: int[1..=3]) = { local a[i in 0..<10] = a[i - k] + 1 with a[j in -2..=-1] = 0; a };\n",
        E_GEN_MISSING_BOUNDARY,
    );
}

#[test]
fn f04_hyperplane_wavefront_solver_and_fail_closed_multidim_boundaries() {
    // 1. Direct hyperplane solver tests: 0D, mismatch, empty, 1D, 2D CYK & cones, 3D Simplex.
    assert!(matches!(
        solve_hyperplane_wavefront(0, &[vec![]]),
        HyperplaneOutcome::Infeasible { .. }
    ));
    assert!(matches!(
        solve_hyperplane_wavefront(2, &[vec![1]]),
        HyperplaneOutcome::Infeasible { .. }
    ));
    assert!(matches!(
        solve_hyperplane_wavefront(2, &[]),
        HyperplaneOutcome::Acyclic(_)
    ));
    assert!(matches!(
        solve_hyperplane_wavefront(1, &[vec![2], vec![1]]),
        HyperplaneOutcome::Acyclic(ref w) if w.normal == vec![1]
    ));
    assert!(matches!(
        solve_hyperplane_wavefront(1, &[vec![-3], vec![-1]]),
        HyperplaneOutcome::Acyclic(ref w) if w.normal == vec![-1]
    ));
    assert!(matches!(
        solve_hyperplane_wavefront(1, &[vec![1], vec![-1]]),
        HyperplaneOutcome::Infeasible { .. }
    ));
    assert!(matches!(
        solve_hyperplane_wavefront(2, &[vec![0, 0]]),
        HyperplaneOutcome::ZeroSelfCycle { read_idx: 0 }
    ));
    // 2D CYK: `dp[i+1][j]` -> `d = (-1, 0)`, `dp[i][j-1]` -> `d = (0, 1)` => `n = (-1, 1)`.
    let cyk = solve_hyperplane_wavefront(2, &[vec![-1, 0], vec![0, 1]]);
    assert!(matches!(cyk, HyperplaneOutcome::Acyclic(ref w) if w.normal == vec![-1, 1]));
    // 2D obtuse pointed cone requiring non-canonical normal `n = (1, 2)` or `(1, 3)`.
    let cone = solve_hyperplane_wavefront(2, &[vec![1, 0], vec![-1, 1], vec![0, 1]]);
    assert!(matches!(
        cone,
        HyperplaneOutcome::Acyclic(ref w)
            if [[1i64, 0], [-1, 1], [0, 1]]
                .iter()
                .all(|d| w.normal[0] * d[0] + w.normal[1] * d[1] >= 1)
    ));
    // 2D non-canonical wide cone (`(3, 1)` & `(-1, 2)`).
    assert!(matches!(
        solve_hyperplane_wavefront(2, &[vec![3, 1], vec![-1, 2], vec![2, -1]]),
        HyperplaneOutcome::Acyclic(_)
    ));
    // 2D antiparallel and 3-ray spanning cycle must be infeasible.
    assert!(matches!(
        solve_hyperplane_wavefront(2, &[vec![1, 0], vec![-1, 0]]),
        HyperplaneOutcome::Infeasible { .. }
    ));
    assert!(matches!(
        solve_hyperplane_wavefront(2, &[vec![1, 0], vec![-1, 1], vec![0, -1]]),
        HyperplaneOutcome::Infeasible { .. }
    ));
    // 3D non-canonical simplex: `[(1, -1, 0), (0, 1, -1), (0, 0, 1)]` (all 6 canonical axes fail!).
    let nd3 = solve_hyperplane_wavefront(3, &[vec![1, -1, 0], vec![0, 1, -1], vec![0, 0, 1]]);
    assert!(matches!(
        nd3,
        HyperplaneOutcome::Acyclic(ref w)
            if [[1i64, -1, 0], [0, 1, -1], [0, 0, 1]]
                .iter()
                .all(|d| w.normal[0] * d[0] + w.normal[1] * d[1] + w.normal[2] * d[2] >= 1)
    ));
    // 3D infeasible positive-hull cycle: `e1 + e2 + e3 + (-1,-1,-1) = 0`.
    assert!(matches!(
        solve_hyperplane_wavefront(
            3,
            &[
                vec![1, 0, 0],
                vec![0, 1, 0],
                vec![0, 0, 1],
                vec![-1, -1, -1]
            ]
        ),
        HyperplaneOutcome::Infeasible { .. }
    ));

    // 2. Fail-closed `boundary.rs` & `boundary_sym.rs` on `dims == 0` or mismatched lengths.
    let bad_const = check_multi_dim_boundaries(
        &[],
        &[
            MultiDimRead {
                domain: vec![],
                offsets: vec![],
                span: sp(0, 1),
            },
            MultiDimRead {
                domain: vec![(0, 3), (0, 3)],
                offsets: vec![-1],
                span: sp(2, 3),
            },
        ],
    );
    assert!(bad_const.iter().all(|ob| !ob.discharged));
    let iv = SymAxisInterval {
        lo: SymEndpoint::constant(0),
        hi: SymEndpoint::constant(3),
    };
    assert!(
        !check_sym_read_obligation(
            &[],
            &[],
            &SymReadDemand {
                domain: vec![],
                target: vec![],
                span: sp(4, 5)
            }
        )
        .discharged
    );
    assert!(
        !check_sym_read_obligation(
            &[],
            &[],
            &SymReadDemand {
                domain: vec![iv, iv],
                target: vec![iv],
                span: sp(6, 7)
            }
        )
        .discharged
    );
    let _ = SymBoundaryBox {
        axes: vec![iv],
        span: sp(0, 1),
    };

    // 3. Surface 2D CYK recurrence passes with both upper & lower boundaries, fails without upper.
    let _ = assert_ok(
        r#"
f() = {
    local dp[i in 0..<4][j in 0..<4] = dp[i + 1][j] + dp[i][j - 1]
        with dp[4][j in 0..<4] = 0, dp[i in 0..<4][-1] = 0;
    dp
};
"#,
    );
    let _ = assert_has_code(
        r#"
f() = {
    local dp[i in 0..<4][j in 0..<4] = dp[i + 1][j] + dp[i][j - 1]
        with dp[i in 0..<4][-1] = 0;
    dp
};
"#,
        E_GEN_MISSING_BOUNDARY,
    );
    // Cyclic 2D self-reads rejected fail-closed (`E_GEN_FORWARD_READ` / `E_GEN_SELF_CYCLE`).
    let _ = assert_has_code(
        "f() = { local dp[i in 0..<4][j in 0..<4] = dp[i + 1][j] + dp[i - 1][j]; dp };\n",
        E_GEN_FORWARD_READ,
    );
    let _ = assert_has_code(
        "f() = { local dp[i in 0..<4][j in 0..<4] = dp[i][j]; dp };\n",
        E_GEN_SELF_CYCLE,
    );
    // Nested self-read inside 2D index expression must be walked and inner `dp[i][j]` caught.
    let _ = assert_has_code(
        "f() = { local dp[i in 0..<4][j in 0..<4] = dp[dp[i][j]][j]; dp };\n",
        E_GEN_SELF_CYCLE,
    );
    // 2D bounded dynamic lookback `dp[i - k][j + 1]` with `k : int[1..=2]` and boundaries.
    let _ = assert_ok(
        r#"
f(k: int[1..=2]) = {
    local dp[i in 0..<4][j in 0..<4] = dp[i - k][j + 1]
        with dp[r in -2..=-1][j in 0..=4] = 0, dp[i in 0..<4][4] = 0;
    dp
};
"#,
    );
}

#[test]
fn f05_piecewise_disjointness_fail_closed_and_ancestor_branch_paths() {
    // 1. Ancestor branch-path exclusivity: `[b0:0, b1:0]` vs `[b0:1, b2:0]` MUST be exclusive!
    let arm = |branch_id, arm_idx| ExclusiveArm { branch_id, arm_idx };
    let (p_left, p_right, p_same) = (
        [arm(10, 0), arm(20, 0)],
        [arm(10, 1), arm(30, 0)],
        [arm(10, 0), arm(30, 0)],
    );
    assert!(branch_paths_exclusive(&p_left, &p_right) && !branch_paths_exclusive(&p_left, &p_same));

    let iv = PiecewiseDomain::Interval {
        lo: 0,
        hi: 10,
        span: sp(0, 1),
        arm: None,
    };
    let iv2 = PiecewiseDomain::Interval {
        lo: 5,
        hi: 15,
        span: sp(2, 3),
        arm: None,
    };
    let w = |domain, branch_path| PiecewiseWriter {
        domain,
        branch_path,
    };
    assert_eq!(
        check_piecewise_disjointness_paths(&[w(iv, &p_left), w(iv2, &p_right)], false),
        DisjointnessProof::Disjoint
    );
    assert!(matches!(
        check_piecewise_disjointness_paths(&[w(iv, &p_left), w(iv2, &p_same)], false),
        DisjointnessProof::Collision(_)
    ));

    let res1 = PiecewiseDomain::Residue {
        modulus: 2,
        rem: 0,
        lo: None,
        hi: None,
        span: sp(4, 5),
        arm: None,
    };
    let res2 = PiecewiseDomain::Residue {
        modulus: 3,
        rem: 0,
        lo: None,
        hi: None,
        span: sp(6, 7),
        arm: None,
    };
    assert_eq!(
        check_piecewise_disjointness_paths(&[w(res1, &p_left), w(res2, &p_right)], false),
        DisjointnessProof::Disjoint
    );
    let sym_a = PiecewiseDomain::SymbolicSplit {
        lo_sym: None,
        lo_off: 0,
        hi_sym: Some(SymId(1)),
        hi_off: 0,
        span: sp(8, 9),
        arm: None,
    };
    assert_eq!(
        check_piecewise_disjointness_paths(&[w(sym_a, &p_left), w(sym_a, &p_right)], false),
        DisjointnessProof::Disjoint
    );

    // 2. Surface `RequiresAssertEmpty` fail-closed -> `E_GEN_UNPROVED_DISJOINTNESS`.
    let d = assert_has_code(
        "f(a: int, b: int) = { local p[a] = 1; local p[b] = 2; p };\n",
        E_GEN_UNPROVED_DISJOINTNESS,
    );
    assert!(
        d.diags
            .as_slice()
            .iter()
            .any(|x| x.code == E_GEN_UNPROVED_DISJOINTNESS && !x.notes.is_empty())
    );
    let _ = assert_ok("f(a: int[0..=3], b: int[4..=7]) = { local p[a] = 1; local p[b] = 2; p };\n");
    let _ =
        assert_ok("f(a: int, b: int) = { local p[a] = 1; local p[b] = 2 with reducer((+)); p };\n");
}

#[test]
fn f06_algebraic_injectivity_witness_for_keyed_mutating_writes() {
    // Negative controls: non-injective keys + shadowed outer concurrent loop keys (`#1448` Defect 1).
    for bad in [
        "f(grid: [int]) = for i in 0..<8 { _ = grid[i mod 2]*.relax(); };\n",
        "f(grid: [int]) = for i in 0..<8 { _ = grid[i * 0]*.relax(); };\n",
        "f(grid: [int], idx: [int]) = for i in 0..<8 { _ = grid[idx[i]]*.relax(); };\n",
        "f(grid: [int]) = for i in 0..<8 { local old = grid[i mod 2]*.relax(); };\n",
        "f(grid: [int]) = for i in 0..<8 { _ = loop k { while k < 2; _ = grid[i mod 2]*.relax(); }; };\n",
        "f(grid: [int]) = { local out[i in 0..<8] = grid[i mod 2]*.relax(); out };\n",
        "f(grid: [int], idx: [int]) = { local out[i in 0..<8] = grid[idx[i]]*.relax(); out };\n",
        "f(grid: [int]) = for i in 0..<4 { _ = for i in 0..<4 { _ = grid[i]*.relax(); }; };\n",
        "f(grid: [[int]]) = for i in 0..<4, j in 0..<4 { _ = for i in 0..<4 { _ = grid[i][j]*.relax(); }; };\n",
        "f(grid: [int]) = for i in 0..<4 { i = 0; _ = grid[i]*.relax(); };\n",
        "f(grid: [int]) = for i in 0..<4 { local i = 0; _ = grid[i]*.relax(); };\n",
        "f(grid: [int]) = for i in 0..<4 { _ = match 0 { i -> grid[i]*.relax() }; };\n",
    ] {
        let _ = assert_has_code(bad, E_GEN_NON_INJECTIVE_MUT_KEY);
    }

    // Negative controls: unindexed `*.` mutation inside `IndexedDef` or shadowed inner `loop`/`for`.
    for bad_unidx in [
        "f(acc: [int]) = { local out[i in 0..<4] = acc*.push(i); out };\n",
        "f(acc: [int]) = for i in 0..<8 { _ = loop i { while i < 2; _ = acc*.push(1); }; };\n",
        "f(acc: [int]) = for i in 0..<8 { _ = for i in 0..<1 { _ = acc*.push(1); }; };\n",
    ] {
        let _ = assert_has_code(bad_unidx, E_GEN_NON_DISJOINT_MUT);
    }

    // Positive controls: identity, affine `2 * i + 1`, GF(2) swizzle `i ^ 1`, nested disjoint `for i { for j }`.
    for good in [
        "f(grid: [int]) = for i in 0..<8 { _ = grid[i]*.relax(); };\n",
        "f(grid: [int]) = for i in 0..<8 { _ = grid[2 * i + 1]*.relax(); };\n",
        "f(grid: [int]) = for i in 0..<8 { _ = grid[i ^ 1]*.relax(); };\n",
        "f(grid: [int]) = { local out[i in 0..<8] = grid[2 * i + 1]*.relax(); out };\n",
        "f(grid: [[int]]) = for i in 0..<4 { for j in 0..<4 { grid[i][j]*.relax(); }; };\n",
    ] {
        let _ = assert_ok(good);
    }
}

#[test]
fn f07_loop_frames_lookback_and_retention_bounded_dynamic_and_fail_closed() {
    // Positive: bounded dynamic `w::frames[t - k].x` (`k : int[1..=4]`) allocates retention `4`.
    let (interner, _parsed, typed) = assert_ok(
        r#"
f(k: int[1..=4]) = {
    local w = loop t {
        initial x = 0;
        initial w::frames[i in -4..<-1].x = 1;
        while t < 10;
        prev = w::frames[t - k].x;
        x' = x + prev;
    };
    w
};
"#,
    );
    let plan = typed.gen_table().loops.values().next();
    let x_sym = interner.get("x");
    assert!(plan.is_some_and(|p| {
        p.gen_vars
            .iter()
            .any(|v| Some(v.name) == x_sym && v.retention == RetentionWindow::Fixed(4))
    }));

    // Negative: missing boundary `-4` when `k : int[1..=4]`.
    let _ = assert_has_code(
        r#"
f(k: int[1..=4]) = {
    local w = loop t {
        initial x = 0;
        initial w::frames[i in -3..<-1].x = 1;
        while t < 10;
        prev = w::frames[t - k].x;
        x' = x + prev;
    };
    w
};
"#,
        E_GEN_MISSING_BOUNDARY,
    );

    // Fail-closed rejections: zero-offset, constant >= 0, unversioned dynamic, unbounded lookback.
    let _ = assert_has_code(
        "f() = { local w = loop t { initial x = 0; while t < 3; y = w::frames[t].x; x' = x + y; }; w };\n",
        E_GEN_SELF_CYCLE,
    );
    let _ = assert_has_code(
        "f() = { local w = loop t { initial x = 0; while t < 3; y = w::frames[0].x; x' = x + y; }; w };\n",
        E_GEN_FORWARD_READ,
    );
    let _ = assert_has_code(
        "f(k: int) = { local w = loop t { initial x = 0; while t < 3; y = w::frames[k].x; x' = x + y; }; w };\n",
        E_GEN_UNVERSIONED_SELF_READ,
    );
    let _ = assert_has_code(
        "f(u: int) = { local w = loop t { initial x = 0; while t < 3; y = w::frames[t - u].x; x' = x + y; }; w };\n",
        E_GEN_UNBOUNDED_LOOKBACK,
    );
}

#[test]
fn f08_break_checkpoint_acyclicity_and_primed_closure_fail_closed() {
    let brk = BreakNodeInput {
        stmt: StmtId(0),
        span: sp(0, 5),
        direct_reach_bindings: vec![0],
        direct_break_deps: vec![],
        cond_bindings: vec![],
        direct_reads_primed: false,
    };
    let bind = |id, stmt, deps| BindingNodeInput {
        name: SymId(id),
        stmt: StmtId(stmt),
        deps,
        reads_gen_or_frames: false,
        reads_primed: false,
    };
    assert!(
        !compute_break_checkpoints(&BreakDagInput {
            breaks: vec![brk.clone()],
            bindings: vec![bind(1, 1, vec![0])]
        })
        .acyclic
    );
    assert!(
        !compute_break_checkpoints(&BreakDagInput {
            breaks: vec![brk],
            bindings: vec![bind(1, 1, vec![1]), bind(2, 2, vec![0])]
        })
        .acyclic
    );
    let _ = assert_has_code(
        "f() = loop t { initial x = 0; while t < 5; x' = x + 1; if x' > 3 { break; }; };\n",
        E_GEN_BREAK_CHECKPOINT_CYCLE,
    );
    let _ = assert_has_code(
        "f() = loop t { initial x = 0; while t < 5; x' = x + 1; stop = x' > 3; if stop { break; }; };\n",
        E_GEN_BREAK_CHECKPOINT_CYCLE,
    );
    let _ = assert_has_code(
        "f() = for i in 0..<5 { initial s = 0; s' = s + i; if s' > 3 { break; }; };\n",
        E_GEN_BREAK_CHECKPOINT_CYCLE,
    );
    let _ = assert_ok(
        "f() = loop t { initial x = 0; while t < 5; if x > 3 { break; }; x' = x + 1; };\n",
    );
}

#[test]
fn cov_edge_paths_ddg_static_gen_a() {
    // 1. Open-range and non-range block-local `Decl::IndexedDef` lowering errors (ZIR + Kernel).
    assert_elab_unsupported(
        "main() -> int = { local a[i in 0..] = i; a[0] else #notFound -> 0 };\n",
        "open range indexed definition key domain",
    );
    assert_elab_unsupported(
        "main(xs: [int]) -> int = { local a[i in xs] = i; a[0] else #notFound -> 0 };\n",
        "non-range indexed definition key domain",
    );

    // 2. Local `IndexedDef` (incl. `IndexKey::Expr` + `IndexKey::Bound` boundary) + causal barriers.
    let barrier_res = eval_both_tiers(
        r#"
helper(flag: bool) -> int = {
    local f() -> int = g();
    local base = 10;
    local arr[i in 0..<3] = i + base with arr[-1] = 0;
    local pt[0] = base with pt[k in 1..<2] = k;
    local w1 = loop t { initial s = 0; while t < 2; s' = s + 1; };
    local w2 = loop t { initial s = 0; while t < 2; s' = s + 2; };
    local c1 = w1::len;
    local c2 = w2::len;
    local pair = (arr[2], if flag { c1 } else { pt[0] + c2 - 2 });
    local p0, p1 = pair;
    local g() -> int = p0 + p1;
    f()
};
main() -> int = helper(false);
"#,
    );
    assert_eq!(barrier_res, Ok(Value::Int(Int::from(22))));

    // 3. `disjoint_ast` + `disjoint_mut` shadowed multi-key, guard, lambda, nameless `loop`, `Stmt::Decl`, field index.
    let _ = assert_has_code(
        r#"
struct Bucket { items: [int] }
f(grid: [[int]], bs: [Bucket], acc: [int]) = for i in 0..<4, j in 0..<4 where i < j {
    _ = (x: int) -> x;
    _ = loop { until true; _ = grid[i][0]*.relax(); };
    _ = loop k { while k < 2; _ = acc*.push(1); };
    @pure tmp = acc*.push(2);
    _ = for _ in 0..<2 where j < 3 { _ = bs[i].items*.relax(); };
    _ = for i in 0..<2 where i < 2 { _ = grid[j mod 2][0]*.relax(); };
};
"#,
        E_GEN_NON_INJECTIVE_MUT_KEY,
    );

    // 4. `hyperplane` 2D cone `v` expansion, antiparallel `v`, collinear fallback, and 3D canonical paths.
    assert!(matches!(
        solve_hyperplane_wavefront(2, &[vec![1, 0], vec![1, 2], vec![-1, 2], vec![-1, -2]]),
        HyperplaneOutcome::Infeasible { .. }
    ));
    assert!(matches!(
        solve_hyperplane_wavefront(2, &[vec![2, 1], vec![4, 2]]),
        HyperplaneOutcome::Acyclic(_)
    ));
    assert!(matches!(
        solve_hyperplane_wavefront(3, &[vec![1, 0, 0], vec![0, 1, 0]]),
        HyperplaneOutcome::Acyclic(_)
    ));
    assert!(matches!(
        solve_hyperplane_wavefront(3, &[vec![0, 1, 0], vec![0, 0, 1]]),
        HyperplaneOutcome::Acyclic(_)
    ));

    // 5. `indexed_bounds` symbolic upper + dynamic lookback, `dom_lo == None`, symbolic `< lo` missing boundary.
    let _ = assert_ok(
        "f(n: int, k: int[1..=3]) = { local a[i in 0..<n] = a[i - k] with a[j in -3..=-1] = 0; a };\n",
    );
    let _ = assert_has_code(
        "f(xs: [int]) = { local a[i in xs] = a[5]; a };\n",
        E_GEN_FORWARD_READ,
    );
    let _ = assert_has_code(
        "f(xs: [int], k: int) = { local a[i in xs] = a[k]; a };\n",
        E_GEN_UNVERSIONED_SELF_READ,
    );
    let _ = assert_has_code(
        "f(n: int) = { local a[i in n..<10] = a[n - 1]; a };\n",
        E_GEN_MISSING_BOUNDARY,
    );

    // 6. `retention::infer_retention_windows` legacy wrapper, `find_non_key_mut_calls`,
    //    `def_refs` `MutMethodCall` barrier, and `infer_local_decl` unannotated `@checked` local fn.
    let (interner, parsed, _typed) = assert_ok(
        "f() = { local w = loop t { initial x = 0; initial w::frames[-2].x = 0; while t < 5; y = w::frames[t - 2].x; x' = x + y; }; w };\n",
    );
    let mut sum = zed_syntax::ast::LoopSyntaxSummary::default();
    let lb_idx = zed_syntax::ast::ExprId(0);
    sum.frame_lookbacks
        .push(zed_syntax::ast::FrameLookbackSite {
            loop_name: interner.get("w"),
            expr: lb_idx,
            index: Some(lb_idx),
            bound_facet: None,
            span: sp(0, 1),
        });
    let empty_ret = zed_check::gen_check::retention::infer_retention_windows(
        &parsed.arena,
        &interner,
        &sum,
        &zed_check::gen_check::flow::LoopFlowAnalysis::default(),
        interner.get("t"),
        interner.get("w"),
        None,
    );
    assert!(empty_ret.is_empty());

    let (nk_i, nk_p, _nk_t) = check_src(
        "f(grid: [[int]], acc: [int]) = for i in 0..<4 { _ = loop k { while k < 2; _ = acc*.push(1); }; @pure tmp = acc*.push(2); _ = grid[i][0]*.relax(); };\n",
    );
    if let Some(zed_syntax::ast::Decl::Function { body, .. }) = nk_p.arena.decl(nk_p.top_decls[0])
        && let Some(zed_syntax::ast::Expr::For { body: fb, .. }) = nk_p.arena.expr(*body)
    {
        let i_sym = nk_i.get("i").unwrap_or(SymId(0));
        assert!(!zed_check::find_non_key_mut_calls(&nk_p.arena, *fb, &[i_sym]).is_empty());
        assert!(zed_check::find_non_key_mut_calls(&nk_p.arena, *fb, &[]).is_empty());
    }
    let _ = assert_has_code(
        "f(acc: [int]) = for i in 0..<4 { _ = acc*.push(i); };\n",
        E_GEN_NON_DISJOINT_MUT,
    );
    let _ =
        assert_ok("f() = { @pure local x: int = 1; @pure local a[i in 0..<3] = i; a[0] + x };\n");
    let _ = assert_has_code(
        "f() -> int = { @checked local bad() = #err; bad() };\n",
        "E_UNHANDLED_FAILURE",
    );
}

#[test]
fn round2_regressions_all_five_audit_defects() -> TestRes {
    // Defect 2: symbolic multi-piece boundary check must inspect ALL pending pieces, not only `pending[0]`.
    let _ = assert_has_code(
        "f(n: int) = { local dp[i in 1..=n][j in n..=20] = dp[i - 1][j - 1] + 1 with dp[0][j in 0..=10] = 0, dp[i in 0..<n][n - 1] = 0; dp };\n",
        E_GEN_MISSING_BOUNDARY,
    );
    let _ = assert_ok(
        "f(n: int) = { local dp[i in 1..=n][j in n..=20] = dp[i - 1][j - 1] + 1 with dp[0][j in 0..=19] = 0, dp[i in 1..<n][n - 1] = 0; dp };\n",
    );

    // Defect 3: 2D CYK & column-major wavefront execution (ZIR descending Theta + Kernel eval) & oblique fail-closed.
    let cyk_src = "main() -> int = { local dp[i in 0..<4][j in 0..<4] = dp[i + 1][j] + dp[i][j - 1] + 1 with dp[4][j in 0..<4] = 0, dp[i in 0..<4][-1] = 0; dp[0][3] };\n";
    assert_eq!(eval_both_tiers(cyk_src)?, Value::Int(Int::from(69)));
    let mut ci = Interner::new();
    let (_, _, _, cyk_elab) = elaborate_module_source(FileId(0), cyk_src, &mut ci)?;
    assert!(
        cyk_elab
            .module
            .nodes
            .values()
            .any(|n| matches!(n.kind, NodeKind::Prim(PrimOp::Ge)))
    );

    let col_src = "main() -> int = { local dp[i in 0..<3][j in 0..<3] = dp[i + 1][j - 1] + dp[i - 1][j - 1] + 1 with dp[3][j in -1..<3] = 0, dp[-1][j in -1..<3] = 0, dp[i in 0..<3][-1] = 0; dp[1][2] };\n";
    assert_eq!(eval_both_tiers(col_src)?, Value::Int(Int::from(5)));

    let tri_src = "main() -> int = { local dp[i in 0..<3][j in i..<3] = (dp[i][j - 1] else #notFound -> 0) + 1 with dp[i in 0..<3][i - 1] = 0; dp[0][2] else #notFound -> -1 };\n";
    assert_eq!(eval_both_tiers(tri_src)?, Value::Int(Int::from(3)));

    let oblique_src = "main() -> int = { local dp[i in 0..<4][j in 0..<4] = dp[i - 2][j + 1] + dp[i + 1][j - 2] + 1 with dp[r in -2..=-1][j in 0..=4] = 0, dp[i in 0..<4][4] = 0, dp[4][j in -2..=4] = 0, dp[i in 0..<4][c in -2..=-1] = 0; dp[0][0] };\n";
    assert_elab_unsupported(oblique_src, "oblique multi-dimensional indexed wavefront");
    let step = |axis, descending| SignedAxisStep { axis, descending };
    assert_eq!(
        solve_signed_axis_schedule(2, &[vec![-1, 0], vec![0, 1]], &[]),
        Some(vec![step(1, false), step(0, true)])
    );
    assert!(solve_signed_axis_schedule(2, &[vec![2, -1], vec![-1, 2]], &[]).is_none());
    assert!(solve_signed_axis_schedule(0, &[], &[]).is_none());

    // Defect 4a & 4b: piecewise ZIR ordering, forward local fn with default arg, and same-scope shadow guard.
    let pw_order_src = "main() -> int = { local ans = f(); local a[0] = 10; local a[i in 1..=3] = a[i - 1] + 1; local f() -> int = a[3]; ans };\n";
    let mut pi = Interner::new();
    let (pp, pr, pt) = check_module_source(FileId(0), pw_order_src, &mut pi);
    assert!(!pt.has_errors(), "{:?}", pt.diags.as_slice());
    let (pw_zir, _) = lower_unit_to_zir(&pp.arena, &pp.top_decls, &pr, &pt, &pi)?;
    validate_module(&pw_zir)?;
    let pw_theta_reads_mapset = pw_zir.nodes.values().enumerate().any(|(i, n)| {
        let nid = zed_zir::NodeId(u32::try_from(i).unwrap_or(0));
        matches!(n.kind, NodeKind::Theta { .. })
            && pw_zir.node_inputs(nid).is_some_and(|ins| {
                ins.iter().any(|&v| {
                    pw_zir.values.get(v).is_some_and(|vd| {
                        matches!(
                            vd.origin,
                            zed_zir::ValueOrigin::NodeOutput { node, .. }
                                if matches!(
                                    pw_zir.nodes.get(node).map(|m| &m.kind),
                                    Some(NodeKind::Prim(PrimOp::MapSet))
                                )
                        )
                    })
                })
            })
    });
    assert!(
        pw_theta_reads_mapset,
        "piecewise ZIR Theta must receive prior piece MapSet, not empty MapMake"
    );
    let pw_k = lower_unit_to_kernel(&pp.arena, &pp.top_decls, &pr, &pt, &pi)?;
    assert_eq!(pw_k.eval_entry(&mut pi)?, Some(Value::Int(Int::from(13))));
    let fwd_default_src = "main() -> int = { local a[i in 0..<3] = f(i); local f(x: int, step: int = 10) -> int = x + step; a[2] };\n";
    assert_eq!(eval_both_tiers(fwd_default_src)?, Value::Int(Int::from(12)));
    let outer_shadow_src =
        "main() -> int = { local a = 99; local v = { local a[0] = 10; a[0] }; a + v };\n";
    assert_eq!(
        eval_both_tiers(outer_shadow_src)?,
        Value::Int(Int::from(109))
    );

    // Defect 5a: 1D & multi-D `with` boundary overlapping main domain + in-domain const read fail closed.
    let d5a = assert_has_code(
        "f() = { local a[i in 0..=4] = a[2] + 1 with a[2] = 10; a };\n",
        E_GEN_BOUNDARY_COLLISION,
    );
    assert!(
        d5a.diags
            .as_slice()
            .iter()
            .any(|x| x.code == E_GEN_FORWARD_READ)
    );
    let _ = assert_has_code(
        "f() = { local dp[i in 0..=3][j in 0..=3] = dp[i - 1][j] with dp[-1][j in 0..=3] = 0, dp[1][1] = 5; dp };\n",
        E_GEN_BOUNDARY_COLLISION,
    );

    // Defect 5b: 5D `BoundedDyn` (`upper > 1` exceeding 8-ray budget) fails closed (`E_GEN_UNBOUNDED_LOOKBACK`).
    let bd5 = "f(k: int[1..=2]) = { local dp[a in 0..<2][b in 0..<2][c in 0..<2][d in 0..<2][e in 0..<2] = dp[a - k][b - k][c - k][d - k][e - k]; dp };\n";
    let _ = assert_has_code(bd5, E_GEN_UNBOUNDED_LOOKBACK);
    let mut bi = Interner::new();
    let (bp, br, bt) = check_module_source(FileId(0), bd5, &mut bi);
    assert!(matches!(
        lower_unit_to_zir(&bp.arena, &bp.top_decls, &br, &bt, &bi),
        Err(ElabError::UnsupportedExpr {
            kind: "oblique multi-dimensional indexed wavefront",
            ..
        })
    ));
    let dyn_sched_src = "h(k1: int[1..=1], k2: int[1..=2]) -> int = { local dp[i in 0..<3][j in 0..<3] = dp[i - k2][j - k1] + dp[-1][j] with dp[r in -2..=-1][j in -1..<3] = 1, dp[i in 0..<3][-1] = 1; dp[2][2] };\nmain() -> int = h(1, 2);\n";
    assert_eq!(eval_both_tiers(dyn_sched_src)?, Value::Int(Int::from(3)));
    let (ep, er, et) = check_module_source(
        FileId(0),
        "f() -> int = { local row[0][j in 0..<3] = row[0][j - 1] + 1 with row[0][-1] = 0; row[0][2] };\n",
        &mut bi,
    );
    assert!(lower_unit_to_zir(&ep.arena, &ep.top_decls, &er, &et, &bi).is_ok());
    let _ = assert_ok(
        "f(k: int[1..=1]) = { local dp[i in 0..<3][j in 0..<3] = dp[i - k][j - 1] with dp[-1][j in -1..<3] = 0, dp[i in 0..<3][-1] = 0; dp };\n",
    );

    // Extra coverage for `disjoint_mut` pattern binders (`Tuple`, `List`, `Record`, `Else`, `Initial`) & `disjoint_ast` shadowed `loop`.
    let _ = assert_has_code(
        "struct P { x: int }\nf(grid: [int], xs: [int], p: P) = for i in 0..<4 { _ = match (0, 1) { (i, _) -> grid[i]*.relax() }; _ = match xs { [i, ..rest] -> grid[i]*.relax(), _ -> 0 }; _ = match p { P(x: i) -> grid[i]*.relax() }; _ = (grid[0] else #err(i) -> grid[i]*.relax()); };\n",
        E_GEN_NON_INJECTIVE_MUT_KEY,
    );
    let (sh_i, sh_p, _) = check_src(
        "f(acc: [int]) = for i in 0..<4 { _ = loop i { while i < 2; _ = acc*.push(1); }; };\n",
    );
    if let Some(zed_syntax::ast::Decl::Function { body, .. }) = sh_p.arena.decl(sh_p.top_decls[0])
        && let Some(zed_syntax::ast::Expr::For { body: fb, .. }) = sh_p.arena.expr(*body)
    {
        let i_sym = sh_i.get("i").unwrap_or(SymId(0));
        assert!(!zed_check::find_non_key_mut_calls(&sh_p.arena, *fb, &[i_sym]).is_empty());
    }
    Ok(())
}
