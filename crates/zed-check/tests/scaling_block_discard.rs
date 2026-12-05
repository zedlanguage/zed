//! Hardware-PMU `1x -> 8x` scaling benchmark for zero-copy consecutive guarded
//! discard block planning plus non-vacuous checker/elaborator regressions for:
//! - `.rangeSummary` `#errs` failure-atom typing,
//! - 2-arg index-dependent `sortBy` / `sliceByKey` order soundness and identity
//!   key-projection plan flags,
//! - `#boundary` key widening (`V | K`) and `#boundary` stripping,
//! - `discardTopDown` exact prefix tuple keys, non-array family restriction,
//!   and arbitrary-depth `type_empty_level_filter`,
//! - homogeneous collection union `.len` / `.count` / `len(...)` elaboration.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_check::diag::E_UNHANDLED_FAILURE;
use zed_check::order::{E_UNPROVED_KEY_ORDER, SeqOrderFact};
use zed_check::{
    check_module_source, check_unit, elaborate_module_source, elaborate_unit_checked,
    standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{Decl, Expr};
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct PreparedGuardBlock {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

fn build_consecutive_guarded_discards(n: usize) -> String {
    let mut src = String::with_capacity(n * 24 + 96);
    src.push_str("f(x: int) -> int | #divByZero = {\n");
    for i in 1..=n {
        let _ = writeln!(src, "    _ = {i} div x;");
    }
    src.push_str("    0\n};\n");
    src
}

fn prepare_guard_block(n: usize) -> PreparedGuardBlock {
    let src = build_consecutive_guarded_discards(n);
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    let _ = interner.intern("divByZero");
    PreparedGuardBlock {
        parsed,
        resolved,
        interner,
    }
}

#[test]
fn consecutive_guarded_discards_scale_linearly_with_negative_control() -> TestRes {
    // 1. `n = 32 -> 256` consecutive guarded discards must scale `O(n)` (`<= 9.0x`),
    // returning all owned outputs from `run` so `Drop` executes outside the PMU window.
    let rep = check_scaling_fresh(
        "check_elab_consecutive_guarded_discards",
        32,
        3,
        prepare_guard_block,
        |mut prep| {
            let typed = check_unit(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &mut prep.interner,
                None,
            );
            assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
            let elab = elaborate_unit_checked(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &typed,
                &prep.interner,
            );
            assert!(elab.is_ok());
            black_box((prep, typed, elab))
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "consecutive guarded discards work ratio {:.2}x > {:.1}x: {rep:?}",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        rep.bytes_ratio.is_some_and(|b| b <= PREFERRED_RATIO),
        "consecutive guarded discards bytes ratio exceeded {:.1}x: {rep:?}",
        PREFERRED_RATIO
    );

    // 2. Negative control: copying `rest_stmts.to_vec()` at each step (`O(n^2)`) MUST fail.
    let neg = check_scaling(
        "guarded_discards_suffix_copy_negative_control",
        64,
        3,
        |n| (0..n as u32).collect::<Vec<u32>>(),
        |stmts| {
            let mut suffixes = Vec::with_capacity(stmts.len());
            for start in 0..stmts.len() {
                suffixes.push(stmts[start..].to_vec());
            }
            black_box(suffixes)
        },
    );
    assert!(
        matches!(
            neg,
            Err(BenchError::WorkLimitExceeded { .. } | BenchError::BytesLimitExceeded { .. })
        ),
        "expected suffix-copy O(n^2) negative control to fail scaling bound, got {neg:?}"
    );
    Ok(())
}

#[test]
fn range_summary_errs_and_index_dependent_sort_slice_by_key_soundness() -> TestRes {
    // 1. `.rangeSummary` over multi-atom elements must require `#errs` handling.
    let mut interner = Interner::new();
    let bad_summary = "\
f() -> int = Seq(#a, #b).rangeSummary(0, 2) else #a -> 1 else #b -> 2;
";
    let (_, r_bad, t_bad) = check_module_source(FileId(0), bad_summary, &mut interner);
    assert!(r_bad.errors.is_empty());
    assert!(
        t_bad
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_UNHANDLED_FAILURE),
        "expected unhandled #errs failure diagnostic, got {:?}",
        t_bad.diags.as_slice()
    );

    let ok_summary = "\
f() -> int = Seq(#a, #b).rangeSummary(0, 2) else #a -> 1 else #b -> 2 else #errs(_) -> 3;
";
    let (_, r_ok, t_ok) = check_module_source(FileId(0), ok_summary, &mut interner);
    assert!(r_ok.errors.is_empty());
    assert!(!t_ok.has_errors(), "{:?}", t_ok.diags.as_slice());

    // 2. 2-arg index-dependent `sortBy` / `sortByDesc` must NOT stamp `SeqOrderFact::Ordered`.
    let bad_idx_sort = "\
k(i: int, x: int) -> int = 0 - i;
main() -> int = {
    local xs = Seq(10, 20, 30, 40, 50).sortBy(k);
    local ys = xs.sliceByKey(k, -3..=-1);
    ys.len
};
";
    let (_, r_idx, t_idx) = check_module_source(FileId(0), bad_idx_sort, &mut interner);
    assert!(r_idx.errors.is_empty());
    assert!(
        t_idx
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_UNPROVED_KEY_ORDER),
        "expected E_UNPROVED_KEY_ORDER on index-dependent 2-arg sortBy, got {:?}",
        t_idx.diags.as_slice()
    );

    let bad_lam_idx = "\
main() -> [int] = Seq(10, 20, 30).sortByDesc((i, x) -> i + x).sliceByKey((i, x) -> i + x, 0..=50);
";
    let (_, _, t_lam) = check_module_source(FileId(0), bad_lam_idx, &mut interner);
    assert!(
        t_lam
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_UNPROVED_KEY_ORDER),
        "expected E_UNPROVED_KEY_ORDER on 2-arg lambda reading index i, got {:?}",
        t_lam.diags.as_slice()
    );

    // 3. 2-arg `(_i, x) -> x` that ignores `_i` DOES establish `Ordered`, and
    //    `Map.sliceByKey((k, _v) -> k, ...)` sets `key_proj_identity == true` while
    //    fallible `key_fn` sets `key_fn_may_fail == true`.
    let ok_plan_src = "\
kf(x: int) -> int | #divByZero = 100 div x;
seq_unused_idx() -> [int] = Seq(30, 10, 20).sortBy((_i, x) -> x).sliceByKey((_i, x) -> x, 10..=25);
map_id_proj(m: Map(int, int)) -> Map(int, int) = m.sliceByKey((k, _v) -> k, 1..=5);
seq_fallible() -> [int] | #divByZero = {
    local xs = Seq(10, 5, 2).sortBy(kf) else #divByZero -> [];
    xs.sliceByKey(kf, 15..=60)
};
";
    let (parsed, r_plan, t_plan) = check_module_source(FileId(0), ok_plan_src, &mut interner);
    assert!(r_plan.errors.is_empty());
    assert!(!t_plan.has_errors(), "{:?}", t_plan.diags.as_slice());

    let mut saw_id_proj = false;
    let mut saw_fallible = false;
    for &did in &parsed.top_decls {
        if let Some(Decl::Function { name, body, .. }) = parsed.arena.decl(did) {
            let fn_name = interner.resolve(*name).unwrap_or("");
            if fn_name == "map_id_proj" {
                let Some(p) = t_plan.range_slice_plan(*body) else {
                    return Err("missing map_id_proj plan".into());
                };
                assert!(p.key_proj_identity);
                assert!(!p.key_fn_may_fail);
                saw_id_proj = true;
            } else if fn_name == "seq_fallible"
                && let Some(Expr::Block {
                    tail: Some(tail_id),
                    ..
                }) = parsed.arena.expr(*body)
            {
                let Some(p) = t_plan.range_slice_plan(*tail_id) else {
                    return Err("missing seq_fallible plan".into());
                };
                assert!(p.key_fn_may_fail);
                assert!(!p.key_proj_identity);
                saw_fallible = true;
            } else if fn_name == "seq_unused_idx"
                && let Some(Expr::MethodCall { receiver, .. }) = parsed.arena.expr(*body)
            {
                assert!(matches!(
                    t_plan.expr_order_fact(*receiver),
                    SeqOrderFact::Ordered(_)
                ));
            }
        }
    }
    assert!(saw_id_proj && saw_fallible);
    Ok(())
}

#[test]
fn boundary_widening_top_down_discard_and_homogeneous_union_len() -> TestRes {
    let mut interner = Interner::new();

    // 1. `#boundary` on `Map(Utf8String, int)` widens value to `int | Utf8String` and strips `#boundary`.
    let bad_map_boundary = "\
main() -> int = {
    local m = Map((\"abc\", 0)).where(v -> #boundary);
    local x = m[\"abc\"] else #notFound -> 0;
    if x is #boundary { 0 } else { x + 1 }
};
";
    let (_, _, t_mb) = check_module_source(FileId(0), bad_map_boundary, &mut interner);
    assert!(
        t_mb.has_errors(),
        "expected type error when adding 1 to `int | Utf8String` after #boundary"
    );

    let bad_arr_boundary = "\
main() -> int = {
    local xs = [\"abc\"].filter(s -> #boundary);
    local x = xs[0] else #outOfBounds -> \"fallback\";
    x.len
};
";
    let (_, _, t_ab) = check_module_source(FileId(0), bad_arr_boundary, &mut interner);
    assert!(
        t_ab.has_errors(),
        "expected type error on `.len` over `Utf8String | int` after array #boundary"
    );

    // 2. `discardTopDown` rejects `k: int` on depth-2 map (since `k: int | (int, Utf8String)`),
    //    preserves nested `[int | #err]` as `[int | #err]` (not `Map`), and converts depth-3
    //    `Range(int)` to `Map(int, int)`.
    let bad_td_key = "\
f(m: Map(int, Map(Utf8String, int))) -> Map(int, Map(Utf8String, int)) =
    discardTopDown(m, (k: int, _v: Any) -> k > 0);
";
    let (_, _, t_tk) = check_module_source(FileId(0), bad_td_key, &mut interner);
    assert!(
        t_tk.has_errors(),
        "expected E_TYPE_MISMATCH when 2-arg discardTopDown key omits tuple prefix"
    );

    let bad_td_arr = "\
f(m: Map(int, [int | #err])) -> Map(int, Map(int, int)) =
    discardTopDown(m, (_k, v) -> v is not #err);
";
    let (_, _, t_ta) = check_module_source(FileId(0), bad_td_arr, &mut interner);
    assert!(
        t_ta.has_errors(),
        "nested `[T]` must stay `[T]` under discardTopDown, not become `Map`"
    );

    let bad_td_depth3_range = "\
take_range(r: Range(int)) -> int = r[0] else #outOfBounds -> -1;
f(m: Map(int, Map(int, Range(int)))) -> int = {
    local out = discardTopDown(m, (_k, _v) -> true);
    local m1 = out[1] else #notFound -> Map();
    local r2 = m1[2] else #notFound -> 0..=0;
    take_range(r2)
};
";
    let (_, _, t_d3) = check_module_source(FileId(0), bad_td_depth3_range, &mut interner);
    assert!(
        t_d3.has_errors(),
        "depth-3 `Range(int)` under discardTopDown becomes `int ->? int`, not `Range(int)`"
    );

    // 3. `.len`, `.count`, `.len()`, and prelude `len(...)` on homogeneous collection unions elaborate cleanly!
    let union_len_src = "\
arr_u(xs: [int]) -> int = {
    local ys = xs.scan(0, (a, x) -> a div x) else #divByZero -> [99];
    ys.len + ys.count + len(ys) + ys.len()
};
set_u(flag: bool) -> int = {
    local s = if flag { Set(1, 2) } else { Set(3) };
    s.len + len(s) + s.len()
};
rng_u(flag: bool) -> int = {
    local r = if flag { 0..<5 } else { 10..=12 };
    r.len + len(r)
};
bytes_u(flag: bool, a: Bytes, b: Bytes) -> int = {
    local bs = if flag { a } else { b };
    bs.len + len(bs)
};
map_u(flag: bool) -> int = {
    local m = if flag { Map((1, 10)) } else { Map() };
    m.len + len(m)
};
";
    let (_, r_ul, t_ul, _elab) = elaborate_module_source(FileId(0), union_len_src, &mut interner)?;
    assert!(r_ul.errors.is_empty());
    assert!(!t_ul.has_errors(), "{:?}", t_ul.diags.as_slice());

    // 4. Exercise `expr_uses_param` across nested lambdas, punned calls/method calls,
    //    blocks with `return` / local `Decl`, `DisplayExpr`, and kernel punned-arg /
    //    multi-arg atom elaboration!
    let pun_src = "\
sub(a: int, b: int) -> int = a - b;
unit_guard(flag: bool) = {
    if flag { return (); };
    ()
};
pun_and_multi_atom(flag: bool) = {
    local a = 20;
    local b = 22;
    local x = 5;
    local xs = [1, 2, 3];
    local s_disp = { 1, 2 };
    local m_disp = { 1 -> 10, 2 -> 20 };
    _ = unit_guard(flag);
    if flag { return #pair(a, b); };
    sub(b:, a:) + x + len(xs:) + s_disp.len + m_disp.len
};
";
    let (_, r_pun, t_pun, _) = elaborate_module_source(FileId(0), pun_src, &mut interner)?;
    assert!(r_pun.errors.is_empty(), "{:?}", r_pun.errors);
    assert!(!t_pun.has_errors(), "{:?}", t_pun.diags.as_slice());

    let walk_src = "\
take_i(i: int) -> int = i;
type Boxed = { v: int };
add_i(self: Boxed, i: int) -> int = self.v + i;
tuple_sort(ps: [(int, int)]) -> [(int, int)] = ps.sortBy(p -> (p[0], p[1]));
cb_inner_atom(xs: [int]) -> [int] = xs.sortBy(x -> { local y = (1 div x) else #divByZero -> 0; x + y });
sort_walk(xs: [int], bxs: [Boxed]) = (
    xs.sortBy((i, x) -> (j -> i + j)(x)),
    xs.sortBy((i, x) -> (i -> i + x)(0)),
    xs.sortBy((i, x) -> take_i(i:) + x),
    bxs.sortBy((i, b) -> b.add_i(i:)),
    bxs.sortBy((i, b) -> b.add_i(i + 1)),
    xs.sortBy((i, x) -> { local y = i + 1; x + y }),
    xs.sortBy((i, x) -> { return i + x; }),
    xs.sortBy((_i, x) -> { local h() -> int = 1; x + h() }),
);
";
    let _ = check_module_source(FileId(0), walk_src, &mut interner);
    Ok(())
}
