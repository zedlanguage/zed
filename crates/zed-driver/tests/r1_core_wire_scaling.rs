//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative
//! controls for Chunk N1 (`R1-02a/wto-solver`, `R1-02b/preimage`,
//! `R1-07b/lower-expr`, `R1-07c/r1-pe-eval`).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test --all-features -p zed-driver --test r1_core_wire_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::standard_prelude_with_collections;
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_domains::{
    CmpOp, Guard, Interval, LinearConstraint, LinearTerm, PreimageOutcome, ScalarDomain, VarId,
    WtoConfig, narrow_guards, solve_wto,
};
use zed_driver::{CompileConfig, DiagFormat, compile_source};
use zed_ds::{DiGraphBuilder, NodeId};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_resolve::resolve_unit;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_stage::{PeEvalOutcome, PureFnTable, StageLimits, eval_r1_expr};
use zed_syntax::ast::{Decl, ExprId};
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_WORK_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r1_core_wire_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

/// 1. Bourdoncle WTO fixpoint solving with landmarks + widen_delay (`1x -> 8x`).
#[test]
fn r1_wto_solver_landmarks_1x_to_8x_pmu_scaling() -> BenchRes {
    let build_cfg = |loops: usize| {
        let mut b = DiGraphBuilder::with_nodes(loops * 3 + 1);
        for i in 0..loops {
            let entry = NodeId((i * 3) as u32);
            let head = NodeId((i * 3 + 1) as u32);
            let body = NodeId((i * 3 + 2) as u32);
            let next = NodeId(((i + 1) * 3) as u32);
            b.add_edge(entry, head);
            b.add_edge(head, body);
            b.add_edge(body, head);
            b.add_edge(head, next);
        }
        let cfg = WtoConfig::new()
            .with_landmarks(vec![Int::zero(), Int::from(10), Int::from(100)])
            .with_widen_delay(1);
        (b.build(), cfg)
    };
    let (g_small, cfg_small) = build_cfg(64);
    let (g_large, cfg_large) = build_cfg(512);

    let rep = check_scaling(
        "r1_wto_solver_landmarks_64_to_512_loops",
        64,
        3,
        |n| n == 512,
        |&is_large| {
            let (g, cfg) = if is_large {
                (&g_large, cfg_large.clone())
            } else {
                (&g_small, cfg_small.clone())
            };
            let out = solve_wto(g, NodeId(0), cfg, |node, preds, states: &[Interval]| {
                if node.0 == 0 {
                    return Interval::singleton(Int::zero());
                }
                let mut acc = Interval::empty();
                for &p in preds {
                    acc = acc.join(&states[p.index()]);
                }
                if node.0 % 3 == 2 {
                    acc.meet(&Interval::at_most(Int::from(9)))
                        .add(&Interval::singleton(Int::one()))
                } else {
                    acc
                }
            });
            assert!(out.is_ok());
            black_box(out)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        HARD_LIMIT_RATIO,
    )
}

/// 2. Relational UTVPI + AcyclicLinear `narrow_guards` on sparse graphs (`1x -> 8x`).
#[test]
fn r1_preimage_relational_utvpi_and_acyclic_linear_1x_to_8x_pmu_scaling() -> BenchRes {
    let build_rel = |blocks: usize| {
        let var_count = blocks * 4;
        let env = vec![ScalarDomain::int_interval(Interval::from_i64(0, 100)); var_count];
        let mut guards = Vec::with_capacity(blocks * 4);
        for b in 0..blocks {
            let base = (b * 4) as u32;
            let (v0, v1, v2, v3) = (
                VarId(base),
                VarId(base + 1),
                VarId(base + 2),
                VarId(base + 3),
            );
            guards.push(Guard::AddCmpConst {
                x: v0,
                y: v1,
                op: CmpOp::Le,
                rhs: Int::from(15),
            });
            guards.push(Guard::VarCmpVar {
                x: v0,
                op: CmpOp::Le,
                y: v1,
            });
            guards.push(Guard::SubCmpConst {
                x: v2,
                y: v1,
                op: CmpOp::Le,
                rhs: Int::from(5),
            });
            guards.push(Guard::Linear(LinearConstraint::new(
                vec![
                    LinearTerm {
                        var: v2,
                        coeff: Rat::from_int(Int::from(2)),
                    },
                    LinearTerm {
                        var: v3,
                        coeff: Rat::from_int(Int::from(3)),
                    },
                ],
                CmpOp::Le,
                Rat::from_int(Int::from(60)),
            )));
        }
        (env, guards)
    };
    let (env_s, g_s) = build_rel(64);
    let (env_l, g_l) = build_rel(512);

    let rep = check_scaling(
        "r1_preimage_utvpi_acyclic_64_to_512_blocks",
        64,
        3,
        |n| n == 512,
        |&is_large| {
            let (env, guards) = if is_large {
                (&env_l, &g_l)
            } else {
                (&env_s, &g_s)
            };
            let out = narrow_guards(black_box(env), black_box(guards));
            assert!(matches!(out, Ok(PreimageOutcome::Narrowed(_))));
            black_box(out)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )
}

/// 3. Dynamic `is` fast-path `O(1)` (`ExpectZero`, `0 -> 0 B`) + linear `show([int])` (`1x -> 8x`).
#[test]
fn r1_dynamic_is_o1_expect_zero_and_show_linear_pmu_scaling() -> BenchRes {
    let is_src = "\
struct Pt { x: int, y: int }
check_is(v: int | bool | f64 | Utf8String | Pt) -> bool = v is int[0..=1000] || v is bool;
main() -> bool = check_is(42);
";
    let compiled = compile_source("dyn_is_o1.zed", is_src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    let elab = compiled.elaborated().ok_or("missing elab")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: compiled.atoms,
            ..JitConfig::default()
        },
    )?;
    let fn_sym = compiled
        .interner
        .get("check_is")
        .ok_or("missing check_is")?;
    let mut rt_ctx = RtContext::default();
    let w_small = OwnedWord::int(42);
    let w_large = OwnedWord::int(420);

    // O(1) zero-allocation dynamic `is` probe across 1x vs 8x input magnitudes.
    let o1_rep = check_scaling(
        "r1_dynamic_is_o1_zero_alloc",
        64,
        7,
        |n| n == 512,
        |&is_large| {
            let arg = if is_large { &w_large } else { &w_small };
            let out = jit.call_by_name_owned(fn_sym, &mut rt_ctx, &[black_box(arg)]);
            assert!(out.is_ok());
            black_box(out)
        },
    )?;
    assert_eq!(rt_ctx.heap.live_objects(), 0);
    assert_report(
        &o1_rep,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )?;

    // Linear `show([int])` formatting across 1x (256) -> 8x (2048) uniform 4-digit
    // elements (both sizes exceed `LEAF_COALESCE_BYTES = 512`; setup & drop outside!).
    let show_src = "\
build_arr(n: int) -> [int] = {
    local xs = loop t {
        initial acc: [int] = [];
        while t < n;
        acc' = acc.push(1000 + t);
    };
    xs.acc
};
show_arr(xs: [int]) -> Utf8String = show(xs);
main() -> Utf8String = show_arr(build_arr(4));
";
    let show_unit = compile_source("show_scale.zed", show_src, CompileConfig::default())?;
    assert!(
        !show_unit.has_errors(),
        "{}",
        show_unit.render_diagnostics(DiagFormat::Plain)
    );
    let show_elab = show_unit.elaborated().ok_or("missing elab")?;
    let show_jit = JitModule::compile(
        &show_elab.module,
        &show_elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: show_unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let build_sym = show_unit
        .interner
        .get("build_arr")
        .ok_or("missing build_arr")?;
    let show_sym = show_unit
        .interner
        .get("show_arr")
        .ok_or("missing show_arr")?;

    // Verify 0 heap leaks on a sanity run before PMU measurement.
    {
        let mut check_ctx = RtContext::default();
        let n_arg = OwnedWord::int(4);
        let arr = show_jit.call_by_name_owned(build_sym, &mut check_ctx, &[&n_arg])?;
        let rendered = show_jit.call_by_name_owned(show_sym, &mut check_ctx, &[&arr])?;
        let text = check_ctx
            .heap
            .inspect_rope_to_string(rendered.as_ref(&check_ctx.heap)?)?;
        assert_eq!(text, "[1000, 1001, 1002, 1003]");
        let _ = check_ctx.heap.release(rendered);
        let _ = check_ctx.heap.release(arr);
        assert_eq!(check_ctx.heap.live_objects(), 0);
    }

    struct ShowRun {
        ctx: RtContext,
        arr: Option<OwnedWord>,
        out: Option<OwnedWord>,
    }
    impl Drop for ShowRun {
        fn drop(&mut self) {
            if let Some(w) = self.out.take() {
                let _ = self.ctx.heap.release(w);
            }
            if let Some(a) = self.arr.take() {
                let _ = self.ctx.heap.release(a);
            }
        }
    }

    let show_rep = check_scaling_fresh(
        "r1_show_array_256_to_2048_elems",
        256,
        3,
        |n| {
            let mut ctx = RtContext::default();
            let n_arg = OwnedWord::int(n as i64);
            let arr = show_jit
                .call_by_name_owned(build_sym, &mut ctx, &[&n_arg])
                .expect("build_arr ok");
            ShowRun {
                ctx,
                arr: Some(arr),
                out: None,
            }
        },
        |mut run| {
            let res = run
                .arr
                .as_ref()
                .map(|a| show_jit.call_by_name_owned(show_sym, &mut run.ctx, &[black_box(a)]));
            if let Some(Ok(owned)) = res {
                run.out = Some(owned);
            }
            black_box(run)
        },
    )?;
    assert_report(
        &show_rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )
}

/// 4. Metered `zed-kernel`-backed R1 PE (`eval_r1_expr`) scaling (`1x -> 8x`).
#[test]
fn r1_kernel_pe_eval_1x_to_8x_pmu_scaling() -> BenchRes {
    let build_pe = |n: usize| {
        let mut src = String::from("e = ");
        for i in 0..n {
            if i > 0 {
                src.push_str(" + ");
            }
            let _ = write!(src, "bitXor({}, {})", i + 1, (i % 7) + 1);
        }
        src.push_str(";\n");
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), &src, &mut interner);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let root = match parsed.arena.decl(parsed.top_decls[0]) {
            Some(Decl::Bind { value, .. }) => *value,
            _ => ExprId(0),
        };
        (parsed, resolved, interner, root)
    };
    let small = build_pe(64);
    let large = build_pe(512);
    let known = FastHashMap::default();
    let pure_fns = PureFnTable::default();

    let rep = check_scaling(
        "r1_kernel_pe_eval_64_to_512_ops",
        64,
        3,
        |n| n == 512,
        |&is_large| {
            let (p, r, i, root) = if is_large { &large } else { &small };
            let out = eval_r1_expr(
                &p.arena,
                r,
                i,
                *root,
                &known,
                &pure_fns,
                StageLimits::default(),
            );
            assert!(matches!(out, PeEvalOutcome::Evaluated(_)));
            black_box(out)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        HARD_LIMIT_RATIO,
    )
}

/// 5. Fail-closed negative controls (3/3): quadratic work, unexpected alloc, linear under sublinear.
#[test]
fn r1_core_wire_scaling_negative_controls_3_of_3() -> BenchRes {
    let quad = check_scaling(
        "r1_core_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "r1_core_neg_alloc_under_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "r1_core_neg_linear_under_sublinear",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) ^ 0x9e37_79b9_7f4a_7c15);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
