//! Hardware-PMU `1x`-vs-`8x` scaling benchmarks for `zed-verify` independent
//! algebraic law replay (`R3-03b2/law-replay`):
//! 1. Graph-size scaling (`1x -> 8x` RVSDG nodes) for batched `replay_law_cert` (`O(V + E)`).
//! 2. Step-count scaling (`1x -> 8x` multi-step chain length without intermediates) (`O(K · (V + E))`).
//! 3. Quadratic negative control proving the scaling harness rejects `O(n^2)` regressions.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, Grade, LawReplayContext, RewriteStep, StepJustification, VerifyCert,
    replay_law_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeRemapInfo,
    ParamSpec, PrimOp, RegionKind, RemapMoveKind, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirError, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType,
    ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct ReplayFixture {
    before: ZirModule,
    after: ZirModule,
    cert: VerifyCert,
    interner: Interner,
    ctx: LawReplayContext,
}

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn try_build_graph_size_fixture(n: usize) -> Result<ReplayFixture, ZirError> {
    let mut interner = Interner::new();
    let fn_name = interner.intern("scale_graph");

    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(fn_name, &[ParamSpec::new(f_map())], true, sp())?;
    b.set_entry(fid);
    let (lbody, lps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lbody, &[lps[0]])?;
    let (_, id_lam) = b.emit_lambda(
        root,
        lbody,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;

    let mut matched = Vec::with_capacity(n);
    let mut cur = ps[0];
    let mut remap_nodes = Vec::with_capacity(n);
    for _ in 0..n {
        let (rn, rv) = b.emit_prim(root, PrimOp::Reindex, &[cur, id_lam], f_map(), sp())?;
        matched.push(rn.0);
        remap_nodes.push(rn);
        cur = rv;
    }
    b.set_region_results(root, &[cur])?;
    let mut before = b.finish();
    let mut id_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    id_cert.digest = alpha_hash_cert(&id_cert, &interner);
    for node in remap_nodes {
        before.remaps.push(NodeRemapInfo {
            node,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(id_cert.clone()),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }

    let mut a = ModuleBuilder::new();
    let (af, ar, aps) = a.begin_function(fn_name, &[ParamSpec::new(f_map())], true, sp())?;
    a.set_entry(af);
    let (abody, alps) = a.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    a.set_region_results(abody, &[alps[0]])?;
    let _ = a.emit_lambda(
        ar,
        abody,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    a.set_region_results(ar, &[aps[0]])?;
    let after = a.finish();

    let h_before = alpha_hash_module(&before, &interner)?;
    let h_after = alpha_hash_module(&after, &interner)?;
    let cert = VerifyCert {
        initial: h_before,
        final_addr: h_after,
        steps: vec![RewriteStep {
            before: h_before,
            after: h_after,
            matched,
            justification: StepJustification::Law {
                law: AlgebraLawId::IdentityReindex,
                side: None,
            },
        }],
    };
    Ok(ReplayFixture {
        before,
        after,
        cert,
        interner,
        ctx: LawReplayContext::strict(),
    })
}

fn try_build_step_count_fixture(k: usize) -> Result<ReplayFixture, ZirError> {
    const FIXED_LIVE: usize = 600;
    const DEAD_POOL: usize = 128;
    assert!(k <= DEAD_POOL);

    let mut interner = Interner::new();
    let fn_name = interner.intern("scale_steps");

    let build_state = |dead_count: usize| -> Result<ZirModule, ZirError> {
        let mut b = ModuleBuilder::new();
        let (fid, root, ps) = b.begin_function(fn_name, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid);
        let (_, one) = b.emit_const(root, ConstVal::Int(Int::one()), f_int(), sp())?;
        let mut live = ps[0];
        for _ in 0..FIXED_LIVE {
            let (_, next) = b.emit_prim(root, PrimOp::Add, &[live, one], f_int(), sp())?;
            live = next;
        }
        for i in 0..dead_count {
            let _ = b.emit_const(root, ConstVal::Int(Int::from(i as i64 + 10)), f_int(), sp())?;
        }
        b.set_region_results(root, &[live])?;
        Ok(b.finish())
    };

    let before = build_state(DEAD_POOL)?;
    let after = build_state(DEAD_POOL - k)?;
    let initial = alpha_hash_module(&before, &interner)?;
    let mut prev_hash = initial;
    let mut steps = Vec::with_capacity(k);
    for step_i in 0..k {
        let remaining_after = DEAD_POOL - step_i - 1;
        let next_mod = build_state(remaining_after)?;
        let next_hash = alpha_hash_module(&next_mod, &interner)?;
        let pruned_id = (1 + FIXED_LIVE + remaining_after) as u32;
        steps.push(RewriteStep {
            before: prev_hash,
            after: next_hash,
            matched: vec![pruned_id],
            justification: StepJustification::Law {
                law: AlgebraLawId::DeadPruning,
                side: None,
            },
        });
        prev_hash = next_hash;
    }
    let cert = VerifyCert {
        initial,
        final_addr: prev_hash,
        steps,
    };
    Ok(ReplayFixture {
        before,
        after,
        cert,
        interner,
        ctx: LawReplayContext::strict(),
    })
}

fn run_replay_fixture(fx_res: &Result<ReplayFixture, ZirError>) -> bool {
    match fx_res {
        Ok(fx) => {
            let res = replay_law_cert(&fx.before, &fx.after, &fx.cert, &fx.interner, &fx.ctx);
            assert_eq!(res, Ok(Grade::Proved));
            black_box(res.is_ok())
        }
        Err(err) => {
            assert_eq!(err.to_string(), "");
            false
        }
    }
}

fn assert_linear_scaling(report: &ScalingReport) {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({:?} -> {:?}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    assert!(
        !report.above_preferred && report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} must observe heap allocations",
        report.name,
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes_ratio {:.2}x exceeded {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO,
        );
    }
}

#[test]
fn law_replay_pmu_linear_scaling_and_negative_control() -> Result<(), Box<dyn Error>> {
    let graph_rep = check_scaling(
        "law_replay_graph_size_1x_8x",
        200,
        3,
        try_build_graph_size_fixture,
        run_replay_fixture,
    )?;
    assert_linear_scaling(&graph_rep);

    let step_rep = check_scaling(
        "law_replay_step_count_1x_8x",
        12,
        3,
        try_build_step_count_fixture,
        run_replay_fixture,
    )?;
    assert_linear_scaling(&step_rep);

    // Explicit quadratic negative control: prove the PMU harness rejects O(n^2) regressions.
    let quad_err = check_scaling(
        "law_replay_quadratic_negative_control",
        250,
        3,
        |n| vec![1u64; n],
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        quad_err.is_err(),
        "negative control MUST fail scaling check (hard cap {HARD_LIMIT_RATIO}x), got {quad_err:?}",
    );
    Ok(())
}
