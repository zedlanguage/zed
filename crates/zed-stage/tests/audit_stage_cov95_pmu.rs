//! Coverage closure, soundness verification, and Core-0 Hardware-PMU `1x -> 8x`
//! linear scaling audit for `mix/prim_fold.rs` and `MixEngine` remap indexing.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_stage::bta::BtaSeeds;
use zed_stage::mix::{MixConfig, MixError, mix_module};
use zed_stage::{MixResidualCache, StageError, StageLimits};
use zed_zir::{
    ConstId, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, LineageTransform, ModuleBuilder,
    NodeKind, NodeRemapInfo, ParamSpec, PrimOp, RegionKind, ValueId, ZirError, ZirModule,
    ZirRemapOp, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res = Result<(), Box<dyn Error>>;

fn build_or_rhs_true_module(
    interner: &mut Interner,
    cryptosafe: bool,
) -> Result<(ZirModule, ValueId), ZirError> {
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut mb = ModuleBuilder::new();
    let (rid, params) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec {
            name: None,
            fact: bool_f.clone(),
        }],
    )?;
    let (_, c_true) = mb.emit_const(rid, ConstVal::Bool(true), bool_f.clone(), sp)?;
    let (_, res) = mb.emit_prim(rid, PrimOp::Or, &[params[0], c_true], bool_f, sp)?;
    mb.set_region_results(rid, &[res])?;
    let fid = mb.add_function(interner.intern("or_rhs_true"), rid, false, sp)?;
    if cryptosafe {
        mb.record_cryptosafe(fid);
    }
    Ok((mb.finish(), params[0]))
}

fn build_remap_chain_module(interner: &mut Interner, count: usize) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut mb = ModuleBuilder::new();
    let (rid, params) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec {
            name: None,
            fact: arr_f.clone(),
        }],
    )?;
    let (_, key_val) = mb.emit_const(rid, ConstVal::Int(Int::from(0)), int_f, sp)?;
    let mut cur = params[0];
    for i in 0..count {
        let (op, remap_op) = if i % 2 == 0 {
            (PrimOp::Discard, ZirRemapOp::Discard { top_down: false })
        } else {
            (PrimOp::Group, ZirRemapOp::Group)
        };
        let (nid, next) = mb.emit_prim(rid, op, &[cur, key_val], arr_f.clone(), sp)?;
        mb.attach_remap(NodeRemapInfo {
            node: nid,
            op: remap_op,
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        })?;
        cur = next;
    }
    mb.set_region_results(rid, &[cur])?;
    let _ = mb.add_function(interner.intern("remap_chain"), rid, false, sp)?;
    Ok(mb.finish())
}

#[test]
fn prim_fold_or_rhs_true_and_secret_isolation() -> Res {
    let mut interner = Interner::new();
    let (normal, _) = build_or_rhs_true_module(&mut interner, false)?;
    let (crypto, secret_param) = build_or_rhs_true_module(&mut interner, true)?;

    let mut cache_n = MixResidualCache::new(1 << 20);
    let out_n = mix_module(
        &normal,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache_n,
    )?;
    assert!(
        out_n.stats.folded_values >= 1,
        "public x || true must fold when non-secret"
    );
    let rm_n = &out_n.residual.residual_module;
    let body_n = rm_n.funcs.get(FuncId(0)).expect("fn").body;
    let has_or_n = rm_n
        .regions
        .get(body_n)
        .expect("reg")
        .nodes
        .iter()
        .filter_map(|&nid| rm_n.nodes.get(nid))
        .any(|n| matches!(n.kind, NodeKind::Prim(PrimOp::Or)));
    assert!(!has_or_n, "folded x || true must eliminate PrimOp::Or");

    let mut secret_seeds = BtaSeeds::default();
    secret_seeds.secret_values.insert(secret_param);
    secret_seeds.cryptosafe_funcs.insert(FuncId(0));
    let mut cache_c = MixResidualCache::new(1 << 20);
    let out_c = mix_module(
        &crypto,
        &secret_seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache_c,
    )?;
    let rm_c = &out_c.residual.residual_module;
    let body_c = rm_c.funcs.get(FuncId(0)).expect("fn").body;
    let has_or_c = rm_c
        .regions
        .get(body_c)
        .expect("reg")
        .nodes
        .iter()
        .filter_map(|&nid| rm_c.nodes.get(nid))
        .any(|n| matches!(n.kind, NodeKind::Prim(PrimOp::Or)));
    assert!(has_or_c, "#secret / @cryptosafe must preserve x || true");
    Ok(())
}

#[test]
fn prim_fold_remaps_preserve_and_rebind_node_ids() -> Res {
    let mut interner = Interner::new();
    let module = build_remap_chain_module(&mut interner, 4)?;
    let mut cache = MixResidualCache::new(1 << 20);
    let out = mix_module(
        &module,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    let rm = &out.residual.residual_module;
    assert_eq!(rm.remaps.len(), 4);
    for info in &rm.remaps {
        let nd = rm.nodes.get(info.node).expect("remapped node");
        assert!(matches!(
            nd.kind,
            NodeKind::Prim(PrimOp::Discard | PrimOp::Group)
        ));
    }
    Ok(())
}

#[test]
fn prim_fold_const_out_of_bounds_fails_closed() -> Res {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let (cnid, cv) = mb.emit_const(rid, ConstVal::Bool(false), int_f, sp)?;
    mb.set_region_results(rid, &[cv])?;
    let _ = mb.add_function(interner.intern("bad_const"), rid, false, sp)?;
    let mut module = mb.finish();
    // Corrupt ConstId out of bounds to verify fail-closed ZirError latching.
    if let Some(nd) = module.nodes.get_mut(cnid) {
        nd.kind = NodeKind::Const(ConstId(999));
    }
    let mut cache = MixResidualCache::new(1 << 20);
    let err = match mix_module(
        &module,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    ) {
        Ok(_) => return Err("corrupt ConstId must fail closed".into()),
        Err(e) => e,
    };
    assert!(
        matches!(
            err,
            MixError::Stage(StageError::InvalidZir(ZirError::ConstOutOfBounds {
                constant: ConstId(999),
                ..
            }))
        ),
        "unexpected error: {err:?}"
    );
    Ok(())
}

#[test]
fn prim_fold_remap_scaling_linear_1x_to_8x_pmu_and_negative_control() -> Res {
    let rep = check_scaling(
        "stage_mix_remap_chain_linear",
        64,
        3,
        |n| {
            let mut interner = Interner::new();
            build_remap_chain_module(&mut interner, n).expect("remap module")
        },
        |module| {
            let mut interner = Interner::new();
            let _ = interner.intern("remap_chain");
            let mut cache = MixResidualCache::new(64 << 20);
            let cfg = MixConfig {
                limits: StageLimits {
                    work_limit: 10_000_000,
                    mem_limit_bytes: 64 << 20,
                },
                ..MixConfig::default()
            };
            let out = mix_module(module, &BtaSeeds::default(), &mut interner, cfg, &mut cache)
                .expect("mix remap chain");
            black_box(out.residual.residual_module.remaps.len());
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;

    // Negative control: deliberate O(n^2) linear scan over remap table must fail check_scaling.
    let neg_quad = check_scaling(
        "stage_mix_remap_neg_quadratic",
        96,
        2,
        |n| (0..n as u32).collect::<Vec<u32>>(),
        |ids| {
            let mut hits = 0usize;
            for &target in ids {
                if ids.contains(&target) {
                    hits += 1;
                }
            }
            black_box(hits);
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic remap scan must fail closed: {neg_quad:?}"
    );
    assert!(matches!(
        rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
