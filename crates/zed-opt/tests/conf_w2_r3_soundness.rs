//! Dedicated `#1077` optimizer + verifier replay + Cranelift JIT soundness
//! regressions for `CONF-P0-W2` Claims 6, 7, sibling Law 22, and Claim 9:
//! - Claim 6 (Law 4 `DiscardIdentityFusion`): refuses `#boundary` and atom-valued
//!   selectors; verifier rejects forged steps; JIT evaluates `{1->7, 7->7}` to `{7->7}`.
//! - Claim 7 (Law 5 `DiscardReindexCommutation`): refuses `#boundary` across key
//!   change (1-arg, 2-arg key-only, `val_fn`); verifier rejects forged steps; JIT
//!   evaluates `{1->7}.reindex(k->k+1).where(v->#boundary)` to `{2->2}`.
//! - Sibling Law 22 (`PredicatePushdown`): refuses `#boundary` over `Join3`;
//!   verifier rejects forged pushdown.
//! - Claim 9 (Fused `HighGroup`): emits nested `Map(K2, Map(K1, V))` via
//!   `MapMake`/`MapSet` (preserving original keys), passes `verify_fusion_step` +
//!   JIT parity (`live_objects() == 0`), and rejects forged `ArrayMake`/`ArrayPush`,
//!   `Map(K, Array(V))`, and `FlatMap -> HighGroup(1-arg)`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, rt_owned};
use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::{FuseConfig, LawConfig, apply_law, fuse_module};
use zed_rt::RtContext;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, BuilderKind, FuseCheckContext, FuseCheckError, FusionCert, LawReplayContext,
    RewriteStep, StepJustification, replay_law_step, validate_verify_cert, verify_fusion_step,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId,
    NodeKind, NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
    plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_map_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int))),
    ))
}
fn f_map_arr() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Array(Box::new(ZirType::Int))),
    ))
}

fn make_cert(
    interner: &Interner,
    entry: ZirCatalogEntry,
    detail: ZirWitnessDetail,
) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn eval_jit_0arg(
    module: &ZirModule,
    atoms: AtomTable,
    enable_proof_opts: bool,
) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    verify_rc_balance(module, &rc)?;
    let jit = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts,
            atoms,
        },
    )?;
    let mut ctx = RtContext::default();
    let entry = module.entry.ok_or("module missing entry")?;
    let out = jit.call_func_owned(entry, &mut ctx, &[])?;
    let formatted = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in JIT execution");
    Ok(formatted)
}

fn emit_int_map(
    b: &mut ModuleBuilder,
    rid: RegionId,
    entries: &[(i64, i64)],
) -> Result<ValueId, Box<dyn Error>> {
    let mut args = Vec::with_capacity(entries.len() * 2);
    for &(k, v) in entries {
        let (_, kv) = b.emit_const(rid, ConstVal::Int(Int::from(k)), f_int(), sp())?;
        let (_, vv) = b.emit_const(rid, ConstVal::Int(Int::from(v)), f_int(), sp())?;
        args.push(kv);
        args.push(vv);
    }
    Ok(b.emit_prim(rid, PrimOp::MapMake, &args, f_map_int(), sp())?
        .1)
}

fn emit_const_atom_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arity: usize,
    atom_sym: SymId,
    ret_ty: ZirType,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, _) = b.create_region(RegionKind::Lambda, &vec![ParamSpec::new(f_int()); arity])?;
    let (_, a) = b.emit_const(
        lr,
        ConstVal::Atom(atom_sym),
        EdgeFact::typed(ret_ty.clone()),
        sp(),
    )?;
    b.set_region_results(lr, &[a])?;
    Ok(b.emit_lambda(
        rid,
        lr,
        u32::try_from(arity)?,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int; arity],
            results: vec![ret_ty],
        }),
        sp(),
    )?
    .1)
}

fn emit_eq_const_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    target: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(lr, ConstVal::Int(Int::from(target)), f_int(), sp())?;
    let (_, eq) = b.emit_prim(lr, PrimOp::Eq, &[lp[0], c], f_bool(), sp())?;
    b.set_region_results(lr, &[eq])?;
    Ok(b.emit_lambda(
        rid,
        lr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?
    .1)
}

fn emit_add_const_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    delta: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(lr, ConstVal::Int(Int::from(delta)), f_int(), sp())?;
    let (_, sum) = b.emit_prim(lr, PrimOp::Add, &[lp[0], c], f_int(), sp())?;
    b.set_region_results(lr, &[sum])?;
    Ok(b.emit_lambda(
        rid,
        lr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?
    .1)
}

fn build_law4_boundary_module(
    interner: &mut Interner,
    atom_name: &str,
    union_with_bool: bool,
) -> Result<(ZirModule, NodeId, NodeId), Box<dyn Error>> {
    let main_sym = interner.intern("main");
    let atom_sym = interner.intern(atom_name);
    let ret_ty = if union_with_bool {
        ZirType::Union(vec![ZirType::Bool, ZirType::Atom(Some(atom_sym))])
    } else {
        ZirType::Atom(Some(atom_sym))
    };
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(main_sym, &[], true, sp())?;
    b.set_entry(fid);
    let src = emit_int_map(&mut b, rid, &[(1, 7), (7, 7)])?;
    let p_atom = emit_const_atom_lambda(&mut b, rid, 1, atom_sym, ret_ty)?;
    let (d1, m1) = b.emit_prim(rid, PrimOp::Discard, &[src, p_atom], f_map_int(), sp())?;
    let p_eq7 = emit_eq_const_lambda(&mut b, rid, 7)?;
    let (d2, m2) = b.emit_prim(rid, PrimOp::Discard, &[m1, p_eq7], f_map_int(), sp())?;
    b.set_region_results(rid, &[m2])?;
    let mut m = b.finish();
    for dn in [d1, d2] {
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    Ok((m, d1, d2))
}

#[test]
fn claim6_law4_refuses_boundary_and_atom_selectors_and_verifier_rejects_forged() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);

    for (atom_name, union_with_bool) in [("boundary", false), ("custom", false), ("boundary", true)]
    {
        let (before, d1, d2) =
            build_law4_boundary_module(&mut interner, atom_name, union_with_bool)?;
        let res = apply_law(
            &before,
            &interner,
            AlgebraLawId::DiscardIdentityFusion,
            &LawConfig::release(),
        )?;
        assert!(
            res.cert.steps.is_empty(),
            "Law 4 must refuse non-Bool `{atom_name}` selector"
        );

        let forged = RewriteStep {
            before: alpha_hash_module(&before, &interner)?,
            after: alpha_hash_module(&before, &interner)?,
            matched: vec![d1.0, d2.0],
            justification: StepJustification::law_with_sides(
                AlgebraLawId::DiscardIdentityFusion,
                Vec::new(),
            ),
        };
        assert!(
            replay_law_step(
                &before,
                &before,
                &forged,
                &interner,
                &LawReplayContext::default()
            )
            .is_err(),
            "verifier must reject forged Law 4 on `{atom_name}` selector"
        );
    }

    // Exact Claim 6 counterexample JIT execution: `{1->7, 7->7}.where(v->#boundary).where(v->v==7) == {7->7}`.
    let (before, _, _) = build_law4_boundary_module(&mut interner, "boundary", false)?;
    for proof_opts in [false, true] {
        let out = eval_jit_0arg(&before, atoms, proof_opts)?;
        assert_eq!(out, "map:{int:7=>int:7}");
    }
    Ok(())
}

fn build_law5_boundary_module(
    interner: &mut Interner,
    pred_arity: usize,
    with_val_fn: bool,
) -> Result<(ZirModule, NodeId, NodeId), Box<dyn Error>> {
    let main_sym = interner.intern("main");
    let boundary_sym = interner.intern("boundary");
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(main_sym, &[], true, sp())?;
    b.set_entry(fid);
    let src = emit_int_map(&mut b, rid, &[(1, 7)])?;
    let k_inc = emit_add_const_lambda(&mut b, rid, 1)?;
    let (rn, reidx) = if with_val_fn {
        let v_inc = emit_add_const_lambda(&mut b, rid, 10)?;
        b.emit_prim(
            rid,
            PrimOp::Reindex,
            &[src, k_inc, v_inc],
            f_map_int(),
            sp(),
        )?
    } else {
        b.emit_prim(rid, PrimOp::Reindex, &[src, k_inc], f_map_int(), sp())?
    };
    let p_bnd = emit_const_atom_lambda(
        &mut b,
        rid,
        pred_arity,
        boundary_sym,
        ZirType::Atom(Some(boundary_sym)),
    )?;
    let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[reidx, p_bnd], f_map_int(), sp())?;
    b.set_region_results(rid, &[disc])?;
    let mut m = b.finish();
    let cert = make_cert(
        interner,
        ZirCatalogEntry::StrictMonotone,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::one(),
            offset: Int::one(),
        },
    );
    m.remaps.push(NodeRemapInfo {
        node: rn,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: with_val_fn,
        },
        cert: Some(cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    m.remaps.push(NodeRemapInfo {
        node: dn,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    Ok((m, rn, dn))
}

#[test]
fn claim7_law5_refuses_boundary_across_reindex_and_verifier_rejects_forged() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);

    for (arity, with_val_fn) in [(1, false), (2, false), (1, true)] {
        let (before, rn, dn) = build_law5_boundary_module(&mut interner, arity, with_val_fn)?;
        let res = apply_law(
            &before,
            &interner,
            AlgebraLawId::DiscardReindexCommutation,
            &LawConfig::release(),
        )?;
        assert!(
            res.cert.steps.is_empty(),
            "Law 5 must refuse #boundary selector (arity={arity}, val_fn={with_val_fn})"
        );
        let forged = RewriteStep {
            before: alpha_hash_module(&before, &interner)?,
            after: alpha_hash_module(&before, &interner)?,
            matched: vec![rn.0, dn.0],
            justification: StepJustification::law_with_sides(
                AlgebraLawId::DiscardReindexCommutation,
                Vec::new(),
            ),
        };
        assert!(
            replay_law_step(
                &before,
                &before,
                &forged,
                &interner,
                &LawReplayContext::default()
            )
            .is_err(),
            "verifier must reject forged Law 5 on #boundary"
        );
    }

    // Exact Claim 7 counterexample JIT execution: `{1->7}.reindex(k->k+1).where(v->#boundary) == {2->2}`.
    let (before, _, _) = build_law5_boundary_module(&mut interner, 1, false)?;
    for proof_opts in [false, true] {
        let out = eval_jit_0arg(&before, atoms, proof_opts)?;
        assert_eq!(out, "map:{int:2=>int:2}");
    }
    Ok(())
}

fn build_law22_boundary_module(
    interner: &mut Interner,
) -> Result<(ZirModule, NodeId, NodeId), Box<dyn Error>> {
    let main_sym = interner.intern("main");
    let boundary_sym = interner.intern("boundary");
    let pair_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let f_pair = EdgeFact::typed(pair_ty.clone());
    let f_map_pair = EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(pair_ty.clone()),
    ));
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(main_sym, &[], true, sp())?;
    b.set_entry(fid);
    let lhs = emit_int_map(&mut b, rid, &[(1, 10)])?;
    let rhs = emit_int_map(&mut b, rid, &[(1, 20)])?;
    let (_, mode) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (jn, joined) = b.emit_prim(
        rid,
        PrimOp::Join3,
        &[lhs, rhs, mode],
        f_map_pair.clone(),
        sp(),
    )?;
    let (pr, _) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_pair)],
    )?;
    let f_bnd = EdgeFact::typed(ZirType::Atom(Some(boundary_sym)));
    let (_, bnd) = b.emit_const(pr, ConstVal::Atom(boundary_sym), f_bnd, sp())?;
    b.set_region_results(pr, &[bnd])?;
    let (_, plam) = b.emit_lambda(
        rid,
        pr,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, pair_ty],
            results: vec![ZirType::Atom(Some(boundary_sym))],
        }),
        sp(),
    )?;
    let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[joined, plam], f_map_pair, sp())?;
    b.set_region_results(rid, &[disc])?;
    let mut before = b.finish();
    before.remaps.push(NodeRemapInfo {
        node: dn,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    Ok((before, jn, dn))
}

#[test]
fn sibling_law22_predicate_pushdown_refuses_boundary_and_verifier_rejects_forged() -> TestRes {
    let mut interner = Interner::new();
    let (before, jn, dn) = build_law22_boundary_module(&mut interner)?;
    let res = apply_law(
        &before,
        &interner,
        AlgebraLawId::PredicatePushdown,
        &LawConfig::release(),
    )?;
    assert!(res.cert.steps.is_empty(), "Law 22 must refuse #boundary");
    assert_forged_law_err(
        &before,
        vec![jn.0, dn.0],
        AlgebraLawId::PredicatePushdown,
        &interner,
    )?;
    let n_a = NodeId(jn.0.saturating_sub(1));
    assert_forged_law_err(
        &before,
        vec![n_a.0, jn.0],
        AlgebraLawId::PortCommutationBarrier,
        &interner,
    )?;
    Ok(())
}

fn build_array_reindex_group_module(
    interner: &mut Interner,
    group_out_fact: EdgeFact,
) -> Result<(ZirModule, NodeId, NodeId), Box<dyn Error>> {
    let main_sym = interner.intern("main");
    let f_arr_int = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(main_sym, &[], true, sp())?;
    b.set_entry(fid);
    let (_, v0) = b.emit_const(rid, ConstVal::Int(Int::from(100)), f_int(), sp())?;
    let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::from(200)), f_int(), sp())?;
    let (_, src) = b.emit_prim(rid, PrimOp::ArrayMake, &[v0, v1], f_arr_int, sp())?;
    let k_inc = emit_add_const_lambda(&mut b, rid, 1)?;
    let (rn, r_out) = b.emit_prim(rid, PrimOp::Reindex, &[src, k_inc], f_map_int(), sp())?;
    let (gr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, z) = b.emit_const(gr, ConstVal::Int(Int::zero()), f_int(), sp())?;
    b.set_region_results(gr, &[z])?;
    let (_, g_lam) = b.emit_lambda(
        rid,
        gr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (gn, grp) = b.emit_prim(rid, PrimOp::Group, &[r_out, g_lam], group_out_fact, sp())?;
    b.set_region_results(rid, &[grp])?;
    let mut m = b.finish();
    let cert = make_cert(
        interner,
        ZirCatalogEntry::StrictMonotone,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::one(),
            offset: Int::one(),
        },
    );
    m.remaps.push(NodeRemapInfo {
        node: rn,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    m.remaps.push(NodeRemapInfo {
        node: gn,
        op: ZirRemapOp::Group,
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    Ok((m, rn, gn))
}

fn build_map_discard_group_module(
    interner: &mut Interner,
    group_out_fact: EdgeFact,
) -> Result<(ZirModule, NodeId, NodeId), Box<dyn Error>> {
    let main_sym = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(main_sym, &[], true, sp())?;
    b.set_entry(fid);
    let src = emit_int_map(&mut b, rid, &[(10, 100), (20, 200)])?;
    let (pr, pp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, z0) = b.emit_const(pr, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[0], z0], f_bool(), sp())?;
    b.set_region_results(pr, &[gt])?;
    let (_, p_lam) = b.emit_lambda(
        rid,
        pr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[src, p_lam], f_map_int(), sp())?;
    let (gr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, z) = b.emit_const(gr, ConstVal::Int(Int::zero()), f_int(), sp())?;
    b.set_region_results(gr, &[z])?;
    let (_, g_lam) = b.emit_lambda(
        rid,
        gr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (gn, grp) = b.emit_prim(rid, PrimOp::Group, &[disc, g_lam], group_out_fact, sp())?;
    b.set_region_results(rid, &[grp])?;
    let mut m = b.finish();
    m.remaps.push(NodeRemapInfo {
        node: dn,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    m.remaps.push(NodeRemapInfo {
        node: gn,
        op: ZirRemapOp::Group,
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    Ok((m, dn, gn))
}

#[test]
fn claim9_fused_map_discard_group_preserves_original_keys() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);

    let (before_map, _, _) = build_map_discard_group_module(&mut interner, f_map_map())?;
    let fused_map = fuse_module(&before_map, &interner, &FuseConfig::release())?;
    validate_module(&fused_map.module)?;
    validate_verify_cert(&fused_map.cert)?;
    assert_eq!(fused_map.stats.fusions_applied, 1);
    assert_eq!(fused_map.plans[0].builder, BuilderKind::GroupMerger);
    assert!(!fused_map.module.nodes.as_slice().iter().any(|n| {
        matches!(
            n.kind,
            NodeKind::Prim(PrimOp::ArrayMake | PrimOp::ArrayPush)
        )
    }));
    let rep_map = verify_fusion_step(
        &before_map,
        &fused_map.module,
        &fused_map.cert.steps[0],
        &interner,
        &FuseCheckContext::default(),
    )?;
    assert_eq!(rep_map.builder, BuilderKind::GroupMerger);
    let expected_map = "map:{int:0=>map:{int:10=>int:100,int:20=>int:200}}";
    for proof_opts in [false, true] {
        assert_eq!(eval_jit_0arg(&before_map, atoms, proof_opts)?, expected_map);
        assert_eq!(
            eval_jit_0arg(&fused_map.module, atoms, proof_opts)?,
            expected_map
        );
    }
    Ok(())
}

#[test]
fn claim9_fused_array_reindex_group_and_forged_array_bucket_rejection() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);

    // 1. Valid `[100, 200] -> Reindex(k -> k + 1) -> Group(v -> 0)` fuses to `GroupMerger`
    //    and preserves reindexed keys `{0 -> {1 -> 100, 2 -> 200}}`!
    let (before_arr, _, _) = build_array_reindex_group_module(&mut interner, f_map_map())?;
    let fused_arr = fuse_module(&before_arr, &interner, &FuseConfig::release())?;
    validate_module(&fused_arr.module)?;
    validate_verify_cert(&fused_arr.cert)?;
    assert_eq!(fused_arr.stats.fusions_applied, 1);
    assert_eq!(fused_arr.plans[0].builder, BuilderKind::GroupMerger);
    let rep_arr = verify_fusion_step(
        &before_arr,
        &fused_arr.module,
        &fused_arr.cert.steps[0],
        &interner,
        &FuseCheckContext::default(),
    )?;
    assert_eq!(rep_arr.builder, BuilderKind::GroupMerger);
    let expected_arr = "map:{int:0=>map:{int:1=>int:100,int:2=>int:200}}";
    for proof_opts in [false, true] {
        assert_eq!(eval_jit_0arg(&before_arr, atoms, proof_opts)?, expected_arr);
        assert_eq!(
            eval_jit_0arg(&fused_arr.module, atoms, proof_opts)?,
            expected_arr
        );
    }

    // 2. Negative control: `PrimOp::Group` wrongly typed `Map(Int, Array(Int))` is refused by
    //    optimizer AND rejected by `verify_fusion_step` with `ReplayMismatch`!
    let (bad_arr_group, rn, gn) = build_array_reindex_group_module(&mut interner, f_map_arr())?;
    let refused = fuse_module(&bad_arr_group, &interner, &FuseConfig::release())?;
    assert_eq!(
        refused.stats.fusions_applied, 0,
        "Group with Array bucket type must not fuse"
    );
    let mut forged_after = fused_arr.module.clone();
    for fact in &mut forged_after.edge_facts {
        if matches!(fact.ty, ZirType::Map(_, ref v) if matches!(v.as_ref(), ZirType::Map(_, _))) {
            fact.ty = f_map_arr().ty;
        }
    }
    let fused_id = fused_arr.plans[0]
        .final_fused
        .unwrap_or(fused_arr.plans[0].fused);
    let forged_step = RewriteStep {
        before: alpha_hash_module(&bad_arr_group, &interner)?,
        after: alpha_hash_module(&forged_after, &interner)?,
        matched: vec![rn.0, gn.0],
        justification: StepJustification::Fusion(FusionCert {
            builder: BuilderKind::GroupMerger,
            producers: vec![rn.0],
            consumers: vec![gn.0],
            fused: fused_id.0,
        }),
    };
    let err = verify_fusion_step(
        &bad_arr_group,
        &forged_after,
        &forged_step,
        &interner,
        &FuseCheckContext::default(),
    )
    .err()
    .ok_or("expected verifier rejection for Map(Int, Array(Int)) Group")?;
    assert!(
        matches!(err, FuseCheckError::ReplayMismatch { .. }),
        "expected ReplayMismatch, got {err:?}"
    );
    Ok(())
}

#[test]
fn claim6_law4_positive_bool_fusion_replay() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let main_sym = interner.intern("main");

    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(main_sym, &[], true, sp())?;
    b.set_entry(fid);
    let src = emit_int_map(&mut b, rid, &[(1, 7), (7, 7)])?;
    let p1 = emit_eq_const_lambda(&mut b, rid, 7)?;
    let p2 = emit_eq_const_lambda(&mut b, rid, 7)?;
    let (d1, m1) = b.emit_prim(rid, PrimOp::Discard, &[src, p1], f_map_int(), sp())?;
    let (d2, m2) = b.emit_prim(rid, PrimOp::Discard, &[m1, p2], f_map_int(), sp())?;
    let (d_unmatched, _) = b.emit_prim(rid, PrimOp::Discard, &[src, p1], f_map_int(), sp())?;
    b.set_region_results(rid, &[m2])?;
    let mut before = b.finish();
    for dn in [d1, d2, d_unmatched] {
        push_discard_remap(&mut before, dn);
    }
    let res = apply_law(
        &before,
        &interner,
        AlgebraLawId::DiscardIdentityFusion,
        &LawConfig::release(),
    )?;
    assert_eq!(res.cert.steps.len(), 1);
    replay_law_step(
        &before,
        &res.module,
        &res.cert.steps[0],
        &interner,
        &LawReplayContext::default(),
    )?;
    assert_eq!(
        eval_jit_0arg(&before, atoms, true)?,
        eval_jit_0arg(&res.module, atoms, true)?
    );
    Ok(())
}

#[test]
fn claim7_law5_positive_bool_commutation_multiuse_replay() -> TestRes {
    let mut interner = Interner::new();
    let main_sym = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(main_sym, &[ParamSpec::new(f_map_int())], true, sp())?;
    b.set_entry(fid);
    let k_inc = emit_add_const_lambda(&mut b, rid, 1)?;
    let (rn, reidx) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], k_inc], f_map_int(), sp())?;
    let p_eq = emit_eq_const_lambda(&mut b, rid, 7)?;
    let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[reidx, p_eq], f_map_int(), sp())?;
    let (d_extra, _) = b.emit_prim(rid, PrimOp::Discard, &[ps[0], p_eq], f_map_int(), sp())?;
    b.set_region_results(rid, &[disc, reidx])?;
    let mut before = b.finish();
    let cert = make_cert(
        &interner,
        ZirCatalogEntry::StrictMonotone,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::one(),
            offset: Int::one(),
        },
    );
    before.remaps.push(NodeRemapInfo {
        node: rn,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    push_discard_remap(&mut before, dn);
    push_discard_remap(&mut before, d_extra);
    let res = apply_law(
        &before,
        &interner,
        AlgebraLawId::DiscardReindexCommutation,
        &LawConfig::release(),
    )?;
    assert_eq!(res.cert.steps.len(), 1);
    replay_law_step(
        &before,
        &res.module,
        &res.cert.steps[0],
        &interner,
        &LawReplayContext::default(),
    )?;
    assert_forged_law_err(
        &before,
        vec![d_extra.0],
        AlgebraLawId::DiscardReindexCommutation,
        &interner,
    )?;
    let mut no_reidx_remap = before.clone();
    no_reidx_remap.remaps.retain(|r| r.node != rn);
    assert_forged_law_err(
        &no_reidx_remap,
        vec![rn.0, dn.0],
        AlgebraLawId::DiscardReindexCommutation,
        &interner,
    )?;
    Ok(())
}

#[test]
fn law22_positive_bool_pushdown_left_semi_replay() -> TestRes {
    let mut interner = Interner::new();
    let main_sym = interner.intern("main");
    let mut b1 = ModuleBuilder::new();
    let (fid1, rid1, ps1) = b1.begin_function(
        main_sym,
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b1.set_entry(fid1);
    let (_, mode_semi) = b1.emit_const(rid1, ConstVal::Int(Int::from(4 | 2048)), f_int(), sp())?;
    let (_, j1) = b1.emit_prim(
        rid1,
        PrimOp::Join3,
        &[ps1[0], ps1[1], mode_semi],
        f_map_int(),
        sp(),
    )?;
    let p_eq = emit_eq_const_lambda(&mut b1, rid1, 7)?;
    let (d1, out1) = b1.emit_prim(rid1, PrimOp::Discard, &[j1, p_eq], f_map_int(), sp())?;
    let (d_extra, _) = b1.emit_prim(rid1, PrimOp::Discard, &[ps1[0], p_eq], f_map_int(), sp())?;
    b1.set_region_results(rid1, &[out1, j1])?;
    let mut semi_before = b1.finish();
    push_discard_remap(&mut semi_before, d1);
    push_discard_remap(&mut semi_before, d_extra);
    let semi_res = apply_law(
        &semi_before,
        &interner,
        AlgebraLawId::PredicatePushdown,
        &LawConfig::release(),
    )?;
    assert_eq!(semi_res.cert.steps.len(), 1);
    replay_law_step(
        &semi_before,
        &semi_res.module,
        &semi_res.cert.steps[0],
        &interner,
        &LawReplayContext::default(),
    )?;
    assert_forged_law_err(
        &semi_before,
        vec![d_extra.0],
        AlgebraLawId::PredicatePushdown,
        &interner,
    )?;
    let mut no_remap = semi_before.clone();
    no_remap.remaps.clear();
    assert_forged_law_err(
        &no_remap,
        vec![d1.0],
        AlgebraLawId::PredicatePushdown,
        &interner,
    )?;
    Ok(())
}

fn push_discard_remap(m: &mut ZirModule, node: NodeId) {
    m.remaps.push(NodeRemapInfo {
        node,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
}

fn assert_forged_law_err(
    module: &ZirModule,
    matched: Vec<u32>,
    law: AlgebraLawId,
    interner: &Interner,
) -> TestRes {
    let h = alpha_hash_module(module, interner)?;
    let step = RewriteStep {
        before: h,
        after: h,
        matched,
        justification: StepJustification::law_with_sides(law, Vec::new()),
    };
    assert!(
        replay_law_step(
            module,
            module,
            &step,
            interner,
            &LawReplayContext::default()
        )
        .is_err(),
        "verifier must reject forged {law:?}"
    );
    Ok(())
}

#[test]
fn law22_positive_bool_pushdown_capturing_unique_replay() -> TestRes {
    let mut interner = Interner::new();
    let main_sym = interner.intern("main");
    let mut f_arr_u = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    f_arr_u.alias = AliasClass::Unique;
    let f_set = EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)));
    let mut f_cap_u = f_int();
    f_cap_u.alias = AliasClass::Unique;
    let pair_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Unit]);
    let f_pair = EdgeFact::typed(pair_ty.clone());
    let f_map_pair = EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(pair_ty.clone()),
    ));
    let mut b2 = ModuleBuilder::new();
    let params = [
        ParamSpec::new(f_arr_u),
        ParamSpec::new(f_set),
        ParamSpec::new(f_cap_u.clone()),
    ];
    let (fid2, rid2, ps2) = b2.begin_function(main_sym, &params, true, sp())?;
    b2.set_entry(fid2);
    let (_, mode_in) = b2.emit_const(rid2, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, j2) = b2.emit_prim(
        rid2,
        PrimOp::Join3,
        &[ps2[0], ps2[1], mode_in],
        f_map_pair.clone(),
        sp(),
    )?;
    let lam_params = [
        ParamSpec::new(f_int()),
        ParamSpec::new(f_pair),
        ParamSpec::new(f_cap_u),
    ];
    let (pr, pp) = b2.create_region(RegionKind::Lambda, &lam_params)?;
    let (_, eq_cap) = b2.emit_prim(pr, PrimOp::Eq, &[pp[0], pp[2]], f_bool(), sp())?;
    b2.set_region_results(pr, &[eq_cap])?;
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int, pair_ty],
        results: vec![ZirType::Bool],
    });
    let (_, plam) = b2.emit_lambda(rid2, pr, 2, 1, &[ps2[2]], fn_ty, sp())?;
    let (d2, out2) = b2.emit_prim(rid2, PrimOp::Discard, &[j2, plam], f_map_pair, sp())?;
    b2.set_region_results(rid2, &[out2])?;
    let mut cap_before = b2.finish();
    push_discard_remap(&mut cap_before, d2);
    let cap_res = apply_law(
        &cap_before,
        &interner,
        AlgebraLawId::PredicatePushdown,
        &LawConfig::release(),
    )?;
    assert_eq!(cap_res.cert.steps.len(), 1);
    replay_law_step(
        &cap_before,
        &cap_res.module,
        &cap_res.cert.steps[0],
        &interner,
        &LawReplayContext::default(),
    )?;
    Ok(())
}
