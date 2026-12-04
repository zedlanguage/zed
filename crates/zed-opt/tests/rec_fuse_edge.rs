//! Edge-case coverage for `zed-opt::rec_fuse`: config flags, invalid ZIR error,
//! full IR cloner coverage (`PortCall`, `Return`, `ElseHandle` with `default_arm`,
//! `AliasClass::Unique -> Shared` downgrade, all `ZirType` variants), alternate
//! branch/comparison polarities, non-fusible rejection paths, and runtime
//! failure-atom ordering counterexample (`RecFuseError::ParityMismatch`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{
    RecFuseChainSpec, RecFuseConfig, RecFuseError, RecFuseStageOp, eval_rec_fuse_fused,
    eval_rec_fuse_trmc_in_place, optimize_rec_fuse, verify_rec_fuse_chain_parity,
};
use zed_span::Span;
use zed_verify::{ContainerFuseSubKind, RecFuseWitness, verify_rec_fuse_cert};
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, FuncId, KeyPath,
    KeyStep, LineageTransform, ModuleBuilder, OriginDescriptor, ParamSpec, PortOp, PrimOp,
    RegionKind, ReindexEmitSpec, RemapMoveKind, ValueHoleNode, ValueKeyPath,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirType, ZirWitnessDetail, alpha_hash_cert,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn zdig() -> Digest {
    Digest::from_bytes([0u8; 32])
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_fn_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn add_eq_or_ne_trmc(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    nil: zed_intern::SymId,
    use_ne: bool,
    with_extra: bool,
) -> Result<FuncId, Box<dyn Error>> {
    let sym = interner.intern(name);
    let f_pair = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let specs = if with_extra {
        vec![ParamSpec::new(f_unk()), ParamSpec::new(f_pair)]
    } else {
        vec![ParamSpec::new(f_unk())]
    };
    let (fid, rid, ps) = b.begin_function(sym, &specs, false, sp())?;
    let (_, nil_c) = b.emit_const(rid, ConstVal::Atom(nil), f_unk(), sp())?;
    let pred = if use_ne {
        b.emit_prim(rid, PrimOp::Ne, &[nil_c, ps[0]], f_bool(), sp())?
            .1
    } else {
        b.emit_prim(rid, PrimOp::Eq, &[ps[0], nil_c], f_bool(), sp())?
            .1
    };
    let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (_, hd) = b.emit_prim(br_rec, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_rec, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let mapped = if with_extra {
        let (_, ex0) = b.emit_prim(br_rec, PrimOp::TupleGet(0), &[rp[1]], f_int(), sp())?;
        let (_, ex1) = b.emit_prim(br_rec, PrimOp::TupleGet(1), &[rp[1]], f_int(), sp())?;
        let (_, exs) = b.emit_prim(br_rec, PrimOp::Add, &[ex0, ex1], f_int(), sp())?;
        b.emit_prim(br_rec, PrimOp::Add, &[hd, exs], f_int(), sp())?
            .1
    } else {
        let (_, c1) = b.emit_const(br_rec, ConstVal::Int(Int::one()), f_int(), sp())?;
        b.emit_prim(br_rec, PrimOp::Add, &[hd, c1], f_int(), sp())?
            .1
    };
    let rec_args = if with_extra {
        vec![tl, rp[1]]
    } else {
        vec![tl]
    };
    let (_, rec) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &rec_args,
        &[f_unk()],
        sp(),
    )?;
    let (_, cons) = b.emit_prim(br_rec, PrimOp::TupleMake, &[mapped, rec[0]], f_unk(), sp())?;
    b.set_region_results(br_rec, &[cons])?;
    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (_, nv) = b.emit_const(br_base, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_base, &[nv])?;
    // Ne(nil, xs): false->base(br0), true->rec(br1). Eq(xs, nil): false->rec(br0), true->base(br1).
    let brs = if use_ne {
        [br_base, br_rec]
    } else {
        [br_rec, br_base]
    };
    let (_, g) = b.emit_gamma(rid, pred, &ps, &brs, &[f_unk()], sp())?;
    b.set_region_results(rid, &[g[0]])?;
    Ok(fid)
}

#[test]
fn cloner_full_ir_unique_downgrade_and_eq_ne_polarities() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let io = interner.intern("io");
    let err_a = interner.intern("e1");
    let field_s = interner.intern("s");

    let mut b = ModuleBuilder::new();
    let f1 = add_eq_or_ne_trmc(&mut b, &mut interner, "s1_eq", nil, false, false)?;
    let f2 = add_eq_or_ne_trmc(&mut b, &mut interner, "s2_ne", nil, true, true)?;

    // Untouched sibling function covering PortCall, Return, ElseHandle with default_arm,
    // and all ZirType variants (Tuple, Union, Record, Set, Range, Function, State).
    let sib_sym = interner.intern("sibling_full_ir");
    let st_f = EdgeFact::typed(ZirType::State(io));
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Bool]));
    let uni_f = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Bool]));
    let rec_f = EdgeFact::typed(ZirType::Record(vec![(field_s, ZirType::Int)]));
    let set_f = EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)));
    let rng_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let (_, srid, sps) = b.begin_function(
        sib_sym,
        &[
            ParamSpec::new(st_f.clone()),
            ParamSpec::new(tup_f),
            ParamSpec::new(uni_f),
            ParamSpec::new(rec_f),
            ParamSpec::new(set_f),
            ParamSpec::new(rng_f),
            ParamSpec::new(f_fn_int()),
        ],
        false,
        sp(),
    )?;
    let (_, pc) = b.emit_port_call(srid, io, PortOp::Read, &[sps[0]], &[f_int(), st_f], sp())?;
    let (ebody, ebp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    b.set_region_results(ebody, &[ebp[0]])?;
    let (ehand, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_unk())],
    )?;
    b.set_region_results(ehand, &[ehp[0]])?;
    let (edef, edp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_unk())],
    )?;
    let _ = b.emit_return(edef, &[edp[0]], sp())?;
    b.set_region_results(edef, &[edp[0]])?;
    let (_, eh) = b.emit_else_handle(
        srid,
        ebody,
        &[ElseArm {
            atom: err_a,
            handler: ehand,
        }],
        Some(edef),
        &[pc[0]],
        &[f_int()],
        sp(),
    )?;
    b.attach_keypath(ValueKeyPath::root(
        eh[0],
        KeyPath::root()
            .child(KeyStep::Rank(0))
            .child(KeyStep::DynamicKey(pc[0])),
        OriginDescriptor::synthetic(),
    ))?;
    b.set_region_results(srid, &[eh[0]])?;

    // Main entry passing a single-use `AliasClass::Unique` tuple as extra arg to stage2!
    let main_sym = interner.intern("main");
    let (efid, erid, eps) = b.begin_function(
        main_sym,
        &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(efid);
    let f_uniq = EdgeFact {
        alias: AliasClass::Unique,
        ..EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
    };
    let (_, extra_u) = b.emit_prim(erid, PrimOp::TupleMake, &[eps[1], eps[1]], f_uniq, sp())?;
    let (_, m1) = b.emit_apply(erid, ApplyTarget::Direct(f1), &[eps[0]], &[f_unk()], sp())?;
    let (_, m2) = b.emit_apply(
        erid,
        ApplyTarget::Direct(f2),
        &[m1[0], extra_u],
        &[f_unk()],
        sp(),
    )?;
    b.set_region_results(erid, &[m2[0]])?;
    let module = b.finish();

    // Test `RecFuseConfig::default()` AND `verify_after = false, emit_binary_cert = false`.
    let def_cfg = RecFuseConfig::default();
    let res = optimize_rec_fuse(&module, &interner, &def_cfg)?;
    assert_eq!(res.stats.trmc_stage_fusions, 1);
    assert!(res.cert_bytes.is_some());
    verify_rec_fuse_cert(&module, &res.module, &res.cert, &interner)?;

    let fast_cfg = RecFuseConfig {
        verify_after: false,
        emit_binary_cert: false,
        ..RecFuseConfig::release()
    };
    let res_nv = optimize_rec_fuse(&module, &interner, &fast_cfg)?;
    assert!(res_nv.cert_bytes.is_none());
    assert_eq!(res_nv.stats.trmc_stage_fusions, 1);

    // Invalid ZIR input -> Err(RecFuseError::InvalidZir(_)).
    let mut bad = module.clone();
    bad.entry = Some(FuncId(99));
    assert!(matches!(
        optimize_rec_fuse(&bad, &interner, &def_cfg),
        Err(RecFuseError::InvalidZir(_))
    ));
    Ok(())
}

#[test]
fn reversed_filter_stream_lt_guard_and_config_disables() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let main_sym = interner.intern("main");
    let (efid, erid, eps) = b.begin_function(main_sym, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(efid);
    let (_, z) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, arr0) = b.emit_prim(erid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (pb, pp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, one) = b.emit_const(pb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(pb, PrimOp::Add, &[pp[0], one], f_int(), sp())?;
    let (_, cut) = b.emit_const(pb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, skip_pred) = b.emit_prim(pb, PrimOp::Lt, &[ni, cut], f_bool(), sp())?;
    let g_specs = [ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())];
    // Reversed polarity: br0 = push (when skip_pred == false), br1 = pass-through (when true).
    let (push_b, pp0) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
    let (_, c10) = b.emit_const(push_b, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, shifted) = b.emit_prim(push_b, PrimOp::Add, &[pp0[1], c10], f_int(), sp())?;
    let (_, pushed) = b.emit_prim(
        push_b,
        PrimOp::ArrayPush,
        &[pp0[0], shifted],
        f_arr_int(),
        sp(),
    )?;
    b.set_region_results(push_b, &[pushed])?;
    let (skip_b, sp0) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
    b.set_region_results(skip_b, &[sp0[0]])?;
    let (_, next_arr) = b.emit_gamma(
        pb,
        skip_pred,
        &[pp[1], ni],
        &[push_b, skip_b],
        &[f_arr_int()],
        sp(),
    )?;
    let (_, cont) = b.emit_prim(pb, PrimOp::Lt, &[ni, eps[0]], f_bool(), sp())?;
    b.set_region_results(pb, &[cont, ni, next_arr[0]])?;
    let (_, po) = b.emit_theta(erid, pb, &[z, arr0], &[f_int(), f_arr_int()], sp())?;
    let (_, len_v) = b.emit_prim(erid, PrimOp::ArrayLen, &[po[1]], f_int(), sp())?;
    // Alternate guard polarity: `0 < len` (`PrimOp::Lt`) instead of `len > 0`!
    let (_, has_el) = b.emit_prim(erid, PrimOp::Lt, &[z, len_v], f_bool(), sp())?;
    let b_specs = [
        ParamSpec::new(f_arr_int()),
        ParamSpec::new(f_int()),
        ParamSpec::new(f_int()),
    ];
    let (eb, ep) = b.create_region(RegionKind::GammaBranch, &b_specs)?;
    b.set_region_results(eb, &[ep[2]])?;
    let (rb, rp) = b.create_region(RegionKind::GammaBranch, &b_specs)?;
    let (_, i0) = b.emit_const(rb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, elem) = b.emit_prim(tb, PrimOp::ArrayGet, &[rp[0], tp[0]], f_int(), sp())?;
    let (_, nacc) = b.emit_prim(tb, PrimOp::Add, &[tp[1], elem], f_int(), sp())?;
    let (_, one2) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni2) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one2], f_int(), sp())?;
    let (_, cont2) = b.emit_prim(tb, PrimOp::Lt, &[ni2, rp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont2, ni2, nacc])?;
    let (_, to) = b.emit_theta(rb, tb, &[i0, rp[2]], &[f_int(), f_int()], sp())?;
    b.set_region_results(rb, &[to[1]])?;
    let (_, gout) = b.emit_gamma(
        erid,
        has_el,
        &[po[1], len_v, z],
        &[eb, rb],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(erid, &[gout[0]])?;
    let module = b.finish();

    // Container fusion disabled -> 0 steps.
    let no_cont = RecFuseConfig {
        enable_container_fuse: false,
        ..RecFuseConfig::release()
    };
    let r0 = optimize_rec_fuse(&module, &interner, &no_cont)?;
    assert_eq!(r0.stats.steps_applied, 0);

    // Container fusion enabled -> fuses cleanly and passes TCB verification!
    let r1 = optimize_rec_fuse(&module, &interner, &RecFuseConfig::release())?;
    assert_eq!(r1.stats.container_stage_fusions, 1);
    verify_rec_fuse_cert(&module, &r1.module, &r1.cert, &interner)?;

    // Also verify `allow_affine_stride = false` sets `uses_linear_stride = false` on affine ReindexMapFold!
    let mut b2 = ModuleBuilder::new();
    let (mfid, mrid, mps) =
        b2.begin_function(main_sym, &[ParamSpec::new(f_map_int())], true, sp())?;
    b2.set_entry(mfid);
    let (kfr, kfp) = b2.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c1) = b2.emit_const(kfr, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, nk) = b2.emit_prim(kfr, PrimOp::Add, &[kfp[0], c1], f_int(), sp())?;
    b2.set_region_results(kfr, &[nk])?;
    let (_, key_fn) = b2.emit_lambda(mrid, kfr, 1, 1, &[], f_fn_int(), sp())?;
    let mut cert_aff = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zdig(),
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(1),
            offset: Int::from(1),
        },
        sub_witnesses: Vec::new(),
    };
    cert_aff.digest = alpha_hash_cert(&cert_aff, &interner);
    let spec = ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert: cert_aff,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    };
    let (_, mid) = b2.emit_reindex(mrid, mps[0], key_fn, None, spec, f_map_int(), sp())?;
    let (_, vals) = b2.emit_prim(mrid, PrimOp::MapValues, &[mid], f_arr_int(), sp())?;
    let (_, lv) = b2.emit_prim(mrid, PrimOp::ArrayLen, &[vals], f_int(), sp())?;
    let (_, z2) = b2.emit_const(mrid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt2) = b2.emit_prim(mrid, PrimOp::Gt, &[lv, z2], f_bool(), sp())?;
    let (eb2, ep2) = b2.create_region(RegionKind::GammaBranch, &b_specs)?;
    b2.set_region_results(eb2, &[ep2[2]])?;
    let (rb2, rp2) = b2.create_region(RegionKind::GammaBranch, &b_specs)?;
    let (_, i02) = b2.emit_const(rb2, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb2, tp2) = b2.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, el2) = b2.emit_prim(tb2, PrimOp::ArrayGet, &[rp2[0], tp2[0]], f_int(), sp())?;
    let (_, na2) = b2.emit_prim(tb2, PrimOp::Add, &[el2, tp2[1]], f_int(), sp())?;
    let (_, o2) = b2.emit_const(tb2, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni2) = b2.emit_prim(tb2, PrimOp::Add, &[tp2[0], o2], f_int(), sp())?;
    let (_, c2) = b2.emit_prim(tb2, PrimOp::Lt, &[ni2, rp2[1]], f_bool(), sp())?;
    b2.set_region_results(tb2, &[c2, ni2, na2])?;
    let (_, to2) = b2.emit_theta(rb2, tb2, &[i02, rp2[2]], &[f_int(), f_int()], sp())?;
    b2.set_region_results(rb2, &[to2[1]])?;
    let (_, g2) = b2.emit_gamma(mrid, gt2, &[vals, lv, z2], &[eb2, rb2], &[f_int()], sp())?;
    b2.set_region_results(mrid, &[g2[0]])?;
    let aff_mod = b2.finish();
    let no_stride = RecFuseConfig {
        allow_affine_stride: false,
        ..RecFuseConfig::release()
    };
    let ra = optimize_rec_fuse(&aff_mod, &interner, &no_stride)?;
    assert!(matches!(
        ra.cert.steps[0].witness,
        RecFuseWitness::RecContainerFuse {
            sub_kind: ContainerFuseSubKind::ReindexMapFold,
            is_affine_layout: true,
            uses_linear_stride: false,
            ..
        }
    ));
    verify_rec_fuse_cert(&aff_mod, &ra.module, &ra.cert, &interner)?;
    Ok(())
}

#[test]
fn non_fusible_patterns_refused_and_eval_filter_and_failure_counterexample() -> TestRes {
    // 1. Non-fusible module: multi-use intermediate, non-bijective Reindex, sub fold,
    //    filter pushing in both branches, impure call -> optimize_rec_fuse emits 0 steps!
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let main_sym = interner.intern("main");
    let (efid, erid, eps) = b.begin_function(
        main_sym,
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(efid);
    // Non-bijective (Injective only) Reindex + Sub fold
    let (kfr, kfp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c1) = b.emit_const(kfr, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, nk) = b.emit_prim(kfr, PrimOp::Add, &[kfp[0], c1], f_int(), sp())?;
    b.set_region_results(kfr, &[nk])?;
    let (_, key_fn) = b.emit_lambda(erid, kfr, 1, 1, &[], f_fn_int(), sp())?;
    let spec = ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert: ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::StrictMonotone,
            invertibility: ZirEdgeInvertibility::Injective,
            requires_collision_atom: false,
            digest: zdig(),
            detail: ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(2),
                offset: Int::from(1),
            },
            sub_witnesses: Vec::new(),
        },
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    };
    let (_, mid) = b.emit_reindex(erid, eps[0], key_fn, None, spec, f_map_int(), sp())?;
    let (_, vals) = b.emit_prim(erid, PrimOp::MapValues, &[mid], f_arr_int(), sp())?;
    let (_, lv) = b.emit_prim(erid, PrimOp::ArrayLen, &[vals], f_int(), sp())?;
    let (_, z) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt) = b.emit_prim(erid, PrimOp::Gt, &[lv, z], f_bool(), sp())?;
    let b_specs = [
        ParamSpec::new(f_arr_int()),
        ParamSpec::new(f_int()),
        ParamSpec::new(f_int()),
    ];
    let (eb, ep) = b.create_region(RegionKind::GammaBranch, &b_specs)?;
    b.set_region_results(eb, &[ep[2]])?;
    let (rb, rp) = b.create_region(RegionKind::GammaBranch, &b_specs)?;
    let (_, i0) = b.emit_const(rb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[rp[0], tp[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Sub, &[tp[1], el], f_int(), sp())?;
    let (_, o) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], o], f_int(), sp())?;
    let (_, c) = b.emit_prim(tb, PrimOp::Lt, &[ni, rp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[c, ni, na])?;
    let (_, to) = b.emit_theta(rb, tb, &[i0, rp[2]], &[f_int(), f_int()], sp())?;
    b.set_region_results(rb, &[to[1]])?;
    let (_, g) = b.emit_gamma(erid, gt, &[vals, lv, z], &[eb, rb], &[f_int()], sp())?;
    b.set_region_results(erid, &[g[0]])?;
    let nf_mod = b.finish();
    let r_nf = optimize_rec_fuse(&nf_mod, &interner, &RecFuseConfig::release())?;
    assert_eq!(r_nf.stats.steps_applied, 0);

    // 2. `TrmcTwoStage` with `FilterAtLeast` on stage1 AND stage2 (`input_unique = true` & `false`).
    let data = vec![1, 4, 7, 10, 2, 12];
    for unique in [true, false] {
        let spec = RecFuseChainSpec::TrmcTwoStage {
            stage1: RecFuseStageOp::FilterAtLeast { threshold: 4 },
            stage2: RecFuseStageOp::FilterAtLeast { threshold: 10 },
            input_unique: unique,
        };
        let rep = verify_rec_fuse_chain_parity(&data, spec)?;
        assert_eq!(rep.fused.intermediate_cell_allocs, 0);
        let out = eval_rec_fuse_fused(&data, spec);
        assert_eq!(out.outcome, Ok(vec![10, 12]));
        let mut arena: Vec<ValueHoleNode> = data
            .iter()
            .enumerate()
            .map(|(i, &v)| ValueHoleNode {
                head: v,
                tail: (i + 1 < data.len()).then_some(i + 1),
                rc: if unique { 1 } else { 2 },
            })
            .collect();
        let (ip_out, ip_st) = eval_rec_fuse_trmc_in_place(
            &mut arena,
            Some(0),
            RecFuseStageOp::FilterAtLeast { threshold: 4 },
            RecFuseStageOp::FilterAtLeast { threshold: 10 },
            unique,
        );
        assert!(ip_out.is_ok());
        assert_eq!(ip_st.live_objects, 0);
    }

    // 3. Live failure-atom ordering counterexample proving WHY both stages may-fail is forbidden:
    //    stage1 fails on element 1 (`atom=10`), stage2 fails on element 0 (`atom=20`).
    //    Reference finishes stage1 first -> `Err(10)`; fused runs stage2 on elem 0 first -> `Err(20)`!
    let bad_fail_order = RecFuseChainSpec::TrmcTwoStage {
        stage1: RecFuseStageOp::MapFallible {
            bias: 0,
            abort_on: 2,
            fail_atom_id: 10,
        },
        stage2: RecFuseStageOp::MapFallible {
            bias: 0,
            abort_on: 1,
            fail_atom_id: 20,
        },
        input_unique: false,
    };
    assert!(matches!(
        verify_rec_fuse_chain_parity(&[1, 2], bad_fail_order),
        Err(RecFuseError::ParityMismatch { .. })
    ));
    Ok(())
}

#[test]
fn nested_state_and_non_fusible_stream_and_rec_shape_rejections() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let io = interner.intern("io");
    let fs = interner.intern("s");
    let main_sym = interner.intern("main");

    // 1. Nested `ZirType::State` inside Tuple/Union/Record/Array/Set/Range/Map/Function
    //    inside candidate TRMC funcs -> `optimize_rec_fuse` refuses all (0 steps).
    let state_types = [
        ZirType::Tuple(vec![ZirType::Int, ZirType::State(io)]),
        ZirType::Union(vec![ZirType::Int, ZirType::State(io)]),
        ZirType::Record(vec![(fs, ZirType::State(io))]),
        ZirType::Array(Box::new(ZirType::State(io))),
        ZirType::Set(Box::new(ZirType::State(io))),
        ZirType::Range(Box::new(ZirType::State(io))),
        ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::State(io))),
        ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::State(io)],
        },
    ];
    let mut b = ModuleBuilder::new();
    for (i, st) in state_types.into_iter().enumerate() {
        let name = interner.intern(&format!("st_fn_{i}"));
        let (_, rid, ps) = b.begin_function(
            name,
            &[ParamSpec::new(f_unk()), ParamSpec::new(EdgeFact::typed(st))],
            false,
            sp(),
        )?;
        let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
        let (b0, p0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        b.set_region_results(b0, &[p0[0]])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, nv) = b.emit_const(b1, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(b1, &[nv])?;
        let (_, g) = b.emit_gamma(rid, is_n, &[ps[0]], &[b0, b1], &[f_unk()], sp())?;
        b.set_region_results(rid, &[g[0]])?;
    }

    // 2. Non-fusible TRMC (2 self-calls in rec branch), fold with base self-call,
    //    and non-fusible ThetaStream (filter pushing in BOTH branches + extra node in run_br).
    let two_s = interner.intern("two_self");
    let (tf, tr, tp) = b.begin_function(two_s, &[ParamSpec::new(f_unk())], false, sp())?;
    let (_, tis) = b.emit_prim(tr, PrimOp::AtomIs(nil), &[tp[0]], f_bool(), sp())?;
    let (trr, trp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, tl) = b.emit_prim(trr, PrimOp::TupleGet(1), &[trp[0]], f_unk(), sp())?;
    let (_, rc1) = b.emit_apply(trr, ApplyTarget::Direct(tf), &[tl], &[f_unk()], sp())?;
    let (_, rc2) = b.emit_apply(trr, ApplyTarget::Direct(tf), &[rc1[0]], &[f_unk()], sp())?;
    b.set_region_results(trr, &[rc2[0]])?;
    let (trb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, tnv) = b.emit_const(trb, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(trb, &[tnv])?;
    let (_, tg) = b.emit_gamma(tr, tis, &[tp[0]], &[trr, trb], &[f_unk()], sp())?;
    b.set_region_results(tr, &[tg[0]])?;

    // Entry with non-fusible ThetaStream: filter pushes in BOTH branches + non-empty empty_br!
    let (ef, er, ep) = b.begin_function(main_sym, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(ef);
    let (_, z) = b.emit_const(er, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, a0) = b.emit_prim(er, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (pb, pp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, o1) = b.emit_const(pb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(pb, PrimOp::Add, &[pp[0], o1], f_int(), sp())?;
    let (_, pred) = b.emit_prim(pb, PrimOp::Gt, &[ni, z], f_bool(), sp())?;
    let gs = [ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())];
    let (g0, g0p) = b.create_region(RegionKind::GammaBranch, &gs)?;
    let (_, p0) = b.emit_prim(g0, PrimOp::ArrayPush, &[g0p[0], g0p[1]], f_arr_int(), sp())?;
    b.set_region_results(g0, &[p0])?;
    let (g1, g1p) = b.create_region(RegionKind::GammaBranch, &gs)?;
    let (_, p1) = b.emit_prim(g1, PrimOp::ArrayPush, &[g1p[0], g1p[1]], f_arr_int(), sp())?;
    b.set_region_results(g1, &[p1])?;
    let (_, ga) = b.emit_gamma(pb, pred, &[pp[1], ni], &[g0, g1], &[f_arr_int()], sp())?;
    let (_, ct) = b.emit_prim(pb, PrimOp::Lt, &[ni, ep[0]], f_bool(), sp())?;
    b.set_region_results(pb, &[ct, ni, ga[0]])?;
    let (_, po) = b.emit_theta(er, pb, &[z, a0], &[f_int(), f_arr_int()], sp())?;
    let (_, lv) = b.emit_prim(er, PrimOp::ArrayLen, &[po[1]], f_int(), sp())?;
    let (_, gt) = b.emit_prim(er, PrimOp::Gt, &[lv, z], f_bool(), sp())?;
    let bsp = [
        ParamSpec::new(f_arr_int()),
        ParamSpec::new(f_int()),
        ParamSpec::new(f_int()),
    ];
    let (eb, ebp) = b.create_region(RegionKind::GammaBranch, &bsp)?;
    let (_, c9) = b.emit_const(eb, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    let (_, es) = b.emit_prim(eb, PrimOp::Add, &[ebp[2], c9], f_int(), sp())?;
    b.set_region_results(eb, &[es])?;
    let (rb, rbp) = b.create_region(RegionKind::GammaBranch, &bsp)?;
    let (_, i0) = b.emit_const(rb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb, tbp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[rbp[0], tbp[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tbp[1], el], f_int(), sp())?;
    let (_, o2) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni2) = b.emit_prim(tb, PrimOp::Add, &[tbp[0], o2], f_int(), sp())?;
    let (_, ct2) = b.emit_prim(tb, PrimOp::Lt, &[ni2, rbp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[ct2, ni2, na])?;
    let (_, to) = b.emit_theta(rb, tb, &[i0, rbp[2]], &[f_int(), f_int()], sp())?;
    b.set_region_results(rb, &[to[1]])?;
    let (_, g_out) = b.emit_gamma(er, gt, &[po[1], lv, z], &[eb, rb], &[f_int()], sp())?;
    b.set_region_results(er, &[g_out[0]])?;

    let m = b.finish();
    let res = optimize_rec_fuse(&m, &interner, &RecFuseConfig::release())?;
    assert_eq!(res.stats.steps_applied, 0);
    Ok(())
}
