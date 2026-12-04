//! Edge-case TCB verification, signature-conservation, precondition-rejection,
//! and per-witness canonical codec truncation tests for `zed-verify::rec_fuse_check`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    CERT_FORMAT_VERSION, CERT_MAGIC, ContainerFuseSubKind, KIND_REC_FUSE_CERT, MAX_REC_FUSE_STEPS,
    RecFuseCert, RecFuseCheckError, RecFuseKind, RecFuseStep, RecFuseWitness,
    compute_rec_fuse_cert_digest, decode_rec_fuse_cert, encode_rec_fuse_cert, verify_rec_fuse_cert,
    verify_rec_fuse_step,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, LineageTransform, ModuleBuilder,
    NodeId, ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ReindexEmitSpec, RemapMoveKind,
    ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility,
    ZirInjectivityCert, ZirModule, ZirType, ZirWitnessDetail, alpha_hash_module,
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

fn sign(before_digest: Digest, after_digest: Digest, steps: Vec<RecFuseStep>) -> RecFuseCert {
    let mut cert = RecFuseCert {
        before_digest,
        after_digest,
        steps,
        cert_digest: zdig(),
    };
    cert.cert_digest = compute_rec_fuse_cert_digest(&cert);
    cert
}

fn simple_id_module(
    interner: &mut Interner,
    exported: bool,
    param_ty: ZirType,
    res_ty: ZirType,
    extra_fn: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let main_sym = interner.intern("main");
    let pf = EdgeFact::typed(param_ty.clone());
    let rf = EdgeFact::typed(res_ty.clone());
    let (fid, rid, ps) = b.begin_function(main_sym, &[ParamSpec::new(pf)], exported, sp())?;
    b.set_entry(fid);
    if param_ty == res_ty {
        b.set_region_results(rid, &[ps[0]])?;
    } else {
        let (_, c) = b.emit_const(rid, ConstVal::Bool(true), rf, sp())?;
        b.set_region_results(rid, &[c])?;
    }
    if extra_fn {
        let h_sym = interner.intern("extra");
        let (_, hrid, hps) = b.begin_function(h_sym, &[ParamSpec::new(f_int())], false, sp())?;
        b.set_region_results(hrid, &[hps[0]])?;
    }
    Ok(b.finish())
}

#[test]
fn signature_mismatch_and_invalid_zir_rejections() -> TestRes {
    let mut interner = Interner::new();
    let m_base = simple_id_module(&mut interner, true, ZirType::Int, ZirType::Int, false)?;
    let m_extra = simple_id_module(&mut interner, true, ZirType::Int, ZirType::Int, true)?;
    let m_priv = simple_id_module(&mut interner, false, ZirType::Int, ZirType::Int, false)?;
    let m_param = simple_id_module(&mut interner, true, ZirType::Bool, ZirType::Bool, false)?;
    let m_res = simple_id_module(&mut interner, true, ZirType::Int, ZirType::Bool, false)?;

    // 1. SignatureMismatch across function count, exported flag, param type, result type.
    for other in [&m_extra, &m_priv, &m_param, &m_res] {
        let bd = alpha_hash_module(&m_base, &interner)?;
        let ad = alpha_hash_module(other, &interner)?;
        let cert = sign(bd, ad, Vec::new());
        assert!(matches!(
            verify_rec_fuse_cert(&m_base, other, &cert, &interner),
            Err(RecFuseCheckError::SignatureMismatch { .. })
        ));
    }

    // 3. Empty-steps cert with matching before_digest & after_digest on DIFFERENT valid modules -> AfterDigestMismatch!
    let m_diff = {
        let mut b = ModuleBuilder::new();
        let main_sym = interner.intern("main");
        let (fid, rid, _ps) = b.begin_function(main_sym, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid);
        let (_, c42) = b.emit_const(rid, ConstVal::Int(Int::from(42)), f_int(), sp())?;
        b.set_region_results(rid, &[c42])?;
        b.finish()
    };
    let bd = alpha_hash_module(&m_base, &interner)?;
    let dd = alpha_hash_module(&m_diff, &interner)?;
    let empty_mismatch = sign(bd, dd, Vec::new());
    assert!(matches!(
        verify_rec_fuse_cert(&m_base, &m_diff, &empty_mismatch, &interner),
        Err(RecFuseCheckError::AfterDigestMismatch)
    ));

    // 4. Invalid ZIR on `before` and on `after` -> InvalidZir.
    let mut bad_mod = m_base.clone();
    bad_mod.entry = Some(FuncId(99));
    let dummy_cert = sign(zdig(), zdig(), Vec::new());
    assert!(matches!(
        verify_rec_fuse_cert(&bad_mod, &m_base, &dummy_cert, &interner),
        Err(RecFuseCheckError::InvalidZir(_))
    ));
    assert!(matches!(
        verify_rec_fuse_cert(&m_base, &bad_mod, &dummy_cert, &interner),
        Err(RecFuseCheckError::InvalidZir(_))
    ));
    Ok(())
}

#[test]
fn nested_state_types_and_caller_order_rejections() -> TestRes {
    let mut interner = Interner::new();
    let io = interner.intern("io");
    let field_s = interner.intern("s");
    let state_types = [
        ZirType::State(io),
        ZirType::Tuple(vec![ZirType::Int, ZirType::State(io)]),
        ZirType::Union(vec![ZirType::Int, ZirType::State(io)]),
        ZirType::Record(vec![(field_s, ZirType::State(io))]),
        ZirType::Array(Box::new(ZirType::State(io))),
        ZirType::Set(Box::new(ZirType::State(io))),
        ZirType::Range(Box::new(ZirType::State(io))),
        ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::State(io))),
        ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::State(io)],
        },
    ];
    let nil = interner.intern("nil");

    // Every nested `State` parameter inside a TRMC producer MUST reject with `ImpureReorderForbidden`.
    for st_ty in state_types {
        let mut b = ModuleBuilder::new();
        let map_sym = interner.intern("map_s");
        let (mfid, mrid, _mps) = b.begin_function(
            map_sym,
            &[
                ParamSpec::new(f_unk()),
                ParamSpec::new(EdgeFact::typed(st_ty.clone())),
            ],
            false,
            sp(),
        )?;
        let (_, nv) = b.emit_const(mrid, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(mrid, &[nv])?;
        let main_sym = interner.intern("main");
        let (efid, erid, eps) = b.begin_function(
            main_sym,
            &[
                ParamSpec::new(f_unk()),
                ParamSpec::new(EdgeFact::typed(st_ty.clone())),
                ParamSpec::new(EdgeFact::typed(st_ty)),
            ],
            true,
            sp(),
        )?;
        b.set_entry(efid);
        let (c1, m1) = b.emit_apply(
            erid,
            ApplyTarget::Direct(mfid),
            &[eps[0], eps[1]],
            &[f_unk()],
            sp(),
        )?;
        let (c2, m2) = b.emit_apply(
            erid,
            ApplyTarget::Direct(mfid),
            &[m1[0], eps[2]],
            &[f_unk()],
            sp(),
        )?;
        b.set_region_results(erid, &[m2[0]])?;
        let module = b.finish();
        let d = alpha_hash_module(&module, &interner)?;
        let step = RecFuseStep {
            kind: RecFuseKind::TrmcStageFuse,
            before_step_digest: d,
            after_step_digest: d,
            witness: RecFuseWitness::TrmcStageFuse {
                caller_func: efid,
                caller_region: erid,
                stage1_func: mfid,
                stage2_func: mfid,
                stage1_call: c1,
                stage2_call: c2,
                intermediate_value: m1[0],
                hole_field_index: 1,
                fused_theta: c2,
                deforested_allocs: 1,
            },
        };
        assert!(matches!(
            verify_rec_fuse_step(&module, &module, &step, &interner),
            Err(RecFuseCheckError::ImpureReorderForbidden { step_index: 0, .. })
        ));
    }

    // Intervening `MayFailPure` (`Div`) and intervening `Impure` (`PortCall`) between may-fail producer & consumer.
    for impure_mid in [false, true] {
        let mut b = ModuleBuilder::new();
        let f1 = interner.intern("p_div");
        let (p_fid, p_rid, p_ps) = b.begin_function(f1, &[ParamSpec::new(f_unk())], false, sp())?;
        let (_, is_n) = b.emit_prim(p_rid, PrimOp::AtomIs(nil), &[p_ps[0]], f_bool(), sp())?;
        let (pr, prp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, hd) = b.emit_prim(pr, PrimOp::TupleGet(0), &[prp[0]], f_int(), sp())?;
        let (_, tl) = b.emit_prim(pr, PrimOp::TupleGet(1), &[prp[0]], f_unk(), sp())?;
        let (_, c2) = b.emit_const(pr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, q) = b.emit_prim(pr, PrimOp::Div, &[hd, c2], f_int(), sp())?;
        let (_, rec) = b.emit_apply(pr, ApplyTarget::Direct(p_fid), &[tl], &[f_unk()], sp())?;
        let (_, cons) = b.emit_prim(pr, PrimOp::TupleMake, &[q, rec[0]], f_unk(), sp())?;
        b.set_region_results(pr, &[cons])?;
        let (pb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, pnv) = b.emit_const(pb, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(pb, &[pnv])?;
        let (_, pg) = b.emit_gamma(p_rid, is_n, &[p_ps[0]], &[pr, pb], &[f_unk()], sp())?;
        b.set_region_results(p_rid, &[pg[0]])?;

        // Pure stage2
        let f2 = interner.intern("s2_pure");
        let (s2_fid, s2_rid, s2_ps) =
            b.begin_function(f2, &[ParamSpec::new(f_unk())], false, sp())?;
        let (_, s2_n) = b.emit_prim(s2_rid, PrimOp::AtomIs(nil), &[s2_ps[0]], f_bool(), sp())?;
        let (sr, srp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, shd) = b.emit_prim(sr, PrimOp::TupleGet(0), &[srp[0]], f_int(), sp())?;
        let (_, stl) = b.emit_prim(sr, PrimOp::TupleGet(1), &[srp[0]], f_unk(), sp())?;
        let (_, srec) = b.emit_apply(sr, ApplyTarget::Direct(s2_fid), &[stl], &[f_unk()], sp())?;
        let (_, scons) = b.emit_prim(sr, PrimOp::TupleMake, &[shd, srec[0]], f_unk(), sp())?;
        b.set_region_results(sr, &[scons])?;
        let (sb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, snv) = b.emit_const(sb, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(sb, &[snv])?;
        let (_, sg) = b.emit_gamma(s2_rid, s2_n, &[s2_ps[0]], &[sr, sb], &[f_unk()], sp())?;
        b.set_region_results(s2_rid, &[sg[0]])?;

        // Caller with intervening node between p_fid call and s2_fid call
        let st_fact = EdgeFact::typed(ZirType::State(io));
        let main_sym = interner.intern("main");
        let (efid, erid, eps) = b.begin_function(
            main_sym,
            &[
                ParamSpec::new(f_unk()),
                ParamSpec::new(f_int()),
                ParamSpec::new(st_fact.clone()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(efid);
        let (c1, m1) = b.emit_apply(
            erid,
            ApplyTarget::Direct(p_fid),
            &[eps[0]],
            &[f_unk()],
            sp(),
        )?;
        let mid_v = if impure_mid {
            b.emit_port_call(erid, io, PortOp::Read, &[eps[2]], &[f_int(), st_fact], sp())?
                .1[0]
        } else {
            let (_, d3) = b.emit_const(erid, ConstVal::Int(Int::from(3)), f_int(), sp())?;
            b.emit_prim(erid, PrimOp::Div, &[eps[1], d3], f_int(), sp())?
                .1
        };
        let (c2, m2) = b.emit_apply(
            erid,
            ApplyTarget::Direct(s2_fid),
            &[m1[0]],
            &[f_unk()],
            sp(),
        )?;
        let (_, tup) = b.emit_prim(erid, PrimOp::TupleMake, &[mid_v, m2[0]], f_unk(), sp())?;
        b.set_region_results(erid, &[tup])?;
        let module = b.finish();
        let d = alpha_hash_module(&module, &interner)?;
        let step = RecFuseStep {
            kind: RecFuseKind::TrmcStageFuse,
            before_step_digest: d,
            after_step_digest: d,
            witness: RecFuseWitness::TrmcStageFuse {
                caller_func: efid,
                caller_region: erid,
                stage1_func: p_fid,
                stage2_func: s2_fid,
                stage1_call: c1,
                stage2_call: c2,
                intermediate_value: m1[0],
                hole_field_index: 1,
                fused_theta: c2,
                deforested_allocs: 1,
            },
        };
        let res = verify_rec_fuse_step(&module, &module, &step, &interner);
        if impure_mid {
            assert!(matches!(
                res,
                Err(RecFuseCheckError::ImpureReorderForbidden { step_index: 0, .. })
            ));
        } else {
            assert!(matches!(
                res,
                Err(RecFuseCheckError::FailureOrderViolation { step_index: 0, .. })
            ));
        }
    }
    Ok(())
}

#[test]
fn theta_stream_and_reindex_edge_precond_rejections() -> TestRes {
    let mut interner = Interner::new();

    // 1. ThetaStreamToFold invalid witness variants (missing aux_node, uses_linear_stride,
    //    bad caller, impure producer, escaping mid_arr, non-empty empty_br, both may-fail).
    let mut b = ModuleBuilder::new();
    let main_sym = interner.intern("main");
    let io = interner.intern("io");
    let st_fact = EdgeFact::typed(ZirType::State(io));
    let (efid, erid, eps) = b.begin_function(
        main_sym,
        &[ParamSpec::new(f_int()), ParamSpec::new(st_fact.clone())],
        true,
        sp(),
    )?;
    b.set_entry(efid);
    let (_, z) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, arr0) = b.emit_prim(erid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (pb, pp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, one) = b.emit_const(pb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(pb, PrimOp::Add, &[pp[0], one], f_int(), sp())?;
    let (_, c2) = b.emit_const(pb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, q) = b.emit_prim(pb, PrimOp::Div, &[ni, c2], f_int(), sp())?;
    let (_, pushed) = b.emit_prim(pb, PrimOp::ArrayPush, &[pp[1], q], f_arr_int(), sp())?;
    let (_, cont) = b.emit_prim(pb, PrimOp::Lt, &[ni, eps[0]], f_bool(), sp())?;
    b.set_region_results(pb, &[cont, ni, pushed])?;
    let (prod_th, po) = b.emit_theta(erid, pb, &[z, arr0], &[f_int(), f_arr_int()], sp())?;
    let (len_n, len_v) = b.emit_prim(erid, PrimOp::ArrayLen, &[po[1]], f_int(), sp())?;
    let (_, gt) = b.emit_prim(erid, PrimOp::Gt, &[len_v, z], f_bool(), sp())?;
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
    let (_, nacc) = b.emit_prim(tb, PrimOp::Div, &[tp[1], elem], f_int(), sp())?;
    let (_, one2) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni2) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one2], f_int(), sp())?;
    let (_, cont2) = b.emit_prim(tb, PrimOp::Lt, &[ni2, rp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont2, ni2, nacc])?;
    let (_, to) = b.emit_theta(rb, tb, &[i0, rp[2]], &[f_int(), f_int()], sp())?;
    b.set_region_results(rb, &[to[1]])?;
    let (cons_g, go) = b.emit_gamma(erid, gt, &[po[1], len_v, z], &[eb, rb], &[f_int()], sp())?;
    b.set_region_results(erid, &[go[0]])?;
    let st_mod = b.finish();
    let sd = alpha_hash_module(&st_mod, &interner)?;

    // Both stream producer & consumer have `Div` -> FailureOrderViolation!
    let mk_stream_step =
        |aux: Option<NodeId>, stride: bool, allocs: u32, prod: NodeId| RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            before_step_digest: sd,
            after_step_digest: sd,
            witness: RecFuseWitness::RecContainerFuse {
                sub_kind: ContainerFuseSubKind::ThetaStreamToFold,
                caller_func: efid,
                caller_region: erid,
                producer_node: prod,
                consumer_node: cons_g,
                intermediate_value: po[1],
                aux_node: aux,
                fused_node: cons_g,
                is_affine_layout: false,
                uses_linear_stride: stride,
                deforested_allocs: allocs,
            },
        };
    assert!(matches!(
        verify_rec_fuse_step(
            &st_mod,
            &st_mod,
            &mk_stream_step(Some(len_n), false, 1, prod_th),
            &interner
        ),
        Err(RecFuseCheckError::FailureOrderViolation { step_index: 0, .. })
    ));
    assert!(matches!(
        verify_rec_fuse_step(
            &st_mod,
            &st_mod,
            &mk_stream_step(None, false, 1, prod_th),
            &interner
        ),
        Err(RecFuseCheckError::InvalidStepWitness { step_index: 0, .. })
    ));
    assert!(matches!(
        verify_rec_fuse_step(
            &st_mod,
            &st_mod,
            &mk_stream_step(Some(len_n), true, 1, prod_th),
            &interner
        ),
        Err(RecFuseCheckError::InvalidStepWitness { step_index: 0, .. })
    ));
    assert!(matches!(
        verify_rec_fuse_step(
            &st_mod,
            &st_mod,
            &mk_stream_step(Some(len_n), false, 0, prod_th),
            &interner
        ),
        Err(RecFuseCheckError::InvalidStepWitness { step_index: 0, .. })
    ));
    assert!(matches!(
        verify_rec_fuse_step(
            &st_mod,
            &st_mod,
            &mk_stream_step(Some(len_n), false, 1, cons_g),
            &interner
        ),
        Err(RecFuseCheckError::InvalidStepWitness { step_index: 0, .. })
    ));

    // 2. ReindexMapFold with non-Lambda key_fn (`param`) -> ImpureReorderForbidden,
    //    and Map(_, Bool) -> InvalidStepWitness, and missing aux_node -> InvalidStepWitness!
    let mut b2 = ModuleBuilder::new();
    let (rfid, rrid, rps) = b2.begin_function(
        main_sym,
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_fn_int())],
        true,
        sp(),
    )?;
    b2.set_entry(rfid);
    let cert_aff = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zdig(),
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(1),
            offset: Int::from(2),
        },
        sub_witnesses: Vec::new(),
    };
    let spec = ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert: cert_aff,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    };
    let (rn, mid) = b2.emit_reindex(rrid, rps[0], rps[1], None, spec, f_map_int(), sp())?;
    let (mvn, vals) = b2.emit_prim(rrid, PrimOp::MapValues, &[mid], f_arr_int(), sp())?;
    b2.set_region_results(rrid, &[vals])?;
    let rm_mod = b2.finish();
    let rd = alpha_hash_module(&rm_mod, &interner)?;
    let rm_step = |aux: Option<NodeId>| RecFuseStep {
        kind: RecFuseKind::RecContainerFuse,
        before_step_digest: rd,
        after_step_digest: rd,
        witness: RecFuseWitness::RecContainerFuse {
            sub_kind: ContainerFuseSubKind::ReindexMapFold,
            caller_func: rfid,
            caller_region: rrid,
            producer_node: rn,
            consumer_node: mvn,
            intermediate_value: mid,
            aux_node: aux,
            fused_node: mvn,
            is_affine_layout: true,
            uses_linear_stride: true,
            deforested_allocs: 1,
        },
    };
    assert!(matches!(
        verify_rec_fuse_step(&rm_mod, &rm_mod, &rm_step(None), &interner),
        Err(RecFuseCheckError::InvalidStepWitness { step_index: 0, .. })
    ));
    assert!(matches!(
        verify_rec_fuse_step(&rm_mod, &rm_mod, &rm_step(Some(mvn)), &interner),
        Err(RecFuseCheckError::ImpureReorderForbidden { step_index: 0, .. })
    ));
    Ok(())
}

#[test]
fn codec_per_witness_prefix_truncation_and_max_steps_limit() -> TestRes {
    let d0 = Digest::from_bytes([0x11; 32]);
    let d1 = Digest::from_bytes([0x22; 32]);
    let single_steps = [
        RecFuseStep {
            kind: RecFuseKind::RecDeforest,
            before_step_digest: d0,
            after_step_digest: d1,
            witness: RecFuseWitness::RecDeforest {
                caller_func: FuncId(2),
                caller_region: RegionId(6),
                producer_func: FuncId(0),
                consumer_func: FuncId(1),
                producer_call: NodeId(10),
                consumer_call: NodeId(12),
                intermediate_value: ValueId(15),
                consumer_list_slot: 1,
                fused_theta: NodeId(20),
                deforested_allocs: 1,
            },
        },
        RecFuseStep {
            kind: RecFuseKind::TrmcStageFuse,
            before_step_digest: d0,
            after_step_digest: d1,
            witness: RecFuseWitness::TrmcStageFuse {
                caller_func: FuncId(2),
                caller_region: RegionId(6),
                stage1_func: FuncId(0),
                stage2_func: FuncId(3),
                stage1_call: NodeId(11),
                stage2_call: NodeId(13),
                intermediate_value: ValueId(16),
                hole_field_index: 1,
                fused_theta: NodeId(21),
                deforested_allocs: 2,
            },
        },
        RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            before_step_digest: d0,
            after_step_digest: d1,
            witness: RecFuseWitness::RecContainerFuse {
                sub_kind: ContainerFuseSubKind::ThetaStreamToFold,
                caller_func: FuncId(4),
                caller_region: RegionId(12),
                producer_node: NodeId(30),
                consumer_node: NodeId(35),
                intermediate_value: ValueId(40),
                aux_node: Some(NodeId(31)),
                fused_node: NodeId(36),
                is_affine_layout: false,
                uses_linear_stride: false,
                deforested_allocs: 1,
            },
        },
        RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            before_step_digest: d0,
            after_step_digest: d1,
            witness: RecFuseWitness::RecContainerFuse {
                sub_kind: ContainerFuseSubKind::ReindexMapFold,
                caller_func: FuncId(5),
                caller_region: RegionId(14),
                producer_node: NodeId(41),
                consumer_node: NodeId(42),
                intermediate_value: ValueId(45),
                aux_node: None,
                fused_node: NodeId(43),
                is_affine_layout: true,
                uses_linear_stride: true,
                deforested_allocs: 1,
            },
        },
    ];

    // Prefix truncation with 2 large-ID padding steps BEFORE the target step so
    // `remaining >= 3 * MIN_STEP_ENCODED_BYTES` passes BEFORE hitting every byte of step 2!
    let big_pad = RecFuseStep {
        kind: RecFuseKind::RecDeforest,
        before_step_digest: d0,
        after_step_digest: d0,
        witness: RecFuseWitness::RecDeforest {
            caller_func: FuncId(u32::MAX),
            caller_region: RegionId(u32::MAX),
            producer_func: FuncId(u32::MAX),
            consumer_func: FuncId(u32::MAX),
            producer_call: NodeId(u32::MAX),
            consumer_call: NodeId(u32::MAX),
            intermediate_value: ValueId(u32::MAX),
            consumer_list_slot: u32::MAX,
            fused_theta: NodeId(u32::MAX),
            deforested_allocs: u32::MAX,
        },
    };
    for step in single_steps {
        let cert = sign(d0, d1, vec![big_pad, big_pad, step]);
        let bytes = encode_rec_fuse_cert(&cert);
        let dec = decode_rec_fuse_cert(&bytes)?;
        assert_eq!(dec, cert);
        // Truncate across every byte from the start of step 2 through the end (and header)!
        for cut in 0..80 {
            assert!(decode_rec_fuse_cert(&bytes[..cut]).is_err());
        }
        for cut in (bytes.len().saturating_sub(140))..bytes.len() {
            assert!(
                decode_rec_fuse_cert(&bytes[..cut]).is_err(),
                "3-step suffix cut={cut} must fail"
            );
        }
    }

    // Trigger `step_count > MAX_REC_FUSE_STEPS` directly (pad buffer past `MIN_STEP_ENCODED_BYTES`).
    let mut big = Vec::with_capacity(78 + (MAX_REC_FUSE_STEPS + 1) * 74);
    big.extend_from_slice(&CERT_MAGIC);
    big.extend_from_slice(&CERT_FORMAT_VERSION.to_le_bytes());
    big.push(KIND_REC_FUSE_CERT);
    big.extend_from_slice(d0.as_bytes());
    big.extend_from_slice(d1.as_bytes());
    // 65537 in LEB128: [0x81, 0x80, 0x04]
    big.extend_from_slice(&[0x81, 0x80, 0x04]);
    big.resize(78 + (MAX_REC_FUSE_STEPS + 1) * 74, 0u8);
    assert!(decode_rec_fuse_cert(&big).is_err());
    Ok(())
}
