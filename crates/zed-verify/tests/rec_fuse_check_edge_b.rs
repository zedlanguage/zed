//! Edge-case TCB verification, signature-conservation, precondition-rejection,
//! and per-witness canonical codec truncation tests for `zed-verify::rec_fuse_check`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    ContainerFuseSubKind, RecFuseCheckError, RecFuseKind, RecFuseStep, RecFuseWitness,
    verify_rec_fuse_step,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, LineageTransform, ModuleBuilder,
    NodeId, ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ReindexEmitSpec, RemapMoveKind,
    ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility,
    ZirInjectivityCert, ZirType, ZirWitnessDetail, alpha_hash_module,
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

#[test]
fn impure_consumers_trmc_stage2_and_replay_mismatch_rejections() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let other_nil = interner.intern("empty");
    let io = interner.intern("io");
    let st_f = EdgeFact::typed(ZirType::State(io));
    let main_sym = interner.intern("main");

    // 1. Impure fold consumer (State param) + bad caller_region + bad allocs + wrong fused_theta.
    {
        let mut b = ModuleBuilder::new();
        let ms = interner.intern("m");
        let (mf, mr, mp) = b.begin_function(ms, &[ParamSpec::new(f_unk())], false, sp())?;
        let (_, is_n) = b.emit_prim(mr, PrimOp::AtomIs(nil), &[mp[0]], f_bool(), sp())?;
        let (br_r, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
        let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
        let (_, rec) = b.emit_apply(br_r, ApplyTarget::Direct(mf), &[tl], &[f_unk()], sp())?;
        let (_, cons) = b.emit_prim(br_r, PrimOp::TupleMake, &[hd, rec[0]], f_unk(), sp())?;
        b.set_region_results(br_r, &[cons])?;
        let (br_b, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, nv) = b.emit_const(br_b, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(br_b, &[nv])?;
        let (_, g) = b.emit_gamma(mr, is_n, &[mp[0]], &[br_r, br_b], &[f_unk()], sp())?;
        b.set_region_results(mr, &[g[0]])?;

        // Impure fold consumer with State param
        let fs = interner.intern("f_imp");
        let (ff, fr, fp) = b.begin_function(
            fs,
            &[ParamSpec::new(f_unk()), ParamSpec::new(st_f.clone())],
            false,
            sp(),
        )?;
        let (_, pc) = b.emit_port_call(
            fr,
            io,
            PortOp::Read,
            &[fp[1]],
            &[f_int(), st_f.clone()],
            sp(),
        )?;
        b.set_region_results(fr, &[pc[0]])?;

        // Non-Gamma fold consumer (pure)
        let bs = interner.intern("f_bad");
        let (bf, br, bp) = b.begin_function(
            bs,
            &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
            false,
            sp(),
        )?;
        b.set_region_results(br, &[bp[1]])?;

        // Valid tail-fold consumer (for wrong fused_theta replay check!)
        let vs = interner.intern("f_ok");
        let v_sp = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
        let (vf, vr, vp) = b.begin_function(vs, &v_sp, false, sp())?;
        let (_, vis) = b.emit_prim(vr, PrimOp::AtomIs(nil), &[vp[0]], f_bool(), sp())?;
        let (vrr, vrp) = b.create_region(RegionKind::GammaBranch, &v_sp)?;
        let (_, vhd) = b.emit_prim(vrr, PrimOp::TupleGet(0), &[vrp[0]], f_int(), sp())?;
        let (_, vtl) = b.emit_prim(vrr, PrimOp::TupleGet(1), &[vrp[0]], f_unk(), sp())?;
        let (_, vna) = b.emit_prim(vrr, PrimOp::Add, &[vrp[1], vhd], f_int(), sp())?;
        let (_, vtc) = b.emit_apply(vrr, ApplyTarget::Direct(vf), &[vtl, vna], &[f_int()], sp())?;
        b.set_region_results(vrr, &[vtc[0]])?;
        let (vrb, vbp) = b.create_region(RegionKind::GammaBranch, &v_sp)?;
        b.set_region_results(vrb, &[vbp[1]])?;
        let (_, vg) = b.emit_gamma(vr, vis, &vp, &[vrr, vrb], &[f_int()], sp())?;
        b.set_region_results(vr, &[vg[0]])?;

        // Stage2 with mismatched nil sentinel + reversed polarity
        let s2s = interner.intern("s2_bad_nil");
        let (s2f, s2r, s2p) = b.begin_function(s2s, &[ParamSpec::new(f_unk())], false, sp())?;
        let (_, s2is) = b.emit_prim(s2r, PrimOp::AtomIs(other_nil), &[s2p[0]], f_bool(), sp())?;
        let (s2rr, s2rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, s2hd) = b.emit_prim(s2rr, PrimOp::TupleGet(0), &[s2rp[0]], f_int(), sp())?;
        let (_, s2tl) = b.emit_prim(s2rr, PrimOp::TupleGet(1), &[s2rp[0]], f_unk(), sp())?;
        let (_, s2rc) = b.emit_apply(s2rr, ApplyTarget::Direct(s2f), &[s2tl], &[f_unk()], sp())?;
        let (_, s2cs) = b.emit_prim(s2rr, PrimOp::TupleMake, &[s2hd, s2rc[0]], f_unk(), sp())?;
        b.set_region_results(s2rr, &[s2cs])?;
        let (s2rb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, s2nv) = b.emit_const(s2rb, ConstVal::Atom(other_nil), f_unk(), sp())?;
        b.set_region_results(s2rb, &[s2nv])?;
        let (_, s2g) = b.emit_gamma(s2r, s2is, &[s2p[0]], &[s2rr, s2rb], &[f_unk()], sp())?;
        b.set_region_results(s2r, &[s2g[0]])?;

        let (ef, er, ep) = b.begin_function(
            main_sym,
            &[ParamSpec::new(f_unk()), ParamSpec::new(st_f.clone())],
            true,
            sp(),
        )?;
        b.set_entry(ef);
        let (p1, m1) = b.emit_apply(er, ApplyTarget::Direct(mf), &[ep[0]], &[f_unk()], sp())?;
        let (c1, r1) = b.emit_apply(
            er,
            ApplyTarget::Direct(ff),
            &[m1[0], ep[1]],
            &[f_int()],
            sp(),
        )?;
        let (p2, m2) = b.emit_apply(er, ApplyTarget::Direct(mf), &[ep[0]], &[f_unk()], sp())?;
        let (c2, r2) = b.emit_apply(
            er,
            ApplyTarget::Direct(bf),
            &[m2[0], r1[0]],
            &[f_int()],
            sp(),
        )?;
        let (p3, m3) = b.emit_apply(er, ApplyTarget::Direct(mf), &[ep[0]], &[f_unk()], sp())?;
        let (c3, r3) = b.emit_apply(
            er,
            ApplyTarget::Direct(vf),
            &[m3[0], r2[0]],
            &[f_int()],
            sp(),
        )?;
        let (p4, m4) = b.emit_apply(er, ApplyTarget::Direct(mf), &[ep[0]], &[f_unk()], sp())?;
        let (c4, r4) = b.emit_apply(er, ApplyTarget::Direct(s2f), &[m4[0]], &[f_unk()], sp())?;
        let (p5, m5) = b.emit_apply(er, ApplyTarget::Direct(mf), &[ep[0]], &[f_unk()], sp())?;
        let (c5, r5) = b.emit_apply(er, ApplyTarget::Direct(mf), &[m5[0]], &[f_unk()], sp())?;
        let (_, t1) = b.emit_prim(er, PrimOp::TupleMake, &[r3[0], r4[0]], f_unk(), sp())?;
        let (_, t2) = b.emit_prim(er, PrimOp::TupleMake, &[t1, r5[0]], f_unk(), sp())?;
        b.set_region_results(er, &[t2])?;
        let m = b.finish();
        let d = alpha_hash_module(&m, &interner)?;

        let mk_df =
            |cf: FuncId, pc: NodeId, cc: NodeId, mv: ValueId, ft: NodeId, al: u32, cr: RegionId| {
                RecFuseStep {
                    kind: RecFuseKind::RecDeforest,
                    before_step_digest: d,
                    after_step_digest: d,
                    witness: RecFuseWitness::RecDeforest {
                        caller_func: ef,
                        caller_region: cr,
                        producer_func: mf,
                        consumer_func: cf,
                        producer_call: pc,
                        consumer_call: cc,
                        intermediate_value: mv,
                        consumer_list_slot: 0,
                        fused_theta: ft,
                        deforested_allocs: al,
                    },
                }
            };
        // Impure consumer -> ImpureReorderForbidden
        assert!(matches!(
            verify_rec_fuse_step(&m, &m, &mk_df(ff, p1, c1, m1[0], c1, 1, er), &interner),
            Err(RecFuseCheckError::ImpureReorderForbidden { .. })
        ));
        // Non-Gamma consumer -> InvalidStepWitness
        assert!(matches!(
            verify_rec_fuse_step(&m, &m, &mk_df(bf, p2, c2, m2[0], c2, 1, er), &interner),
            Err(RecFuseCheckError::InvalidStepWitness { .. })
        ));
        // Wrong allocs (0) & wrong caller_region -> InvalidStepWitness
        assert!(matches!(
            verify_rec_fuse_step(&m, &m, &mk_df(vf, p3, c3, m3[0], c3, 0, er), &interner),
            Err(RecFuseCheckError::InvalidStepWitness { .. })
        ));
        assert!(matches!(
            verify_rec_fuse_step(&m, &m, &mk_df(vf, p3, c3, m3[0], c3, 1, mr), &interner),
            Err(RecFuseCheckError::InvalidStepWitness { .. })
        ));
        // Valid RecDeforest precondition with WRONG fused_theta -> hits replay_deforest_checked mismatch!
        assert!(matches!(
            verify_rec_fuse_step(
                &m,
                &m,
                &mk_df(vf, p3, c3, m3[0], NodeId(999), 1, er),
                &interner
            ),
            Err(RecFuseCheckError::InvalidStepWitness { .. })
        ));
        // TrmcStageFuse stage2 nil mismatch -> FailureOrderViolation
        let s2_bad_step = RecFuseStep {
            kind: RecFuseKind::TrmcStageFuse,
            before_step_digest: d,
            after_step_digest: d,
            witness: RecFuseWitness::TrmcStageFuse {
                caller_func: ef,
                caller_region: er,
                stage1_func: mf,
                stage2_func: s2f,
                stage1_call: p4,
                stage2_call: c4,
                intermediate_value: m4[0],
                hole_field_index: 1,
                fused_theta: c4,
                deforested_allocs: 1,
            },
        };
        assert!(matches!(
            verify_rec_fuse_step(&m, &m, &s2_bad_step, &interner),
            Err(RecFuseCheckError::FailureOrderViolation { .. })
        ));
        // Valid TrmcStageFuse precondition with WRONG fused_theta -> hits replay_trmc_checked mismatch!
        let s2_wrong_ft = RecFuseStep {
            kind: RecFuseKind::TrmcStageFuse,
            before_step_digest: d,
            after_step_digest: d,
            witness: RecFuseWitness::TrmcStageFuse {
                caller_func: ef,
                caller_region: er,
                stage1_func: mf,
                stage2_func: mf,
                stage1_call: p5,
                stage2_call: c5,
                intermediate_value: m5[0],
                hole_field_index: 1,
                fused_theta: NodeId(999),
                deforested_allocs: 1,
            },
        };
        assert!(matches!(
            verify_rec_fuse_step(&m, &m, &s2_wrong_ft, &interner),
            Err(RecFuseCheckError::InvalidStepWitness { .. })
        ));
    }

    // 2. Impure stream producer, impure stream consumer, impure Reindex key_fn, Map(_, Bool) source,
    //    and `cursor != actual_after` (`AfterDigestMismatch` after valid step 0)!
    {
        let mut b = ModuleBuilder::new();
        let map_bool_f = EdgeFact::typed(ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Bool),
        ));
        let (ef, er, ep) = b.begin_function(
            main_sym,
            &[
                ParamSpec::new(f_map_int()),
                ParamSpec::new(map_bool_f.clone()),
                ParamSpec::new(f_fn_int()),
                ParamSpec::new(f_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(ef);
        // Impure Lambda key_fn (Indirect Apply)
        let (kfr, kfp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_fn_int())],
        )?;
        let (_, kpc) = b.emit_apply(
            kfr,
            ApplyTarget::Indirect,
            &[kfp[1], kfp[0]],
            &[f_int()],
            sp(),
        )?;
        b.set_region_results(kfr, &[kpc[0]])?;
        let (_, imp_kf) = b.emit_lambda(er, kfr, 1, 1, &[ep[2]], f_fn_int(), sp())?;
        let aff_cert = ZirInjectivityCert {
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
        let mk_spec = || ReindexEmitSpec {
            move_kind: RemapMoveKind::Repack,
            cert: aff_cert.clone(),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
            keypath: None,
        };
        let (r_imp, m_imp) =
            b.emit_reindex(er, ep[0], imp_kf, None, mk_spec(), f_map_int(), sp())?;
        let (mv_imp, v_imp) = b.emit_prim(er, PrimOp::MapValues, &[m_imp], f_arr_int(), sp())?;
        let (r_bool, m_bool) =
            b.emit_reindex(er, ep[1], imp_kf, None, mk_spec(), map_bool_f, sp())?;
        let (mv_bool, v_bool) = b.emit_prim(er, PrimOp::MapValues, &[m_bool], f_arr_int(), sp())?;

        // Impure ThetaStream producer (contains Indirect Apply)
        let (_, z) = b.emit_const(er, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, a0) = b.emit_prim(er, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (pb, pp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, ppc) =
            b.emit_apply(pb, ApplyTarget::Indirect, &[ep[2], pp[0]], &[f_int()], sp())?;
        let (_, pushed) =
            b.emit_prim(pb, PrimOp::ArrayPush, &[pp[1], ppc[0]], f_arr_int(), sp())?;
        let (_, o1) = b.emit_const(pb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(pb, PrimOp::Add, &[pp[0], o1], f_int(), sp())?;
        let (_, ct) = b.emit_prim(pb, PrimOp::Lt, &[ni, ep[3]], f_bool(), sp())?;
        b.set_region_results(pb, &[ct, ni, pushed])?;
        let (p_th, po) = b.emit_theta(er, pb, &[z, a0], &[f_int(), f_arr_int()], sp())?;
        let (ln_imp, lv_imp) = b.emit_prim(er, PrimOp::ArrayLen, &[po[1]], f_int(), sp())?;
        let (_, gt_imp) = b.emit_prim(er, PrimOp::Gt, &[lv_imp, z], f_bool(), sp())?;
        let bsp = [
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ];
        let (eb, ebp) = b.create_region(RegionKind::GammaBranch, &bsp)?;
        b.set_region_results(eb, &[ebp[2]])?;
        let (rb, rbp) = b.create_region(RegionKind::GammaBranch, &bsp)?;
        let (_, rpc) = b.emit_apply(
            rb,
            ApplyTarget::Indirect,
            &[ep[2], rbp[1]],
            &[f_int()],
            sp(),
        )?;
        b.set_region_results(rb, &[rpc[0]])?;
        let (cg_imp, cgo) =
            b.emit_gamma(er, gt_imp, &[po[1], lv_imp, z], &[eb, rb], &[f_int()], sp())?;

        // Pure producer + impure consumer stream (hits consumer `.map_err`!)
        let (_, a1) = b.emit_prim(er, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (pb2, pp2) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, o2) = b.emit_const(pb2, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni2) = b.emit_prim(pb2, PrimOp::Add, &[pp2[0], o2], f_int(), sp())?;
        let (_, psh2) = b.emit_prim(pb2, PrimOp::ArrayPush, &[pp2[1], ni2], f_arr_int(), sp())?;
        let (_, ct2) = b.emit_prim(pb2, PrimOp::Lt, &[ni2, ep[3]], f_bool(), sp())?;
        b.set_region_results(pb2, &[ct2, ni2, psh2])?;
        let (p_th2, po2) = b.emit_theta(er, pb2, &[z, a1], &[f_int(), f_arr_int()], sp())?;
        let (ln2, lv2) = b.emit_prim(er, PrimOp::ArrayLen, &[po2[1]], f_int(), sp())?;
        let (_, gt2) = b.emit_prim(er, PrimOp::Gt, &[lv2, z], f_bool(), sp())?;
        let (eb2, ebp2) = b.create_region(RegionKind::GammaBranch, &bsp)?;
        b.set_region_results(eb2, &[ebp2[2]])?;
        let (rb2, rbp2) = b.create_region(RegionKind::GammaBranch, &bsp)?;
        let (_, rpc2) = b.emit_apply(
            rb2,
            ApplyTarget::Indirect,
            &[ep[2], rbp2[1]],
            &[f_int()],
            sp(),
        )?;
        b.set_region_results(rb2, &[rpc2[0]])?;
        let (cg2, cgo2) =
            b.emit_gamma(er, gt2, &[po2[1], lv2, z], &[eb2, rb2], &[f_int()], sp())?;

        let (_, res_t) = b.emit_prim(er, PrimOp::TupleMake, &[v_imp, v_bool], f_unk(), sp())?;
        let (_, res_t2) = b.emit_prim(er, PrimOp::TupleMake, &[cgo[0], cgo2[0]], f_unk(), sp())?;
        let (_, res_all) = b.emit_prim(er, PrimOp::TupleMake, &[res_t, res_t2], f_unk(), sp())?;
        b.set_region_results(er, &[res_all])?;
        let m2 = b.finish();
        let d2 = alpha_hash_module(&m2, &interner)?;

        // Impure key_fn -> ImpureReorderForbidden
        let st_ikf = RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            before_step_digest: d2,
            after_step_digest: d2,
            witness: RecFuseWitness::RecContainerFuse {
                sub_kind: ContainerFuseSubKind::ReindexMapFold,
                caller_func: ef,
                caller_region: er,
                producer_node: r_imp,
                consumer_node: mv_imp,
                intermediate_value: m_imp,
                aux_node: Some(cg_imp),
                fused_node: mv_imp,
                is_affine_layout: true,
                uses_linear_stride: true,
                deforested_allocs: 1,
            },
        };
        assert!(matches!(
            verify_rec_fuse_step(&m2, &m2, &st_ikf, &interner),
            Err(RecFuseCheckError::ImpureReorderForbidden { .. })
        ));
        // Map(_, Bool) source -> InvalidStepWitness
        let st_bool = RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            before_step_digest: d2,
            after_step_digest: d2,
            witness: RecFuseWitness::RecContainerFuse {
                sub_kind: ContainerFuseSubKind::ReindexMapFold,
                caller_func: ef,
                caller_region: er,
                producer_node: r_bool,
                consumer_node: mv_bool,
                intermediate_value: m_bool,
                aux_node: Some(cg_imp),
                fused_node: mv_bool,
                is_affine_layout: true,
                uses_linear_stride: true,
                deforested_allocs: 1,
            },
        };
        assert!(matches!(
            verify_rec_fuse_step(&m2, &m2, &st_bool, &interner),
            Err(RecFuseCheckError::InvalidStepWitness { .. })
        ));
        // Impure stream producer -> ImpureReorderForbidden
        let st_ip = RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            before_step_digest: d2,
            after_step_digest: d2,
            witness: RecFuseWitness::RecContainerFuse {
                sub_kind: ContainerFuseSubKind::ThetaStreamToFold,
                caller_func: ef,
                caller_region: er,
                producer_node: p_th,
                consumer_node: cg_imp,
                intermediate_value: po[1],
                aux_node: Some(ln_imp),
                fused_node: cg_imp,
                is_affine_layout: false,
                uses_linear_stride: false,
                deforested_allocs: 1,
            },
        };
        assert!(matches!(
            verify_rec_fuse_step(&m2, &m2, &st_ip, &interner),
            Err(RecFuseCheckError::ImpureReorderForbidden { .. })
        ));
        // Pure producer + impure stream consumer -> ImpureReorderForbidden
        let st_ic = RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            before_step_digest: d2,
            after_step_digest: d2,
            witness: RecFuseWitness::RecContainerFuse {
                sub_kind: ContainerFuseSubKind::ThetaStreamToFold,
                caller_func: ef,
                caller_region: er,
                producer_node: p_th2,
                consumer_node: cg2,
                intermediate_value: po2[1],
                aux_node: Some(ln2),
                fused_node: cg2,
                is_affine_layout: false,
                uses_linear_stride: false,
                deforested_allocs: 1,
            },
        };
        assert!(matches!(
            verify_rec_fuse_step(&m2, &m2, &st_ic, &interner),
            Err(RecFuseCheckError::ImpureReorderForbidden { .. })
        ));
    }
    Ok(())
}
