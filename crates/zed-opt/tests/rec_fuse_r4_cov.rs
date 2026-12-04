//! Structural cloning, metadata preservation, and incremental α-hashing coverage
//! tests for `zed-opt::rec_fuse` (`rec_fuse_builder`, `rec_fuse_lower`,
//! `rec_fuse_check_splice`, `rec_fuse_check_hash`, `rec_fuse_check_hash_region`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{RecFuseConfig, RecFuseError, optimize_rec_fuse};
use zed_span::Span;
use zed_verify::verify_rec_fuse_cert;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, KeyPath, KeyStep,
    LineageTransform, ModuleBuilder, OriginDescriptor, ParamSpec, PortOp, PrimOp, Purity,
    RegionKind, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirType, ZirWitnessDetail,
    alpha_hash_cert,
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
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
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

fn add_map_and_sum(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    nil: zed_intern::SymId,
) -> Result<(FuncId, FuncId), Box<dyn Error>> {
    let f_map = interner.intern("map_cov");
    let (mfid, mrid, mps) = b.begin_function(f_map, &[ParamSpec::new(f_unk())], false, sp())?;
    let (_, is_n) = b.emit_prim(mrid, PrimOp::AtomIs(nil), &[mps[0]], f_bool(), sp())?;
    let (br_r, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, c2) = b.emit_const(br_r, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, mhd) = b.emit_prim(br_r, PrimOp::Mul, &[hd, c2], f_int(), sp())?;
    let (_, rec) = b.emit_apply(br_r, ApplyTarget::Direct(mfid), &[tl], &[f_unk()], sp())?;
    let (_, cons) = b.emit_prim(br_r, PrimOp::TupleMake, &[mhd, rec[0]], f_unk(), sp())?;
    b.set_region_results(br_r, &[cons])?;
    let (br_b, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, nv) = b.emit_const(br_b, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_b, &[nv])?;
    let (_, mg) = b.emit_gamma(mrid, is_n, &[mps[0]], &[br_r, br_b], &[f_unk()], sp())?;
    b.set_region_results(mrid, &[mg[0]])?;

    let f_sum = interner.intern("sum_cov");
    let specs = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
    let (sfid, srid, sps) = b.begin_function(f_sum, &specs, false, sp())?;
    let (_, sis_n) = b.emit_prim(srid, PrimOp::AtomIs(nil), &[sps[0]], f_bool(), sp())?;
    let (sr, srp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (_, shd) = b.emit_prim(sr, PrimOp::TupleGet(0), &[srp[0]], f_int(), sp())?;
    let (_, stl) = b.emit_prim(sr, PrimOp::TupleGet(1), &[srp[0]], f_unk(), sp())?;
    let (_, nacc) = b.emit_prim(sr, PrimOp::Add, &[srp[1], shd], f_int(), sp())?;
    let (_, tail) = b.emit_apply(
        sr,
        ApplyTarget::Direct(sfid),
        &[stl, nacc],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(sr, &[tail[0]])?;
    let (sb, sbp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    b.set_region_results(sb, &[sbp[1]])?;
    let (_, sg) = b.emit_gamma(srid, sis_n, &sps, &[sr, sb], &[f_int()], sp())?;
    b.set_region_results(srid, &[sg[0]])?;
    Ok((mfid, sfid))
}

#[test]
fn rich_caller_clones_all_node_kinds_metadata_and_propagates_rev_callers() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let io = interner.intern("io");
    let err_a = interner.intern("err_a");
    let err_b = interner.intern("err_b");
    let f_st = EdgeFact::typed(ZirType::State(io));
    let mut b = ModuleBuilder::new();
    let (mfid, sfid) = add_map_and_sum(&mut b, &mut interner, nil)?;

    // Rich caller function containing a fusible RecDeforest site PLUS Lambda, Apply(Indirect),
    // LoadParam, ElseHandle (with 2 arms + Some default AND None default), PortCall (Read/Push/Sync),
    // Return, AliasClass::Region, ValueKeyPath (param + output + DynamicKey + TupleIndex),
    // NodeRemapInfo (Group), and an unreached pure node.
    let f_rich = interner.intern("rich_caller");
    let (rfid, rrid, rps) = b.begin_function(
        f_rich,
        &[
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_st.clone()),
            ParamSpec::new(f_map_int()),
        ],
        false,
        sp(),
    )?;
    // 1. Fusible RecDeforest site FIRST (zero intervening impure ops between prod & cons).
    let (_, mapped) = b.emit_apply(rrid, ApplyTarget::Direct(mfid), &[rps[0]], &[f_unk()], sp())?;
    let (_, z0) = b.emit_const(rrid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, fused_sum) = b.emit_apply(
        rrid,
        ApplyTarget::Direct(sfid),
        &[mapped[0], z0],
        &[f_int()],
        sp(),
    )?;

    // 2. LoadParam + unreached dead pure const.
    let (_, lp_v) = b.emit_load_param(rrid, 1, f_bool(), sp())?;
    let _dead_const = b.emit_const(rrid, ConstVal::Int(Int::from(77)), f_int(), sp())?;

    // 3. Lambda + Apply(Indirect) + AliasClass::Region on result.
    let (lam_r, lam_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c1) = b.emit_const(lam_r, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, inc) = b.emit_prim(lam_r, PrimOp::Add, &[lam_p[0], c1], f_int(), sp())?;
    b.set_region_results(lam_r, &[inc])?;
    let (_, lam_v) = b.emit_lambda(rrid, lam_r, 1, 1, &[], f_fn_int(), sp())?;
    let mut reg_fact = f_int();
    reg_fact.alias = AliasClass::Region(rrid);
    let (_, ind_out) = b.emit_apply(
        rrid,
        ApplyTarget::Indirect,
        &[lam_v, fused_sum[0]],
        &[reg_fact],
        sp(),
    )?;

    // 4. ElseHandle #1 (2 named arms + Some(default_arm)) and ElseHandle #2 (None default).
    let (eb1, ebp1) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    b.set_region_results(eb1, &[ebp1[0]])?;
    let (ea1, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
    )?;
    let (_, c10) = b.emit_const(ea1, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    b.set_region_results(ea1, &[c10])?;
    let (ea2, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
    )?;
    let (_, c20) = b.emit_const(ea2, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    b.set_region_results(ea2, &[c20])?;
    let (edef, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
    )?;
    let (_, c30) = b.emit_const(edef, ConstVal::Int(Int::from(30)), f_int(), sp())?;
    b.set_region_results(edef, &[c30])?;
    let (_, eh1) = b.emit_else_handle(
        rrid,
        eb1,
        &[
            ElseArm {
                atom: err_b,
                handler: ea2,
            },
            ElseArm {
                atom: err_a,
                handler: ea1,
            },
        ],
        Some(edef),
        &[ind_out[0]],
        &[f_int()],
        sp(),
    )?;

    let (eb2, ebp2) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    b.set_region_results(eb2, &[ebp2[0]])?;
    let (ea3, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
    )?;
    let (_, c40) = b.emit_const(ea3, ConstVal::Int(Int::from(40)), f_int(), sp())?;
    b.set_region_results(ea3, &[c40])?;
    let (_, eh2) = b.emit_else_handle(
        rrid,
        eb2,
        &[ElseArm {
            atom: err_a,
            handler: ea3,
        }],
        None,
        &[eh1[0]],
        &[f_int()],
        sp(),
    )?;

    // 5. PortCalls (Read, Push, Sync) threading state token linearly.
    let (_, pc1) = b.emit_port_call(
        rrid,
        io,
        PortOp::Read,
        &[rps[2]],
        &[f_int(), f_st.clone()],
        sp(),
    )?;
    let (_, pc2) = b.emit_port_call(
        rrid,
        io,
        PortOp::Push,
        &[pc1[1], eh2[0]],
        std::slice::from_ref(&f_st),
        sp(),
    )?;
    let (_, pc3) = b.emit_port_call(
        rrid,
        io,
        PortOp::Sync,
        &[pc2[0]],
        std::slice::from_ref(&f_st),
        sp(),
    )?;

    // 6. Early Return inside a Gamma branch + untouched Group remap + KeyPaths on param & output.
    let (gr0, grp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    b.set_region_results(gr0, &[grp0[0]])?;
    let (gr1, grp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let _ = b.emit_return(gr1, &[grp1[0]], sp())?;
    b.set_region_results(gr1, &[grp1[0]])?;
    let (_, gr_out) = b.emit_gamma(rrid, lp_v, &[eh2[0]], &[gr0, gr1], &[f_int()], sp())?;

    let mut grp_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    grp_cert.digest = alpha_hash_cert(&grp_cert, &interner);
    let (_, grp_v) = b.emit_group(rrid, rps[3], lam_v, grp_cert, None, f_map_int(), sp())?;
    b.attach_keypath(ValueKeyPath {
        value: rps[3],
        source: None,
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::Rank(0)]),
        origin: OriginDescriptor::synthetic(),
    })?;
    b.attach_keypath(ValueKeyPath {
        value: grp_v,
        source: Some(rps[3]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(gr_out[0]), KeyStep::Rank(1)]),
        origin: OriginDescriptor::synthetic(),
    })?;
    let (_, final_v) = b.emit_prim(rrid, PrimOp::Add, &[gr_out[0], pc1[0]], f_int(), sp())?;
    b.set_region_results(rrid, &[final_v, pc3[0], grp_v])?;

    // 7. Entry caller invoking `rich_caller` (exercises rev_callers propagation in module hasher)
    //    + a pure helper calling `rich_caller` without meta.
    let f_entry = interner.intern("entry");
    let (efid, erid, eps) = b.begin_function(
        f_entry,
        &[
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_st.clone()),
            ParamSpec::new(f_map_int()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(efid);
    let (_, call_r) = b.emit_apply(
        erid,
        ApplyTarget::Direct(rfid),
        &eps,
        &[f_int(), f_st, f_map_int()],
        sp(),
    )?;
    b.set_region_results(erid, &[call_r[0], call_r[1]])?;

    let module = b.finish();
    let cfg = RecFuseConfig::release();
    let res = optimize_rec_fuse(&module, &interner, &cfg)?;
    assert_eq!(res.stats.steps_applied, 1);
    let rep = verify_rec_fuse_cert(&module, &res.module, &res.cert, &interner)?;
    assert_eq!(rep.deforest_steps, 1);
    assert_eq!(res.module.remaps.len(), 1);
    assert_eq!(res.module.keypaths.len(), 2);
    Ok(())
}

#[test]
fn multi_func_mutual_scc_and_budget_and_rev_caller_propagation() -> TestRes {
    // Module with a 2-function mutual-recursion SCC (`even <-> odd`) + a 2-site fusible caller
    // + a wrapper calling the fusible caller (no metadata) so incremental hasher covers:
    // - `has_multi_scc` fallback path in `RecFuseModuleHasher::new` / `update_func`,
    // - `rev_callers` propagation when `has_multi_scc == false`,
    // - `max_fusions = 1` budget exhaustion.
    for include_mutual_scc in [false, true] {
        let mut interner = Interner::new();
        let nil = interner.intern("nil");
        let mut b = ModuleBuilder::new();
        let (mfid, sfid) = add_map_and_sum(&mut b, &mut interner, nil)?;

        if include_mutual_scc {
            let f_even = interner.intern("even");
            let f_odd = interner.intern("odd");
            let (ev_id, ev_r, ev_p) =
                b.begin_function(f_even, &[ParamSpec::new(f_int())], false, sp())?;
            let (od_id, od_r, od_p) =
                b.begin_function(f_odd, &[ParamSpec::new(f_int())], false, sp())?;
            let (_, ev_call) = b.emit_apply(
                ev_r,
                ApplyTarget::Direct(od_id),
                &[ev_p[0]],
                &[f_int()],
                sp(),
            )?;
            b.set_region_results(ev_r, &[ev_call[0]])?;
            let (_, od_call) = b.emit_apply(
                od_r,
                ApplyTarget::Direct(ev_id),
                &[od_p[0]],
                &[f_int()],
                sp(),
            )?;
            b.set_region_results(od_r, &[od_call[0]])?;
        }

        let f_work = interner.intern("work");
        let (wfid, wrid, wps) = b.begin_function(
            f_work,
            &[ParamSpec::new(f_unk()), ParamSpec::new(f_unk())],
            false,
            sp(),
        )?;
        let (_, m1) = b.emit_apply(wrid, ApplyTarget::Direct(mfid), &[wps[0]], &[f_unk()], sp())?;
        let (_, z0) = b.emit_const(wrid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, s1) = b.emit_apply(
            wrid,
            ApplyTarget::Direct(sfid),
            &[m1[0], z0],
            &[f_int()],
            sp(),
        )?;
        let (_, m2) = b.emit_apply(wrid, ApplyTarget::Direct(mfid), &[wps[1]], &[f_unk()], sp())?;
        let (_, s2) = b.emit_apply(
            wrid,
            ApplyTarget::Direct(sfid),
            &[m2[0], z0],
            &[f_int()],
            sp(),
        )?;
        let (_, sum) = b.emit_prim(wrid, PrimOp::Add, &[s1[0], s2[0]], f_int(), sp())?;
        b.set_region_results(wrid, &[sum])?;

        let f_entry = interner.intern("main");
        let (efid, erid, eps) = b.begin_function(
            f_entry,
            &[ParamSpec::new(f_unk()), ParamSpec::new(f_unk())],
            true,
            sp(),
        )?;
        b.set_entry(efid);
        let (_, wout) = b.emit_apply(erid, ApplyTarget::Direct(wfid), &eps, &[f_int()], sp())?;
        b.set_region_results(erid, &[wout[0]])?;
        let module = b.finish();

        // Full fusion + verification.
        let res = optimize_rec_fuse(&module, &interner, &RecFuseConfig::release())?;
        assert_eq!(res.stats.steps_applied, 2);
        assert!(!res.stats.budget_exhausted);
        verify_rec_fuse_cert(&module, &res.module, &res.cert, &interner)?;

        // Budget-capped (`max_fusions = 1`) fusion.
        let capped_cfg = RecFuseConfig {
            max_fusions: 1,
            ..RecFuseConfig::release()
        };
        let capped = optimize_rec_fuse(&module, &interner, &capped_cfg)?;
        assert_eq!(capped.stats.steps_applied, 1);
        assert!(capped.stats.budget_exhausted);
        verify_rec_fuse_cert(&module, &capped.module, &capped.cert, &interner)?;
    }
    Ok(())
}

#[test]
fn rich_caller_no_meta_covers_incremental_region_hasher() -> TestRes {
    // Metadata-free caller exercising ALL RVSDG NodeKinds through `RecFuseModuleHasher`
    // (`incremental_active = true`) + `RegionTreeHasher`: Lambda, Apply(Indirect), LoadParam,
    // ElseHandle (Some + None default), PortCall (Read/Push/Sync), Return, Purity::Impure,
    // and an unreached pure node.
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let io = interner.intern("io");
    let err_a = interner.intern("err_a");
    let err_b = interner.intern("err_b");
    let f_st = EdgeFact::typed(ZirType::State(io));
    let mut b = ModuleBuilder::new();
    let (mfid, sfid) = add_map_and_sum(&mut b, &mut interner, nil)?;

    let f_rich = interner.intern("rich_no_meta");
    let (rfid, rrid, rps) = b.begin_function(
        f_rich,
        &[
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_st.clone()),
        ],
        false,
        sp(),
    )?;
    let (_, mapped) = b.emit_apply(rrid, ApplyTarget::Direct(mfid), &[rps[0]], &[f_unk()], sp())?;
    let (_, z0) = b.emit_const(rrid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, fused_sum) = b.emit_apply(
        rrid,
        ApplyTarget::Direct(sfid),
        &[mapped[0], z0],
        &[f_int()],
        sp(),
    )?;

    let (_, lp_v) = b.emit_load_param(rrid, 1, f_bool(), sp())?;
    let _dead_const = b.emit_const(rrid, ConstVal::Int(Int::from(77)), f_int(), sp())?;

    let (lam_r, lam_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c1) = b.emit_const(lam_r, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, inc) = b.emit_prim(lam_r, PrimOp::Add, &[lam_p[0], c1], f_int(), sp())?;
    b.set_region_results(lam_r, &[inc])?;
    let (_, lam_v) = b.emit_lambda(rrid, lam_r, 1, 1, &[], f_fn_int(), sp())?;
    let mut imp_fact = f_int();
    imp_fact.purity = Purity::Impure;
    let (_, ind_out) = b.emit_apply(
        rrid,
        ApplyTarget::Indirect,
        &[lam_v, fused_sum[0]],
        &[imp_fact],
        sp(),
    )?;

    let (eb1, ebp1) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    b.set_region_results(eb1, &[ebp1[0]])?;
    let h_specs = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
    let (ea1, _) = b.create_region(RegionKind::ElseHandler, &h_specs)?;
    let (_, c10) = b.emit_const(ea1, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    b.set_region_results(ea1, &[c10])?;
    let (ea2, _) = b.create_region(RegionKind::ElseHandler, &h_specs)?;
    let (_, c20) = b.emit_const(ea2, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    b.set_region_results(ea2, &[c20])?;
    let (edef, _) = b.create_region(RegionKind::ElseHandler, &h_specs)?;
    let (_, c30) = b.emit_const(edef, ConstVal::Int(Int::from(30)), f_int(), sp())?;
    b.set_region_results(edef, &[c30])?;
    let (_, eh1) = b.emit_else_handle(
        rrid,
        eb1,
        &[
            ElseArm {
                atom: err_b,
                handler: ea2,
            },
            ElseArm {
                atom: err_a,
                handler: ea1,
            },
        ],
        Some(edef),
        &[ind_out[0]],
        &[f_int()],
        sp(),
    )?;

    let (eb2, ebp2) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    b.set_region_results(eb2, &[ebp2[0]])?;
    let (ea3, _) = b.create_region(RegionKind::ElseHandler, &h_specs)?;
    let (_, c40) = b.emit_const(ea3, ConstVal::Int(Int::from(40)), f_int(), sp())?;
    b.set_region_results(ea3, &[c40])?;
    let (_, eh2) = b.emit_else_handle(
        rrid,
        eb2,
        &[ElseArm {
            atom: err_a,
            handler: ea3,
        }],
        None,
        &[eh1[0]],
        &[f_int()],
        sp(),
    )?;

    let (_, pc1) = b.emit_port_call(
        rrid,
        io,
        PortOp::Read,
        &[rps[2]],
        &[f_int(), f_st.clone()],
        sp(),
    )?;
    let (_, pc2) = b.emit_port_call(
        rrid,
        io,
        PortOp::Push,
        &[pc1[1], eh2[0]],
        std::slice::from_ref(&f_st),
        sp(),
    )?;
    let (_, pc3) = b.emit_port_call(
        rrid,
        io,
        PortOp::Sync,
        &[pc2[0]],
        std::slice::from_ref(&f_st),
        sp(),
    )?;

    let (gr0, grp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    b.set_region_results(gr0, &[grp0[0]])?;
    let (gr1, grp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let _ = b.emit_return(gr1, &[grp1[0]], sp())?;
    b.set_region_results(gr1, &[grp1[0]])?;
    let (_, gr_out) = b.emit_gamma(rrid, lp_v, &[eh2[0]], &[gr0, gr1], &[f_int()], sp())?;
    let (_, final_v) = b.emit_prim(rrid, PrimOp::Add, &[gr_out[0], pc1[0]], f_int(), sp())?;
    b.set_region_results(rrid, &[final_v, pc3[0]])?;

    let f_entry = interner.intern("main_no_meta");
    let (efid, erid, eps) = b.begin_function(
        f_entry,
        &[
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_st.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(efid);
    let (_, call_r) = b.emit_apply(
        erid,
        ApplyTarget::Direct(rfid),
        &eps,
        &[f_int(), f_st],
        sp(),
    )?;
    b.set_region_results(erid, &[call_r[0], call_r[1]])?;

    let module = b.finish();
    let res = optimize_rec_fuse(&module, &interner, &RecFuseConfig::default())?;
    assert_eq!(res.stats.steps_applied, 1);
    verify_rec_fuse_cert(&module, &res.module, &res.cert, &interner)?;
    Ok(())
}

#[test]
fn config_guards_invalid_zir_and_analyze_meta_and_nil_dispatch_edges() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");

    // 1. Invalid ZIR propagates RecFuseError::InvalidZir.
    let bad = ZirModule {
        entry: Some(FuncId(99)),
        ..ZirModule::default()
    };
    assert!(matches!(
        optimize_rec_fuse(&bad, &interner, &RecFuseConfig::release()),
        Err(RecFuseError::InvalidZir(_))
    ));

    // 2. Config short-circuit branches: max_fusions=0, all flags disabled, verify_after=false.
    let mut b = ModuleBuilder::new();
    let (mfid, sfid) = add_map_and_sum(&mut b, &mut interner, nil)?;
    let (efid, erid, eps) =
        b.begin_function(interner.intern("e"), &[ParamSpec::new(f_unk())], true, sp())?;
    b.set_entry(efid);
    let (_, m1) = b.emit_apply(erid, ApplyTarget::Direct(mfid), &[eps[0]], &[f_unk()], sp())?;
    let (_, z0) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, s1) = b.emit_apply(
        erid,
        ApplyTarget::Direct(sfid),
        &[m1[0], z0],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(erid, &[s1[0]])?;
    let module = b.finish();

    let cfg_zero = RecFuseConfig {
        max_fusions: 0,
        verify_after: false,
        emit_binary_cert: false,
        ..RecFuseConfig::release()
    };
    let r0 = optimize_rec_fuse(&module, &interner, &cfg_zero)?;
    assert_eq!(r0.stats.steps_applied, 0);
    assert!(r0.cert_bytes.is_none());

    let cfg_off = RecFuseConfig {
        enable_deforest: false,
        enable_trmc_stage_fuse: false,
        enable_container_fuse: false,
        ..RecFuseConfig::release()
    };
    let roff = optimize_rec_fuse(&module, &interner, &cfg_off)?;
    assert_eq!(roff.stats.steps_applied, 0);

    // 3. `region_has_meta == true` (both KeyPath & Group remap) and `detect_nil_dispatch`
    //    `Ne` / swapped `ins[1] == target` / non-atom Eq / wrong-target Eq branches.
    let mut bm = ModuleBuilder::new();
    let (pm, pmr, pmp) = bm.begin_function(
        interner.intern("meta_trmc"),
        &[ParamSpec::new(f_unk())],
        false,
        sp(),
    )?;
    let (_, nil_c) = bm.emit_const(pmr, ConstVal::Atom(nil), f_unk(), sp())?;
    let (_, ne_p) = bm.emit_prim(pmr, PrimOp::Ne, &[nil_c, pmp[0]], f_bool(), sp())?;
    let (b_nil, _) = bm.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, nc2) = bm.emit_const(b_nil, ConstVal::Atom(nil), f_unk(), sp())?;
    bm.set_region_results(b_nil, &[nc2])?;
    let (b_rec, brp) = bm.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, hd) = bm.emit_prim(b_rec, PrimOp::TupleGet(0), &[brp[0]], f_int(), sp())?;
    let (_, tl) = bm.emit_prim(b_rec, PrimOp::TupleGet(1), &[brp[0]], f_unk(), sp())?;
    let (_, rec) = bm.emit_apply(b_rec, ApplyTarget::Direct(pm), &[tl], &[f_unk()], sp())?;
    let (_, cons) = bm.emit_prim(b_rec, PrimOp::TupleMake, &[hd, rec[0]], f_unk(), sp())?;
    bm.set_region_results(b_rec, &[cons])?;
    let (_, pg) = bm.emit_gamma(pmr, ne_p, &[pmp[0]], &[b_nil, b_rec], &[f_unk()], sp())?;
    bm.set_region_results(pmr, &[pg[0]])?;
    bm.attach_keypath(ValueKeyPath {
        value: pmp[0],
        source: None,
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::Rank(0)]),
        origin: OriginDescriptor::synthetic(),
    })?;

    // Function with non-target Eq and non-atom Eq inside Gamma to hit nil_dispatch negatives.
    let (nfn, nfr, nfp) = bm.begin_function(
        interner.intern("non_nil_eq"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    bm.set_entry(nfn);
    let (_, c9) = bm.emit_const(nfr, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    let (_, eq_bad) = bm.emit_prim(nfr, PrimOp::Eq, &[nfp[1], c9], f_bool(), sp())?;
    let (nb0, nbp0) = bm.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    bm.set_region_results(nb0, &[nbp0[0]])?;
    let (nb1, nbp1) = bm.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    bm.set_region_results(nb1, &[nbp1[0]])?;
    let (_, ng) = bm.emit_gamma(nfr, eq_bad, &[nfp[0]], &[nb0, nb1], &[f_int()], sp())?;
    bm.set_region_results(nfr, &[ng[0]])?;

    let m_meta = bm.finish();
    let rm = optimize_rec_fuse(&m_meta, &interner, &RecFuseConfig::release())?;
    assert_eq!(rm.stats.steps_applied, 0);
    Ok(())
}
