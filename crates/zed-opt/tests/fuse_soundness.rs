//! Soundness, High-ZIR morphism (`Reindex`/`Discard`/`Group`/`PrefixScan`),
//! Entry-10 `is_affine == false` XOR bit-swizzle guard, multi-use escape,
//! impure `PortCall` barrier, strict IEEE `f64` `#canonicalTree`, `--debug`
//! suppression, and budget exhaustion tests + negative controls for
//! `R3-03a2/weld-fuse`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::{Determinism, FuseConfig, OptError, PipelineOptConfig, fuse_module, optimize_module};
use zed_span::Span;
use zed_verify::{BuilderKind, decode_verify_cert, encode_verify_cert, validate_verify_cert};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform, ModuleBuilder,
    NodeKind, NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp, PrimOp, Purity, RegionId,
    RegionKind, RemapMoveKind, ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType,
    ZirWitnessDetail, alpha_hash_cert, plan_module_rc, validate_module, verify_rc_balance,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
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
        digest: zed_hash::Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn emit_unary_int_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    op: PrimOp,
    rhs: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(lr, ConstVal::Int(Int::from(rhs)), f_int(), sp())?;
    let (_, res) = b.emit_prim(lr, op, &[lp[0], c], f_int(), sp())?;
    b.set_region_results(lr, &[res])?;
    let (_, lam) = b.emit_lambda(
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
    )?;
    Ok(lam)
}

fn emit_pred_gt_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arity: usize,
    thr: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(RegionKind::Lambda, &vec![ParamSpec::new(f_int()); arity])?;
    let (_, c) = b.emit_const(lr, ConstVal::Int(Int::from(thr)), f_int(), sp())?;
    let (_, gt) = b.emit_prim(lr, PrimOp::Gt, &[lp[arity - 1], c], f_bool(), sp())?;
    b.set_region_results(lr, &[gt])?;
    let (_, lam) = b.emit_lambda(
        rid,
        lr,
        u32::try_from(arity)?,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int; arity],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    Ok(lam)
}

fn emit_simple_map_theta(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    is_range: bool,
) -> Result<ValueId, Box<dyn Error>> {
    let (len_op, get_op) = if is_range {
        (PrimOp::RangeLen, PrimOp::RangeGet)
    } else {
        (PrimOp::ArrayLen, PrimOp::ArrayGet)
    };
    let (_, len) = b.emit_prim(rid, len_op, &[src], f_int(), sp())?;
    let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[zero, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, x) = b.emit_prim(tb, get_op, &[src, tp[0]], f_int(), sp())?;
    let (_, c2) = b.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Mul, &[x, c2], f_int(), sp())?;
    let (_, next_acc) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, next_acc])?;
    let (_, touts) = b.emit_theta(lb, tb, &[zero, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    Ok(gouts[0])
}

fn emit_simple_sum_theta(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    use_idx_in_acc: bool,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[zero, len], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[zero])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let term = if use_idx_in_acc {
        b.emit_prim(tb, PrimOp::Add, &[x, tp[0]], f_int(), sp())?.1
    } else {
        x
    };
    let (_, next_acc) = b.emit_prim(tb, PrimOp::Add, &[tp[1], term], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, next_acc])?;
    let (_, touts) = b.emit_theta(lb, tb, &[zero, zero], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok(gouts[0])
}

// ============================================================================
// 1. Entry-10 Non-Affine GF(2) XOR Swizzle Guard vs Affine Entry-5 Bijection
// ============================================================================

#[test]
fn entry10_non_affine_xor_swizzle_blocks_linear_stride_stepping() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    // Case A: Non-affine Entry-10 GF(2) XOR swizzle (width=3, involutory [0b101, 0b010, 0b100]).
    let xor_cert = make_cert(
        &interner,
        ZirCatalogEntry::BitSwizzleAffine,
        ZirWitnessDetail::BitSwizzle {
            width_bits: 3,
            basis_masks: vec![0b101, 0b010, 0b100],
            inverse_masks: vec![0b101, 0b010, 0b100],
            outer_affine: None,
        },
    );
    assert!(!xor_cert.is_affine());

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
    b.set_entry(fid);
    let key_xor = emit_unary_int_lambda(&mut b, rid, PrimOp::BitXor, 5)?;
    let val_add = emit_unary_int_lambda(&mut b, rid, PrimOp::Add, 1)?;
    let pred = emit_pred_gt_lambda(&mut b, rid, 2, 0)?;
    let (rnid, reidx) = b.emit_prim(
        rid,
        PrimOp::Reindex,
        &[ps[0], key_xor, val_add],
        f_map_int(),
        sp(),
    )?;
    let (dnid, disc) = b.emit_prim(rid, PrimOp::Discard, &[reidx, pred], f_map_int(), sp())?;
    b.set_region_results(rid, &[disc])?;
    let mut m_xor = b.finish();
    m_xor.remaps.push(NodeRemapInfo {
        node: rnid,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: true,
        },
        cert: Some(xor_cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    m_xor.remaps.push(NodeRemapInfo {
        node: dnid,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let res_xor = fuse_module(&m_xor, &interner, &FuseConfig::release())?;
    validate_module(&res_xor.module)?;
    verify_rc_balance(&res_xor.module, &plan_module_rc(&res_xor.module)?)?;
    validate_verify_cert(&res_xor.cert)?;
    assert_eq!(res_xor.plans.len(), 1);
    let p_xor = &res_xor.plans[0];
    assert_eq!(p_xor.builder, BuilderKind::Appender);
    assert!(p_xor.has_layout_bijection);
    assert!(
        !p_xor.is_affine_layout,
        "Entry-10 XOR swizzle MUST set is_affine_layout=false"
    );
    assert!(
        !p_xor.linear_stride_eligible,
        "Entry-10 XOR swizzle MUST forbid linear stride stepping"
    );
    // Exact BitXor key computation MUST be preserved in fused IR!
    assert!(
        res_xor
            .module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::BitXor))),
        "expected exact BitXor preserved in Entry-10 fused loop"
    );

    // Case B: Affine Entry-5 bijection (slope=2, offset=3) permits linear stride stepping!
    let aff_cert = make_cert(
        &interner,
        ZirCatalogEntry::StrictMonotone,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(2),
            offset: Int::from(3),
        },
    );
    assert!(aff_cert.is_affine());
    let mut b2 = ModuleBuilder::new();
    let (fid2, rid2, ps2) = b2.begin_function(f, &[ParamSpec::new(f_map_int())], true, sp())?;
    b2.set_entry(fid2);
    let k_aff = emit_unary_int_lambda(&mut b2, rid2, PrimOp::Mul, 2)?;
    let pred2 = emit_pred_gt_lambda(&mut b2, rid2, 1, 0)?;
    let (rn2, r2) = b2.emit_prim(rid2, PrimOp::Reindex, &[ps2[0], k_aff], f_map_int(), sp())?;
    let (dn2, d2) = b2.emit_prim(rid2, PrimOp::Discard, &[r2, pred2], f_map_int(), sp())?;
    b2.set_region_results(rid2, &[d2])?;
    let mut m_aff = b2.finish();
    m_aff.remaps.push(NodeRemapInfo {
        node: rn2,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(aff_cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    m_aff.remaps.push(NodeRemapInfo {
        node: dn2,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let res_aff = fuse_module(&m_aff, &interner, &FuseConfig::release())?;
    validate_module(&res_aff.module)?;
    verify_rc_balance(&res_aff.module, &plan_module_rc(&res_aff.module)?)?;
    assert!(res_aff.plans[0].is_affine_layout);
    assert!(res_aff.plans[0].linear_stride_eligible);
    Ok(())
}

// ============================================================================
// 2. High-ZIR Group (1-arg & 2-arg), Range Source, and Scalar PrefixScan Fold
// ============================================================================

#[test]
fn high_zir_group_range_source_and_scalar_scan_fusion() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    // A: Reindex(Identity, val_fn) -> High-ZIR Group (1-arg & 2-arg key_fn) -> GroupMerger
    for key_arity in [1usize, 2usize] {
        let id_cert = make_cert(
            &interner,
            ZirCatalogEntry::Identity,
            ZirWitnessDetail::Identity,
        );
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (ir, ip) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(ir, &[ip[0]])?;
        let (_, id_lam) = b.emit_lambda(
            rid,
            ir,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let val_fn = emit_unary_int_lambda(&mut b, rid, PrimOp::Add, 1)?;
        let (rn, r_out) = b.emit_prim(
            rid,
            PrimOp::Reindex,
            &[ps[0], id_lam, val_fn],
            f_arr_int(),
            sp(),
        )?;
        let (kr, kp) = b.create_region(
            RegionKind::Lambda,
            &vec![ParamSpec::new(f_int()); key_arity],
        )?;
        let (_, c2) = b.emit_const(kr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, km) = b.emit_prim(kr, PrimOp::Mod, &[kp[key_arity - 1], c2], f_int(), sp())?;
        b.set_region_results(kr, &[km])?;
        let (_, k_lam) = b.emit_lambda(
            rid,
            kr,
            u32::try_from(key_arity)?,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int; key_arity],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (gn, grp) = b.emit_prim(rid, PrimOp::Group, &[r_out, k_lam], f_map_map(), sp())?;
        b.set_region_results(rid, &[grp])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: true,
            },
            cert: Some(id_cert),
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
        let res = fuse_module(&m, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        verify_rc_balance(&res.module, &plan_module_rc(&res.module)?)?;
        validate_verify_cert(&res.cert)?;
        assert_eq!(res.plans[0].builder, BuilderKind::GroupMerger);
        let decoded = decode_verify_cert(&encode_verify_cert(&res.cert))?;
        assert_eq!(decoded, res.cert);
    }

    // B: Range source -> map Theta -> Array-output PrefixScan (Merger), plus scalar negative control
    {
        let f_rng = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_rng)], true, sp())?;
        b.set_entry(fid);
        let mapped = emit_simple_map_theta(&mut b, rid, ps[0], true)?;
        let (sr, sps) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, add) = b.emit_prim(sr, PrimOp::Add, &[sps[0], sps[1]], f_int(), sp())?;
        b.set_region_results(sr, &[add])?;
        let (_, step) = b.emit_lambda(
            rid,
            sr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, fold) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[mapped, fl, step, z0],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[fold])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        verify_rc_balance(&res.module, &plan_module_rc(&res.module)?)?;
        assert_eq!(res.plans[0].builder, BuilderKind::Merger);
    }
    Ok(())
}

// ============================================================================
// 3. Mandatory Negative Controls (ALL Soundness Guards Must Reject!)
// ============================================================================

#[test]
fn refuses_impure_port_barriers_failing_bodies_and_escaped_intermediates() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let log_port = interner.intern("log");
    let mut f_state = EdgeFact::typed(ZirType::State(log_port));
    f_state.purity = Purity::Impure;

    // 1. Impure PortCall between two sibling horizontal loops refuses horizontal fusion!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_state.clone())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let s1 = emit_simple_sum_theta(&mut b, rid, ps[0], false)?;
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, p_outs) = b.emit_port_call(
            rid,
            log_port,
            PortOp::Push,
            &[ps[1], c1],
            &[f_state.clone()],
            sp(),
        )?;
        let s2 = emit_simple_sum_theta(&mut b, rid, ps[0], false)?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[s1, s2], f_int(), sp())?;
        b.set_region_results(rid, &[p_outs[0], sum])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(
            res.stats.fusions_applied, 0,
            "must refuse across PortCall barrier"
        );
    }

    // 2. Failing body (unguarded Div by dynamic param) refuses fusion!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[zero, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, div) = b.emit_prim(tb, PrimOp::Div, &[x, ps[1]], f_int(), sp())?;
        let (_, pushed) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], div], f_arr_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, pushed])?;
        let (_, touts) = b.emit_theta(lb, tb, &[zero, init], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (_, mid) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
        let sum = emit_simple_sum_theta(&mut b, rid, mid[0], false)?;
        b.set_region_results(rid, &[sum])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(
            res.stats.fusions_applied, 0,
            "must refuse unguarded failing Div"
        );
    }

    // 3. Escaped multi-use intermediate: returned in (mid, sum(mid)) OR cited by keypaths!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let mid = emit_simple_map_theta(&mut b, rid, ps[0], false)?;
        let sum = emit_simple_sum_theta(&mut b, rid, mid, false)?;
        let (_, tup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[mid, sum],
            EdgeFact::typed(ZirType::Tuple(vec![
                ZirType::Array(Box::new(ZirType::Int)),
                ZirType::Int,
            ])),
            sp(),
        )?;
        b.set_region_results(rid, &[tup])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(
            res.stats.fusions_applied, 0,
            "must refuse escaped intermediate"
        );
    }
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let mid = emit_simple_map_theta(&mut b, rid, ps[0], false)?;
        let sum = emit_simple_sum_theta(&mut b, rid, mid, false)?;
        b.set_region_results(rid, &[sum])?;
        let mut m = b.finish();
        m.keypaths.push(ValueKeyPath::derived(
            sum,
            mid,
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::DynamicKey(mid)]),
            OriginDescriptor::synthetic(),
        ));
        let res = fuse_module(&m, &interner, &FuseConfig::release())?;
        assert_eq!(
            res.stats.fusions_applied, 0,
            "must refuse keypath-referenced intermediate"
        );
    }
    Ok(())
}

#[test]
fn refuses_strict_ieee_tree_scan_debug_mode_index_shift_and_enforces_budget() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    // 1. Strict IEEE f64 #canonicalTree PrefixScan refused under BitIdentical, allowed under Nondeterministic!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_f64())], true, sp())?;
        b.set_entry(fid);
        let (pr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_f64())])?;
        let (_, bt) = b.emit_const(pr, ConstVal::Bool(true), f_bool(), sp())?;
        b.set_region_results(pr, &[bt])?;
        let (_, plam) = b.emit_lambda(
            rid,
            pr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::F64],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dnid, disc) = b.emit_prim(
            rid,
            PrimOp::Discard,
            &[ps[0], plam],
            EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::F64))),
            sp(),
        )?;
        let (sr, sps) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_f64()), ParamSpec::new(f_f64())],
        )?;
        let (_, fadd) = b.emit_prim(sr, PrimOp::Add, &[sps[0], sps[1]], f_f64(), sp())?;
        b.set_region_results(sr, &[fadd])?;
        let (_, slam) = b.emit_lambda(
            rid,
            sr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::F64, ZirType::F64],
                results: vec![ZirType::F64],
            }),
            sp(),
        )?;
        // strategy=1 (#canonicalTree) << 2 | has_init(16) = 20
        let (_, fl_v) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (_, f0) = b.emit_const(rid, ConstVal::F64(CanonF64::new(0.0)), f_f64(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[disc, fl_v, slam, f0],
            f_arr_f64(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dnid,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let strict_res = fuse_module(&m, &interner, &FuseConfig::release())?;
        assert_eq!(
            strict_res.stats.fusions_applied, 0,
            "must refuse #canonicalTree f64 scan"
        );

        let mut relaxed = FuseConfig::release();
        relaxed.determinism = Determinism::Nondeterministic;
        let relaxed_res = fuse_module(&m, &interner, &relaxed)?;
        assert_eq!(relaxed_res.stats.fusions_applied, 1);
    }

    // 2. Index-dependent consumer after filter refuses fusion (protects against index shift!).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let pred = emit_pred_gt_lambda(&mut b, rid, 1, 0)?;
        let (dnid, disc) = b.emit_prim(rid, PrimOp::Discard, &[ps[0], pred], f_arr_int(), sp())?;
        let sum_idx = emit_simple_sum_theta(&mut b, rid, disc, true)?;
        b.set_region_results(rid, &[sum_idx])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dnid,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = fuse_module(&m, &interner, &FuseConfig::release())?;
        assert_eq!(
            res.stats.fusions_applied, 0,
            "must refuse index-dependent consumer after Discard"
        );
    }

    // 3. --debug (OptLevel::Fast), budget_exhausted, builder toggles, horizontal dominance, and InvalidZir!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let m1 = emit_simple_map_theta(&mut b, rid, ps[0], false)?;
        let s1 = emit_simple_sum_theta(&mut b, rid, m1, false)?;
        let m2 = emit_simple_map_theta(&mut b, rid, ps[0], false)?;
        let s2 = emit_simple_sum_theta(&mut b, rid, m2, false)?;
        let (_, total) = b.emit_prim(rid, PrimOp::Add, &[s1, s2], f_int(), sp())?;
        b.set_region_results(rid, &[total])?;
        let module = b.finish();

        // --debug suppresses all fusion
        let dbg = fuse_module(&module, &interner, &FuseConfig::debug_fast())?;
        assert_eq!(dbg.stats.fusions_applied, 0);
        assert_eq!(dbg.stats.passes_run, 0);
        let pipe_dbg = optimize_module(&module, &interner, &PipelineOptConfig::debug_fast())?;
        assert_eq!(pipe_dbg.fuse_stats.fusions_applied, 0);

        // max_fusions = 1 sets budget_exhausted and keeps cert valid
        let mut b1 = FuseConfig::release();
        b1.max_fusions = 1;
        let r1 = fuse_module(&module, &interner, &b1)?;
        validate_verify_cert(&r1.cert)?;
        assert_eq!(r1.stats.fusions_applied, 1);
        assert!(r1.stats.budget_exhausted);

        // max_fusions = 0 immediately exhausts budget with 0 fusions
        let mut b0 = FuseConfig::release();
        b0.max_fusions = 0;
        let r0 = fuse_module(&module, &interner, &b0)?;
        assert_eq!(r0.stats.fusions_applied, 0);
        assert!(r0.stats.budget_exhausted);

        // Disabling Merger and Horizontal leaves 0 fusions on map->sum
        let mut disabled = FuseConfig::release();
        disabled.enable_merger = false;
        disabled.enable_horizontal = false;
        let rd = fuse_module(&module, &interner, &disabled)?;
        assert_eq!(rd.stats.fusions_applied, 0);
    }

    // 4. Horizontal dominance barrier: node between loop0 & loop1 uses loop0 output -> refused!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let s1 = emit_simple_sum_theta(&mut b, rid, ps[0], false)?;
        let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, mid_use) = b.emit_prim(rid, PrimOp::Add, &[s1, c5], f_int(), sp())?;
        let s2 = emit_simple_sum_theta(&mut b, rid, ps[0], false)?;
        let (_, out) = b.emit_prim(rid, PrimOp::Add, &[mid_use, s2], f_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(res.stats.horizontal_fusions, 0);
    }

    // 5. Invalid ZIR returns OptError::InvalidZir for both fuse_module and optimize_module.
    let mut bad = ZirModule::new();
    bad.entry = Some(zed_zir::FuncId(99));
    assert!(matches!(
        fuse_module(&bad, &interner, &FuseConfig::release()),
        Err(OptError::InvalidZir(_))
    ));
    assert!(matches!(
        optimize_module(&bad, &interner, &PipelineOptConfig::release()),
        Err(OptError::InvalidZir(_))
    ));
    Ok(())
}

#[test]
fn extra_guard_edges_set_root_multi_op_scan_and_unsafe_prim() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    // 1. Unsupported root source `Set(Int)` into High-ZIR Discard -> Discard hits `source_kind_of -> None`!
    {
        let f_set = EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)));
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_set)], true, sp())?;
        b.set_entry(fid);
        let pl = emit_pred_gt_lambda(&mut b, rid, 1, 0)?;
        let (d1n, d1) = b.emit_prim(rid, PrimOp::Discard, &[ps[0], pl], f_map_int(), sp())?;
        let (d2n, d2) = b.emit_prim(rid, PrimOp::Discard, &[d1, pl], f_map_int(), sp())?;
        b.set_region_results(rid, &[d2])?;
        let mut m = b.finish();
        for nid in [d1n, d2n] {
            m.remaps.push(NodeRemapInfo {
                node: nid,
                op: ZirRemapOp::Discard { top_down: false },
                cert: None,
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }
        assert_eq!(
            fuse_module(&m, &interner, &FuseConfig::release())?
                .stats
                .fusions_applied,
            0
        );
    }

    // 2. `#canonicalTree` PrefixScan with multi-op `|a, b| (a + b) + 1`, const `|a, b| 7`,
    //    unary `|a, b| -a`, and carrier-mismatch `|a, b| a == b` are ALL refused!
    for mode in [0u8, 1u8, 2u8, 3u8] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let mid = emit_simple_map_theta(&mut b, rid, ps[0], false)?;
        let (sr, sp2) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (res_v, res_ty) = match mode {
            0 => {
                let (_, s) = b.emit_prim(sr, PrimOp::Add, &[sp2[0], sp2[1]], f_int(), sp())?;
                let (_, c1) = b.emit_const(sr, ConstVal::Int(Int::one()), f_int(), sp())?;
                (
                    b.emit_prim(sr, PrimOp::Add, &[s, c1], f_int(), sp())?.1,
                    ZirType::Int,
                )
            }
            1 => (
                b.emit_const(sr, ConstVal::Int(Int::from(7)), f_int(), sp())?
                    .1,
                ZirType::Int,
            ),
            2 => (
                b.emit_prim(sr, PrimOp::Neg, &[sp2[0]], f_int(), sp())?.1,
                ZirType::Int,
            ),
            _ => (
                b.emit_prim(sr, PrimOp::Eq, &[sp2[0], sp2[1]], f_bool(), sp())?
                    .1,
                ZirType::Bool,
            ),
        };
        b.set_region_results(sr, &[res_v])?;
        let (_, step) = b.emit_lambda(
            rid,
            sr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![res_ty],
            }),
            sp(),
        )?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[mid, fl, step, z],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        assert_eq!(
            fuse_module(&b.finish(), &interner, &FuseConfig::release())?
                .stats
                .fusions_applied,
            0
        );
    }

    // 3. Unguarded `ArrayGet` on a second array AND `PortCall` inside ThetaBody are refused!
    {
        let log = interner.intern("log");
        let f_st = EdgeFact::typed(ZirType::State(log));
        for is_port in [false, true] {
            let mut b = ModuleBuilder::new();
            let (fid, rid, ps) = b.begin_function(
                f,
                &[
                    ParamSpec::new(f_arr_int()),
                    ParamSpec::new(f_arr_int()),
                    ParamSpec::new(f_st.clone()),
                ],
                true,
                sp(),
            )?;
            b.set_entry(fid);
            let mid = emit_simple_map_theta(&mut b, rid, ps[0], false)?;
            let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
            let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
            let acc_init = if is_port { ps[2] } else { z };
            let acc_fact = if is_port { f_st.clone() } else { f_int() };
            let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(eb, &[acc_init])?;
            let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (tb, tp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(acc_fact.clone())],
            )?;
            let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?;
            let next_acc = if is_port {
                b.emit_port_call(
                    tb,
                    log,
                    PortOp::Push,
                    &[tp[1], x],
                    std::slice::from_ref(&f_st),
                    sp(),
                )?
                .1[0]
            } else {
                let (_, y) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[1], tp[0]], f_int(), sp())?;
                let (_, xy) = b.emit_prim(tb, PrimOp::Add, &[x, y], f_int(), sp())?;
                b.emit_prim(tb, PrimOp::Add, &[tp[1], xy], f_int(), sp())?.1
            };
            let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
            let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
            b.set_region_results(tb, &[cont, ni, next_acc])?;
            let (_, t) =
                b.emit_theta(lb, tb, &[z, acc_init], &[f_int(), acc_fact.clone()], sp())?;
            b.set_region_results(lb, &[t[1]])?;
            let (_, g) = b.emit_gamma(rid, has, &[], &[eb, lb], &[acc_fact], sp())?;
            b.set_region_results(rid, &[g[0]])?;
            assert_eq!(
                fuse_module(&b.finish(), &interner, &FuseConfig::release())?
                    .stats
                    .fusions_applied,
                0
            );
        }
    }
    Ok(())
}
