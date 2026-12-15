//! Adversarial audit and coverage closure tests for `zed-zir` (Part A):
//! AD VJP cotangent normalization/addition/outer-lifting, binary/text codecs
//! for `WorkSpan` and `TargetHasIntrinsic`, IR/plan helpers, FFI metadata, and
//! function hashing.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::CanonF64;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, CodecError, ConstVal, CostHint, EdgeFact, IntrinsicId, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ValueId, VjpConfig, ZirFfiPrim, ZirFfiRetRefinement, ZirForeignImport,
    ZirType, alpha_hash_func, alpha_hash_module, decode_binary, decode_text, encode_binary,
    encode_text, validate_module, vjp_function,
};

type Res = Result<(), Box<dyn Error>>;

fn prim(
    mb: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    op: PrimOp,
    ins: &[ValueId],
    ty: ZirType,
    sp: Span,
) -> Result<ValueId, Box<dyn Error>> {
    Ok(mb.emit_prim(r, op, ins, EdgeFact::typed(ty), sp)?.1)
}

#[test]
fn vjp_normalizes_tuple_and_record_with_array_and_adds_record_cotangents() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let f_sym = interner.intern("f");
    let k_x = interner.intern("x");
    let k_a = interner.intern("a");

    // 1. Tuple containing (f64, [f64]): exercises push_norm_tuple + pack_norm_tuple + Unit/zero elision.
    let arr_ty = ZirType::Array(Box::new(ZirType::F64));
    let tup_ty = ZirType::Tuple(vec![ZirType::F64, arr_ty.clone()]);
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) = mb.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, tup_ty),
            ParamSpec::typed(None, ZirType::Unit),
        ],
        true,
        sp,
    )?;
    let s0 = prim(&mut mb, b, PrimOp::TupleGet(0), &[p[0]], ZirType::F64, sp)?;
    let arr = prim(&mut mb, b, PrimOp::TupleGet(1), &[p[0]], arr_ty.clone(), sp)?;
    let c0 = mb
        .emit_const(
            b,
            ConstVal::Int(0.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?
        .1;
    let elem = prim(&mut mb, b, PrimOp::ArrayGet, &[arr, c0], ZirType::F64, sp)?;
    let sum = prim(&mut mb, b, PrimOp::Add, &[s0, elem], ZirType::F64, sp)?;
    mb.set_region_results(b, &[sum])?;
    mb.set_entry(fid);
    let m = mb.finish();
    validate_module(&m)?;
    let cfg = VjpConfig::reals(nd);
    let r = vjp_function(&m, fid, &cfg)?;
    validate_module(&r.module)?;

    // 2. Record containing { x: f64, a: [f64] } used twice: exercises push_norm_record,
    //    pack_norm_record, AND Record+Record cotangent addition in cotan_add.rs.
    let rec_ty = ZirType::Record(vec![(k_x, ZirType::F64), (k_a, arr_ty.clone())]);
    let mut mb2 = ModuleBuilder::new();
    let (fid2, b2, p2) = mb2.begin_function(f_sym, &[ParamSpec::typed(None, rec_ty)], true, sp)?;
    let rx1 = prim(
        &mut mb2,
        b2,
        PrimOp::RecordGet(k_x),
        &[p2[0]],
        ZirType::F64,
        sp,
    )?;
    let rx2 = prim(
        &mut mb2,
        b2,
        PrimOp::RecordGet(k_x),
        &[p2[0]],
        ZirType::F64,
        sp,
    )?;
    let ra = prim(&mut mb2, b2, PrimOp::RecordGet(k_a), &[p2[0]], arr_ty, sp)?;
    let c0_2 = mb2
        .emit_const(
            b2,
            ConstVal::Int(0.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?
        .1;
    let re = prim(
        &mut mb2,
        b2,
        PrimOp::ArrayGet,
        &[ra, c0_2],
        ZirType::F64,
        sp,
    )?;
    let s1 = prim(&mut mb2, b2, PrimOp::Add, &[rx1, rx2], ZirType::F64, sp)?;
    let s2 = prim(&mut mb2, b2, PrimOp::Add, &[s1, re], ZirType::F64, sp)?;
    mb2.set_region_results(b2, &[s2])?;
    mb2.set_entry(fid2);
    let m2 = mb2.finish();
    validate_module(&m2)?;
    let r2 = vjp_function(&m2, fid2, &cfg)?;
    validate_module(&r2.module)?;
    Ok(())
}

#[test]
fn vjp_lift_outer_theta_lambda_and_const_in_gamma_branch() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let f_sym = interner.intern("f");

    let mut mb = ModuleBuilder::new();
    let (fid, b, p) = mb.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    let c_zero = mb
        .emit_const(
            b,
            ConstVal::Int(0.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?
        .1;
    let (tb, tp) = mb.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let c_false = mb
        .emit_const(
            tb,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?
        .1;
    let c_one = mb
        .emit_const(
            tb,
            ConstVal::Int(1.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?
        .1;
    let next_i = prim(&mut mb, tb, PrimOp::Add, &[tp[0], c_one], ZirType::Int, sp)?;
    mb.set_region_results(tb, &[c_false, next_i])?;
    let (_, theta_outs) = mb.emit_theta(b, tb, &[c_zero], &[EdgeFact::typed(ZirType::Int)], sp)?;

    let (lb, lp) = mb.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let lsum = prim(&mut mb, lb, PrimOp::Add, &[lp[0], lp[1]], ZirType::Int, sp)?;
    mb.set_region_results(lb, &[lsum])?;
    let (_, lam_v) = mb.emit_lambda(b, lb, 1, 1, &[theta_outs[0]], EdgeFact::unknown(), sp)?;
    let (_, applied) = mb.emit_apply(
        b,
        ApplyTarget::Indirect,
        &[lam_v, theta_outs[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    let scale = mb
        .emit_const(
            b,
            ConstVal::F64(CanonF64::new(2.0)),
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;

    let (b_f, bp_f) = mb.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let rf = prim(
        &mut mb,
        b_f,
        PrimOp::Mul,
        &[bp_f[0], bp_f[1]],
        ZirType::F64,
        sp,
    )?;
    mb.set_region_results(b_f, &[rf])?;
    let (b_t, bp_t) = mb.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let rt = prim(
        &mut mb,
        b_t,
        PrimOp::Add,
        &[bp_t[0], bp_t[1]],
        ZirType::F64,
        sp,
    )?;
    mb.set_region_results(b_t, &[rt])?;
    let (_, g_outs) = mb.emit_gamma(
        b,
        p[1],
        &[p[0], scale, applied[0]],
        &[b_f, b_t],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    mb.set_region_results(b, &g_outs)?;
    mb.set_entry(fid);
    let m = mb.finish();
    validate_module(&m)?;
    let r = vjp_function(&m, fid, &VjpConfig::reals(nd))?;
    validate_module(&r.module)?;
    Ok(())
}

#[test]
fn codec_bin_text_workspan_intrinsic_ffi_meta_and_ir_helpers() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_sym = interner.intern("f");
    let fail_sym = interner.intern("rangeErr");

    let mut mb = ModuleBuilder::new();
    let (fid, b, _) = mb.begin_function(f_sym, &[], true, sp)?;
    let mut fact = EdgeFact::typed(ZirType::Bool);
    fact.cost = CostHint::WorkSpan {
        work_lb: 2,
        work_ub: 10,
        depth_ub: 4,
        alloc_bytes_ub: 64,
        super_constant: true,
    };
    let (_, has_intr) = mb.emit_prim(
        b,
        PrimOp::TargetHasIntrinsic(IntrinsicId::BitPopcount),
        &[],
        fact,
        sp,
    )?;
    mb.set_region_results(b, &[has_intr])?;
    mb.set_entry(fid);

    let imp_a = ZirForeignImport {
        func: fid,
        library: "m".to_owned(),
        symbol: "c_ext".to_owned(),
        isolated: false,
        commutes_all: true,
        params: vec![ZirFfiPrim::I64],
        param_consumes: vec![false],
        ret: ZirFfiPrim::I64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: u32::MAX,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: Some(ZirFfiRetRefinement {
            min: Some(0),
            max: Some(100),
            non_empty: false,
            fail_atom: u32::MAX,
        }),
    };
    let (fid2, r2, p2) = mb.begin_function(
        interner.intern("c_ext2_fn"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        false,
        sp,
    )?;
    mb.set_region_results(r2, &[p2[0]])?;
    let imp_b = ZirForeignImport {
        func: fid2,
        library: "m".to_owned(),
        symbol: "c_ext2".to_owned(),
        isolated: true,
        commutes_all: false,
        params: vec![ZirFfiPrim::I64],
        param_consumes: vec![false],
        ret: ZirFfiPrim::I64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: u32::MAX,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: Some(ZirFfiRetRefinement {
            min: None,
            max: Some(42),
            non_empty: true,
            fail_atom: fail_sym.0,
        }),
    };
    let m = mb.finish();
    validate_module(&m)?;
    assert!(!m.is_cryptosafe_func(fid));

    let mut mb_ffi = ModuleBuilder::from_existing(m.clone());
    mb_ffi.record_cryptosafe(fid);
    mb_ffi.record_foreign_import(imp_a);
    mb_ffi.record_foreign_import(imp_b);
    mb_ffi.extend_static_plans(&m);
    let m_ffi = mb_ffi.finish();
    assert!(m_ffi.is_cryptosafe_func(fid));
    validate_module(&m_ffi)?;
    let d_ffi = alpha_hash_module(&m_ffi, &interner)?;

    let d1 = alpha_hash_module(&m, &interner)?;
    assert_ne!(d1, d_ffi);
    let _fn_d = alpha_hash_func(&m, fid, &interner)?;

    let bytes = encode_binary(&m, &interner)?;
    let mut int_bin = Interner::new();
    let dec_bin = decode_binary(&bytes, &mut int_bin)?;
    validate_module(&dec_bin)?;
    assert_eq!(d1, alpha_hash_module(&dec_bin, &int_bin)?);

    let text = encode_text(&m, &interner)?;
    let mut int_txt = Interner::new();
    let dec_txt = decode_text(&text, &mut int_txt)?;
    validate_module(&dec_txt)?;
    assert_eq!(d1, alpha_hash_module(&dec_txt, &int_txt)?);

    // Negative control: unknown intrinsic name in text codec
    let bad_txt = text.replace("bit.popcount", "nonexistent_intrinsic_xyz");
    assert!(decode_text(&bad_txt, &mut Interner::new()).is_err());

    // Negative control: corrupt CostHint::WorkSpan so work_lb > work_ub
    let mut pattern = vec![5u8];
    pattern.extend_from_slice(&2u64.to_le_bytes());
    pattern.extend_from_slice(&10u64.to_le_bytes());
    let pos = bytes
        .windows(pattern.len())
        .position(|w| w == pattern.as_slice())
        .expect("WorkSpan encoding present");
    let mut corrupt = bytes.clone();
    corrupt[pos + 1..pos + 9].copy_from_slice(&99u64.to_le_bytes());
    assert!(matches!(
        decode_binary(&corrupt, &mut Interner::new()),
        Err(CodecError::UnknownTag { tag: 5, .. })
    ));

    // Negative control: corrupt IntrinsicId in TargetHasIntrinsic (tag 90)
    let mut ipat = vec![90u8];
    ipat.extend_from_slice(&u32::from(IntrinsicId::BitPopcount.to_u16()).to_le_bytes());
    let ipos = bytes
        .windows(ipat.len())
        .position(|w| w == ipat.as_slice())
        .expect("TargetHasIntrinsic encoding present");
    let mut corrupt_i = bytes.clone();
    corrupt_i[ipos + 1..ipos + 5].copy_from_slice(&0xFFFF_FFFFu32.to_le_bytes());
    assert!(matches!(
        decode_binary(&corrupt_i, &mut Interner::new()),
        Err(CodecError::UnknownTag { tag: 90, .. })
    ));
    Ok(())
}
