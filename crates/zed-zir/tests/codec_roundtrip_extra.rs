//! Lossless round-trip tests for nested RVSDG regions, ports, empty modules, and deep types.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionKind,
    ZirModule, ZirType, alpha_hash_module, decode_binary, decode_text, encode_binary, encode_text,
    validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_structural_module(interner: &mut Interner) -> Result<ZirModule, Box<dyn Error>> {
    let f_main = interner.intern("main");
    let f_helper = interner.intern("helper");
    let a_div = interner.intern("divByZero");
    let p_in = interner.intern("stdin");
    let p_out = interner.intern("stdout");
    let p_sync = interner.intern("rpc");
    let span = Span::new(FileId(2), BytePos(0), BytePos(24));
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    let mut b = ModuleBuilder::new();
    let (fid_helper, r_help, ph) =
        b.begin_function(f_helper, &[ParamSpec::new(int_f.clone())], false, span)?;
    let (_, lp) = b.emit_load_param(r_help, 0, int_f.clone(), syn)?;
    let (_, sum_h) = b.emit_prim(r_help, PrimOp::Add, &[ph[0], lp], int_f.clone(), syn)?;
    b.set_region_results(r_help, &[sum_h])?;
    b.emit_return(r_help, &[sum_h], syn)?;

    let (fid_main, r0, p0) = b.begin_function(
        f_main,
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::typed(None, ZirType::State(p_in)),
            ParamSpec::typed(None, ZirType::State(p_out)),
            ParamSpec::typed(None, ZirType::State(p_sync)),
        ],
        true,
        span,
    )?;
    b.set_entry(fid_main);

    let (_, b0) = b.emit_const(
        r0,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        syn,
    )?;
    let (_, i1) = b.emit_const(r0, ConstVal::Int(Int::from(9)), int_f.clone(), syn)?;

    // Lambda with capture + Indirect Apply + Direct Apply.
    let (r_lam, p_lam) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, lam_sum) = b.emit_prim(
        r_lam,
        PrimOp::Add,
        &[p_lam[0], p_lam[1]],
        int_f.clone(),
        syn,
    )?;
    b.set_region_results(r_lam, &[lam_sum])?;
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let (_, lam_val) = b.emit_lambda(r0, r_lam, 1, 1, &[p0[0]], EdgeFact::typed(fn_ty), syn)?;
    let (_, ind_out) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[lam_val, i1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    let (_, dir_out) = b.emit_apply(
        r0,
        ApplyTarget::Direct(fid_helper),
        &[ind_out[0]],
        std::slice::from_ref(&int_f),
        syn,
    )?;

    // Gamma.
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(g0, &[gp0[0]])?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, g1_neg) = b.emit_prim(g1, PrimOp::Neg, &[gp1[0]], int_f.clone(), syn)?;
    b.set_region_results(g1, &[g1_neg])?;
    let (_, gam_out) = b.emit_gamma(
        r0,
        b0,
        &[dir_out[0]],
        &[g0, g1],
        std::slice::from_ref(&int_f),
        syn,
    )?;

    // Theta.
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, t_done) = b.emit_const(
        tb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        syn,
    )?;
    b.set_region_results(tb, &[t_done, tp[0]])?;
    let (_, th_out) = b.emit_theta(r0, tb, &[gam_out[0]], std::slice::from_ref(&int_f), syn)?;

    // ElseHandle (with default) and ElseHandle (without default).
    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(eb, &[ep[0]])?;
    let h_spec = [
        ParamSpec::typed(None, ZirType::Atom(None)),
        ParamSpec::new(int_f.clone()),
    ];
    let (eh1, ehp1) = b.create_region(RegionKind::ElseHandler, &h_spec)?;
    b.set_region_results(eh1, &[ehp1[1]])?;
    let (eh_def, ehpd) = b.create_region(RegionKind::ElseHandler, &h_spec)?;
    b.set_region_results(eh_def, &[ehpd[1]])?;
    let (_, eh_out) = b.emit_else_handle(
        r0,
        eb,
        &[ElseArm {
            atom: a_div,
            handler: eh1,
        }],
        Some(eh_def),
        &[th_out[0]],
        std::slice::from_ref(&int_f),
        syn,
    )?;

    let (eb2, ep2) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(eb2, &[ep2[0]])?;
    let (_, eh2_out) = b.emit_else_handle(
        r0,
        eb2,
        &[],
        None,
        &[eh_out[0]],
        std::slice::from_ref(&int_f),
        syn,
    )?;

    // PortCall Read / Push / Sync.
    let (_, rd) = b.emit_port_call(
        r0,
        p_in,
        PortOp::Read,
        &[p0[1]],
        &[
            EdgeFact::typed(ZirType::Str),
            EdgeFact::typed(ZirType::State(p_in)),
        ],
        syn,
    )?;
    let (_, ps) = b.emit_port_call(
        r0,
        p_out,
        PortOp::Push,
        &[p0[2], rd[0]],
        &[EdgeFact::typed(ZirType::State(p_out))],
        syn,
    )?;
    let (_, sy) = b.emit_port_call(
        r0,
        p_sync,
        PortOp::Sync,
        &[p0[3], eh2_out[0]],
        &[EdgeFact::typed(ZirType::State(p_sync)), int_f],
        syn,
    )?;
    b.set_region_results(r0, &[sy[1], rd[1], ps[0], sy[0]])?;

    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn roundtrips_nested_regions_ports_and_empty_module() -> TestRes {
    let mut interner = Interner::new();
    let module = build_structural_module(&mut interner)?;
    let orig_hash = alpha_hash_module(&module, &interner)?;

    let text = encode_text(&module, &interner)?;
    let dt = decode_text(&text, &mut interner)?;
    assert_eq!(dt, module);
    assert_eq!(alpha_hash_module(&dt, &interner)?, orig_hash);

    let bin = encode_binary(&module, &interner)?;
    let db = decode_binary(&bin, &mut interner)?;
    assert_eq!(db, module);
    assert_eq!(alpha_hash_module(&db, &interner)?, orig_hash);

    // Exhaustive binary byte-prefix and text token-prefix truncation sweep on all nested regions.
    for cut in 0..bin.len() {
        assert!(decode_binary(&bin[..cut], &mut Interner::new()).is_err());
    }
    let trimmed = text.trim_end();
    let text_bytes = trimmed.as_bytes();
    for pos in 0..text_bytes.len() {
        let on_boundary = pos == 0
            || matches!(text_bytes[pos], b'(' | b')' | b' ' | b'\n')
            || matches!(text_bytes[pos - 1], b'(' | b' ');
        if on_boundary {
            assert!(decode_text(&trimmed[..pos], &mut Interner::new()).is_err());
        }
    }

    let empty = ZirModule::new();
    assert_eq!(
        decode_text(&encode_text(&empty, &interner)?, &mut interner)?,
        empty
    );
    assert_eq!(
        decode_binary(&encode_binary(&empty, &interner)?, &mut interner)?,
        empty
    );
    Ok(())
}

#[test]
fn deeply_nested_zir_type_is_iterative_across_hash_text_and_binary() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("deep_ty");
    let mut ty = ZirType::Int;
    for _ in 0..1_500 {
        ty = ZirType::Array(Box::new(ty));
    }
    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) =
        b.begin_function(f, &[ParamSpec::typed(None, ty)], true, Span::synthetic())?;
    b.set_entry(fid);
    b.set_region_results(r0, &[p0[0]])?;
    let module = b.finish();
    validate_module(&module)?;

    let h = alpha_hash_module(&module, &interner)?;
    let dt = decode_text(&encode_text(&module, &interner)?, &mut interner)?;
    assert_eq!(dt, module);
    let db = decode_binary(&encode_binary(&module, &interner)?, &mut interner)?;
    assert_eq!(db, module);
    assert_eq!(alpha_hash_module(&db, &interner)?, h);
    Ok(())
}
