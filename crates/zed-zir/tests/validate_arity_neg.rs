//! Negative validation tests for RVSDG node/region arities and region kinds.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionKind,
    ZirError, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn rejects_gamma_theta_lambda_and_else_handle_mismatches() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("f");
    let a = interner.intern("err");
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    // Gamma branch result mismatch.
    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::typed(None, ZirType::Bool)], true, span)?;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(br0, ConstVal::Int(Int::from(1)), int_f.clone(), span)?;
    b.set_region_results(br0, &[c1])?;
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g_out) = b.emit_gamma(
        r0,
        p0[0],
        &[],
        &[br0, br1],
        std::slice::from_ref(&int_f),
        span,
    )?;
    b.set_region_results(r0, &[g_out[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::RegionArityMismatch {
            role: "gamma branch results",
            ..
        })
    ));

    // Gamma with 0 branches.
    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::typed(None, ZirType::Bool)], true, span)?;
    let _ = b.emit_gamma(r0, p0[0], &[], &[], &[], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::RegionArityMismatch {
            role: "gamma branches",
            ..
        })
    ));

    // Theta body result count mismatch (expected carried + 1).
    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(tb, &[tp[0]])?;
    let (_, th) = b.emit_theta(r0, tb, &[p0[0]], std::slice::from_ref(&int_f), span)?;
    b.set_region_results(r0, &[th[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::RegionArityMismatch {
            role: "theta body results",
            ..
        })
    ));

    // Lambda results mismatch.
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let (lb, _) = b.create_region(RegionKind::Lambda, &[])?;
    let (_, lv) = b.emit_lambda(r0, lb, 0, 1, &[], EdgeFact::unknown(), span)?;
    b.set_region_results(r0, &[lv])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::RegionArityMismatch {
            role: "lambda results",
            ..
        })
    ));

    // ElseHandle duplicate atom.
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let atom_p = [ParamSpec::typed(None, ZirType::Atom(None))];
    let (h1, _) = b.create_region(RegionKind::ElseHandler, &atom_p)?;
    let (h2, _) = b.create_region(RegionKind::ElseHandler, &atom_p)?;
    let _ = b.emit_else_handle(
        r0,
        eb,
        &[
            ElseArm {
                atom: a,
                handler: h1,
            },
            ElseArm {
                atom: a,
                handler: h2,
            },
        ],
        None,
        &[],
        &[],
        span,
    )?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::DuplicateElseAtom { .. })
    ));

    // Region kind mismatch (Function region used as ThetaBody).
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let (bad_tb, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, c_f) = b.emit_const(
        bad_tb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        span,
    )?;
    b.set_region_results(bad_tb, &[c_f])?;
    let _ = b.emit_theta(r0, bad_tb, &[], &[], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::RegionKindMismatch { .. })
    ));
    Ok(())
}

#[test]
fn rejects_apply_prim_load_param_return_and_port_mismatches() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("f");
    let p = interner.intern("io");
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    // Prim arity mismatch (Add given 1 input).
    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    let _ = b.emit_prim(r0, PrimOp::Add, &[p0[0]], int_f.clone(), span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ArityMismatch {
            expected: 2,
            got: 1,
            ..
        })
    ));

    // LoadParam out-of-bounds index.
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let (_, lp) = b.emit_load_param(r0, 0, EdgeFact::unknown(), span)?;
    b.set_region_results(r0, &[lp])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ParamIndexOutOfBounds { .. })
    ));

    // Return arity mismatch.
    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    let _ = b.emit_return(r0, &[p0[0]], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ArityMismatch { .. })
    ));

    // PortCall Push arity mismatch.
    let mut b = ModuleBuilder::new();
    let st_f = EdgeFact::typed(ZirType::State(p));
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(st_f.clone())], true, span)?;
    let _ = b.emit_port_call(r0, p, PortOp::Push, &[p0[0]], &[st_f], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ArityMismatch {
            expected: 2,
            got: 1,
            ..
        })
    ));

    // PortCall Sync with 0 inputs.
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let _ = b.emit_port_call(r0, p, PortOp::Sync, &[], std::slice::from_ref(&int_f), span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ArityMismatch { .. })
    ));

    // Direct Apply arity mismatch.
    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    b.set_region_results(r0, &[p0[0]])?;
    let _ = b.emit_apply(
        r0,
        ApplyTarget::Direct(fid),
        &[],
        std::slice::from_ref(&int_f),
        span,
    )?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ArityMismatch {
            expected: 1,
            got: 0,
            ..
        })
    ));

    // Indirect Apply arity mismatch against Lambda & Function type.
    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(lb, &[lp[0]])?;
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let (_, lam) = b.emit_lambda(r0, lb, 1, 1, &[], EdgeFact::typed(fn_ty), span)?;
    let (_, res) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[lam, p0[0], p0[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    b.set_region_results(r0, &[res[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ArityMismatch { .. })
    ));

    // Additional output & child-region arity mismatches across Const, Prim, LoadParam, Return,
    // Lambda, Apply, Gamma, Theta, ElseHandle, and PortCall.
    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    let cid = b.add_const(ConstVal::Unit)?;
    let _ = b.emit_node(
        r0,
        zed_zir::NodeKind::Const(cid),
        &[p0[0]],
        &[EdgeFact::unknown()],
        span,
    )?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ArityMismatch { .. })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let cid = b.add_const(ConstVal::Unit)?;
    let _ = b.emit_node(r0, zed_zir::NodeKind::Const(cid), &[], &[], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::OutputArityMismatch { .. })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    let _ = b.emit_node(
        r0,
        zed_zir::NodeKind::LoadParam { index: 0 },
        &[p0[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ArityMismatch { .. })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    let _ = b.emit_node(
        r0,
        zed_zir::NodeKind::Return,
        &[p0[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::OutputArityMismatch { .. })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    let (lb, _) = b.create_region(RegionKind::Lambda, &[])?;
    let _ = b.emit_lambda(r0, lb, 1, 0, &[p0[0]], EdgeFact::unknown(), span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::RegionArityMismatch {
            role: "lambda params",
            ..
        })
    ));

    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    b.set_region_results(r0, &[p0[0]])?;
    let _ = b.emit_apply(r0, ApplyTarget::Direct(fid), &[p0[0]], &[], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::OutputArityMismatch { .. })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(lb, &[lp[0]])?;
    let (_, lam) = b.emit_lambda(r0, lb, 1, 1, &[], EdgeFact::unknown(), span)?;
    let _ = b.emit_apply(r0, ApplyTarget::Indirect, &[lam, p0[0]], &[], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::OutputArityMismatch { .. })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(
        f,
        &[
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        span,
    )?;
    let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let _ = b.emit_gamma(r0, p0[0], &[p0[1]], &[br], &[], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::RegionArityMismatch {
            role: "gamma branch params",
            ..
        })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    let (tb, _) = b.create_region(RegionKind::ThetaBody, &[])?;
    let _ = b.emit_theta(r0, tb, &[p0[0]], std::slice::from_ref(&int_f), span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::RegionArityMismatch {
            role: "theta body params",
            ..
        })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    let (tb, _) = b.create_region(RegionKind::ThetaBody, &[])?;
    let _ = b.emit_theta(r0, tb, &[p0[0]], &[], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::OutputArityMismatch { .. })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let _ = b.emit_else_handle(r0, eb, &[], None, &[p0[0]], &[], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::RegionArityMismatch {
            role: "else-handle body params",
            ..
        })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let _ = b.emit_else_handle(r0, eb, &[], None, &[], std::slice::from_ref(&int_f), span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::RegionArityMismatch {
            role: "else-handle body results",
            ..
        })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[])?;
    let _ = b.emit_else_handle(
        r0,
        eb,
        &[ElseArm {
            atom: p,
            handler: eh,
        }],
        None,
        &[],
        &[],
        span,
    )?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::RegionArityMismatch {
            role: "else-handle arm params",
            ..
        })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::typed(None, ZirType::Atom(None))],
    )?;
    let (_, c1) = b.emit_const(eh, ConstVal::Int(Int::from(1)), int_f.clone(), span)?;
    b.set_region_results(eh, &[c1])?;
    let _ = b.emit_else_handle(
        r0,
        eb,
        &[ElseArm {
            atom: p,
            handler: eh,
        }],
        None,
        &[],
        &[],
        span,
    )?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::RegionArityMismatch {
            role: "else-handle arm results",
            ..
        })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (ed, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::typed(None, ZirType::Atom(None))],
    )?;
    let (_, c1) = b.emit_const(ed, ConstVal::Int(Int::from(1)), int_f, span)?;
    b.set_region_results(ed, &[c1])?;
    let _ = b.emit_else_handle(r0, eb, &[], Some(ed), &[], &[], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::RegionArityMismatch {
            role: "else-handle default results",
            ..
        })
    ));

    let mut b = ModuleBuilder::new();
    let st = EdgeFact::typed(ZirType::State(p));
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let _ = b.emit_port_call(r0, p, PortOp::Read, &[], &[EdgeFact::unknown(), st], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ArityMismatch {
            expected: 1,
            got: 0,
            ..
        })
    ));
    Ok(())
}

#[test]
fn rejects_gamma_arg_alias_escape_and_duplicate_state_returns() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. Gamma `[s, s]` where `b0(p0, p1)` consumes `p0` and returns `p1` as `g_out[0]`.
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("gamma_alias_escape"),
        &[
            ParamSpec::new(bool_f),
            ParamSpec::new(st_io.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (b0, b0_p) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(st_io.clone())],
    )?;
    let (_, _) = b.emit_port_call(
        b0,
        p_io,
        PortOp::Push,
        &[b0_p[0], ps[2]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(b0, &[b0_p[1]])?;
    let (b1, b1_p) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(st_io.clone())],
    )?;
    b.set_region_results(b1, &[b1_p[0]])?;
    let (_, g_out) = b.emit_gamma(
        r,
        ps[0],
        &[ps[1], ps[1]],
        &[b0, b1],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    let (_, s2) = b.emit_port_call(
        r,
        p_io,
        PortOp::Push,
        &[g_out[0], ps[2]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[s2[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 2. Duplicate `[s, s]` in `region.results` and via `NodeKind::Return`.
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("dup_ret"),
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, s1) = b.emit_port_call(
        r,
        p_io,
        PortOp::Push,
        &[ps[0], ps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[s1[0], s1[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("dup_return_node"),
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, s1) = b.emit_port_call(
        r,
        p_io,
        PortOp::Push,
        &[ps[0], ps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[s1[0], s1[0]])?;
    let _ = b.emit_return(r, &[s1[0], s1[0]], sp)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 3. ElseHandle body consumes `s` while handler arm returns `s`.
    let err_a = interner.intern("err_a");
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("else_body_consume_arm_return"),
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(int_f)],
        true,
        sp,
    )?;
    let (eb, eb_p) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(st_io.clone())])?;
    let (_, ebs) = b.emit_port_call(
        eb,
        p_io,
        PortOp::Push,
        &[eb_p[0], ps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(eb, &[ebs[0]])?;
    let (ea, ea_p) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(err_a)))),
            ParamSpec::new(st_io.clone()),
        ],
    )?;
    b.set_region_results(ea, &[ea_p[1]])?;
    let (_, eh_out) = b.emit_else_handle(
        r,
        eb,
        &[ElseArm {
            atom: err_a,
            handler: ea,
        }],
        None,
        &[ps[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[eh_out[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));
    Ok(())
}

#[test]
fn rejects_tuple_packing_load_param_aliasing_and_dual_unit_root_minting() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let p_io = interner.intern("io");
    let p_log = interner.intern("log");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let st_log = EdgeFact::typed(ZirType::State(p_log));
    let int_f = EdgeFact::typed(ZirType::Int);

    // 1. Packing `State(io)` into `PrimOp::TupleMake`.
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("pack_tuple"),
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::State(p_io)]));
    let (_, tup) = b.emit_prim(r, PrimOp::TupleMake, &[ps[0]], tup_f, sp)?;
    let (_, a) = b.emit_prim(r, PrimOp::TupleGet(0), &[tup], st_io.clone(), sp)?;
    let (_, s1) = b.emit_port_call(
        r,
        p_io,
        PortOp::Push,
        &[a, ps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[s1[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 2. Aliasing `params[0]` via `LoadParam(0)` and consuming both.
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("load_param_alias"),
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, lp) = b.emit_load_param(r, 0, st_io.clone(), sp)?;
    let (_, _) = b.emit_port_call(
        r,
        p_io,
        PortOp::Push,
        &[lp, ps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    let (_, s2) = b.emit_port_call(
        r,
        p_io,
        PortOp::Push,
        &[ps[0], ps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[s2[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 3. Minting two `ConstVal::Unit` root tokens for the same port on one path.
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("dual_unit"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, u1) = b.emit_const(r, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, u2) = b.emit_const(r, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, _) = b.emit_port_call(
        r,
        p_io,
        PortOp::Push,
        &[u1, ps[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    let (_, s2) = b.emit_port_call(
        r,
        p_io,
        PortOp::Push,
        &[u2, ps[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[s2[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 4. Positive control: two distinct ports each minting their own root `Unit` pass.
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("distinct_root_ports"),
        &[ParamSpec::new(int_f)],
        true,
        sp,
    )?;
    let (_, u1) = b.emit_const(r, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, u2) = b.emit_const(r, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, s1) = b.emit_port_call(
        r,
        p_io,
        PortOp::Push,
        &[u1, ps[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    let (_, s2) = b.emit_port_call(
        r,
        p_log,
        PortOp::Push,
        &[u2, ps[0]],
        std::slice::from_ref(&st_log),
        sp,
    )?;
    b.set_region_results(r, &[s1[0], s2[0]])?;
    validate_module(&b.finish())?;

    // 5. Zero-PortCall module duplicating `State(_)` in `region.results` is rejected.
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("dup_no_portcall"),
        &[ParamSpec::new(st_io.clone())],
        true,
        sp,
    )?;
    b.set_region_results(r, &[ps[0], ps[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 6. `PortCall` payload slot carrying a `State(_)` value is rejected.
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("portcall_state_payload"),
        &[
            ParamSpec::new(st_log.clone()),
            ParamSpec::new(st_io.clone()),
        ],
        true,
        sp,
    )?;
    let (_, s1) = b.emit_port_call(r, p_log, PortOp::Push, &[ps[0], ps[1]], &[st_log], sp)?;
    b.set_region_results(r, &[s1[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 7. `Lambda` capturing an unused `State(_)` token is rejected.
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("lambda_unused_state_cap"),
        &[ParamSpec::new(st_io.clone())],
        true,
        sp,
    )?;
    let (lb, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(st_io.clone())])?;
    let (_, c1) = b.emit_const(lb, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    b.set_region_results(lb, &[c1])?;
    let (_, lam) = b.emit_lambda(r, lb, 0, 1, &[ps[0]], EdgeFact::unknown(), sp)?;
    b.set_region_results(r, &[lam])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 8. `LoadParam` with `EdgeFact::unknown()` aliasing a `State(_)` param is rejected
    // with exact region/value/reason payloads when returned alongside the param, packed
    // into a `Prim`, or forked across `Apply`.
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("dup_load_param_unknown_fact"),
        &[ParamSpec::new(st_io.clone())],
        true,
        sp,
    )?;
    let (_, lp) = b.emit_load_param(r, 0, EdgeFact::unknown(), sp)?;
    b.set_region_results(r, &[ps[0], lp])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation {
            region,
            value,
            reason,
            ..
        }) if region == r && value == lp && reason.contains("duplicate")
    ));

    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("prim_load_param_unknown_fact"),
        &[ParamSpec::new(st_io.clone())],
        true,
        sp,
    )?;
    let (_, lp) = b.emit_load_param(r, 0, EdgeFact::unknown(), sp)?;
    let (prim_nid, bad_add) = b.emit_prim(r, PrimOp::Add, &[lp, lp], EdgeFact::unknown(), sp)?;
    b.set_region_results(r, &[ps[0], bad_add])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation {
            region,
            node,
            value,
            reason,
        }) if region == r && node == prim_nid && value == lp && reason.contains("data primitives")
    ));

    let mut b = ModuleBuilder::new();
    let (sink, sr, sps) = b.begin_function(
        interner.intern("state_sink"),
        &[ParamSpec::new(st_io.clone())],
        true,
        sp,
    )?;
    b.set_region_results(sr, &[sps[0]])?;
    let (_, r, ps) = b.begin_function(
        interner.intern("apply_load_param_unknown_fact"),
        &[ParamSpec::new(st_io.clone())],
        true,
        sp,
    )?;
    let (_, lp) = b.emit_load_param(r, 0, EdgeFact::unknown(), sp)?;
    let (_, out1) = b.emit_apply(
        r,
        ApplyTarget::Direct(sink),
        &[lp],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[ps[0], out1[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation {
            region,
            value,
            reason,
            ..
        }) if region == r && value == ps[0] && reason.contains("already-consumed")
    ));

    // 9. Mirror configuration: `RegionParam` has `EdgeFact::unknown()` while `LoadParam(0)`
    // carries `ZirType::State(io)` (plus transitive unknown `LoadParam(0)` emitted before it).
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("dup_return_unknown_param_state_lp"),
        &[ParamSpec::new(EdgeFact::unknown())],
        true,
        sp,
    )?;
    let (_, lp) = b.emit_load_param(r, 0, st_io.clone(), sp)?;
    b.set_region_results(r, &[lp, ps[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation {
            region,
            value,
            reason,
            ..
        }) if region == r && value == ps[0] && reason.contains("duplicate")
    ));

    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("pack_unknown_param_state_lp"),
        &[ParamSpec::new(EdgeFact::unknown())],
        true,
        sp,
    )?;
    let (_, lp) = b.emit_load_param(r, 0, st_io.clone(), sp)?;
    let (_, pc) = b.emit_port_call(
        r,
        p_io,
        PortOp::Read,
        &[lp],
        &[EdgeFact::typed(ZirType::Int), st_io.clone()],
        sp,
    )?;
    let (tup_nid, tup) = b.emit_prim(
        r,
        PrimOp::TupleMake,
        &[ps[0], pc[0]],
        EdgeFact::unknown(),
        sp,
    )?;
    b.set_region_results(r, &[pc[1], tup])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation {
            region,
            node,
            value,
            reason,
        }) if region == r && node == tup_nid && value == ps[0] && reason.contains("data primitives")
    ));

    let mut b = ModuleBuilder::new();
    let (_, r, _) = b.begin_function(
        interner.intern("transitive_unknown_lp_before_state_lp"),
        &[ParamSpec::new(EdgeFact::unknown())],
        true,
        sp,
    )?;
    let (_, lp_unk) = b.emit_load_param(r, 0, EdgeFact::unknown(), sp)?;
    let (_, lp_st) = b.emit_load_param(r, 0, st_io.clone(), sp)?;
    b.set_region_results(r, &[lp_unk, lp_st])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation {
            region,
            value,
            reason,
            ..
        }) if region == r && value == lp_st && reason.contains("duplicate")
    ));
    Ok(())
}
