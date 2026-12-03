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

fn assert_port_viol(b: ModuleBuilder) {
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));
}

fn mk_fn(
    interner: &mut Interner,
    name: &str,
    facts: &[EdgeFact],
) -> Result<(ModuleBuilder, zed_zir::RegionId, Vec<zed_zir::ValueId>), ZirError> {
    let mut b = ModuleBuilder::new();
    let specs: Vec<ParamSpec> = facts.iter().cloned().map(ParamSpec::new).collect();
    let (fid, r, ps) = b.begin_function(interner.intern(name), &specs, true, Span::synthetic())?;
    b.set_entry(fid);
    Ok((b, r, ps))
}

#[test]
fn rejects_gamma_arg_alias_escape_and_duplicate_state_returns() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let one_st = std::slice::from_ref(&st_io);

    // 1. Gamma `[s, s]` where `b0(p0, p1)` consumes `p0` and returns `p1` as `g_out[0]`.
    let (mut b, r, ps) = mk_fn(
        &mut interner,
        "gamma_alias_escape",
        &[bool_f, st_io.clone(), int_f.clone()],
    )?;
    let two_st = [ParamSpec::new(st_io.clone()), ParamSpec::new(st_io.clone())];
    let (b0, b0_p) = b.create_region(RegionKind::GammaBranch, &two_st)?;
    let _ = b.emit_port_call(b0, p_io, PortOp::Push, &[b0_p[0], ps[2]], one_st, sp)?;
    b.set_region_results(b0, &[b0_p[1]])?;
    let (b1, b1_p) = b.create_region(RegionKind::GammaBranch, &two_st)?;
    b.set_region_results(b1, &[b1_p[0]])?;
    let (_, g_out) = b.emit_gamma(r, ps[0], &[ps[1], ps[1]], &[b0, b1], one_st, sp)?;
    let (_, s2) = b.emit_port_call(r, p_io, PortOp::Push, &[g_out[0], ps[2]], one_st, sp)?;
    b.set_region_results(r, &[s2[0]])?;
    assert_port_viol(b);

    // 2. Duplicate `[s, s]` in `region.results` and via `NodeKind::Return`.
    for with_ret_node in [false, true] {
        let (mut b, r, ps) = mk_fn(&mut interner, "dup_ret", &[st_io.clone(), int_f.clone()])?;
        let (_, s1) = b.emit_port_call(r, p_io, PortOp::Push, &[ps[0], ps[1]], one_st, sp)?;
        b.set_region_results(r, &[s1[0], s1[0]])?;
        if with_ret_node {
            let _ = b.emit_return(r, &[s1[0], s1[0]], sp)?;
        }
        assert_port_viol(b);
    }

    // 3. ElseHandle body consumes `s` while handler arm returns `s`.
    let err_a = interner.intern("err_a");
    let (mut b, r, ps) = mk_fn(
        &mut interner,
        "else_body_consume_arm_return",
        &[st_io.clone(), int_f],
    )?;
    let (eb, eb_p) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(st_io.clone())])?;
    let (_, ebs) = b.emit_port_call(eb, p_io, PortOp::Push, &[eb_p[0], ps[1]], one_st, sp)?;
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
        one_st,
        sp,
    )?;
    b.set_region_results(r, &[eh_out[0]])?;
    assert_port_viol(b);
    Ok(())
}

#[test]
fn rejects_tuple_packing_load_param_aliasing_and_dual_unit_root_minting() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let (p_io, p_log) = (interner.intern("io"), interner.intern("log"));
    let (st_io, st_log) = (
        EdgeFact::typed(ZirType::State(p_io)),
        EdgeFact::typed(ZirType::State(p_log)),
    );
    let (int_f, unit_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Unit),
    );
    let one_st = std::slice::from_ref(&st_io);

    // 1. Packing `State(io)` into `PrimOp::TupleMake`.
    let (mut b, r, ps) = mk_fn(&mut interner, "pack_tuple", &[st_io.clone(), int_f.clone()])?;
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::State(p_io)]));
    let (_, tup) = b.emit_prim(r, PrimOp::TupleMake, &[ps[0]], tup_f, sp)?;
    let (_, a) = b.emit_prim(r, PrimOp::TupleGet(0), &[tup], st_io.clone(), sp)?;
    let (_, s1) = b.emit_port_call(r, p_io, PortOp::Push, &[a, ps[1]], one_st, sp)?;
    b.set_region_results(r, &[s1[0]])?;
    assert_port_viol(b);

    // 2. Aliasing `params[0]` via `LoadParam(0)` and consuming both.
    let (mut b, r, ps) = mk_fn(
        &mut interner,
        "load_param_alias",
        &[st_io.clone(), int_f.clone()],
    )?;
    let (_, lp) = b.emit_load_param(r, 0, st_io.clone(), sp)?;
    let _ = b.emit_port_call(r, p_io, PortOp::Push, &[lp, ps[1]], one_st, sp)?;
    let (_, s2) = b.emit_port_call(r, p_io, PortOp::Push, &[ps[0], ps[1]], one_st, sp)?;
    b.set_region_results(r, &[s2[0]])?;
    assert_port_viol(b);

    // 3-4. Dual root `Unit` minting: same port rejected, distinct ports accepted.
    let (mut b, r, ps) = mk_fn(&mut interner, "dual_unit", std::slice::from_ref(&int_f))?;
    let (_, u1) = b.emit_const(r, ConstVal::Unit, unit_f.clone(), sp)?;
    let (_, u2) = b.emit_const(r, ConstVal::Unit, unit_f.clone(), sp)?;
    let _ = b.emit_port_call(r, p_io, PortOp::Push, &[u1, ps[0]], one_st, sp)?;
    let (_, s2) = b.emit_port_call(r, p_io, PortOp::Push, &[u2, ps[0]], one_st, sp)?;
    b.set_region_results(r, &[s2[0]])?;
    assert_port_viol(b);

    let (mut b, r, ps) = mk_fn(
        &mut interner,
        "distinct_root_ports",
        std::slice::from_ref(&int_f),
    )?;
    let (_, u1) = b.emit_const(r, ConstVal::Unit, unit_f.clone(), sp)?;
    let (_, u2) = b.emit_const(r, ConstVal::Unit, unit_f.clone(), sp)?;
    let (_, s1) = b.emit_port_call(r, p_io, PortOp::Push, &[u1, ps[0]], one_st, sp)?;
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

    // 5-7. Zero-PortCall dup, PortCall State payload, Lambda unused State capture.
    let (mut b, r, ps) = mk_fn(&mut interner, "dup_no_portcall", one_st)?;
    b.set_region_results(r, &[ps[0], ps[0]])?;
    assert_port_viol(b);

    let (mut b, r, ps) = mk_fn(
        &mut interner,
        "portcall_state_payload",
        &[st_log.clone(), st_io.clone()],
    )?;
    let (_, s1) = b.emit_port_call(r, p_log, PortOp::Push, &[ps[0], ps[1]], &[st_log], sp)?;
    b.set_region_results(r, &[s1[0]])?;
    assert_port_viol(b);

    let (mut b, r, ps) = mk_fn(&mut interner, "lambda_unused_state_cap", one_st)?;
    let (lb, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(st_io.clone())])?;
    let (_, c1) = b.emit_const(lb, ConstVal::Unit, unit_f, sp)?;
    b.set_region_results(lb, &[c1])?;
    let (_, lam) = b.emit_lambda(r, lb, 0, 1, &[ps[0]], EdgeFact::unknown(), sp)?;
    b.set_region_results(r, &[lam])?;
    assert_port_viol(b);

    // 8-9. `LoadParam` with `EdgeFact::unknown()` aliasing `State(_)` (both directions).
    let chk_port = |b: ModuleBuilder, reg, val, sub: &str| {
        assert!(matches!(
            validate_module(&b.finish()),
            Err(ZirError::PortStateViolation { region, value, reason, .. })
                if region == reg && value == val && reason.contains(sub)
        ));
    };
    let (mut b, r, ps) = mk_fn(&mut interner, "dup_lp_unk", one_st)?;
    let (_, lp) = b.emit_load_param(r, 0, EdgeFact::unknown(), sp)?;
    b.set_region_results(r, &[ps[0], lp])?;
    chk_port(b, r, lp, "duplicate");

    let (mut b, r, ps) = mk_fn(&mut interner, "prim_lp_unk", one_st)?;
    let (_, lp) = b.emit_load_param(r, 0, EdgeFact::unknown(), sp)?;
    let (prim_nid, bad_add) = b.emit_prim(r, PrimOp::Add, &[lp, lp], EdgeFact::unknown(), sp)?;
    b.set_region_results(r, &[ps[0], bad_add])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, node, value, reason })
            if region == r && node == prim_nid && value == lp && reason.contains("data primitives")
    ));

    let (mut b, sr, sps) = mk_fn(&mut interner, "state_sink", one_st)?;
    b.set_region_results(sr, &[sps[0]])?;
    let (_, r, ps) = b.begin_function(
        interner.intern("apply_lp_unk"),
        &[ParamSpec::new(st_io.clone())],
        true,
        sp,
    )?;
    let (_, lp) = b.emit_load_param(r, 0, EdgeFact::unknown(), sp)?;
    let (_, out1) = b.emit_apply(
        r,
        ApplyTarget::Direct(zed_zir::FuncId(0)),
        &[lp],
        one_st,
        sp,
    )?;
    b.set_region_results(r, &[ps[0], out1[0]])?;
    chk_port(b, r, ps[0], "already-consumed");

    let (mut b, r, ps) = mk_fn(&mut interner, "dup_unk_p_st_lp", &[EdgeFact::unknown()])?;
    let (_, lp) = b.emit_load_param(r, 0, st_io.clone(), sp)?;
    b.set_region_results(r, &[lp, ps[0]])?;
    chk_port(b, r, ps[0], "duplicate");

    let (mut b, r, ps) = mk_fn(&mut interner, "pack_unk_p_st_lp", &[EdgeFact::unknown()])?;
    let (_, lp) = b.emit_load_param(r, 0, st_io.clone(), sp)?;
    let (_, pc) = b.emit_port_call(r, p_io, PortOp::Read, &[lp], &[int_f, st_io.clone()], sp)?;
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
        Err(ZirError::PortStateViolation { region, node, value, reason })
            if region == r && node == tup_nid && value == ps[0] && reason.contains("data primitives")
    ));

    let (mut b, r, _) = mk_fn(&mut interner, "trans_unk_lp", &[EdgeFact::unknown()])?;
    let (_, lp_unk) = b.emit_load_param(r, 0, EdgeFact::unknown(), sp)?;
    let (_, lp_st) = b.emit_load_param(r, 0, st_io, sp)?;
    b.set_region_results(r, &[lp_unk, lp_st])?;
    chk_port(b, r, lp_st, "duplicate");
    Ok(())
}

#[test]
fn rejects_unknown_typed_forwarded_child_formals_and_outputs() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let (p_io, err_a) = (interner.intern("io"), interner.intern("err_a"));
    let (st_io, bool_f, unk) = (
        EdgeFact::typed(ZirType::State(p_io)),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::unknown(),
    );
    let one_unk = std::slice::from_ref(&unk);

    // 1. Gamma forwarding `State(io)` into `Unknown`-typed branch formal duplicated in results.
    let (mut b, r, ps) = mk_fn(&mut interner, "g_unk_dup", &[bool_f.clone(), st_io.clone()])?;
    let (b0, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(b0, &[bp0[0], bp0[0]])?;
    let (b1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(b1, &[bp1[0], bp1[0]])?;
    let (_, go) = b.emit_gamma(
        r,
        ps[0],
        &[ps[1]],
        &[b0, b1],
        &[unk.clone(), unk.clone()],
        sp,
    )?;
    b.set_region_results(r, &[go[0], go[1]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, value, reason, .. })
            if region == b0 && value == bp0[0] && reason.contains("duplicate")
    ));

    // 2. Gamma forwarding `State(io)` into `Unknown` formal packed into `TupleMake`.
    let (mut b, r, ps) = mk_fn(
        &mut interner,
        "g_unk_pack",
        &[bool_f.clone(), st_io.clone()],
    )?;
    let (b0, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    let (tnid, tup) = b.emit_prim(b0, PrimOp::TupleMake, &[bp0[0]], unk.clone(), sp)?;
    b.set_region_results(b0, &[tup])?;
    let (b1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(b1, &[bp1[0]])?;
    let (_, go) = b.emit_gamma(r, ps[0], &[ps[1]], &[b0, b1], one_unk, sp)?;
    b.set_region_results(r, &[go[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, node, value, reason })
            if region == b0 && node == tnid && value == bp0[0] && reason.contains("data primitives")
    ));

    // 3. Bottom-up -> top-down sibling propagation: parent `Unknown`, b0 `State`, b1 `Unknown` packed.
    let (mut b, r, ps) = mk_fn(&mut interner, "g_sib_prop", &[bool_f.clone(), unk.clone()])?;
    let (b0, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(st_io.clone())])?;
    b.set_region_results(b0, &[bp0[0]])?;
    let (b1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    let (s_tnid, s_tup) = b.emit_prim(b1, PrimOp::TupleMake, &[bp1[0]], unk.clone(), sp)?;
    b.set_region_results(b1, &[s_tup])?;
    let (_, go) = b.emit_gamma(r, ps[0], &[ps[1]], &[b0, b1], one_unk, sp)?;
    b.set_region_results(r, &[go[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, node, value, reason })
            if region == b1 && node == s_tnid && value == bp1[0] && reason.contains("data primitives")
    ));

    // 4. Child-result -> `Unknown` Gamma output duplicated in parent results + positive control.
    for dup in [true, false] {
        let (mut b, r, ps) = mk_fn(&mut interner, "g_out_chk", &[bool_f.clone(), st_io.clone()])?;
        let (b0, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
        b.set_region_results(b0, &[bp0[0]])?;
        let (b1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
        b.set_region_results(b1, &[bp1[0]])?;
        let (_, go) = b.emit_gamma(r, ps[0], &[ps[1]], &[b0, b1], one_unk, sp)?;
        if dup {
            b.set_region_results(r, &[go[0], go[0]])?;
            assert!(matches!(
                validate_module(&b.finish()),
                Err(ZirError::PortStateViolation { region, value, reason, .. })
                    if region == r && value == go[0] && reason.contains("duplicate")
            ));
        } else {
            b.set_region_results(r, &[go[0]])?;
            validate_module(&b.finish())?;
        }
    }

    // 5. Theta forwarding `State(io)` into `Unknown` body formal packed into `TupleMake`.
    let (mut b, r, ps) = mk_fn(&mut interner, "th_unk_pack", std::slice::from_ref(&st_io))?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(unk.clone())])?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f, sp)?;
    let (tt_nid, tt) = b.emit_prim(tb, PrimOp::TupleMake, &[tp[0]], unk.clone(), sp)?;
    b.set_region_results(tb, &[cf, tt])?;
    let (_, th) = b.emit_theta(r, tb, &[ps[0]], one_unk, sp)?;
    b.set_region_results(r, &[th[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, node, value, reason })
            if region == tb && node == tt_nid && value == tp[0] && reason.contains("data primitives")
    ));

    // 6. ElseHandle forwarding `State(io)` into `Unknown` body + arm formals (both move `s`).
    let (mut b, sr, sps) = mk_fn(&mut interner, "eh_sink", std::slice::from_ref(&st_io))?;
    b.set_region_results(sr, &[sps[0]])?;
    let (_, r, ps) = b.begin_function(
        interner.intern("eh_unk_both"),
        &[ParamSpec::new(st_io.clone())],
        true,
        sp,
    )?;
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(unk.clone())])?;
    let (_, ec) = b.emit_apply(
        eb,
        ApplyTarget::Direct(zed_zir::FuncId(0)),
        &[ebp[0]],
        one_unk,
        sp,
    )?;
    b.set_region_results(eb, &[ec[0]])?;
    let (ea, eap) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(err_a)))),
            ParamSpec::new(unk.clone()),
        ],
    )?;
    b.set_region_results(ea, &[eap[1]])?;
    let (_, eo) = b.emit_else_handle(
        r,
        eb,
        &[ElseArm {
            atom: err_a,
            handler: ea,
        }],
        None,
        &[ps[0]],
        one_unk,
        sp,
    )?;
    b.set_region_results(r, &[eo[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, reason, .. })
            if region == r && reason.contains("both else-handle")
    ));

    // 7. Lambda capturing `Unknown` outer value whose body capture param has `State(io)`.
    let (mut b, r, ps) = mk_fn(&mut interner, "lam_unk_cap", one_unk)?;
    let (lb, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(st_io.clone())])?;
    let (_, cu) = b.emit_const(lb, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    b.set_region_results(lb, &[cu])?;
    let (lnid, lam) = b.emit_lambda(r, lb, 0, 1, &[ps[0]], unk.clone(), sp)?;
    b.set_region_results(r, &[lam])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, node, value, reason })
            if region == r && node == lnid && value == ps[0] && reason.contains("capture")
    ));

    // 8. 3-hop sequential `Unknown` Gamma + LoadParam chain (topological & non-topological).
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    for swap_order in [false, true] {
        let (mut b, r, ps) = mk_fn(
            &mut interner,
            "chain3_unk",
            &[bool_f.clone(), int_f.clone()],
        )?;
        let (g1_b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, u0) = b.emit_const(g1_b0, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
        let (_, s0) = b.emit_port_call(
            g1_b0,
            p_io,
            PortOp::Push,
            &[u0, ps[1]],
            std::slice::from_ref(&st_io),
            sp,
        )?;
        b.set_region_results(g1_b0, &[s0[0]])?;
        let (g1_b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, u1) = b.emit_const(g1_b1, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
        let (_, s1) = b.emit_port_call(
            g1_b1,
            p_io,
            PortOp::Push,
            &[u1, ps[1]],
            std::slice::from_ref(&st_io),
            sp,
        )?;
        b.set_region_results(g1_b1, &[s1[0]])?;
        let (_, v1) = b.emit_gamma(r, ps[0], &[], &[g1_b0, g1_b1], one_unk, sp)?;
        let mut cur = v1[0];
        for _ in 0..2 {
            let (ba, _) =
                b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
            let (_, lpa) = b.emit_load_param(ba, 0, unk.clone(), sp)?;
            b.set_region_results(ba, &[lpa])?;
            let (bb, _) =
                b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
            let (_, lpb) = b.emit_load_param(bb, 0, unk.clone(), sp)?;
            b.set_region_results(bb, &[lpb])?;
            let (_, vn) = b.emit_gamma(r, ps[0], &[cur], &[ba, bb], one_unk, sp)?;
            cur = vn[0];
        }
        let (pack_nid, packed) = b.emit_prim(r, PrimOp::TupleMake, &[cur, cur], unk.clone(), sp)?;
        b.set_region_results(r, &[packed])?;
        let mut m = b.finish();
        if swap_order && let Some(reg) = m.regions.get_mut(r) {
            reg.nodes.swap(0, 1);
        }
        assert!(matches!(
            validate_module(&m),
            Err(ZirError::PortStateViolation { region, node, value, reason })
                if region == r && node == pack_nid && value == cur && reason.contains("data primitives")
        ));
    }

    // 9. Theta loop-carried `Unknown` back-edge: rejects packing `p0`, keeps `ConstVal::Unit` init unpoisoned.
    for bad_pack in [true, false] {
        let (mut b, mr, _) = mk_fn(&mut interner, "mk_st", &[])?;
        let (_, mu) = b.emit_const(mr, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
        let (_, mpc) = b.emit_port_call(
            mr,
            p_io,
            PortOp::Read,
            &[mu],
            &[int_f.clone(), st_io.clone()],
            sp,
        )?;
        b.set_region_results(mr, &[mpc[1]])?;
        let (_, r, _) = b.begin_function(interner.intern("th_back"), &[], true, sp)?;
        let (_, u_init) = b.emit_const(r, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(unk.clone())])?;
        let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
        let (_, st_next) = b.emit_apply(
            tb,
            ApplyTarget::Direct(zed_zir::FuncId(0)),
            &[],
            std::slice::from_ref(&st_io),
            sp,
        )?;
        let pack_nid = if bad_pack {
            let (nid, _) = b.emit_prim(tb, PrimOp::TupleMake, &[tp[0], tp[0]], unk.clone(), sp)?;
            Some(nid)
        } else {
            None
        };
        b.set_region_results(tb, &[cf, st_next[0]])?;
        let (_, th) = b.emit_theta(r, tb, &[u_init], one_unk, sp)?;
        let (_, u_tup) = b.emit_prim(r, PrimOp::TupleMake, &[u_init], unk.clone(), sp)?;
        b.set_region_results(r, &[th[0], u_tup])?;
        if let Some(nid) = pack_nid {
            assert!(matches!(
                validate_module(&b.finish()),
                Err(ZirError::PortStateViolation { region, node, value, reason })
                    if region == tb && node == nid && value == tp[0] && reason.contains("data primitives")
            ));
        } else {
            validate_module(&b.finish())?;
        }
    }
    Ok(())
}
