//! Regression tests for `theta_iv_refine` (`OPT-B-2`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::refine_theta_iv_domains;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType,
    validate_module,
};

#[test]
fn else_handle_handler_slot_zero_is_caught_atom_not_input_zero()
-> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let f_sym = interner.intern("f");
    let err_sym = interner.intern("err");
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let atom_f = EdgeFact::typed(ZirType::Atom(None));
    let sp = Span::synthetic();

    let (root, rps) = b.create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])?;
    let (_, c_ten) = b.emit_const(root, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;

    let (body, bps) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(body, &[bps[0]])?;

    let (handler, hps) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(atom_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    let (_, h_out) = b.emit_prim(handler, PrimOp::Add, &[hps[1], hps[1]], int_f.clone(), sp)?;
    b.set_region_results(handler, &[h_out])?;

    let (def_arm, dps) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(atom_f), ParamSpec::new(int_f.clone())],
    )?;
    b.set_region_results(def_arm, &[dps[1]])?;

    let (_, eh_outs) = b.emit_else_handle(
        root,
        body,
        &[ElseArm {
            atom: err_sym,
            handler,
        }],
        Some(def_arm),
        &[c_ten],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, final_v) = b.emit_prim(root, PrimOp::Add, &[rps[0], eh_outs[0]], int_f, sp)?;
    b.set_region_results(root, &[final_v])?;
    let _ = b.add_function(f_sym, root, false, sp)?;

    let mut module = b.finish();
    validate_module(&module)?;
    let _rep = refine_theta_iv_domains(&mut module);
    validate_module(&module)?;

    assert!(
        module
            .edge_fact(hps[0])
            .and_then(|f| f.domain.as_ref())
            .and_then(|d| d.interval.as_ref())
            .is_none(),
        "ElseHandle handler slot 0 (caught atom) must not receive inputs[0] bound"
    );
    assert!(
        module
            .edge_fact(dps[0])
            .and_then(|f| f.domain.as_ref())
            .and_then(|d| d.interval.as_ref())
            .is_none(),
        "ElseHandle default_arm slot 0 (caught atom) must not receive inputs[0] bound"
    );
    Ok(())
}
