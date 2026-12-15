//! Unit tests for `ElseHandle` byte-body interval joins in `int_interval_prop`.

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{ElseArm, ModuleBuilder, ParamSpec, RegionKind};

use super::*;

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

#[test]
fn else_handle_byte_body_is_bounded_but_gamma_and_arm_bytes_are_not() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [
        ParamSpec::new(EdgeFact::typed(ZirType::Str)),
        ParamSpec::new(int_fact()),
        ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
    ];
    let (fid, root, pv) = b.begin_function(interner.intern("f"), &params, true, sp())?;
    b.set_entry(fid);
    let (s, i, cond) = (pv[0], pv[1], pv[2]);

    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, byte) = b.emit_prim(eb, PrimOp::StrByteAt, &[s, i], int_fact(), sp())?;
    b.set_region_results(eb, &[byte])?;
    let atom_fact = EdgeFact::typed(ZirType::Atom(None));
    let (ea, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(atom_fact.clone())],
    )?;
    let (_, zero) = b.emit_const(ea, ConstVal::Int(Int::from(0)), int_fact(), sp())?;
    b.set_region_results(ea, &[zero])?;
    let atom = interner.intern("outOfBounds");
    let arms = [ElseArm { atom, handler: ea }];
    let (_, ok) = b.emit_else_handle(root, eb, &arms, None, &[], &[int_fact()], sp())?;

    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, one) = b.emit_const(eb2, ConstVal::Int(Int::from(1)), int_fact(), sp())?;
    b.set_region_results(eb2, &[one])?;
    let (ea2, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_fact)])?;
    let (_, arm_byte) = b.emit_prim(ea2, PrimOp::BytesGet, &[s, i], int_fact(), sp())?;
    b.set_region_results(ea2, &[arm_byte])?;
    let arms2 = [ElseArm { atom, handler: ea2 }];
    let (_, arm_out) = b.emit_else_handle(root, eb2, &arms2, None, &[], &[int_fact()], sp())?;

    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, gb) = b.emit_prim(br0, PrimOp::StrByteAt, &[s, i], int_fact(), sp())?;
    b.set_region_results(br0, &[gb])?;
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g1) = b.emit_const(br1, ConstVal::Int(Int::from(2)), int_fact(), sp())?;
    b.set_region_results(br1, &[g1])?;
    let (_, gouts) = b.emit_gamma(root, cond, &[], &[br0, br1], &[int_fact()], sp())?;

    b.set_region_results(root, &[ok[0]])?;
    let mut m = b.finish();
    let _ = propagate_int_intervals_validated(&mut m);
    assert_eq!(zir_int_closed_i128(&m, ok[0]), Some((0, 255)));
    assert_eq!(zir_int_closed_i128(&m, arm_out[0]), None);
    assert_eq!(zir_int_closed_i128(&m, gouts[0]), None);
    assert_eq!(else_body_byte_bounds(&m, eb, i, Some(eb)), None);
    assert_eq!(else_body_byte_bounds(&m, eb, one, Some(eb)), None);
    Ok(())
}
