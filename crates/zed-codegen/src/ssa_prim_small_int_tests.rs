//! Unit tests for boxed unary/small-int fast paths (`Wave O32b`).

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec, PrimOp, plan_module_rc};

use crate::{AtomTable, OptLevel, dump_module_clif};

#[test]
fn boxed_unary_not_and_neg_emit_inline_fast_paths() {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let main = it.intern("main");
    let unk = EdgeFact::unknown();
    let p2 = [
        ParamSpec {
            name: None,
            fact: unk.clone(),
        },
        ParamSpec {
            name: None,
            fact: unk.clone(),
        },
    ];
    let mut mb = ModuleBuilder::new();
    let (mf, mr, mps) = mb.begin_function(main, &p2, true, sp).unwrap();
    mb.set_entry(mf);
    let (_, n1) = mb
        .emit_prim(mr, PrimOp::Not, &[mps[0]], unk.clone(), sp)
        .unwrap();
    let (_, n2) = mb
        .emit_prim(mr, PrimOp::Neg, &[mps[1]], unk.clone(), sp)
        .unwrap();
    let mut acc = n2;
    for op in [
        PrimOp::BitAnd,
        PrimOp::BitOr,
        PrimOp::BitXor,
        PrimOp::Shl,
        PrimOp::Shr,
    ] {
        let (_, next) = mb
            .emit_prim(mr, op, &[acc, mps[1]], unk.clone(), sp)
            .unwrap();
        acc = next;
    }
    let (_, pair) = mb
        .emit_prim(mr, PrimOp::TupleMake, &[n1, acc], unk, sp)
        .unwrap();
    mb.set_region_results(mr, &[pair]).unwrap();
    let zir = mb.finish();
    let rc = plan_module_rc(&zir).unwrap();
    let clif = dump_module_clif(&zir, &rc, AtomTable::default(), OptLevel::Speed, true).unwrap();
    let clif_none =
        dump_module_clif(&zir, &rc, AtomTable::default(), OptLevel::Fast, false).unwrap();
    assert!(clif.contains("bxor") && clif_none.contains("ishl") && clif_none.contains("sshr"));
    assert!(clif.contains("ineg"));
    assert!(clif.contains("ishl"));
    assert!(clif.contains("sshr"));
}

#[test]
fn covers_fueled_tail_borrow_aot_and_restitute() {
    use zed_zir::{ApplyTarget, ConstVal, ElseArm, RegionKind, ZirType};
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let atoms = AtomTable::from_interner(&mut it);
    let fuel_sym = zed_intern::SymId(atoms.fuel_exhausted);
    let int_f = EdgeFact::typed(ZirType::Int);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let res_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(fuel_sym))]));
    let mut mb = ModuleBuilder::new();
    let (fid, fr, p) = mb
        .begin_function(
            it.intern("f"),
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
            false,
            sp,
        )
        .unwrap();
    let (_, z) = mb
        .emit_const(fr, ConstVal::Int(0i64.into()), int_f.clone(), sp)
        .unwrap();
    let (_, one) = mb
        .emit_const(fr, ConstVal::Int(1i64.into()), int_f.clone(), sp)
        .unwrap();
    let (_, c) = mb
        .emit_prim(
            fr,
            PrimOp::Le,
            &[p[1], z],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .unwrap();
    let (g0, _) = mb.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, cneg) = mb
        .emit_prim(
            g0,
            PrimOp::Lt,
            &[p[1], z],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .unwrap();
    let (gn0, _) = mb.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, rpush) = mb
        .emit_prim(gn0, PrimOp::ArrayPush, &[p[0], one], arr_f.clone(), sp)
        .unwrap();
    mb.set_region_results(gn0, &[rpush]).unwrap();
    let (gn1, _) = mb.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, rfail) = mb
        .emit_const(
            gn1,
            ConstVal::Atom(fuel_sym),
            EdgeFact::typed(ZirType::Atom(Some(fuel_sym))),
            sp,
        )
        .unwrap();
    mb.set_region_results(gn1, &[rfail]).unwrap();
    let (_, r0) = mb
        .emit_gamma(g0, cneg, &[], &[gn0, gn1], std::slice::from_ref(&res_f), sp)
        .unwrap();
    mb.set_region_results(g0, &[r0[0]]).unwrap();
    let (g1, _) = mb.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, nm1) = mb
        .emit_prim(g1, PrimOp::Sub, &[p[1], one], int_f.clone(), sp)
        .unwrap();
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[]).unwrap();
    let (_, rec) = mb
        .emit_apply(
            eb,
            ApplyTarget::Direct(fid),
            &[p[0], nm1],
            std::slice::from_ref(&res_f),
            sp,
        )
        .unwrap();
    mb.set_region_results(eb, &[rec[0]]).unwrap();
    let (ea, _) = mb
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(
                fuel_sym,
            ))))],
        )
        .unwrap();
    mb.set_region_results(ea, &[p[0]]).unwrap();
    let arms = [ElseArm {
        atom: fuel_sym,
        handler: ea,
    }];
    let (_, eh) = mb
        .emit_else_handle(g1, eb, &arms, None, &[], std::slice::from_ref(&res_f), sp)
        .unwrap();
    let (_, rec2) = mb
        .emit_apply(
            g1,
            ApplyTarget::Direct(fid),
            &[eh[0], nm1],
            std::slice::from_ref(&res_f),
            sp,
        )
        .unwrap();
    let _ = rec2;
    mb.set_region_results(g1, &[eh[0]]).unwrap();
    let (_, gr) = mb
        .emit_gamma(fr, c, &[], &[g0, g1], std::slice::from_ref(&res_f), sp)
        .unwrap();
    mb.set_region_results(fr, &[gr[0]]).unwrap();
    let (mf, mr, mp) = mb
        .begin_function(
            it.intern("main"),
            &[ParamSpec::new(arr_f), ParamSpec::new(int_f)],
            true,
            sp,
        )
        .unwrap();
    mb.set_entry(mf);
    let (_, mres) = mb
        .emit_apply(mr, ApplyTarget::Direct(fid), &[mp[0], mp[1]], &[res_f], sp)
        .unwrap();
    mb.set_region_results(mr, &[mres[0]]).unwrap();
    let zir = mb.finish();
    let rc = plan_module_rc(&zir).unwrap();
    let mut fuel = crate::FuelLimits::new();
    fuel.insert(fid, 10);
    let obj = crate::emit_module_object_with_fuel(
        &zir,
        &rc,
        None,
        None,
        &crate::AotConfig::default(),
        &fuel,
    )
    .unwrap();
    assert!(!obj.bytes.is_empty());
}
