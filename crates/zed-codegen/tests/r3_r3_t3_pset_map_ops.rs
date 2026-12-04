//! Cranelift JIT regressions verifying `PSet` self-map (`k -> k`) parity across
//! `PrimOp::MapKeys`, `PrimOp::MapValues`, `PrimOp::MapSet`, `PrimOp::MapRemove`,
//! and `PrimOp::Eq` with heap-allocated `Utf8String` elements (`live_objects() == 0`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, PrimOp, ZirType, plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn pset_supports_map_keys_values_set_remove_with_zero_leaks() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let str_ty = EdgeFact::typed(ZirType::Str);
    let set_ty = EdgeFact::typed(ZirType::Set(Box::new(ZirType::Str)));
    let map_ty = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Str), Box::new(ZirType::Str)));
    let arr_ty = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)));
    let bool_ty = EdgeFact::typed(ZirType::Bool);

    let (fid, root, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);

    let (_, sa) = b.emit_const(root, ConstVal::Str("a".into()), str_ty.clone(), sp)?;
    let (_, sb) = b.emit_const(root, ConstVal::Str("b".into()), str_ty.clone(), sp)?;
    let (_, sc) = b.emit_const(root, ConstVal::Str("c".into()), str_ty.clone(), sp)?;
    let (_, s_cap_c) = b.emit_const(root, ConstVal::Str("C".into()), str_ty, sp)?;

    let (_, pset) = b.emit_prim(root, PrimOp::SetMake, &[sa, sb], set_ty.clone(), sp)?;
    let (_, keys) = b.emit_prim(root, PrimOp::MapKeys, &[pset], arr_ty.clone(), sp)?;
    let (_, vals) = b.emit_prim(root, PrimOp::MapValues, &[pset], arr_ty.clone(), sp)?;
    let (_, want_arr) = b.emit_prim(root, PrimOp::ArrayMake, &[sa, sb], arr_ty, sp)?;

    let (_, eq_k) = b.emit_prim(root, PrimOp::Eq, &[keys, want_arr], bool_ty.clone(), sp)?;
    let (_, eq_v) = b.emit_prim(root, PrimOp::Eq, &[vals, want_arr], bool_ty.clone(), sp)?;

    // `MapSet` promotes owned `PSet` to identity `PMap` then inserts `("c", "C")`.
    let (_, with_c) = b.emit_prim(
        root,
        PrimOp::MapSet,
        &[pset, sc, s_cap_c],
        map_ty.clone(),
        sp,
    )?;
    let (_, want_map) = b.emit_prim(
        root,
        PrimOp::MapMake,
        &[sa, sa, sb, sb, sc, s_cap_c],
        map_ty.clone(),
        sp,
    )?;
    let (_, eq_set) = b.emit_prim(root, PrimOp::Eq, &[with_c, want_map], bool_ty.clone(), sp)?;

    // `MapRemove` removes `"a"` directly from owned `PSet`, matching `Map(("b", "b"))`.
    let (_, pset2) = b.emit_prim(root, PrimOp::SetMake, &[sa, sb], set_ty, sp)?;
    let (_, removed) = b.emit_prim(root, PrimOp::MapRemove, &[pset2, sa], map_ty.clone(), sp)?;
    let (_, want_rm) = b.emit_prim(root, PrimOp::MapMake, &[sb, sb], map_ty, sp)?;
    let (_, eq_rm) = b.emit_prim(root, PrimOp::Eq, &[removed, want_rm], bool_ty.clone(), sp)?;

    let (_, a1) = b.emit_prim(root, PrimOp::And, &[eq_k, eq_v], bool_ty.clone(), sp)?;
    let (_, a2) = b.emit_prim(root, PrimOp::And, &[a1, eq_set], bool_ty.clone(), sp)?;
    let (_, all_ok) = b.emit_prim(root, PrimOp::And, &[a2, eq_rm], bool_ty, sp)?;
    b.set_region_results(root, &[all_ok])?;

    let m = b.finish();
    validate_module(&m)?;
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;

    let mut ctx = RtContext::new(256);
    let res = jit.call_entry(&mut ctx)?;
    assert_eq!(res, Word::bool(true));
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "PSet MapKeys/MapValues/MapSet/MapRemove leaked heap objects"
    );
    Ok(())
}
