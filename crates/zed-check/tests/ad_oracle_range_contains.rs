#![forbid(unsafe_code)]
//! Unit tests covering `PrimOp::RangeContains` (`TestIntervalSet`, `TypeTestSpec`, plain `Range`)
//! and `PrimOp::SetMake` (`IntervalSetMake` marker vs plain `SetMake`) lowering in
//! `elab/zir_to_kernel_coll.rs`.

use std::error::Error;

use zed_check::elab::zir_module_to_kernel_oracle;
use zed_intern::Interner;
use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, INTERVAL_SET_MAKE_MAGIC, ModuleBuilder, PrimOp, TestIntervalSetSpec,
    TypeTestCarrier, TypeTestNode, TypeTestSpec, ZirInterval, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn zir_to_kernel_dispatches_range_contains_descriptors_and_interval_set_make() -> TestRes {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let f_iset = interner.intern("test_iset");
    let f_tt = interner.intern("test_tt");
    let f_rng = interner.intern("test_rng");
    let f_mk_is = interner.intern("test_mk_iset");
    let f_mk_set = interner.intern("test_mk_set");

    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unit_f = EdgeFact::typed(ZirType::Unit);

    // 1. PrimOp::RangeContains with ZEDIS TestIntervalSetSpec -> Prim::TestIntervalSet
    let (_fid1, r1, _) = b.begin_function(f_iset, &[], true, sp)?;
    let spec_is = TestIntervalSetSpec::new(
        vec![
            ZirInterval { lo: 48, hi: 57 },
            ZirInterval { lo: 65, hi: 90 },
        ],
        false,
    );
    let (_, c_is) = b.emit_const(r1, ConstVal::Bytes(spec_is.encode()), unit_f.clone(), sp)?;
    let (_, c53) = b.emit_const(r1, ConstVal::Int(Int::from(53_i64)), int_f.clone(), sp)?;
    let (_, hit_is) = b.emit_prim(r1, PrimOp::RangeContains, &[c_is, c53], bool_f.clone(), sp)?;
    b.set_region_results(r1, &[hit_is])?;

    // 2. PrimOp::RangeContains with ZEDTY TypeTestSpec -> Prim::TestIntervalSet
    let (_fid2, r2, _) = b.begin_function(f_tt, &[], true, sp)?;
    let spec_tt = TypeTestSpec {
        negated: false,
        root: 0,
        nodes: vec![TypeTestNode::Carrier(TypeTestCarrier::Int)],
    };
    let (_, c_tt) = b.emit_const(r2, ConstVal::Bytes(spec_tt.encode()), unit_f.clone(), sp)?;
    let (_, c7) = b.emit_const(r2, ConstVal::Int(Int::from(7_i64)), int_f.clone(), sp)?;
    let (_, hit_tt) = b.emit_prim(r2, PrimOp::RangeContains, &[c_tt, c7], bool_f.clone(), sp)?;
    b.set_region_results(r2, &[hit_tt])?;

    // 3. PrimOp::RangeContains with plain IntRange -> Prim::RangeContains
    let (_fid3, r3, _) = b.begin_function(f_rng, &[], true, sp)?;
    let (_, c0) = b.emit_const(r3, ConstVal::Int(Int::from(0_i64)), int_f.clone(), sp)?;
    let (_, c10) = b.emit_const(r3, ConstVal::Int(Int::from(10_i64)), int_f.clone(), sp)?;
    let (_, c5) = b.emit_const(r3, ConstVal::Int(Int::from(5_i64)), int_f.clone(), sp)?;
    let rng_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let (_, rng) = b.emit_prim(
        r3,
        PrimOp::RangeMake { inclusive: true },
        &[c0, c10],
        rng_f,
        sp,
    )?;
    let (_, hit_rng) = b.emit_prim(r3, PrimOp::RangeContains, &[rng, c5], bool_f.clone(), sp)?;
    b.set_region_results(r3, &[hit_rng])?;

    // 4. PrimOp::SetMake with INTERVAL_SET_MAKE_MAGIC -> Prim::IntervalSetMake
    let (_fid4, r4, _) = b.begin_function(f_mk_is, &[], true, sp)?;
    let (_, mk) = b.emit_const(
        r4,
        ConstVal::Bytes(INTERVAL_SET_MAKE_MAGIC.to_vec()),
        unit_f,
        sp,
    )?;
    let (_, c1) = b.emit_const(r4, ConstVal::Int(Int::from(1_i64)), int_f.clone(), sp)?;
    let (_, c4) = b.emit_const(r4, ConstVal::Int(Int::from(4_i64)), int_f.clone(), sp)?;
    let rng_f2 = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let (_, rng2) = b.emit_prim(
        r4,
        PrimOp::RangeMake { inclusive: true },
        &[c1, c4],
        rng_f2,
        sp,
    )?;
    let set_f = EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)));
    let (_, iset) = b.emit_prim(r4, PrimOp::SetMake, &[mk, rng2], set_f.clone(), sp)?;
    let (_, c3) = b.emit_const(r4, ConstVal::Int(Int::from(3_i64)), int_f.clone(), sp)?;
    let (_, hit_in) = b.emit_prim(r4, PrimOp::SetContains, &[iset, c3], bool_f.clone(), sp)?;
    b.set_region_results(r4, &[hit_in])?;

    // 5. PrimOp::SetMake without marker -> Prim::SetMake
    let (_fid5, r5, _) = b.begin_function(f_mk_set, &[], true, sp)?;
    let (_, c9) = b.emit_const(r5, ConstVal::Int(Int::from(9_i64)), int_f, sp)?;
    let (_, s_plain) = b.emit_prim(r5, PrimOp::SetMake, &[c9], set_f, sp)?;
    let (_, hit_s) = b.emit_prim(r5, PrimOp::SetContains, &[s_plain, c9], bool_f, sp)?;
    b.set_region_results(r5, &[hit_s])?;

    let module = b.finish();
    let oracle = zir_module_to_kernel_oracle(&module, &interner)?;

    // Verify expected kernel primitives were emitted.
    let mut saw_test_iset = 0usize;
    let mut saw_range_contains = 0usize;
    let mut saw_iset_make = 0usize;
    let mut saw_set_make = 0usize;
    for raw in 0..oracle.arena.len() {
        let Some(id_u32) = u32::try_from(raw).ok() else {
            continue;
        };
        if let Some(Term::Prim { prim, .. }) = oracle.arena.get(TermId(id_u32)) {
            match prim {
                Prim::TestIntervalSet => saw_test_iset += 1,
                Prim::RangeContains => saw_range_contains += 1,
                Prim::IntervalSetMake => saw_iset_make += 1,
                Prim::SetMake => saw_set_make += 1,
                _ => {}
            }
        }
    }
    assert_eq!(saw_test_iset, 2, "expected 2 Prim::TestIntervalSet terms");
    assert_eq!(saw_range_contains, 1, "expected 1 Prim::RangeContains term");
    assert_eq!(saw_iset_make, 1, "expected 1 Prim::IntervalSetMake term");
    assert_eq!(saw_set_make, 1, "expected 1 Prim::SetMake term");

    // Evaluate every function in zed-kernel and confirm all 5 return Bool(true).
    for name in [f_iset, f_tt, f_rng, f_mk_is, f_mk_set] {
        let out = oracle.eval_call(name, &[], &mut interner)?;
        assert_eq!(out, Value::Bool(true), "kernel eval failed for {name:?}");
    }
    Ok(())
}
