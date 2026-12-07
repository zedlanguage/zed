//! Direct unit-coverage suite for `zed-codegen::match_gen::interval_set`,
//! `rt_coll_map` interval-set shims, `rt_coll_seq` CT contains, and `rt_cmp`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, INTERVAL_SET_MAKE_MAGIC, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    TestIntervalSetSpec, ZirInterval, ZirType, emit_test_interval_set, plan_module_rc,
};

type Res = Result<(), Box<dyn Error>>;

fn run_spec_with_clif(
    spec: &TestIntervalSetSpec,
    arg: OwnedWord,
) -> Result<(bool, String), Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (rid, params) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec {
            name: None,
            fact: EdgeFact::unknown(),
        }],
    )?;
    let (_, res) = emit_test_interval_set(&mut mb, rid, params[0], spec, sp)?;
    mb.set_region_results(rid, &[res])?;
    let fid = mb.add_function(interner.intern("main"), rid, true, sp)?;
    mb.set_entry(fid);
    let zir = mb.finish();
    let rc = plan_module_rc(&zir)?;
    let clif = dump_module_clif(&zir, &rc, AtomTable::default(), OptLevel::Speed, true)?;
    let jit = JitModule::compile(&zir, &rc, JitConfig::default())?;
    let mut rt = RtContext::default();
    let out = jit.call_func_owned(fid, &mut rt, &[&arg])?;
    let hit = out.as_ref(&rt.heap)?.as_bool().unwrap_or(false);
    rt.heap.release(out)?;
    rt.heap.release(arg)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok((hit, clif))
}

fn run_spec_on_word(spec: &TestIntervalSetSpec, arg: OwnedWord) -> Result<bool, Box<dyn Error>> {
    Ok(run_spec_with_clif(spec, arg)?.0)
}

#[test]
fn codegen_interval_set_boxed_scalar_and_nonzero_bitset_paths() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let (_, bv) = mb.emit_const(
        rid,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let spec_neg = TestIntervalSetSpec::new(vec![ZirInterval { lo: 0, hi: 10 }], true);
    let (_, r) = emit_test_interval_set(&mut mb, rid, bv, &spec_neg, sp)?;
    mb.set_region_results(rid, &[r])?;
    let fid = mb.add_function(interner.intern("main"), rid, true, sp)?;
    mb.set_entry(fid);
    let zir = mb.finish();
    let rc = plan_module_rc(&zir)?;
    let jit = JitModule::compile(&zir, &rc, JitConfig::default())?;
    let mut rt = RtContext::default();
    let out = jit.call_func_owned(fid, &mut rt, &[])?;
    assert_eq!(out.as_ref(&rt.heap)?.as_bool(), Some(true));
    rt.heap.release(out)?;
    assert_eq!(rt.heap.live_objects(), 0);

    // Non-zero base RodataBitset + non-zero base Bitmask64 (covers base != 0 paths).
    let non_ct_bm = TestIntervalSetSpec::new(
        vec![ZirInterval { lo: 10, hi: 20 }, ZirInterval::singleton(30)],
        false,
    );
    assert!(run_spec_on_word(&non_ct_bm, OwnedWord::int(30))?);
    assert!(!run_spec_on_word(&non_ct_bm, OwnedWord::int(5))?);
    let nonzero_bs = TestIntervalSetSpec::new(
        (0..6)
            .map(|i| ZirInterval {
                lo: 100 + i * 100,
                hi: 105 + i * 100,
            })
            .collect(),
        false,
    );
    assert!(run_spec_on_word(&nonzero_bs, OwnedWord::int(302))?);
    assert!(!run_spec_on_word(&nonzero_bs, OwnedWord::int(50))?);
    Ok(())
}

#[test]
fn codegen_interval_set_ct_zero_shift_and_trivial_paths() -> Res {
    let ct_empty = TestIntervalSetSpec::new(vec![], false).with_constant_time(true);
    let ct_univ = TestIntervalSetSpec::new(
        vec![ZirInterval {
            lo: i64::MIN,
            hi: i64::MAX,
        }],
        false,
    )
    .with_constant_time(true);
    let ct_bm = TestIntervalSetSpec::new(
        vec![ZirInterval { lo: 10, hi: 20 }, ZirInterval::singleton(30)],
        false,
    )
    .with_constant_time(true);
    let ct_lin = TestIntervalSetSpec::new(
        vec![
            ZirInterval { lo: 0, hi: 10 },
            ZirInterval { lo: 1000, hi: 2000 },
        ],
        true,
    )
    .with_constant_time(true);

    assert!(!run_spec_on_word(&ct_empty, OwnedWord::int(5))?);
    assert!(run_spec_on_word(&ct_univ, OwnedWord::int(5))?);
    assert!(!run_spec_on_word(&ct_univ, OwnedWord::bool(true))?);
    let (ct_hit, ct_clif) = run_spec_with_clif(&ct_bm, OwnedWord::int(30))?;
    assert!(ct_hit);
    assert!(
        !ct_clif.contains("ushr")
            && !ct_clif.contains("ishl")
            && !ct_clif.contains("symbol_value")
            && !ct_clif.contains("br_table"),
        "CT span<=64 must not use variable shifts, .rodata, or br_table:\n{ct_clif}"
    );
    assert!(!run_spec_on_word(&ct_bm, OwnedWord::int(31))?);
    assert!(!run_spec_on_word(&ct_lin, OwnedWord::int(1500))?);
    assert!(run_spec_on_word(&ct_lin, OwnedWord::bool(false))?);
    Ok(())
}

#[test]
fn codegen_interval_set_dynamic_ct_and_canonical_format() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut mb2 = ModuleBuilder::new();
    let (r2, p2) = mb2.create_region(
        RegionKind::Function,
        &[ParamSpec {
            name: None,
            fact: int_f.clone(),
        }],
    )?;
    let (_, mk) = mb2.emit_const(
        r2,
        ConstVal::Bytes(INTERVAL_SET_MAKE_MAGIC.to_vec()),
        EdgeFact::typed(ZirType::Unit),
        sp,
    )?;
    let (_, c0) = mb2.emit_const(r2, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, c5) = mb2.emit_const(r2, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
    let (_, rng) = mb2.emit_prim(
        r2,
        PrimOp::RangeMake { inclusive: true },
        &[c0, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp,
    )?;
    let (_, iset) = mb2.emit_prim(
        r2,
        PrimOp::SetMake,
        &[mk, rng],
        EdgeFact::typed(ZirType::Record(Vec::new())),
        sp,
    )?;
    let (_, hit_ct) = mb2.emit_prim(
        r2,
        PrimOp::RangeContains,
        &[iset, p2[0]],
        bool_f.clone(),
        sp,
    )?;
    let (_, rlen) = mb2.emit_prim(r2, PrimOp::RangeLen, &[rng], int_f, sp)?;
    let (_, eq_s) = mb2.emit_prim(r2, PrimOp::Eq, &[iset, iset], bool_f, sp)?;
    let (_, tup) = mb2.emit_prim(
        r2,
        PrimOp::TupleMake,
        &[hit_ct, rlen, eq_s, iset],
        EdgeFact::unknown(),
        sp,
    )?;
    mb2.set_region_results(r2, &[tup])?;
    let f2 = mb2.add_function(interner.intern("main"), r2, true, sp)?;
    mb2.set_entry(f2);
    let z2 = mb2.finish();
    let rc2 = plan_module_rc(&z2)?;
    let jit2 = JitModule::compile(&z2, &rc2, JitConfig::default())?;
    let mut rt2 = RtContext::default();
    let out2 = jit2.call_func_owned(f2, &mut rt2, &[&OwnedWord::int(3)])?;
    let canon = zed_codegen::rt_owned::format_word_ref_canonical(&rt2, out2.as_ref(&rt2.heap)?)?;
    assert_eq!(
        canon,
        "tuple:(bool:true,int:6,bool:true,interval_set:[0..=5])"
    );
    rt2.heap.release(out2)?;
    assert_eq!(rt2.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn codegen_interval_set_shim_edge_and_coll_paths() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let unk = EdgeFact::unknown();
    let mut mb = ModuleBuilder::new();
    let (rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let (_, mk) = mb.emit_const(
        rid,
        ConstVal::Bytes(INTERVAL_SET_MAKE_MAGIC.to_vec()),
        EdgeFact::typed(ZirType::Unit),
        sp,
    )?;
    let (_, c0) = mb.emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, c5) = mb.emit_const(rid, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
    let (_, btrue) = mb.emit_const(
        rid,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let err_sym = interner.intern("err");
    let a_sym = interner.intern("a");
    let b_sym = interner.intern("b");
    let errs_sym = interner.intern("errs");
    let (_, e_atom) = mb.emit_const(rid, ConstVal::Atom(err_sym), unk.clone(), sp)?;
    let (_, a_atom) = mb.emit_const(rid, ConstVal::Atom(a_sym), unk.clone(), sp)?;
    let (_, b_atom) = mb.emit_const(rid, ConstVal::Atom(b_sym), unk.clone(), sp)?;
    let (_, iset) = mb.emit_prim(rid, PrimOp::SetMake, &[mk, c0, c5], unk.clone(), sp)?;
    let (_, arr_err) = mb.emit_prim(rid, PrimOp::ArrayMake, &[c0, e_atom], unk.clone(), sp)?;
    let (_, err_iset) = mb.emit_prim(rid, PrimOp::SetMake, &[mk, arr_err], unk.clone(), sp)?;
    let (_, has_err) = mb.emit_prim(rid, PrimOp::SetContains, &[iset, e_atom], unk.clone(), sp)?;
    let (_, has_bool) = mb.emit_prim(rid, PrimOp::SetContains, &[iset, btrue], unk.clone(), sp)?;
    let (_, pset) = mb.emit_prim(rid, PrimOp::SetMake, &[c0, c5], unk.clone(), sp)?;
    let (_, pset_len) = mb.emit_prim(rid, PrimOp::RangeLen, &[pset], int_f.clone(), sp)?;
    let (_, pam) = mb.emit_prim(rid, PrimOp::SeqMake, &[c0], unk.clone(), sp)?;
    let (_, pam2) = mb.emit_prim(rid, PrimOp::SeqMake, &[c5], unk.clone(), sp)?;
    let (_, pam_emp) = mb.emit_prim(rid, PrimOp::SeqMake, &[], unk.clone(), sp)?;
    let (_, pushed) = mb.emit_prim(rid, PrimOp::ArrayPush, &[pam, c5], unk.clone(), sp)?;
    let (_, concated) = mb.emit_prim(rid, PrimOp::ArrayConcat, &[pam, pam2], unk.clone(), sp)?;
    let (_, popped_emp) = mb.emit_prim(rid, PrimOp::ArrayPop, &[pam_emp], unk.clone(), sp)?;
    let (_, id_map) = mb.emit_prim(rid, PrimOp::MapMake, &[a_atom, a_atom], unk.clone(), sp)?;
    let (_, errs_map) =
        mb.emit_prim(rid, PrimOp::AtomWrap(errs_sym), &[id_map], unk.clone(), sp)?;
    let (_, merged_err) =
        mb.emit_prim(rid, PrimOp::SetUnion, &[errs_map, b_atom], unk.clone(), sp)?;
    let (_, tup) = mb.emit_prim(
        rid,
        PrimOp::TupleMake,
        &[
            err_iset, has_err, has_bool, pset_len, pushed, concated, popped_emp, merged_err,
        ],
        unk,
        sp,
    )?;
    mb.set_region_results(rid, &[tup])?;
    let fid = mb.add_function(interner.intern("main"), rid, true, sp)?;
    mb.set_entry(fid);
    let zir = mb.finish();
    let rc = plan_module_rc(&zir)?;
    let cfg = JitConfig {
        atoms: AtomTable::from_interner(&mut interner),
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&zir, &rc, cfg)?;
    let mut rt = RtContext::default();
    let out = jit.call_func_owned(fid, &mut rt, &[])?;
    let canon = zed_codegen::rt_owned::format_word_ref_canonical(&rt, out.as_ref(&rt.heap)?)?;
    assert!(canon.contains("int:2"), "unexpected canon: {canon}");
    rt.heap.release(out)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn codegen_rt_coll_slice_concat_and_interval_len_paths() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let unk = EdgeFact::unknown();
    let mut mb = ModuleBuilder::new();
    let (rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let (_, mk) = mb.emit_const(
        rid,
        ConstVal::Bytes(INTERVAL_SET_MAKE_MAGIC.to_vec()),
        EdgeFact::typed(ZirType::Unit),
        sp,
    )?;
    let (_, cn1) = mb.emit_const(rid, ConstVal::Int(Int::from(-1)), int_f.clone(), sp)?;
    let (_, c0) = mb.emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, c1) = mb.emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, c5) = mb.emit_const(rid, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
    let (_, iset) = mb.emit_prim(rid, PrimOp::SetMake, &[mk, c0, c5], unk.clone(), sp)?;
    let (_, iset_len) = mb.emit_prim(rid, PrimOp::SetLen, &[iset], int_f, sp)?;
    let (_, pam1) = mb.emit_prim(rid, PrimOp::SeqMake, &[c0], unk.clone(), sp)?;
    let (_, pam2) = mb.emit_prim(rid, PrimOp::SeqMake, &[c5], unk.clone(), sp)?;
    let (_, pv2) = mb.emit_prim(rid, PrimOp::ArrayPush, &[pam1, c1], unk.clone(), sp)?;
    let (_, sliced) = mb.emit_prim(rid, PrimOp::ArraySlice, &[pv2, cn1, c1], unk.clone(), sp)?;
    let (_, cat_uniq) = mb.emit_prim(rid, PrimOp::ArrayConcat, &[pv2, pam2], unk.clone(), sp)?;
    let (_, updated) = mb.emit_prim(rid, PrimOp::ArraySet, &[cat_uniq, c0, c5], unk.clone(), sp)?;
    let (_, tup) = mb.emit_prim(
        rid,
        PrimOp::TupleMake,
        &[iset_len, sliced, updated],
        unk,
        sp,
    )?;
    mb.set_region_results(rid, &[tup])?;
    let fid = mb.add_function(interner.intern("main"), rid, true, sp)?;
    mb.set_entry(fid);
    let zir = mb.finish();
    let rc = plan_module_rc(&zir)?;
    let cfg = JitConfig {
        atoms: AtomTable::from_interner(&mut interner),
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&zir, &rc, cfg)?;
    let mut rt = RtContext::default();
    let out = jit.call_func_owned(fid, &mut rt, &[])?;
    let canon = zed_codegen::rt_owned::format_word_ref_canonical(&rt, out.as_ref(&rt.heap)?)?;
    assert!(canon.contains("int:2"), "unexpected canon: {canon}");
    rt.heap.release(out)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}
