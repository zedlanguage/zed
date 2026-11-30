//! Direct JIT, AOT, Perceus-reuse, `Range` `TryReuse`, and `rt_cmp` verification
//! for `R3-01` Part 2 (`coll-codegen`).

use std::cmp::Ordering;
use std::error::Error;
use std::fs;
use std::process::Command;

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule,
    LinkConfig, OptLevel, check_standalone_elf, emit_module_object, link_executable,
    rt_cmp::{format_word_canonical, word_ieee_order, word_surface_eq},
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType, apply_alias_facts,
    plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn range_try_reuse_and_const_bytes_jit_and_aot_zero_leaks() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let rng_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let bytes_f = EdgeFact::typed(ZirType::Bytes);

    let (fid, root, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, c10) = b.emit_const(root, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (_, c2) = b.emit_const(root, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, c6) = b.emit_const(root, ConstVal::Int(Int::from(6)), int_f.clone(), sp)?;

    // Build r1 = 0..=10, then slice r1 (triggers TryReuse on RangeSlice -> r1!),
    // then build r3 = 2..10 (triggers TryReuse on RangeMake!) and open r4 = 10.. (TryReuse on RangeMakeOpen!).
    let (_, r1) = b.emit_prim(
        root,
        PrimOp::RangeMake { inclusive: true },
        &[c0, c10],
        rng_f.clone(),
        sp,
    )?;
    let (_, r2) = b.emit_prim(root, PrimOp::RangeSlice, &[r1, c2, c6], rng_f.clone(), sp)?;
    let (_, l2) = b.emit_prim(root, PrimOp::RangeLen, &[r2], int_f.clone(), sp)?;
    let (_, r3) = b.emit_prim(
        root,
        PrimOp::RangeMake { inclusive: false },
        &[c2, c10],
        rng_f.clone(),
        sp,
    )?;
    let (_, l3) = b.emit_prim(root, PrimOp::RangeLen, &[r3], int_f.clone(), sp)?;
    let (_, r4) = b.emit_prim(root, PrimOp::RangeMakeOpen, &[c10], rng_f, sp)?;
    let (_, g4) = b.emit_prim(root, PrimOp::RangeGet, &[r4, c2], int_f.clone(), sp)?;
    let (_, cb) = b.emit_const(root, ConstVal::Bytes(vec![10, 20, 30, 40]), bytes_f, sp)?;
    let (_, bl) = b.emit_prim(root, PrimOp::BytesLen, &[cb], int_f.clone(), sp)?;

    let (_, s1) = b.emit_prim(root, PrimOp::Add, &[l2, l3], int_f.clone(), sp)?;
    let (_, s2) = b.emit_prim(root, PrimOp::Add, &[s1, g4], int_f.clone(), sp)?;
    let (_, tot) = b.emit_prim(root, PrimOp::Add, &[s2, bl], int_f, sp)?;
    b.set_region_results(root, &[tot])?;

    let mut module = b.finish();
    let rc = plan_module_rc(&module)?;
    apply_alias_facts(&mut module, &rc);
    verify_rc_balance(&module, &rc)?;

    let jit = JitModule::compile(
        &module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    assert!(
        jit.opt_stats().reuse_sites >= 1,
        "expected Range TryReuse site: {:?}",
        jit.opt_stats()
    );
    let mut rt = RtContext::default();
    let out = jit.call_entry(&mut rt)?;
    // l2 = 4, l3 = 8, g4 = 12, bl = 4 => 28
    assert_eq!(out, Word::int(28));
    assert_eq!(rt.heap.live_objects(), 0);

    // Emit and execute stripped standalone AOT ELF (< 1 MB, zero compiler symbols, exit 0)
    let tmp = std::env::temp_dir().join(format!("zed-coll-aot-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp)?;
    let exe = tmp.join("coll_range");
    let obj = emit_module_object(
        &module,
        &rc,
        None,
        Some(&interner),
        &AotConfig {
            atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe))?;
    let elf_bytes = fs::read(&linked.path)?;
    check_standalone_elf(&elf_bytes, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
    let run = Command::new(&linked.path).output()?;
    assert_eq!(run.status.code(), Some(0));
    assert_eq!(String::from_utf8(run.stdout)?.trim(), "int:28");
    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}

#[test]
fn rt_cmp_covers_pvec_bytes_pmap_pset_and_range_eq_order_and_format() -> TestRes {
    let mut rt = RtContext::default();

    // PVec vs Array & PVec vs PVec equality + canonical formatting
    let pv1 = rt.heap.alloc_pvec(&[Word::int(1), Word::int(2)])?;
    let pv2 = rt.heap.alloc_pvec(&[Word::int(1), Word::int(3)])?;
    let arr1 = rt.heap.alloc_array(&[Word::int(1), Word::int(2)])?;
    assert!(word_surface_eq(&rt, pv1, arr1));
    assert!(!word_surface_eq(&rt, pv1, pv2));
    assert_eq!(format_word_canonical(&rt, pv1), "array:[int:1,int:2]");

    // BytesSlice equality, ordering, and canonical formatting
    let b1 = rt.heap.alloc_bytes(&[1, 2, 3])?;
    let b2 = rt.heap.alloc_bytes(&[1, 2, 4])?;
    let b1_copy = rt.heap.alloc_bytes(&[1, 2, 3])?;
    assert!(word_surface_eq(&rt, b1, b1_copy));
    assert!(!word_surface_eq(&rt, b1, b2));
    assert_eq!(
        word_ieee_order(&rt, b1, b1_copy),
        Some(Some(Ordering::Equal))
    );
    assert_eq!(word_ieee_order(&rt, b1, b2), Some(Some(Ordering::Less)));
    assert_eq!(word_ieee_order(&rt, b2, b1), Some(Some(Ordering::Greater)));
    assert_eq!(format_word_canonical(&rt, b1), "bytes:[1,2,3]");

    // PMap equality (same & different lengths/values) + canonical formatting
    let m1 = rt
        .heap
        .alloc_pmap(&[(Word::int(2), Word::f64(0.0)), (Word::int(1), Word::int(9))])?;
    let m2 = rt.heap.alloc_pmap(&[
        (Word::int(1), Word::int(9)),
        (Word::int(2), Word::f64(-0.0)),
    ])?;
    let m3 = rt.heap.alloc_pmap(&[(Word::int(1), Word::int(9))])?;
    assert!(word_surface_eq(&rt, m1, m2));
    assert!(!word_surface_eq(&rt, m1, m3));
    assert_eq!(
        format_word_canonical(&rt, m1),
        "map:{int:1=>int:9,int:2=>f64:0x0000000000000000}"
    );

    // PSet equality + canonical formatting
    let s1 = rt.heap.alloc_pset(&[Word::int(5), Word::int(2)])?;
    let s2 = rt.heap.alloc_pset(&[Word::int(2), Word::int(5)])?;
    let s3 = rt.heap.alloc_pset(&[Word::int(2)])?;
    assert!(word_surface_eq(&rt, s1, s2));
    assert!(!word_surface_eq(&rt, s1, s3));
    assert_eq!(format_word_canonical(&rt, s1), "set:{int:2,int:5}");

    // Range equality + canonical formatting (open, incl, excl, non-unit step)
    let r_open = rt.heap.alloc_range_open(3, 1)?;
    let r_incl = rt.heap.alloc_range(1, 5, 1, true)?;
    let r_excl = rt.heap.alloc_range(1, 5, 1, false)?;
    let r_step = rt.heap.alloc_range(0, 10, 2, true)?;
    assert!(word_surface_eq(&rt, r_incl, r_incl));
    assert!(!word_surface_eq(&rt, r_incl, r_excl));
    assert_eq!(format_word_canonical(&rt, r_open), "range:3..");
    assert_eq!(format_word_canonical(&rt, r_incl), "range:1..=5");
    assert_eq!(format_word_canonical(&rt, r_excl), "range:1..<5");
    assert_eq!(format_word_canonical(&rt, r_step), "range:0..=10:2");

    for w in [
        pv1, pv2, arr1, b1, b2, b1_copy, m1, m2, m3, s1, s2, s3, r_open, r_incl, r_excl, r_step,
    ] {
        rt.heap.dec_rc(w)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn jit_exercises_all_27_r3_collection_prims_directly_with_zero_leaks() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let any = EdgeFact::unknown();

    let (fid, root, params) = b.begin_function(
        interner.intern("all_r3_prims"),
        &[ParamSpec::new(any.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), any.clone(), sp)?;
    let (_, c2) = b.emit_const(root, ConstVal::Int(Int::from(2)), any.clone(), sp)?;
    let (_, c3) = b.emit_const(root, ConstVal::Int(Int::from(3)), any.clone(), sp)?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), any.clone(), sp)?;

    let (_, a0) = b.emit_prim(root, PrimOp::ArrayMake, &[c1, c2], any.clone(), sp)?;
    let (_, a1) = b.emit_prim(root, PrimOp::ArrayPush, &[a0, c3], any.clone(), sp)?;
    let (_, a2) = b.emit_prim(
        root,
        PrimOp::ArraySet,
        &[a1, c0, params[0]],
        any.clone(),
        sp,
    )?;
    let (_, a3) = b.emit_prim(root, PrimOp::ArrayMake, &[c3], any.clone(), sp)?;
    let (_, a4) = b.emit_prim(root, PrimOp::ArrayConcat, &[a2, a3], any.clone(), sp)?;
    let (_, pop_t) = b.emit_prim(root, PrimOp::ArrayPop, &[a4], any.clone(), sp)?;
    let (_, popped) = b.emit_prim(root, PrimOp::TupleGet(1), &[pop_t], any.clone(), sp)?;

    let (_, m0) = b.emit_prim(root, PrimOp::MapMake, &[c1, c2], any.clone(), sp)?;
    let (_, m1) = b.emit_prim(root, PrimOp::MapSet, &[m0, c2, c3], any.clone(), sp)?;
    let (_, m_has) = b.emit_prim(root, PrimOp::MapContains, &[m1, c2], any.clone(), sp)?;
    let (_, m_keys) = b.emit_prim(root, PrimOp::MapKeys, &[m1], any.clone(), sp)?;
    let (_, m_vals) = b.emit_prim(root, PrimOp::MapValues, &[m1], any.clone(), sp)?;
    let (_, m_len) = b.emit_prim(root, PrimOp::MapLen, &[m1], any.clone(), sp)?;
    let (_, m2) = b.emit_prim(root, PrimOp::MapRemove, &[m1, c1], any.clone(), sp)?;
    let (_, m_val) = b.emit_prim(root, PrimOp::MapGet, &[m2, c2], any.clone(), sp)?;

    let (_, s0) = b.emit_prim(root, PrimOp::SetMake, &[c1, c2], any.clone(), sp)?;
    let (_, s1) = b.emit_prim(root, PrimOp::SetInsert, &[s0, c3], any.clone(), sp)?;
    let (_, s2) = b.emit_prim(root, PrimOp::SetRemove, &[s1, c1], any.clone(), sp)?;
    let (_, s_other) = b.emit_prim(root, PrimOp::SetMake, &[c2], any.clone(), sp)?;
    let (_, su) = b.emit_prim(root, PrimOp::SetUnion, &[s2, s_other], any.clone(), sp)?;
    let (_, si) = b.emit_prim(root, PrimOp::SetInter, &[su, s_other], any.clone(), sp)?;
    let (_, sd) = b.emit_prim(root, PrimOp::SetDiff, &[su, s_other], any.clone(), sp)?;
    let (_, s_has) = b.emit_prim(root, PrimOp::SetContains, &[si, c2], any.clone(), sp)?;
    let (_, s_len) = b.emit_prim(root, PrimOp::SetLen, &[sd], any.clone(), sp)?;

    let (_, b0) = b.emit_prim(root, PrimOp::BytesMake, &[c1, c2], any.clone(), sp)?;
    let (_, b1) = b.emit_prim(root, PrimOp::BytesConcat, &[b0, b0], any.clone(), sp)?;
    let (_, b2) = b.emit_prim(root, PrimOp::BytesSlice, &[b1, c1, c3], any.clone(), sp)?;
    let (_, b_g) = b.emit_prim(root, PrimOp::BytesGet, &[b2, c0], any.clone(), sp)?;
    let (_, b_l) = b.emit_prim(root, PrimOp::BytesLen, &[b2], any.clone(), sp)?;

    let (_, r0) = b.emit_prim(
        root,
        PrimOp::RangeMake { inclusive: true },
        &[c1, c3],
        any.clone(),
        sp,
    )?;
    let (_, r_c) = b.emit_prim(root, PrimOp::RangeContains, &[r0, c2], any.clone(), sp)?;
    let (_, res) = b.emit_prim(
        root,
        PrimOp::TupleMake,
        &[
            popped, m_has, m_keys, m_vals, m_len, m_val, s_has, s_len, b_g, b_l, r_c,
        ],
        any,
        sp,
    )?;
    b.set_region_results(root, &[res])?;

    let mut module = b.finish();
    let rc = plan_module_rc(&module)?;
    apply_alias_facts(&mut module, &rc);
    verify_rc_balance(&module, &rc)?;
    let jit = JitModule::compile(
        &module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut rt = RtContext::default();
    let out = jit.call_func(fid, &mut rt, &[Word::int(9)])?;
    assert_eq!(
        format_word_canonical(&rt, out),
        "tuple:(int:3,bool:true,array:[int:1,int:2],array:[int:2,int:3],int:2,int:3,bool:true,int:1,int:2,int:2,bool:true)"
    );
    rt.heap.dec_rc(out)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}
