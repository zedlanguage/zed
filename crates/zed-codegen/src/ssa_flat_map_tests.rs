#![forbid(unsafe_code)]

use super::*;
use crate::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, PrimOp, ZirType, plan_module_rc,
};

fn bounded_i64(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn const_mix64_runtime_matches_compile_time_eval() {
    assert_eq!(const_mix64(0), const { const_mix64(0) });
    assert_eq!(const_mix64(1), const { const_mix64(1) });
    assert_ne!(const_mix64(0x517c_c1b7_2722_0a95), 0);
}

fn build_flat_map_test_module(it: &mut Interner, pad_funcs: usize) -> zed_zir::ZirModule {
    let sp = Span::synthetic();
    let i_f = bounded_i64(-1_000_000, 1_000_000);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let s_f = EdgeFact::typed(ZirType::Str);
    let dyn_f = EdgeFact::unknown();
    let m_ii = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let m_si = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Str), Box::new(ZirType::Int)));
    let mut mb = ModuleBuilder::new();
    for idx in 0..pad_funcs {
        let (_, r_pad, _) = mb
            .begin_function(it.intern(&format!("pad_map_{idx}")), &[], true, sp)
            .expect("pad");
        let (_, z) = mb
            .emit_const(r_pad, ConstVal::Int(Int::from(0)), i_f.clone(), sp)
            .expect("z");
        mb.set_region_results(r_pad, &[z]).expect("pad_res");
    }

    let (main_fid, r, _) = mb
        .begin_function(it.intern("run_map"), &[], true, sp)
        .expect("run_map");
    mb.set_entry(main_fid);
    let (_, k1) = mb
        .emit_const(r, ConstVal::Int(Int::from(7)), i_f.clone(), sp)
        .expect("k1");
    let (_, k2) = mb
        .emit_const(r, ConstVal::Int(Int::from(99)), i_f.clone(), sp)
        .expect("k2");
    let (_, k_miss) = mb
        .emit_const(r, ConstVal::Int(Int::from(12345)), i_f.clone(), sp)
        .expect("k_miss");
    let (_, v10) = mb
        .emit_const(r, ConstVal::Int(Int::from(10)), i_f.clone(), sp)
        .expect("v10");
    let (_, v25) = mb
        .emit_const(r, ConstVal::Int(Int::from(25)), i_f.clone(), sp)
        .expect("v25");
    let (_, m0) = mb
        .emit_prim(r, PrimOp::MapMake, &[k1, v10], m_ii.clone(), sp)
        .expect("m0");
    let (_, m1) = mb
        .emit_prim(r, PrimOp::MapSet, &[m0, k1, v25], m_ii.clone(), sp)
        .expect("m1");
    // New key insert into existing FlatMap exercises empty-home insert path.
    let (_, m2) = mb
        .emit_prim(r, PrimOp::MapSet, &[m1, k2, v10], m_ii, sp)
        .expect("m2");
    let (_, len_i) = mb
        .emit_prim(r, PrimOp::MapLen, &[m2], i_f.clone(), sp)
        .expect("len_i");
    let (_, got_i) = mb
        .emit_prim(r, PrimOp::MapGet, &[m2, k1], i_f.clone(), sp)
        .expect("got_i");
    let (_, got_k2) = mb
        .emit_prim(r, PrimOp::MapGet, &[m2, k2], i_f.clone(), sp)
        .expect("got_k2");
    // Miss path (`#notFound` inline return) + MapContains hit & miss.
    let (_, _miss_i) = mb
        .emit_prim(r, PrimOp::MapGet, &[m2, k_miss], dyn_f, sp)
        .expect("miss_i");
    let (_, _has_hit) = mb
        .emit_prim(r, PrimOp::MapContains, &[m2, k1], b_f.clone(), sp)
        .expect("has_hit");
    let (_, _has_miss) = mb
        .emit_prim(r, PrimOp::MapContains, &[m2, k_miss], b_f.clone(), sp)
        .expect("has_miss");

    // Also exercise SmallString key dispatch (`emit_key_hash_dispatch`) on Map(Str, Int).
    let (_, sk) = mb
        .emit_const(r, ConstVal::Str("alpha".to_owned()), s_f.clone(), sp)
        .expect("sk");
    let (_, sk_miss) = mb
        .emit_const(r, ConstVal::Str("omega".to_owned()), s_f, sp)
        .expect("sk_miss");
    let (_, sm0) = mb
        .emit_prim(r, PrimOp::MapMake, &[sk, v10], m_si.clone(), sp)
        .expect("sm0");
    let (_, sm1) = mb
        .emit_prim(r, PrimOp::MapSet, &[sm0, sk, v25], m_si, sp)
        .expect("sm1");
    let (_, got_s) = mb
        .emit_prim(r, PrimOp::MapGet, &[sm1, sk], i_f.clone(), sp)
        .expect("got_s");
    let (_, _has_s) = mb
        .emit_prim(r, PrimOp::MapContains, &[sm1, sk_miss], b_f, sp)
        .expect("has_s");

    let (_, s0) = mb
        .emit_prim(r, PrimOp::Add, &[len_i, got_i], i_f.clone(), sp)
        .expect("s0");
    let (_, s1) = mb
        .emit_prim(r, PrimOp::Add, &[s0, got_k2], i_f.clone(), sp)
        .expect("s1");
    let (_, total) = mb
        .emit_prim(r, PrimOp::Add, &[s1, got_s], i_f, sp)
        .expect("total");
    mb.set_region_results(r, &[total]).expect("res");
    mb.finish()
}

#[test]
fn flat_map_unboxed_int_str_keys_and_large_module_non_loop_paths() {
    for pad_funcs in [0usize, 65usize] {
        let mut it = Interner::new();
        let zir = build_flat_map_test_module(&mut it, pad_funcs);
        let rc = plan_module_rc(&zir).expect("rc");
        let atoms = AtomTable::from_interner(&mut it);
        let jit = JitModule::compile(
            &zir,
            &rc,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
            },
        )
        .expect("jit");
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let args: [&OwnedWord; 0] = [];
        let res = jit
            .call_by_name_owned(it.intern("run_map"), &mut ctx, &args)
            .expect("call");
        // len(2) + got_i(25) + got_k2(10) + got_s(25) = 62
        assert_eq!(res.as_int(), Some(62), "pad_funcs={pad_funcs}");
        ctx.heap.release(res).expect("release");
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}

#[test]
fn coll_ops_all_map_set_bytes_range_arms_lower_cleanly() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let i_f = bounded_i64(-100, 100);
    let dyn_f = EdgeFact::unknown();
    let mut mb = ModuleBuilder::new();
    let (fid, r, _) = mb
        .begin_function(it.intern("coll_arms"), &[], true, sp)
        .expect("fn");
    mb.set_entry(fid);
    let (_, z) = mb
        .emit_const(r, ConstVal::Int(Int::from(0)), i_f.clone(), sp)
        .expect("z");
    let (_, one) = mb
        .emit_const(r, ConstVal::Int(Int::from(1)), i_f.clone(), sp)
        .expect("one");
    let (_, two) = mb
        .emit_const(r, ConstVal::Int(Int::from(2)), i_f.clone(), sp)
        .expect("two");
    let (_, a0) = mb
        .emit_prim(r, PrimOp::ArrayMake, &[one], dyn_f.clone(), sp)
        .expect("a0");
    let (_, a1) = mb
        .emit_prim(r, PrimOp::ArrayMake, &[two], dyn_f.clone(), sp)
        .expect("a1");
    let (_, _ac) = mb
        .emit_prim(r, PrimOp::ArrayConcat, &[a0, a1], dyn_f.clone(), sp)
        .expect("ac");
    let (_, m0) = mb
        .emit_prim(r, PrimOp::MapMake, &[one, two], dyn_f.clone(), sp)
        .expect("m0");
    let (_, _mk) = mb
        .emit_prim(r, PrimOp::MapKeys, &[m0], dyn_f.clone(), sp)
        .expect("mk");
    let (_, _mv) = mb
        .emit_prim(r, PrimOp::MapValues, &[m0], dyn_f.clone(), sp)
        .expect("mv");
    let (_, _mr) = mb
        .emit_prim(r, PrimOp::MapRemove, &[m0, one], dyn_f.clone(), sp)
        .expect("mr");
    let (_, s0) = mb
        .emit_prim(r, PrimOp::SetMake, &[one], dyn_f.clone(), sp)
        .expect("s0");
    let (_, s1) = mb
        .emit_prim(r, PrimOp::SetInsert, &[s0, two], dyn_f.clone(), sp)
        .expect("s1");
    let (_, _sc) = mb
        .emit_prim(r, PrimOp::SetContains, &[s1, one], dyn_f.clone(), sp)
        .expect("sc");
    let (_, _sl) = mb
        .emit_prim(r, PrimOp::SetLen, &[s1], i_f.clone(), sp)
        .expect("sl");
    let (_, s2) = mb
        .emit_prim(r, PrimOp::SetRemove, &[s1, one], dyn_f.clone(), sp)
        .expect("s2");
    let (_, s3) = mb
        .emit_prim(r, PrimOp::SetMake, &[two], dyn_f.clone(), sp)
        .expect("s3");
    let (_, _su) = mb
        .emit_prim(r, PrimOp::SetUnion, &[s2, s3], dyn_f.clone(), sp)
        .expect("su");
    let (_, _si) = mb
        .emit_prim(r, PrimOp::SetInter, &[s2, s3], dyn_f.clone(), sp)
        .expect("si");
    let (_, _sd) = mb
        .emit_prim(r, PrimOp::SetDiff, &[s2, s3], dyn_f.clone(), sp)
        .expect("sd");
    let (_, b0) = mb
        .emit_prim(r, PrimOp::BytesMake, &[one, two], dyn_f.clone(), sp)
        .expect("b0");
    let (_, _bl) = mb
        .emit_prim(r, PrimOp::BytesLen, &[b0], i_f.clone(), sp)
        .expect("bl");
    let (_, _bg) = mb
        .emit_prim(r, PrimOp::BytesGet, &[b0, z], dyn_f.clone(), sp)
        .expect("bg");
    let (_, _bs) = mb
        .emit_prim(r, PrimOp::BytesSlice, &[b0, z, one], dyn_f.clone(), sp)
        .expect("bs");
    let (_, _bc) = mb
        .emit_prim(r, PrimOp::BytesConcat, &[b0, b0], dyn_f.clone(), sp)
        .expect("bc");
    let (_, rg) = mb
        .emit_prim(
            r,
            PrimOp::RangeMake { inclusive: true },
            &[z, two],
            dyn_f.clone(),
            sp,
        )
        .expect("rg");
    let (_, _ro) = mb
        .emit_prim(r, PrimOp::RangeMakeOpen, &[z], dyn_f.clone(), sp)
        .expect("ro");
    let (_, _rl) = mb
        .emit_prim(r, PrimOp::RangeLen, &[rg], i_f.clone(), sp)
        .expect("rl");
    let (_, _rget) = mb
        .emit_prim(r, PrimOp::RangeGet, &[rg, z], dyn_f.clone(), sp)
        .expect("rget");
    let (_, _rc) = mb
        .emit_prim(r, PrimOp::RangeContains, &[rg, one], dyn_f.clone(), sp)
        .expect("rc");
    let (_, _rs) = mb
        .emit_prim(r, PrimOp::RangeSlice, &[rg, z, one], dyn_f, sp)
        .expect("rs");
    mb.set_region_results(r, &[one]).expect("res");
    let zir = mb.finish();
    let rc = plan_module_rc(&zir).expect("rc");
    let atoms = AtomTable::from_interner(&mut it);
    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )
    .expect("jit");
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let args: [&OwnedWord; 0] = [];
    let res = jit
        .call_by_name_owned(it.intern("coll_arms"), &mut ctx, &args)
        .expect("call");
    assert_eq!(res.as_int(), Some(1));
    ctx.heap.release(res).expect("release");
    assert_eq!(ctx.heap.live_objects(), 0);
}
