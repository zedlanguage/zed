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
    let s_f = EdgeFact::typed(ZirType::Str);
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
        .emit_prim(r, PrimOp::MapSet, &[m0, k1, v25], m_ii, sp)
        .expect("m1");
    let (_, len_i) = mb
        .emit_prim(r, PrimOp::MapLen, &[m1], i_f.clone(), sp)
        .expect("len_i");
    let (_, got_i) = mb
        .emit_prim(r, PrimOp::MapGet, &[m1, k1], i_f.clone(), sp)
        .expect("got_i");

    // Also exercise SmallString key dispatch (`emit_key_hash_dispatch`) on Map(Str, Int).
    let (_, sk) = mb
        .emit_const(r, ConstVal::Str("alpha".to_owned()), s_f, sp)
        .expect("sk");
    let (_, sm0) = mb
        .emit_prim(r, PrimOp::MapMake, &[sk, v10], m_si.clone(), sp)
        .expect("sm0");
    let (_, sm1) = mb
        .emit_prim(r, PrimOp::MapSet, &[sm0, sk, v25], m_si, sp)
        .expect("sm1");
    let (_, got_s) = mb
        .emit_prim(r, PrimOp::MapGet, &[sm1, sk], i_f.clone(), sp)
        .expect("got_s");

    let (_, s0) = mb
        .emit_prim(r, PrimOp::Add, &[len_i, got_i], i_f.clone(), sp)
        .expect("s0");
    let (_, total) = mb
        .emit_prim(r, PrimOp::Add, &[s0, got_s], i_f, sp)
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
        assert_eq!(res.as_int(), Some(51), "pad_funcs={pad_funcs}");
        ctx.heap.release(res).expect("release");
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}
