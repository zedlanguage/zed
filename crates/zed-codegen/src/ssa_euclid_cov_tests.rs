//! Medium-module (`34`-function) JIT and AOT coverage tests for `ssa_prim_euclid.rs`
//! and `ssa_coll.rs` (`emit_tuple_get`, `emit_atom_is`, `emit_atom_is_inline_word`,
//! `emit_euclid_div_min_ovf`, `emit_i64_div_or_mod`, and `try_emit_small_word_eq`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    ValueId, ZirModule, ZirType, plan_module_rc,
};

use crate::OptLevel;
use crate::abi_map::{AtomTable, INTERNAL_RESOURCE_TAG};
use crate::jit::{JitConfig, JitModule};
use crate::obj_emit::{AotConfig, emit_module_object};

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn prim(mb: &mut ModuleBuilder, r: RegionId, op: PrimOp, ins: &[ValueId], f: EdgeFact) -> ValueId {
    mb.emit_prim(r, op, ins, f, Span::synthetic())
        .expect("prim")
        .1
}

fn iconst(mb: &mut ModuleBuilder, r: RegionId, v: i64) -> ValueId {
    mb.emit_const(
        r,
        ConstVal::Int(Int::from(v)),
        bounded(v, v),
        Span::synthetic(),
    )
    .expect("iconst")
    .1
}

fn mk_fn(
    mb: &mut ModuleBuilder,
    it: &mut Interner,
    name: &str,
    facts: &[&EdgeFact],
) -> (zed_zir::FuncId, RegionId, Vec<ValueId>) {
    let specs: Vec<ParamSpec> = facts.iter().map(|&f| ParamSpec::new(f.clone())).collect();
    mb.begin_function(it.intern(name), &specs, true, Span::synthetic())
        .expect("fn")
}

pub(crate) fn build_34_fn_module(it: &mut Interner) -> (ZirModule, SymId, SymId) {
    let sp = Span::synthetic();
    let tag_a = it.intern("tagAlpha");
    let tag_b = it.intern("tagBeta");
    let any = EdgeFact::unknown();
    let b_f = EdgeFact::typed(ZirType::Bool);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let atom_a_f = EdgeFact::typed(ZirType::Atom(Some(tag_a)));
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let tup_borrow_f = EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Int,
    ]));
    let i_full = bounded(i64::MIN, i64::MAX);
    let i_mid = bounded(-50, 50);
    let i_div = bounded(-10, 10);
    let i_pos = bounded(1, 10);
    let mut mb = ModuleBuilder::new();

    // 0: inline TupleGet (owned element inc_rc + slow fallback)
    let (f0, r0, p0) = mk_fn(&mut mb, it, "tget_inline", &[&any]);
    mb.set_entry(f0);
    let tg0 = prim(&mut mb, r0, PrimOp::TupleGet(0), &[p0[0]], any.clone());
    mb.set_region_results(r0, &[tg0]).expect("r0");

    // 1: borrowed TupleGet (`active_borrowed_tuple_get == true`)
    let (_, r1, p1) = mk_fn(&mut mb, it, "tget_borrow", &[&tup_borrow_f]);
    let b_elem = prim(&mut mb, r1, PrimOp::TupleGet(0), &[p1[0]], arr_f);
    let b_chk = prim(&mut mb, r1, PrimOp::AtomIs(tag_a), &[b_elem], b_f.clone());
    mb.set_region_results(r1, &[b_chk]).expect("r1");

    // 2: unboxed TupleGet (`unbox_owned_word` with `UnboxedI64`, exercises heap `dec_blk`)
    let (_, r2, p2) = mk_fn(&mut mb, it, "tget_unbox", &[&any]);
    let tgu = prim(&mut mb, r2, PrimOp::TupleGet(0), &[p2[0]], i_mid.clone());
    mb.set_region_results(r2, &[tgu]).expect("r2");

    // 3 & 4: `emit_atom_is` in 34-fn module (`emit_atom_is_inline_word` and `INTERNAL_RESOURCE_TAG`)
    let (_, r3, p3) = mk_fn(&mut mb, it, "atom_is_word", &[&any]);
    let aiw = prim(&mut mb, r3, PrimOp::AtomIs(tag_a), &[p3[0]], b_f.clone());
    mb.set_region_results(r3, &[aiw]).expect("r3");

    let (_, r4, p4) = mk_fn(&mut mb, it, "atom_is_res", &[&any]);
    let res_op = PrimOp::AtomIs(SymId(INTERNAL_RESOURCE_TAG));
    let air = prim(&mut mb, r4, res_op, &[p4[0]], b_f.clone());
    mb.set_region_results(r4, &[air]).expect("r4");

    // 5: `AtomIs` and `IsAnyAtom` on unboxed scalars & atoms in 34-fn module
    let (_, r5, p5) = mk_fn(
        &mut mb,
        it,
        "atom_is_scalars",
        &[&i_pos, &b_f, &f64_f, &atom_a_f, &any],
    );
    let s0 = prim(&mut mb, r5, PrimOp::AtomIs(tag_a), &[p5[0]], b_f.clone());
    let s1 = prim(&mut mb, r5, PrimOp::AtomIs(tag_a), &[p5[2]], b_f.clone());
    let s2 = prim(&mut mb, r5, PrimOp::AtomIs(tag_a), &[p5[3]], b_f.clone());
    let s3 = prim(&mut mb, r5, PrimOp::IsAnyAtom, &[p5[1]], b_f.clone());
    let s4 = prim(&mut mb, r5, PrimOp::IsAnyAtom, &[p5[3]], b_f.clone());
    let s5 = prim(&mut mb, r5, PrimOp::IsAnyAtom, &[p5[4]], b_f.clone());
    let mut acc_b = s0;
    for v in [s1, s2, s3, s4, s5] {
        acc_b = prim(&mut mb, r5, PrimOp::Or, &[acc_b, v], b_f.clone());
    }
    mb.set_region_results(r5, &[acc_b]).expect("r5");

    // 6..10: Euclidean `Div` and `Mod` variants
    let (_, r6, p6) = mk_fn(&mut mb, it, "div_min_neg1", &[&i_full]);
    let neg1_6 = iconst(&mut mb, r6, -1);
    let q6 = prim(&mut mb, r6, PrimOp::Div, &[p6[0], neg1_6], any.clone());
    mb.set_region_results(r6, &[q6]).expect("r6");

    let (_, r7, p7) = mk_fn(&mut mb, it, "div_safe_neg1", &[&i_mid]);
    let neg1_7 = iconst(&mut mb, r7, -1);
    let q7 = prim(&mut mb, r7, PrimOp::Div, &[p7[0], neg1_7], i_mid.clone());
    mb.set_region_results(r7, &[q7]).expect("r7");

    let (_, r8, p8) = mk_fn(&mut mb, it, "div_dyn_ovf", &[&i_full, &i_div]);
    let q8 = prim(&mut mb, r8, PrimOp::Div, &[p8[0], p8[1]], any.clone());
    mb.set_region_results(r8, &[q8]).expect("r8");

    let (_, r9, p9) = mk_fn(&mut mb, it, "div_mod_no_ovf", &[&i_mid, &i_div]);
    let q9 = prim(&mut mb, r9, PrimOp::Div, &[p9[0], p9[1]], any.clone());
    let m9 = prim(&mut mb, r9, PrimOp::Mod, &[p9[0], p9[1]], any.clone());
    let t3 = prim(&mut mb, r9, PrimOp::TupleMake, &[q9, m9, q9], any.clone());
    mb.set_region_results(r9, &[t3]).expect("r9");

    let (b0_50, b0_3, b5_10) = (bounded(0, 50), bounded(0, 3), bounded(5, 10));
    let (_, r10, p10) = mk_fn(
        &mut mb,
        it,
        "div_mod_proved",
        &[&i_mid, &i_pos, &b0_50, &b0_3, &b5_10],
    );
    let (c_neg3, c_5, c_0) = (
        iconst(&mut mb, r10, -3),
        iconst(&mut mb, r10, 5),
        iconst(&mut mb, r10, 0),
    );
    let d_a = prim(&mut mb, r10, PrimOp::Div, &[p10[0], p10[1]], i_mid.clone());
    let m_a = prim(&mut mb, r10, PrimOp::Mod, &[p10[0], p10[1]], i_pos.clone());
    let d_b = prim(&mut mb, r10, PrimOp::Div, &[p10[2], p10[1]], b0_50);
    let m_b = prim(&mut mb, r10, PrimOp::Mod, &[p10[2], p10[1]], i_pos);
    let d_c = prim(&mut mb, r10, PrimOp::Div, &[p10[3], p10[4]], bounded(0, 0));
    let m_c = prim(&mut mb, r10, PrimOp::Mod, &[p10[3], p10[4]], b0_3);
    let d_n3 = prim(&mut mb, r10, PrimOp::Div, &[p10[0], c_neg3], i_mid.clone());
    let d_p5 = prim(&mut mb, r10, PrimOp::Div, &[p10[0], c_5], i_mid);
    let m_p5 = prim(&mut mb, r10, PrimOp::Mod, &[p10[0], c_5], bounded(0, 4));
    let d_z0 = prim(&mut mb, r10, PrimOp::Div, &[p10[0], c_0], any.clone());
    let m_n3 = prim(&mut mb, r10, PrimOp::Mod, &[p10[0], c_neg3], any.clone());
    let mut sum = d_a;
    for v in [m_a, d_b, m_b, d_c, m_c, d_n3, d_p5, m_p5] {
        sum = prim(
            &mut mb,
            r10,
            PrimOp::Add,
            &[sum, v],
            EdgeFact::typed(ZirType::Int),
        );
    }
    let out10 = prim(
        &mut mb,
        r10,
        PrimOp::TupleMake,
        &[sum, d_z0, m_n3],
        any.clone(),
    );
    mb.set_region_results(r10, &[out10]).expect("r10");

    // 11: SmallString / SmallBytes constants + `try_emit_small_word_eq` (`Eq` and `Ne`)
    let (_, r11, p11) = mk_fn(&mut mb, it, "small_words", &[&any, &any]);
    let ss = mb
        .emit_const(r11, ConstVal::Str("hi".to_owned()), any.clone(), sp)
        .expect("ss")
        .1;
    let ls = mb
        .emit_const(
            r11,
            ConstVal::Str("0123456789abcdef_long".to_owned()),
            any.clone(),
            sp,
        )
        .expect("ls")
        .1;
    let sb = mb
        .emit_const(r11, ConstVal::Bytes(vec![1, 2, 3]), any.clone(), sp)
        .expect("sb")
        .1;
    let lb = mb
        .emit_const(r11, ConstVal::Bytes(vec![9u8; 20]), any, sp)
        .expect("lb")
        .1;
    let eq1 = prim(&mut mb, r11, PrimOp::Eq, &[p11[0], p11[1]], b_f.clone());
    let ne1 = prim(&mut mb, r11, PrimOp::Ne, &[ss, ls], b_f.clone());
    let ne2 = prim(&mut mb, r11, PrimOp::Ne, &[sb, lb], b_f.clone());
    let a11 = prim(&mut mb, r11, PrimOp::And, &[ne1, ne2], b_f.clone());
    let o11 = prim(&mut mb, r11, PrimOp::And, &[eq1, a11], b_f);
    mb.set_region_results(r11, &[o11]).expect("r11");

    let f_pad = bounded(0, 10);
    for idx in 0..22 {
        let (_, r, ps) = mk_fn(&mut mb, it, &format!("pad34_{idx}"), &[&f_pad]);
        mb.set_region_results(r, &[ps[0]]).expect("pad_res");
    }
    let zir = mb.finish();
    assert_eq!(zir.funcs.len(), 34);
    (zir, tag_a, tag_b)
}

#[test]
fn medium_34_fn_module_covers_inline_tuple_get_atom_is_and_euclid_div_mod() {
    let mut it = Interner::new();
    let (zir, tag_a, tag_b) = build_34_fn_module(&mut it);
    let rc = plan_module_rc(&zir).expect("rc");
    let atoms = AtomTable::from_interner(&mut it);

    let obj = emit_module_object(
        &zir,
        &rc,
        None,
        Some(&it),
        &AotConfig {
            atoms,
            opt_level: OptLevel::Speed,
            ..AotConfig::default()
        },
    )
    .expect("aot34");
    assert!(!obj.bytes.is_empty());

    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )
    .expect("jit34");
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (w10, w20, w30) = (OwnedWord::int(10), OwnedWord::int(20), OwnedWord::int(30));
    let tup3 = ctx.heap.alloc_tuple_owned(&[&w10, &w20, &w30]).expect("t3");
    for fname in ["tget_inline", "tget_unbox"] {
        let ok = jit
            .call_by_name_owned(it.intern(fname), &mut ctx, &[&tup3])
            .expect("tget_ok");
        assert_eq!(ok.as_int(), Some(10));
        ctx.heap.release(ok).expect("rel_ok");
        let bad = jit
            .call_by_name_owned(it.intern(fname), &mut ctx, &[&w10])
            .expect("tget_bad");
        ctx.heap.release(bad).expect("rel_bad");
    }
    ctx.heap.release(tup3).expect("rel_t3");

    let arr1 = ctx.heap.alloc_array_owned(&[&w10]).expect("arr1");
    let btup = ctx.heap.alloc_tuple_owned(&[&arr1, &w20]).expect("btup");
    let bout = jit
        .call_by_name_owned(it.intern("tget_borrow"), &mut ctx, &[&btup])
        .expect("borrow_call");
    assert_eq!(bout.as_bool(), Some(false));
    ctx.heap.release(btup).expect("rel_btup");

    let (bare_a, bare_b) = (OwnedWord::atom(tag_a.0), OwnedWord::atom(tag_b.0));
    let pay_a = ctx
        .heap
        .alloc_atom_payload_owned(tag_a.0, &w10)
        .expect("pa");
    let pay_b = ctx
        .heap
        .alloc_atom_payload_owned(tag_b.0, &w10)
        .expect("pb");
    for (arg, want) in [
        (&bare_a, true),
        (&bare_b, false),
        (&pay_a, true),
        (&pay_b, false),
        (&arr1, false),
        (&w10, false),
    ] {
        let r = jit
            .call_by_name_owned(it.intern("atom_is_word"), &mut ctx, &[arg])
            .expect("aiw");
        assert_eq!(r.as_bool(), Some(want));
    }
    assert_eq!(
        jit.call_by_name_owned(it.intern("atom_is_res"), &mut ctx, &[&pay_a])
            .expect("air")
            .as_bool(),
        Some(false)
    );
    ctx.heap.release(pay_a).expect("rel_pa");
    ctx.heap.release(pay_b).expect("rel_pb");
    ctx.heap.release(arr1).expect("rel_arr1");

    let (w_min, w_neg1, w_zero) = (
        OwnedWord::int(i64::MIN),
        OwnedWord::int(-1),
        OwnedWord::int(0),
    );
    let (w_n7, w_3) = (OwnedWord::int(-7), OwnedWord::int(3));
    let ovf1 = jit
        .call_by_name_owned(it.intern("div_min_neg1"), &mut ctx, &[&w_min])
        .expect("ovf1");
    assert!(ovf1.is_heap_ptr());
    ctx.heap.release(ovf1).expect("rel_ovf1");
    assert_eq!(
        jit.call_by_name_owned(it.intern("div_min_neg1"), &mut ctx, &[&w10])
            .expect("ok1")
            .as_int(),
        Some(-10)
    );
    assert_eq!(
        jit.call_by_name_owned(it.intern("div_safe_neg1"), &mut ctx, &[&w_n7])
            .expect("ok2")
            .as_int(),
        Some(7)
    );
    for (lhs, rhs, expect_heap, expect_atom) in [
        (&w_min, &w_neg1, true, None),
        (&w10, &w_zero, false, Some(atoms.div_by_zero)),
        (&w_n7, &w_3, false, None),
    ] {
        let d = jit
            .call_by_name_owned(it.intern("div_dyn_ovf"), &mut ctx, &[lhs, rhs])
            .expect("dyn_ovf");
        assert_eq!(d.is_heap_ptr(), expect_heap);
        assert_eq!(d.as_atom(), expect_atom);
        ctx.heap.release(d).expect("rel_d");
    }
    for rhs in [&w_3, &w_zero] {
        let t = jit
            .call_by_name_owned(it.intern("div_mod_no_ovf"), &mut ctx, &[&w_n7, rhs])
            .expect("no_ovf");
        ctx.heap.release(t).expect("rel_t");
    }
    let (w_17, w_2, w_5) = (OwnedWord::int(17), OwnedWord::int(2), OwnedWord::int(5));
    let pr = jit
        .call_by_name_owned(
            it.intern("div_mod_proved"),
            &mut ctx,
            &[&w_n7, &w_3, &w_17, &w_2, &w_5],
        )
        .expect("proved");
    ctx.heap.release(pr).expect("rel_pr");

    let ss1 = OwnedWord::from_scalar(Word::small_str("ab").expect("ss1")).expect("ow1");
    let sb1 = OwnedWord::from_scalar(Word::small_bytes(b"xy").expect("sb1")).expect("ow2");
    let rope1 = ctx
        .heap
        .alloc_rope_str_owned("0123456789abcdef_heap")
        .expect("rope1");
    for (a, b, want) in [
        (&ss1, &ss1, true),
        (&sb1, &ss1, false),
        (&rope1, &rope1, true),
    ] {
        let eq_r = jit
            .call_by_name_owned(it.intern("small_words"), &mut ctx, &[a, b])
            .expect("sw");
        assert_eq!(eq_r.as_bool(), Some(want));
    }
    ctx.heap.release(rope1).expect("rel_rope1");
    assert_eq!(ctx.heap.live_objects(), 0);
}
