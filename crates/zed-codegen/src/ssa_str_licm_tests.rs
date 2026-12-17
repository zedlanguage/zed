//! Unit tests for preheader `Utf8String` byte-view `LICM` (`ssa_str_licm.rs`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::Value;
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ZirModule, ZirType, plan_module_rc,
};

use super::{HoistedStrTable, HoistedStrView, StrHoistCandidate, collect_str_candidates};
use crate::{JitConfig, JitModule};

#[expect(
    clippy::panic,
    reason = "test helper unwraps setup Result without per-call ? branches"
)]
fn ok<T, E: std::fmt::Display>(r: Result<T, E>) -> T {
    match r {
        Ok(v) => v,
        Err(e) => panic!("unexpected test error: {e}"),
    }
}

fn sp() -> Span {
    Span::synthetic()
}
fn ps(fact: &EdgeFact) -> ParamSpec {
    ParamSpec::new(fact.clone())
}
fn str_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}
fn mixed_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn int_f(hi: i64) -> EdgeFact {
    let iv = IntInterval::closed(Int::from(0), Int::from(hi));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}

#[test]
fn hoisted_str_table_insert_get_and_restore_undo_in_reverse() {
    let mut tbl = HoistedStrTable::default();
    let key = (Value::from_u32(1), Value::from_u32(2));
    let v1 = HoistedStrView {
        data_ptr: Value::from_u32(3),
        byte_len: Value::from_u32(4),
    };
    let v2 = HoistedStrView {
        data_ptr: Value::from_u32(5),
        byte_len: Value::from_u32(6),
    };
    assert!(tbl.insert(key, v1).is_none());
    let prev = tbl.insert(key, v2);
    assert_eq!(prev.map(|v| v.data_ptr), Some(v1.data_ptr));
    assert_eq!(tbl.get(key).map(|v| v.byte_len), Some(v2.byte_len));
    tbl.restore(vec![(key, prev)]);
    assert_eq!(tbl.get(key).map(|v| v.data_ptr), Some(v1.data_ptr));
    tbl.restore(vec![(key, None)]);
    assert!(tbl.get(key).is_none());
}

#[test]
fn collect_str_candidates_dedupes_carried_captured_and_skips_local_or_non_str() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (s_f, i_f) = (str_f(), int_f(100));
    let fparams = [ps(&s_f), ps(&s_f), ps(&s_f), ps(&i_f)];
    let (_, rid, fp) = ok(b.begin_function(it.intern("cands"), &fparams, true, sp()));
    let (s, t, u, n) = (fp[0], fp[1], fp[2], fp[3]);
    let tparams = [ps(&s_f), ps(&i_f), ps(&s_f), ps(&s_f)];
    let (tb, tp) = ok(b.create_region(RegionKind::ThetaBody, &tparams));
    let (_, lp) = ok(b.emit_load_param(tb, 0, s_f.clone(), sp()));
    for src in [lp, tp[0], tp[3], u, u, tp[2], n] {
        ok(b.emit_prim(tb, PrimOp::StrByteAt, &[src, tp[1]], mixed_f(), sp()));
    }
    let (_, stop) = ok(b.emit_const(tb, ConstVal::Bool(false), bool_f(), sp()));
    ok(b.set_region_results(tb, &[stop, tp[0], tp[1], t, tp[3]]));
    let ins = [s, n, t, s];
    let facts = [s_f.clone(), i_f, s_f.clone(), s_f];
    let (_, outs) = ok(b.emit_theta(rid, tb, &ins, &facts, sp()));
    ok(b.set_region_results(rid, &[outs[1]]));
    let m = b.finish();
    let cands = collect_str_candidates(&m, tb, &tp, &ins);
    let want = vec![
        StrHoistCandidate {
            pre_vid: s,
            carried: vec![0, 3],
        },
        StrHoistCandidate {
            pre_vid: u,
            carried: vec![],
        },
    ];
    assert_eq!(cands, want);
    assert!(collect_str_candidates(&m, RegionId(9_999), &tp, &ins).is_empty());
}

/// `ElseHandle(StrByteAt(body_param, idx)) else _ -> 0` inside `region`.
fn else_byte_at(
    b: &mut ModuleBuilder,
    it: &mut Interner,
    region: RegionId,
    s: ValueId,
    idx: ValueId,
    idx_f: &EdgeFact,
    out_f: &EdgeFact,
) -> ValueId {
    let (eb, ebp) = ok(b.create_region(RegionKind::ElseBody, &[ps(&str_f()), ps(idx_f)]));
    let (_, byte) = ok(b.emit_prim(eb, PrimOp::StrByteAt, &[ebp[0], ebp[1]], mixed_f(), sp()));
    ok(b.set_region_results(eb, &[byte]));
    let atom_f = EdgeFact::typed(ZirType::Atom(None));
    let mut handler = || -> RegionId {
        let (h, _) = ok(b.create_region(
            RegionKind::ElseHandler,
            &[ps(&atom_f), ps(&str_f()), ps(idx_f)],
        ));
        let (_, z) = ok(b.emit_const(h, ConstVal::Int(Int::from(0)), int_f(0), sp()));
        ok(b.set_region_results(h, &[z]));
        h
    };
    let (ea, ed) = (handler(), handler());
    let arm = ElseArm {
        atom: it.intern("outOfBounds"),
        handler: ea,
    };
    let out_facts = std::slice::from_ref(out_f);
    let (_, outs) =
        ok(b.emit_else_handle(region, eb, &[arm], Some(ed), &[s, idx], out_facts, sp()));
    outs[0]
}

/// Theta body: `acc += s[i] + t[i] (else 0) + s[0] + inner(t[0])`, `i += 1`, `i < k`.
fn build_loop_body(
    b: &mut ModuleBuilder,
    it: &mut Interner,
    t: ValueId,
    k: ValueId,
    z0: ValueId,
) -> RegionId {
    let (byte_f, i_f, acc_f) = (int_f(255), int_f(100), int_f(1_000_000));
    let (tb, tp) =
        ok(b.create_region(RegionKind::ThetaBody, &[ps(&str_f()), ps(&i_f), ps(&acc_f)]));
    let e1 = else_byte_at(b, it, tb, tp[0], tp[1], &i_f, &byte_f);
    let e2 = else_byte_at(b, it, tb, t, tp[1], &mixed_f(), &mixed_f());
    let (_, plain) = ok(b.emit_prim(tb, PrimOp::StrByteAt, &[tp[0], z0], byte_f.clone(), sp()));
    let (inner, inp) = ok(b.create_region(RegionKind::ThetaBody, &[ps(&acc_f)]));
    let (_, tb0) = ok(b.emit_prim(inner, PrimOp::StrByteAt, &[t, z0], byte_f, sp()));
    let (_, isum) = ok(b.emit_prim(inner, PrimOp::Add, &[inp[0], tb0], acc_f.clone(), sp()));
    let (_, istop) = ok(b.emit_const(inner, ConstVal::Bool(false), bool_f(), sp()));
    ok(b.set_region_results(inner, &[istop, isum]));
    let acc_fs = std::slice::from_ref(&acc_f);
    let (_, iouts) = ok(b.emit_theta(tb, inner, &[z0], acc_fs, sp()));
    let mut acc = tp[2];
    for v in [e1, e2, plain, iouts[0]] {
        acc = ok(b.emit_prim(tb, PrimOp::Add, &[acc, v], acc_f.clone(), sp())).1;
    }
    let (_, one) = ok(b.emit_const(tb, ConstVal::Int(Int::from(1)), int_f(1), sp()));
    let (_, i1) = ok(b.emit_prim(tb, PrimOp::Add, &[tp[1], one], i_f, sp()));
    let (_, go) = ok(b.emit_prim(tb, PrimOp::Lt, &[i1, k], bool_f(), sp()));
    ok(b.set_region_results(tb, &[go, tp[0], i1, acc]));
    tb
}

fn build_str_loop_module(it: &mut Interner) -> ZirModule {
    let mut b = ModuleBuilder::new();
    let (s_f, k_f, acc_f) = (str_f(), int_f(100), int_f(1_000_000));
    let fparams = [ps(&s_f), ps(&s_f), ps(&k_f)];
    let (fid, rid, fp) = ok(b.begin_function(it.intern("str_loop"), &fparams, true, sp()));
    b.set_entry(fid);
    let (s, t, k) = (fp[0], fp[1], fp[2]);
    let (_, z0) = ok(b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f(0), sp()));
    let tb = build_loop_body(&mut b, it, t, k, z0);
    let facts = [s_f, k_f.clone(), acc_f.clone()];
    let (_, outs) = ok(b.emit_theta(rid, tb, &[s, z0, z0], &facts, sp()));
    let tail = else_byte_at(&mut b, it, rid, s, k, &k_f, &int_f(255));
    let (_, res) = ok(b.emit_prim(rid, PrimOp::Add, &[outs[2], tail], acc_f, sp()));
    ok(b.set_region_results(rid, &[res]));
    b.finish()
}

fn expected(s: &[u8], t: &[u8], k: usize) -> i64 {
    let at = |x: &[u8], i: usize| x.get(i).map_or(0, |&c| i64::from(c));
    let per = |i: usize| at(s, i) + at(t, i) + at(s, 0) + at(t, 0);
    (0..k.max(1)).map(per).sum::<i64>() + at(s, k)
}

#[test]
fn hoisted_str_views_match_reference_for_small_leaf_and_concat_strings() {
    let mut it = Interner::new();
    let m = build_str_loop_module(&mut it);
    let rc = ok(plan_module_rc(&m));
    let long = "q".repeat(1_500);
    let cases: [(&str, &str, i64); 5] = [
        ("kitten", "sitting-on-a-long-heap-leaf", 9),
        ("a-heap-rope-leaf-string", "abcdefghijklmn", 20),
        ("x", "y", 3),
        (long.as_str(), "zz", 30),
        ("abcdefghijklmn", long.as_str(), 14),
    ];
    for enable_proof_opts in [true, false] {
        let cfg = JitConfig {
            enable_proof_opts,
            ..JitConfig::default()
        };
        let jit = ok(JitModule::compile(&m, &rc, cfg));
        for (s, t, k) in cases {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let sw = ok(ctx.heap.alloc_rope_str_owned(s));
            let tw = ok(ctx.heap.alloc_rope_str_owned(t));
            let kw = zed_rt::OwnedWord::int(k);
            let out = ok(jit.call_by_name_owned(it.intern("str_loop"), &mut ctx, &[&sw, &tw, &kw]));
            let k_us = ok(usize::try_from(k));
            let want = expected(s.as_bytes(), t.as_bytes(), k_us);
            assert_eq!(out.as_int(), Some(want), "s={s:.16} t={t:.16} k={k}");
            for w in [out, sw, tw, kw] {
                let _ = ctx.heap.release(w);
            }
            assert_eq!(ctx.heap.live_objects(), 0);
        }
    }
}

#[test]
fn hoisted_rope_concat_flattens_nested_ropes_and_falls_back_when_oversized() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (s_f, k_f, acc_f) = (str_f(), int_f(100), int_f(1_000_000));
    let fparams = [ps(&s_f), ps(&s_f), ps(&s_f), ps(&k_f)];
    let (fid, rid, fp) = ok(b.begin_function(it.intern("concat_loop"), &fparams, true, sp()));
    b.set_entry(fid);
    let (_, z0) = ok(b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f(0), sp()));
    let (_, c12) = ok(b.emit_prim(rid, PrimOp::Add, &[fp[0], fp[1]], s_f.clone(), sp()));
    let (_, c123) = ok(b.emit_prim(rid, PrimOp::Add, &[c12, fp[2]], s_f.clone(), sp()));
    let (_, clen) = ok(b.emit_prim(rid, PrimOp::StrByteLen, &[c123], int_f(10_000), sp()));
    let tb = build_loop_body(&mut b, &mut it, c12, fp[3], z0);
    let facts = [s_f, k_f, acc_f.clone()];
    let (_, outs) = ok(b.emit_theta(rid, tb, &[c123, z0, z0], &facts, sp()));
    let (_, res) = ok(b.emit_prim(rid, PrimOp::Add, &[outs[2], clen], acc_f, sp()));
    ok(b.set_region_results(rid, &[res]));
    let m = b.finish();
    let rc = ok(plan_module_rc(&m));
    let jit = ok(JitModule::compile(&m, &rc, JitConfig::default()));
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let p1 = ok(ctx.heap.alloc_rope_str_owned("alpha-"));
    let p2 = ok(ctx
        .heap
        .alloc_rope_str_owned("beta-long-heap-leaf-segment-"));
    let p3 = ok(ctx.heap.alloc_rope_str_owned("gamma"));
    let kw = zed_rt::OwnedWord::int(40);
    let out = ok(jit.call_by_name_owned(it.intern("concat_loop"), &mut ctx, &[&p1, &p2, &p3, &kw]));
    let s12 = "alpha-beta-long-heap-leaf-segment-";
    let s123 = "alpha-beta-long-heap-leaf-segment-gamma";
    let at = |x: &[u8], i: usize| x.get(i).map_or(0, |&c| i64::from(c));
    let loop_sum: i64 = (0..40)
        .map(|i| {
            at(s123.as_bytes(), i)
                + at(s12.as_bytes(), i)
                + at(s123.as_bytes(), 0)
                + at(s12.as_bytes(), 0)
        })
        .sum();
    assert_eq!(out.as_int(), Some(loop_sum + s123.len() as i64));
    for w in [out, p1, p2, p3, kw] {
        let _ = ctx.heap.release(w);
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn fused_bytes_get_covers_small_bytes_and_word_idx_in_else_handle() {
    use crate::{AtomTable, OptLevel};
    use zed_num::Int;
    use zed_rt::OwnedWord;
    use zed_zir::{DomainSummary, IntInterval, ParamSpec, RegionKind, ZirType};

    let (mut interner, mut mb, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let word_f = EdgeFact::typed(ZirType::Int);
    let bytes_f = EdgeFact::typed(ZirType::Bytes);
    let i64_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(10)),
    ));
    let fname = interner.intern("cov_fused_bytes_get");
    let (_, r, params) = mb
        .begin_function(
            fname,
            &[
                ParamSpec {
                    name: Some(interner.intern("bs")),
                    fact: bytes_f.clone(),
                },
                ParamSpec {
                    name: Some(interner.intern("ii")),
                    fact: i64_f.clone(),
                },
                ParamSpec {
                    name: Some(interner.intern("wi")),
                    fact: EdgeFact::unknown(),
                },
            ],
            true,
            sp,
        )
        .expect("begin");
    let (bs, ii, wi) = (params[0], params[1], params[2]);

    let (body1, bp1) = mb
        .create_region(
            RegionKind::ElseBody,
            &[
                ParamSpec::new(bytes_f.clone()),
                ParamSpec::new(i64_f.clone()),
            ],
        )
        .expect("body1");
    let bg1 = mb
        .emit_prim(
            body1,
            PrimOp::BytesGet,
            &[bp1[0], bp1[1]],
            word_f.clone(),
            sp,
        )
        .expect("bg1")
        .1;
    mb.set_region_results(body1, &[bg1]).expect("b1 res");
    let (def1, _) = mb
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(EdgeFact::unknown()),
                ParamSpec::new(bytes_f.clone()),
                ParamSpec::new(i64_f.clone()),
            ],
        )
        .expect("def1");
    let fb1 = mb
        .emit_const(def1, ConstVal::Int(Int::from(99)), word_f.clone(), sp)
        .expect("fb1")
        .1;
    mb.set_region_results(def1, &[fb1]).expect("d1 res");
    let r1 = mb
        .emit_else_handle(
            r,
            body1,
            &[],
            Some(def1),
            &[bs, ii],
            std::slice::from_ref(&word_f),
            sp,
        )
        .expect("eh1")
        .1[0];

    let (body2, bp2) = mb
        .create_region(
            RegionKind::ElseBody,
            &[
                ParamSpec::new(bytes_f.clone()),
                ParamSpec::new(EdgeFact::unknown()),
            ],
        )
        .expect("body2");
    let bg2 = mb
        .emit_prim(
            body2,
            PrimOp::BytesGet,
            &[bp2[0], bp2[1]],
            word_f.clone(),
            sp,
        )
        .expect("bg2")
        .1;
    mb.set_region_results(body2, &[bg2]).expect("b2 res");
    let (def2, _) = mb
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(EdgeFact::unknown()),
                ParamSpec::new(bytes_f.clone()),
                ParamSpec::new(EdgeFact::unknown()),
            ],
        )
        .expect("def2");
    let fb2 = mb
        .emit_const(def2, ConstVal::Int(Int::from(88)), word_f.clone(), sp)
        .expect("fb2")
        .1;
    mb.set_region_results(def2, &[fb2]).expect("d2 res");
    let r2 = mb
        .emit_else_handle(
            r,
            body2,
            &[],
            Some(def2),
            &[bs, wi],
            std::slice::from_ref(&word_f),
            sp,
        )
        .expect("eh2")
        .1[0];

    let sum = mb
        .emit_prim(r, PrimOp::Add, &[r1, r2], word_f, sp)
        .expect("add")
        .1;
    mb.set_region_results(r, &[sum]).expect("res");
    let module = mb.finish();
    let rc_plan = plan_module_rc(&module).expect("rc");
    let jit = JitModule::compile(
        &module,
        &rc_plan,
        JitConfig {
            atoms: AtomTable::default(),
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )
    .expect("jit");
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let bs_sm = ctx.heap.alloc_bytes_owned(b"hello").expect("bs");
    let (i1, w1) = (OwnedWord::int(1), OwnedWord::int(4));
    let o1 = jit
        .call_by_name_owned(fname, &mut ctx, &[&bs_sm, &i1, &w1])
        .expect("o1");
    assert_eq!(o1.as_int(), Some(i64::from(b'e') + i64::from(b'o')));
    let (i2, w2) = (OwnedWord::int(9), OwnedWord::bool(true));
    let o2 = jit
        .call_by_name_owned(fname, &mut ctx, &[&bs_sm, &i2, &w2])
        .expect("o2");
    assert_eq!(o2.as_int(), Some(99 + 88));
    for v in [o1, o2, bs_sm, i1, w1, i2, w2] {
        ctx.heap.release(v).expect("rel");
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}
