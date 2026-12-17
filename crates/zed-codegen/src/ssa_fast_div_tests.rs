//! Unit tests for `ssa_fast_div.rs`.

#![forbid(unsafe_code)]

use super::{compute_euclid_magic, compute_lemire_fastmod};

fn eval_magic_div(a: i64, m: u64, s: u8) -> i64 {
    let mask = a >> 63;
    let u = (a ^ mask).cast_unsigned();
    let hi = ((u128::from(u) * u128::from(m)) >> 64) as u64;
    let uq = hi >> s;
    (uq ^ mask.cast_unsigned()).cast_signed()
}

#[test]
fn fast_div_magic_exact_across_all_boundaries_and_bench_divisors() {
    let divisors: &[i64] = &[
        3,
        5,
        6,
        7,
        9,
        10,
        11,
        12,
        26,
        100,
        255,
        257,
        1000,
        3808,
        65535,
        100_000,
        1_000_000_000,
        (1i64 << 31) - 1,
        (1i64 << 62) - 1,
        (1i64 << 62) + 1,
        i64::MAX - 1,
        i64::MAX,
    ];
    for &d in divisors {
        let magic = compute_euclid_magic(d);
        assert!(magic.is_some(), "expected magic for divisor {d}");
        let (m, s) = magic.unwrap_or((0, 0));
        let candidates: &[i64] = &[
            i64::MIN,
            i64::MIN + 1,
            i64::MIN + 2,
            -d.saturating_mul(2).saturating_add(1),
            -d.saturating_mul(2),
            -d.saturating_add(1),
            -d,
            -d + 1,
            -2,
            -1,
            0,
            1,
            2,
            d - 1,
            d,
            d.saturating_add(1),
            i64::MAX - 2,
            i64::MAX - 1,
            i64::MAX,
        ];
        for &a in candidates {
            let q = eval_magic_div(a, m, s);
            assert_eq!(q, a.div_euclid(d), "div mismatch for a={a}, d={d}");
            let r = a.wrapping_sub(q.wrapping_mul(d));
            assert_eq!(r, a.rem_euclid(d), "mod mismatch for a={a}, d={d}");
        }
    }
    assert!(compute_euclid_magic(0).is_none());
    assert!(compute_euclid_magic(1).is_none());
    assert!(compute_euclid_magic(2).is_none());
    assert!(compute_euclid_magic(256).is_none());
    assert!(compute_euclid_magic(-3).is_none());
}

#[test]
fn fast_div_negative_const_divisors_exact_across_all_boundaries() {
    let candidates: &[i64] = &[
        i64::MIN,
        i64::MIN + 1,
        i64::MIN + 2,
        -1024,
        -15,
        -8,
        -7,
        -2,
        -1,
        0,
        1,
        2,
        7,
        8,
        15,
        1024,
        i64::MAX - 1,
        i64::MAX,
    ];
    // d == i64::MIN -> ushr(a, 63)
    for &a in candidates {
        let q = (a.cast_unsigned() >> 63).cast_signed();
        assert_eq!(q, a.div_euclid(i64::MIN), "i64::MIN mismatch for a={a}");
    }
    // d == -(2^k) -> -(a >>_s k)
    for k in [1u32, 2, 3, 7, 16, 62] {
        let d = -(1i64 << k);
        for &a in candidates {
            let q = (a >> k).wrapping_neg();
            assert_eq!(q, a.div_euclid(d), "neg pow2 mismatch for a={a}, d={d}");
        }
    }
    // d <= -3 non-pow2 -> -eval_magic_div(a, m, s)
    for &d in &[-3i64, -5, -7, -10, -255, -((1i64 << 62) - 1), -i64::MAX] {
        let (m, s) = compute_euclid_magic(-d).expect("pos magic");
        for &a in candidates {
            let q = eval_magic_div(a, m, s).wrapping_neg();
            assert_eq!(q, a.div_euclid(d), "neg magic mismatch for a={a}, d={d}");
        }
    }
}

#[test]
fn fast_div_and_arith_lowering_covers_nonneg_mul_and_sub_paths() {
    use crate::{AtomTable, JitConfig, JitModule, OptLevel};
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
    use zed_span::Span;
    use zed_zir::{
        ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, ZirType,
        plan_module_rc,
    };

    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let int_range = |lo: i64, hi: i64| {
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
            IntInterval::closed(Int::from(lo), Int::from(hi)),
        ))
    };
    let u_fact = int_range(0, 100_000);
    let s_fact = int_range(-1_000, 1_000);
    let wide_fact = int_range(-100_000_000, 100_000_000);
    let fname = interner.intern("cov_fast_div_arith");
    let (_, r, params) = mb
        .begin_function(
            fname,
            &[
                ParamSpec {
                    name: Some(interner.intern("u")),
                    fact: u_fact,
                },
                ParamSpec {
                    name: Some(interner.intern("x")),
                    fact: s_fact.clone(),
                },
                ParamSpec {
                    name: Some(interner.intern("y")),
                    fact: s_fact,
                },
                ParamSpec {
                    name: Some(interner.intern("b")),
                    fact: int_range(0, 1),
                },
            ],
            true,
            sp,
        )
        .expect("begin_function");
    let (u, x, y, b) = (params[0], params[1], params[2], params[3]);
    let c = |mb: &mut ModuleBuilder, v: i64| {
        mb.emit_const(r, ConstVal::Int(v.into()), int_range(v, v), sp)
            .expect("const")
            .1
    };
    let [c0, c1, cm1, c3, cm7, c11, cmin] = [0, 1, -1, 3, -7, 11, i64::MIN].map(|v| c(&mut mb, v));
    let c5 = mb
        .emit_const(r, ConstVal::Int(5.into()), EdgeFact::default(), sp)
        .expect("c5")
        .1;
    let mut p_op = |op: PrimOp, a, b| {
        mb.emit_prim(r, op, &[a, b], wide_fact.clone(), sp)
            .expect("prim")
            .1
    };
    let terms = [
        p_op(PrimOp::Div, u, c3),
        p_op(PrimOp::Div, u, cm7),
        p_op(PrimOp::Sub, x, y),
        p_op(PrimOp::Mul, x, y),
        p_op(PrimOp::Mul, x, c0),
        p_op(PrimOp::Mul, x, c1),
        p_op(PrimOp::Mul, x, cm1),
        p_op(PrimOp::Mul, x, c11),
        p_op(PrimOp::Mul, b, cmin),
        p_op(PrimOp::Add, x, c5),
        p_op(PrimOp::Sub, x, c5),
    ];
    let acc = terms
        .into_iter()
        .reduce(|a, v| p_op(PrimOp::Add, a, v))
        .expect("acc");
    mb.set_region_results(r, &[acc]).expect("results");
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
    .expect("jit compile");
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (au, ax, ay, ab) = (
        OwnedWord::int(700),
        OwnedWord::int(17),
        OwnedWord::int(-9),
        OwnedWord::int(0),
    );
    let out = jit
        .call_by_name_owned(fname, &mut ctx, &[&au, &ax, &ay, &ab])
        .expect("jit call");
    // 700/3=233, 700.div_euclid(-7)=-100, (17-(-9))=26, 17*(-9)=-153,
    // 0 + 17 + (-17) + 187 + 22 + 12 = 221 => 233 - 100 + 26 - 153 + 221 = 227.
    assert_eq!(out.as_int(), Some(227));
    ctx.heap.release(out).expect("release");
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn rem_bounded_id_and_word_const_fast_paths_cover_int_and_bigint_fallback() {
    use crate::{AtomTable, JitConfig, JitModule, OptLevel};
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
    use zed_span::Span;
    use zed_zir::{
        ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, ZirType,
        plan_module_rc,
    };

    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let int_range = |lo: i64, hi: i64| {
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
            IntInterval::closed(Int::from(lo), Int::from(hi)),
        ))
    };
    let word_f = EdgeFact::typed(ZirType::Int);
    let small_f = int_range(0, 6);
    let fname = interner.intern("cov_word_const_and_bounded");
    let (_, r, params) = mb
        .begin_function(
            fname,
            &[
                ParamSpec {
                    name: Some(interner.intern("w")),
                    fact: word_f.clone(),
                },
                ParamSpec {
                    name: Some(interner.intern("s")),
                    fact: small_f,
                },
            ],
            true,
            sp,
        )
        .expect("begin_function");
    let (w, s) = (params[0], params[1]);
    let c = |mb: &mut ModuleBuilder, v: i64| {
        mb.emit_const(r, ConstVal::Int(v.into()), int_range(v, v), sp)
            .expect("const")
            .1
    };
    let [c0, c1, c7, cm7, c10] = [0, 1, 7, -7, 10].map(|v| c(&mut mb, v));
    // RemBoundedId: s in [0, 6] => s div 10 == 0, s mod 10 == s.
    let bd_div = mb
        .emit_prim(r, PrimOp::Div, &[s, c10], int_range(0, 100), sp)
        .expect("d")
        .1;
    let bd_mod = mb
        .emit_prim(r, PrimOp::Mod, &[s, c10], int_range(0, 100), sp)
        .expect("m")
        .1;
    let mut op_w = |op: PrimOp, a, b| {
        mb.emit_prim(r, op, &[a, b], word_f.clone(), sp)
            .expect("prim")
            .1
    };
    let terms = [
        op_w(PrimOp::Add, w, c0),
        op_w(PrimOp::Add, c0, w),
        op_w(PrimOp::Sub, w, c0),
        op_w(PrimOp::Mul, w, c1),
        op_w(PrimOp::Mul, c1, w),
        op_w(PrimOp::Mul, w, c0),
        op_w(PrimOp::Div, w, c1),
        op_w(PrimOp::Mod, w, c1),
        op_w(PrimOp::Div, w, c7),
        op_w(PrimOp::Div, w, cm7),
        op_w(PrimOp::Mod, w, c7),
        bd_div,
        bd_mod,
    ];
    let acc = terms
        .into_iter()
        .reduce(|a, v| op_w(PrimOp::Add, a, v))
        .expect("acc");
    mb.set_region_results(r, &[acc]).expect("results");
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
    .expect("jit compile");
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    // 1. Small i64 Word fast path (w = -23, s = 5):
    // 6*(-23) + 0 + 0 + (-4) + 4 + 5 + 0 + 5 = -138 + 10 = -128
    let (aw, asv) = (OwnedWord::int(-23), OwnedWord::int(5));
    let out = jit
        .call_by_name_owned(fname, &mut ctx, &[&aw, &asv])
        .expect("jit int");
    assert_eq!(out.as_int(), Some(-128));
    ctx.heap.release(out).expect("rel");
    // 2. Cold BigInt fallback (w = 2^80, s = 3): exercises slow path on non-tag::INT!
    let bw = ctx
        .heap
        .alloc_bigint_owned(1, &[0, 1u64 << 16])
        .expect("bigint");
    let asv2 = OwnedWord::int(3);
    let out_big = jit
        .call_by_name_owned(fname, &mut ctx, &[&bw, &asv2])
        .expect("jit bigint");
    let (sign, limbs) = ctx
        .heap
        .inspect_bigint(out_big.as_ref(&ctx.heap).expect("ref"))
        .expect("inspect_bigint");
    assert_eq!(sign, 1);
    assert!(limbs.len() >= 2);
    for w in [out_big, bw, aw, asv, asv2] {
        ctx.heap.release(w).expect("rel");
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn fast_div_word_const_and_bounded_paths_cover_remaining_branches() {
    use crate::{AtomTable, JitConfig, JitModule, OptLevel};
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
    use zed_span::Span;
    use zed_zir::{
        ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, ZirType,
        plan_module_rc,
    };

    let (mut interner, mut mb, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let int_range = |lo: i64, hi: i64| {
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
            IntInterval::closed(Int::from(lo), Int::from(hi)),
        ))
    };
    let (word_f, i64_f, bounded_f) = (
        EdgeFact::typed(ZirType::Int),
        int_range(-1000, 1000),
        int_range(0, 6),
    );
    let fname = interner.intern("cov_fast_div");
    let (_, r, params) = mb
        .begin_function(
            fname,
            &[
                ParamSpec {
                    name: Some(interner.intern("x")),
                    fact: i64_f.clone(),
                },
                ParamSpec {
                    name: Some(interner.intern("s")),
                    fact: bounded_f,
                },
                ParamSpec {
                    name: Some(interner.intern("w")),
                    fact: word_f.clone(),
                },
            ],
            true,
            sp,
        )
        .expect("begin");
    let (x, s, w) = (params[0], params[1], params[2]);
    let wc = |mb: &mut ModuleBuilder, v: i64| {
        mb.emit_const(r, ConstVal::Int(v.into()), word_f.clone(), sp)
            .expect("wc")
            .1
    };
    let ic = |mb: &mut ModuleBuilder, v: i64| {
        mb.emit_const(r, ConstVal::Int(v.into()), int_range(v, v), sp)
            .expect("ic")
            .1
    };
    let [w0, w7, wm7, wm13, w10, wmin] = [0, 7, -7, -13, 10, i64::MIN].map(|v| wc(&mut mb, v));
    let [c3, c10, cm7, cm13, cmin] = [3, 10, -7, -13, i64::MIN].map(|v| ic(&mut mb, v));
    let pi = |mb: &mut ModuleBuilder, op: PrimOp, a, b| {
        mb.emit_prim(r, op, &[a, b], i64_f.clone(), sp)
            .expect("pi")
            .1
    };
    let pw = |mb: &mut ModuleBuilder, op: PrimOp, a, b| {
        mb.emit_prim(r, op, &[a, b], word_f.clone(), sp)
            .expect("pw")
            .1
    };
    let mut acc = pi(&mut mb, PrimOp::Div, s, w10);
    for (op, a, b) in [
        (PrimOp::Mod, s, w10),
        (PrimOp::Div, c3, w10),
        (PrimOp::Div, x, w7),
        (PrimOp::Mod, x, w7),
        (PrimOp::Add, x, w0),
        (PrimOp::Sub, x, w0),
        (PrimOp::Add, w10, x),
        (PrimOp::Mul, w7, x),
        (PrimOp::Mul, x, cm7),
        (PrimOp::Mul, x, cm13),
        (PrimOp::Div, x, cmin),
        (PrimOp::Div, x, wmin),
        (PrimOp::Mul, x, wm7),
        (PrimOp::Mul, x, wm13),
    ] {
        let t = pi(&mut mb, op, a, b);
        acc = pi(&mut mb, PrimOp::Add, acc, t);
    }
    let ba = pw(&mut mb, PrimOp::BitAnd, w, c10);
    let sum = pw(&mut mb, PrimOp::Add, acc, ba);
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
    let (ax, asv, aw) = (OwnedWord::int(25), OwnedWord::int(1), OwnedWord::int(15));
    let out = jit
        .call_by_name_owned(fname, &mut ctx, &[&ax, &asv, &aw])
        .expect("run");
    assert!(out.as_int().is_some());
    for v in [out, ax, asv, aw] {
        ctx.heap.release(v).expect("rel");
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn lemire_fastmod_exact_and_boundaries() {
    for (d, hi) in [(2, 100), (8, 100), (5, -1), (3, i128::MAX)] {
        assert_eq!(compute_lemire_fastmod(d, hi), None);
    }
    for (d, hi) in [
        (3i64, 1_000_000_000i128),
        (5, 1_000_000_000),
        (7, 1_000_000_000),
        (10, 1_000_000_000),
        (1_000_003, 1_000_000_000),
        (1_000_000_007, 1_000_000_000),
    ] {
        let c = compute_lemire_fastmod(d, hi).expect("lemire");
        let du = d as u64;
        for a in [0, 1, du - 1, du, du + 1, (hi - 1) as u64, hi as u64] {
            let r = (((a.wrapping_mul(c) as u128) * (d as u128)) >> 64) as u64;
            assert_eq!(r, a % du, "d={d} a={a}");
        }
    }
}
