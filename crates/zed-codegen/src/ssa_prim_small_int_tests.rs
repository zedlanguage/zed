//! Unit tests for boxed unary/small-int fast paths (`Wave O32b`).

use super::*;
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

#[test]
fn small_int_fast_op_and_eligibility_matrix() {
    for op in [
        PrimOp::Add,
        PrimOp::Sub,
        PrimOp::Mul,
        PrimOp::BitAnd,
        PrimOp::BitOr,
        PrimOp::BitXor,
        PrimOp::Shl,
        PrimOp::Shr,
        PrimOp::Lt,
        PrimOp::Le,
        PrimOp::Gt,
        PrimOp::Ge,
        PrimOp::Eq,
        PrimOp::Ne,
    ] {
        assert!(is_small_int_fast_op(op));
        assert!(small_int_fast_eligible(op, 0, true, 512));
        assert!(small_int_fast_eligible(
            op,
            0,
            false,
            SMALL_INT_NONLOOP_MAX_FUNCS
        ));
        assert!(!small_int_fast_eligible(
            op,
            0,
            false,
            SMALL_INT_NONLOOP_MAX_FUNCS + 1
        ));
        assert!(!small_int_fast_eligible(op, 1, true, 1));
    }
    for op in [PrimOp::Div, PrimOp::Mod, PrimOp::Pow, PrimOp::Neg] {
        assert!(!is_small_int_fast_op(op));
        assert!(!small_int_fast_eligible(op, 0, true, 1));
    }
    assert_eq!(cmp_cc(PrimOp::Lt), Some(IntCC::SignedLessThan));
    assert_eq!(cmp_cc(PrimOp::Le), Some(IntCC::SignedLessThanOrEqual));
    assert_eq!(cmp_cc(PrimOp::Gt), Some(IntCC::SignedGreaterThan));
    assert_eq!(cmp_cc(PrimOp::Ge), Some(IntCC::SignedGreaterThanOrEqual));
    assert_eq!(cmp_cc(PrimOp::Eq), Some(IntCC::Equal));
    assert_eq!(cmp_cc(PrimOp::Ne), Some(IntCC::NotEqual));
    assert_eq!(cmp_cc(PrimOp::Add), None);
}

#[test]
fn small_int_abs_bitnot_peephole_and_word_const_paths() {
    use zed_num::Int;
    use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
    use zed_zir::{ConstVal, DomainSummary, IntInterval, ZirType};

    let mut it = Interner::new();
    let sp = Span::synthetic();
    let word_f = EdgeFact::typed(ZirType::Int);
    let i64_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(-1_000_000i64), Int::from(1_000_000i64)),
    ));
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let mut mb = ModuleBuilder::new();
    let fname = it.intern("probe_all");
    let (f, r, ps) = mb
        .begin_function(
            fname,
            &[
                ParamSpec::new(word_f.clone()),
                ParamSpec::new(i64_f.clone()),
            ],
            true,
            sp,
        )
        .unwrap();
    mb.set_entry(f);
    let (w, x) = (ps[0], ps[1]);
    let w_c = |mb: &mut ModuleBuilder, n: i64| {
        mb.emit_const(r, ConstVal::Int(n.into()), word_f.clone(), sp)
            .unwrap()
            .1
    };
    let i_c = |mb: &mut ModuleBuilder, n: i64| {
        mb.emit_const(r, ConstVal::Int(n.into()), i64_f.clone(), sp)
            .unwrap()
            .1
    };
    let (wm1, w0, w1, w3, w5, w65) = (
        w_c(&mut mb, -1),
        w_c(&mut mb, 0),
        w_c(&mut mb, 1),
        w_c(&mut mb, 3),
        w_c(&mut mb, 5),
        w_c(&mut mb, 65),
    );
    let i0 = i_c(&mut mb, 0);

    // Unary Abs + BitNot on Word
    let (_, u_abs) = mb
        .emit_prim(r, PrimOp::Abs, &[w], word_f.clone(), sp)
        .unwrap();
    let (_, u_not) = mb
        .emit_prim(r, PrimOp::BitNot, &[w], word_f.clone(), sp)
        .unwrap();
    // Const shift (in-range + out-of-range) and const cmp -> UnboxedBool + UnboxedI64 join shapes
    let (_, shl3) = mb
        .emit_prim(r, PrimOp::Shl, &[w, w3], word_f.clone(), sp)
        .unwrap();
    let (_, shr3) = mb
        .emit_prim(r, PrimOp::Shr, &[w, w3], word_f.clone(), sp)
        .unwrap();
    let (_, shl_oob) = mb
        .emit_prim(r, PrimOp::Shl, &[w, w65], word_f.clone(), sp)
        .unwrap();
    let (_, shr_oob) = mb
        .emit_prim(r, PrimOp::Shr, &[w, w65], word_f.clone(), sp)
        .unwrap();
    let (_, cmp_b) = mb
        .emit_prim(r, PrimOp::Lt, &[w, w5], bool_f.clone(), sp)
        .unwrap();
    let (_, cmp_w) = mb
        .emit_prim(r, PrimOp::Ge, &[w, w0], word_f.clone(), sp)
        .unwrap();
    let (_, add_i) = mb
        .emit_prim(r, PrimOp::Add, &[w, w1], i64_f.clone(), sp)
        .unwrap();
    // [Word, Word] const fast paths: Div/-1, Mul/-1, BitAnd 0/-1, BitOr 0/-1, BitXor 0, Div 5, Mod 5
    let (_, d_m1) = mb
        .emit_prim(r, PrimOp::Div, &[w, wm1], word_f.clone(), sp)
        .unwrap();
    let (_, m_m1) = mb
        .emit_prim(r, PrimOp::Mul, &[w, wm1], i64_f.clone(), sp)
        .unwrap();
    let (_, ba0) = mb
        .emit_prim(r, PrimOp::BitAnd, &[w, w0], word_f.clone(), sp)
        .unwrap();
    let (_, bam1) = mb
        .emit_prim(r, PrimOp::BitAnd, &[w, wm1], word_f.clone(), sp)
        .unwrap();
    let (_, bo0) = mb
        .emit_prim(r, PrimOp::BitOr, &[w, w0], word_f.clone(), sp)
        .unwrap();
    let (_, bom1) = mb
        .emit_prim(r, PrimOp::BitOr, &[w, wm1], word_f.clone(), sp)
        .unwrap();
    let (_, bx0) = mb
        .emit_prim(r, PrimOp::BitXor, &[w, w0], word_f.clone(), sp)
        .unwrap();
    let (_, d5) = mb
        .emit_prim(r, PrimOp::Div, &[w, w5], i64_f.clone(), sp)
        .unwrap();
    let (_, m5) = mb
        .emit_prim(r, PrimOp::Mod, &[w, w5], i64_f.clone(), sp)
        .unwrap();
    // bv_peephole: x ^ (x & -x), x ^ (x & (0 - x)), x + (-x), x - (-x)
    let (_, nx1) = mb
        .emit_prim(r, PrimOp::Neg, &[x], i64_f.clone(), sp)
        .unwrap();
    let (_, nx2) = mb
        .emit_prim(r, PrimOp::Sub, &[i0, x], i64_f.clone(), sp)
        .unwrap();
    let (_, and1) = mb
        .emit_prim(r, PrimOp::BitAnd, &[x, nx1], i64_f.clone(), sp)
        .unwrap();
    let (_, and2) = mb
        .emit_prim(r, PrimOp::BitAnd, &[nx2, x], i64_f.clone(), sp)
        .unwrap();
    let (_, blsr1) = mb
        .emit_prim(r, PrimOp::BitXor, &[x, and1], i64_f.clone(), sp)
        .unwrap();
    let (_, blsr2) = mb
        .emit_prim(r, PrimOp::BitXor, &[and2, x], i64_f.clone(), sp)
        .unwrap();
    let (_, sub_neg) = mb
        .emit_prim(r, PrimOp::Add, &[x, nx1], i64_f.clone(), sp)
        .unwrap();
    let (_, add_neg) = mb
        .emit_prim(r, PrimOp::Sub, &[x, nx1], i64_f.clone(), sp)
        .unwrap();
    let mut acc = u_abs;
    for v in [
        u_not, shl3, shr3, shl_oob, shr_oob, add_i, d_m1, m_m1, ba0, bam1, bo0, bom1, bx0, d5, m5,
        blsr1, blsr2, sub_neg, add_neg,
    ] {
        acc = mb
            .emit_prim(r, PrimOp::Add, &[acc, v], word_f.clone(), sp)
            .unwrap()
            .1;
    }
    let _ = (cmp_b, cmp_w);
    mb.set_region_results(r, &[acc]).unwrap();

    // Cryptosafe function must bail out of speculative tag-guard branches
    let cs_name = it.intern("cs_probe");
    let (csf, csr, csps) = mb
        .begin_function(cs_name, &[ParamSpec::new(word_f.clone())], true, sp)
        .unwrap();
    mb.record_cryptosafe(csf);
    let (_, cs_abs) = mb
        .emit_prim(csr, PrimOp::Abs, &[csps[0]], word_f.clone(), sp)
        .unwrap();
    let (_, cs_m1) = mb
        .emit_const(csr, ConstVal::Int((-1i64).into()), word_f.clone(), sp)
        .unwrap();
    let (_, cs_div) = mb
        .emit_prim(csr, PrimOp::Div, &[cs_abs, cs_m1], word_f.clone(), sp)
        .unwrap();
    mb.set_region_results(csr, &[cs_div]).unwrap();

    let zir = mb.finish();
    let rc = plan_module_rc(&zir).unwrap();
    let jit = crate::JitModule::compile(
        &zir,
        &rc,
        crate::JitConfig {
            atoms: AtomTable::default(),
            opt_level: crate::OptLevel::Speed,
            enable_proof_opts: true,
        },
    )
    .unwrap();
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    for (wv, xv) in [
        (OwnedWord::int(12), OwnedWord::int(12)),
        (OwnedWord::int(-7), OwnedWord::int(-7)),
        (OwnedWord::int(i64::MIN), OwnedWord::int(42)),
    ] {
        let out = jit
            .call_by_name_owned(fname, &mut ctx, &[&wv, &xv])
            .unwrap();
        ctx.heap.release(out).unwrap();
        ctx.heap.release(wv).unwrap();
        ctx.heap.release(xv).unwrap();
    }
    let csa = OwnedWord::int(-9);
    let cso = jit.call_by_name_owned(cs_name, &mut ctx, &[&csa]).unwrap();
    assert_eq!(cso.as_int(), Some(-9));
    ctx.heap.release(cso).unwrap();
    ctx.heap.release(csa).unwrap();
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn bounded_word_no_ovf_sub_mul_shr_const_and_boxed_cmp() {
    use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
    use zed_zir::{ConstVal, ZirType};
    let (mut intern, sp, mut b) = (Interner::new(), Span::synthetic(), ModuleBuilder::new());
    let word_f = EdgeFact::typed(ZirType::Int);
    let any_f = EdgeFact::unknown();
    let f = intern.intern("bounded_word_ops");
    let (_, r, ps) = b
        .begin_function(f, &[ParamSpec::new(word_f.clone())], true, sp)
        .unwrap();
    let (_, c1) = b
        .emit_const(r, ConstVal::Int(1.into()), word_f.clone(), sp)
        .unwrap();
    let (_, shr_v) = b
        .emit_prim(r, PrimOp::Shr, &[ps[0], c1], word_f, sp)
        .unwrap();
    let (_, cmp_v) = b
        .emit_prim(r, PrimOp::Lt, &[ps[0], c1], any_f.clone(), sp)
        .unwrap();
    let (_, tup) = b
        .emit_prim(r, PrimOp::TupleMake, &[shr_v, cmp_v], any_f, sp)
        .unwrap();
    b.set_region_results(r, &[tup]).unwrap();
    let zir = b.finish();
    let rc = plan_module_rc(&zir).unwrap();
    let jit = crate::JitModule::compile(
        &zir,
        &rc,
        crate::JitConfig {
            atoms: AtomTable::default(),
            opt_level: crate::OptLevel::Speed,
            enable_proof_opts: true,
        },
    )
    .unwrap();
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let a = OwnedWord::int(40);
    let out = jit.call_by_name_owned(f, &mut ctx, &[&a]).unwrap();
    ctx.heap.release(out).unwrap();
    ctx.heap.release(a).unwrap();
    assert_eq!(ctx.heap.live_objects(), 0);
}
