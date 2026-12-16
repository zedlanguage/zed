//! Unit tests for `ssa_prim_domain.rs`.

use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    Congruence, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    ZirType, plan_module_rc,
};

use super::{congruence_divisible_by, shl_fits_i64};
use crate::{AotConfig, JitConfig, JitModule, emit_module_object};

#[test]
fn congruence_divisible_by_checks_positive_divisors_and_rejects_invalid() {
    let m6 = Congruence::new(Int::zero(), Int::from(6i64)).unwrap();
    let r3 = Congruence::new(Int::from(3i64), Int::from(6i64)).unwrap();
    let s12 = Congruence::new(Int::from(12i64), Int::zero()).unwrap();
    assert!(congruence_divisible_by(&m6, 3));
    assert!(congruence_divisible_by(&m6, 6));
    assert!(!congruence_divisible_by(&m6, 4));
    assert!(congruence_divisible_by(&r3, 3));
    assert!(!congruence_divisible_by(&r3, 6));
    assert!(congruence_divisible_by(&s12, 4));
    assert!(!congruence_divisible_by(&s12, 5));
    assert!(!congruence_divisible_by(&m6, 0));
    assert!(!congruence_divisible_by(&m6, -3));
}

#[test]
fn shl_fits_i64_checks_bounds_and_rejects_overflow() {
    assert!(shl_fits_i64(0, 100, 10));
    assert!(shl_fits_i64(-1, 0, 63));
    assert!(!shl_fits_i64(0, 1, 63));
    assert!(!shl_fits_i64(0, 1, 64));
    assert!(!shl_fits_i64(-2, 0, 63));
    assert!(!shl_fits_i64(1, 1, 63));
    assert!(!shl_fits_i64(-1, -2, 63));
}

#[test]
fn domain_abs_shift_and_div_mod_cover_all_branches() -> Result<(), Box<dyn std::error::Error>> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let mut pos_fact = EdgeFact::typed(ZirType::Int);
    pos_fact.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(1i64), Int::from(10i64))),
        ..Default::default()
    });
    let mut neg_pos_fact = EdgeFact::typed(ZirType::Int);
    neg_pos_fact.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(-100i64), Int::from(100i64))),
        ..Default::default()
    });
    let mut sh_ok = EdgeFact::typed(ZirType::Int);
    sh_ok.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(0i64), Int::from(3i64))),
        ..Default::default()
    });
    let mut sh_oob = EdgeFact::typed(ZirType::Int);
    sh_oob.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(-1i64), Int::from(64i64))),
        ..Default::default()
    });
    let mut cg_fact = EdgeFact::typed(ZirType::Int);
    cg_fact.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(-1000i64), Int::from(1000i64))),
        congruence: Congruence::new(Int::zero(), Int::from(6i64)),
        ..Default::default()
    });
    let mut c3_fact = EdgeFact::typed(ZirType::Int);
    c3_fact.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(3i64), Int::from(3i64))),
        ..Default::default()
    });
    let mut c5_fact = EdgeFact::typed(ZirType::Int);
    c5_fact.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(5i64), Int::from(5i64))),
        ..Default::default()
    });
    let mut big_div = EdgeFact::typed(ZirType::Int);
    big_div.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(20i64), Int::from(30i64))),
        ..Default::default()
    });
    let mut pos_div = EdgeFact::typed(ZirType::Int);
    pos_div.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(3i64), Int::from(5i64))),
        ..Default::default()
    });
    let mut neg_min_param = EdgeFact::typed(ZirType::Int);
    neg_min_param.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(i64::MIN), Int::from(-1i64))),
        ..Default::default()
    });
    let any_i = EdgeFact::typed(ZirType::Int);
    let (fid, r, ps) = b.begin_function(
        it.intern("neg_abs"),
        &[
            ParamSpec::new(pos_fact),
            ParamSpec::new(neg_pos_fact),
            ParamSpec::new(any_i.clone()),
            ParamSpec::new(sh_ok),
            ParamSpec::new(sh_oob),
            ParamSpec::new(cg_fact.clone()),
            ParamSpec::new(big_div),
            ParamSpec::new(pos_div),
            ParamSpec::new(neg_min_param),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let mut neg_min_fact = EdgeFact::typed(ZirType::Int);
    neg_min_fact.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(i64::MIN), Int::from(0i64))),
        ..Default::default()
    });
    let (_, abs_pos) = b.emit_prim(r, PrimOp::Abs, &[ps[0]], any_i.clone(), sp)?;
    let (_, neg_x) = b.emit_prim(r, PrimOp::Neg, &[ps[0]], neg_min_fact, sp)?;
    let (_, abs_neg) = b.emit_prim(r, PrimOp::Abs, &[neg_x], any_i.clone(), sp)?;
    let (_, abs_neg_min) = b.emit_prim(r, PrimOp::Abs, &[ps[8]], any_i.clone(), sp)?;
    let (_, abs_bounded) = b.emit_prim(r, PrimOp::Abs, &[ps[1]], any_i.clone(), sp)?;
    let (_, abs_any) = b.emit_prim(r, PrimOp::Abs, &[ps[2]], any_i.clone(), sp)?;
    let (_, shl_ok) = b.emit_prim(r, PrimOp::Shl, &[ps[0], ps[3]], any_i.clone(), sp)?;
    let (_, shl_any) = b.emit_prim(r, PrimOp::Shl, &[ps[2], ps[3]], any_i.clone(), sp)?;
    let (_, shl_oob) = b.emit_prim(r, PrimOp::Shl, &[ps[0], ps[4]], any_i.clone(), sp)?;
    let (_, shr_ok) = b.emit_prim(r, PrimOp::Shr, &[ps[0], ps[3]], any_i.clone(), sp)?;
    let mut sh_fake = EdgeFact::typed(ZirType::Int);
    sh_fake.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(0i64), Int::from(3i64))),
        ..Default::default()
    });
    let (_, neg_min_hi) = b.emit_prim(r, PrimOp::Neg, &[ps[8]], sh_fake.clone(), sp)?;
    let (_, shr_nohi) = b.emit_prim(r, PrimOp::Shr, &[ps[0], neg_min_hi], any_i.clone(), sp)?;
    let (_, c3) = b.emit_const(r, ConstVal::Int(Int::from(3i64)), c3_fact.clone(), sp)?;
    let (_, c5) = b.emit_const(r, ConstVal::Int(Int::from(5i64)), c5_fact, sp)?;
    let (_, abs_c3) = b.emit_prim(r, PrimOp::Abs, &[c3], any_i.clone(), sp)?;
    let (_, d_bnd) = b.emit_prim(r, PrimOp::Div, &[ps[0], ps[6]], any_i.clone(), sp)?;
    let (_, m_bnd) = b.emit_prim(r, PrimOp::Mod, &[ps[0], ps[6]], any_i.clone(), sp)?;
    let (_, d_nn) = b.emit_prim(r, PrimOp::Div, &[ps[0], ps[7]], any_i.clone(), sp)?;
    let (_, m_nn) = b.emit_prim(r, PrimOp::Mod, &[ps[0], ps[7]], any_i.clone(), sp)?;
    let (_, d_nn_c3) = b.emit_prim(r, PrimOp::Div, &[ps[0], c3], any_i.clone(), sp)?;
    let (_, m_nn_c3) = b.emit_prim(r, PrimOp::Mod, &[ps[0], c3], any_i.clone(), sp)?;
    let (_, d_cg) = b.emit_prim(r, PrimOp::Div, &[ps[5], c3], any_i.clone(), sp)?;
    let (_, m_cg) = b.emit_prim(r, PrimOp::Mod, &[ps[5], c3], any_i.clone(), sp)?;
    let (_, d_ncg) = b.emit_prim(r, PrimOp::Div, &[ps[5], c5], any_i.clone(), sp)?;
    let mut acc = abs_pos;
    for v in [
        abs_neg,
        abs_neg_min,
        abs_bounded,
        abs_any,
        abs_c3,
        shl_ok,
        shl_any,
        shl_oob,
        shr_ok,
        shr_nohi,
        d_bnd,
        m_bnd,
        d_nn,
        m_nn,
        d_nn_c3,
        m_nn_c3,
        d_cg,
        m_cg,
        d_ncg,
    ] {
        let (_, next) = b.emit_prim(r, PrimOp::Add, &[acc, v], any_i.clone(), sp)?;
        acc = next;
    }
    b.set_region_results(r, &[acc])?;
    let mut min_only = EdgeFact::typed(ZirType::Int);
    min_only.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(
            Int::from(i64::MIN),
            Int::from(i64::MIN),
        )),
        ..Default::default()
    });
    let mut sh_fake2 = EdgeFact::typed(ZirType::Int);
    sh_fake2.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(0i64), Int::from(3i64))),
        ..Default::default()
    });
    let (_, r_nolo, p_nolo) = b.begin_function(
        it.intern("shift_nolo"),
        &[ParamSpec::new(sh_fake2.clone()), ParamSpec::new(min_only)],
        true,
        sp,
    )?;
    let (_, neg_min_only) = b.emit_prim(r_nolo, PrimOp::Neg, &[p_nolo[1]], sh_fake2, sp)?;
    let (_, shr_nolo) = b.emit_prim(
        r_nolo,
        PrimOp::Shr,
        &[p_nolo[0], neg_min_only],
        any_i.clone(),
        sp,
    )?;
    b.set_region_results(r_nolo, &[shr_nolo])?;
    let (cs_fid, r_cs, p_cs) =
        b.begin_function(it.intern("cs_div"), &[ParamSpec::new(cg_fact)], true, sp)?;
    let (_, c3_cs) = b.emit_const(r_cs, ConstVal::Int(Int::from(3i64)), c3_fact, sp)?;
    let (_, d_cs) = b.emit_prim(r_cs, PrimOp::Div, &[p_cs[0], c3_cs], any_i, sp)?;
    b.set_region_results(r_cs, &[d_cs])?;
    let mut m = b.finish();
    m.cryptosafe_funcs.push(cs_fid);
    let rc = plan_module_rc(&m)?;
    for enable_proof_opts in [true, false] {
        let jit = JitModule::compile(
            &m,
            &rc,
            JitConfig {
                enable_proof_opts,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(
            it.intern("neg_abs"),
            &mut ctx,
            &[
                &OwnedWord::int(4),
                &OwnedWord::int(-5),
                &OwnedWord::int(-7),
                &OwnedWord::int(1),
                &OwnedWord::int(1),
                &OwnedWord::int(-12),
                &OwnedWord::int(20),
                &OwnedWord::int(3),
                &OwnedWord::int(-2),
            ],
        )?;
        assert_eq!(out.as_int(), Some(31));
        let _ = ctx.heap.release(out);
        assert_eq!(ctx.heap.live_objects(), 0);
        let obj = emit_module_object(
            &m,
            &rc,
            None,
            Some(&it),
            &AotConfig {
                enable_proof_opts,
                ..AotConfig::default()
            },
        )?;
        assert!(!obj.bytes.is_empty());
    }
    Ok(())
}
