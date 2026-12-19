//! Regression tests for scoped `RegionArena` unwinding across tail calls (`return_call`)
//! and `@fuel` early-exit paths (`Bug #14`).

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirType, plan_module_rc,
};

use crate::{FuelLimits, JitConfig, JitModule, OptLevel};

fn i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(-10_000),
        Int::from(100_000),
    )))
}

#[test]
fn region_arena_unwinds_on_direct_tail_return_call_without_heap_leak() -> Result<(), Box<dyn Error>>
{
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_leaf = it.intern("leaf");
    let f_caller = it.intern("caller");
    let ifact = i64_f();
    let bfact = EdgeFact::typed(ZirType::Bool);
    let afact = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut mb = ModuleBuilder::new();

    // leaf(x: int) -> int (contains a Theta so leaf_inline does not inline it, keeping return_call)
    let (lf, lr, lps) = mb.begin_function(f_leaf, &[ParamSpec::new(ifact.clone())], false, sp)?;
    let (_, c0) = mb.emit_const(lr, ConstVal::Int(Int::from(0)), ifact.clone(), sp)?;
    let (ltr, ltps) = mb.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(ifact.clone()), ParamSpec::new(ifact.clone())],
    )?;
    let (_, c1) = mb.emit_const(ltr, ConstVal::Int(Int::from(1)), ifact.clone(), sp)?;
    let (_, lni) = mb.emit_prim(ltr, PrimOp::Add, &[ltps[0], c1], ifact.clone(), sp)?;
    let (_, lnx) = mb.emit_prim(ltr, PrimOp::Add, &[ltps[1], c1], ifact.clone(), sp)?;
    let (_, lcond) = mb.emit_prim(ltr, PrimOp::Lt, &[lni, c1], bfact, sp)?;
    mb.set_region_results(ltr, &[lcond, lni, lnx])?;
    let (_, ltout) = mb.emit_theta(lr, ltr, &[c0, lps[0]], &[ifact.clone(), ifact.clone()], sp)?;
    mb.set_region_results(lr, &[ltout[1]])?;

    // caller(x: int) -> int { a = [10, 13]; leaf(x + a[0] + a.len) } (RegionArena + return_call)
    let (cf, cr, cps) = mb.begin_function(f_caller, &[ParamSpec::new(ifact.clone())], true, sp)?;
    mb.set_entry(cf);
    let (_, c10) = mb.emit_const(cr, ConstVal::Int(Int::from(10)), ifact.clone(), sp)?;
    let (_, c13) = mb.emit_const(cr, ConstVal::Int(Int::from(13)), ifact.clone(), sp)?;
    let (_, ci0) = mb.emit_const(cr, ConstVal::Int(Int::from(0)), ifact.clone(), sp)?;
    let (_, arr) = mb.emit_prim(cr, PrimOp::ArrayMake, &[c10, c13], afact, sp)?;
    let (_, a0) = mb.emit_prim(cr, PrimOp::ArrayGet, &[arr, ci0], ifact.clone(), sp)?;
    let (_, alen) = mb.emit_prim(cr, PrimOp::ArrayLen, &[arr], ifact.clone(), sp)?;
    let (_, s0) = mb.emit_prim(cr, PrimOp::Add, &[cps[0], a0], ifact.clone(), sp)?;
    let (_, s1) = mb.emit_prim(cr, PrimOp::Add, &[s0, alen], ifact.clone(), sp)?;
    let (_, call_out) = mb.emit_apply(cr, ApplyTarget::Direct(lf), &[s1], &[ifact], sp)?;
    mb.set_region_results(cr, &[call_out[0]])?;

    let zir = mb.finish();
    let rc = plan_module_rc(&zir)?;

    for enable_proof_opts in [false, true] {
        let jit = JitModule::compile(
            &zir,
            &rc,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts,
                ..JitConfig::default()
            },
        )?;
        if enable_proof_opts {
            let st = jit.ump_stats();
            assert!(
                st.arena_regions_lowered >= 1 && st.arena_allocs_lowered >= 1,
                "expected arena lowering on caller's array, got {st:?}"
            );
        }
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        ctx.heap.set_assert_unique_poison(true);
        for k in 0..8i64 {
            let arg = OwnedWord::int(k);
            let out = jit.call_func_owned(cf, &mut ctx, &[&arg])?;
            assert_eq!(out.as_int(), Some(k + 13));
            ctx.heap.release(out)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0, "po={enable_proof_opts}");
        assert_eq!(ctx.heap.arena_live_objects(), 0, "po={enable_proof_opts}");
        assert_eq!(ctx.heap.unique_poison_trips(), 0, "po={enable_proof_opts}");
    }
    Ok(())
}

#[test]
fn region_arena_unwinds_on_fuel_theta_early_exit_without_heap_leak() -> Result<(), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let ifact = i64_f();
    let bfact = EdgeFact::typed(ZirType::Bool);
    let afact = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut mb = ModuleBuilder::new();

    // main(n: int) -> int { a = [10, 13]; loop i < n { acc += a[0] + a.len } }
    let (mf, mr, mps) = mb.begin_function(f_main, &[ParamSpec::new(ifact.clone())], true, sp)?;
    mb.set_entry(mf);
    let (_, c10) = mb.emit_const(mr, ConstVal::Int(Int::from(10)), ifact.clone(), sp)?;
    let (_, c13) = mb.emit_const(mr, ConstVal::Int(Int::from(13)), ifact.clone(), sp)?;
    let (_, ci0) = mb.emit_const(mr, ConstVal::Int(Int::from(0)), ifact.clone(), sp)?;
    let (_, arr) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c10, c13], afact, sp)?;
    let (_, a0) = mb.emit_prim(mr, PrimOp::ArrayGet, &[arr, ci0], ifact.clone(), sp)?;
    let (_, alen) = mb.emit_prim(mr, PrimOp::ArrayLen, &[arr], ifact.clone(), sp)?;
    let (tr, tps) = mb.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(ifact.clone()),
            ParamSpec::new(ifact.clone()),
            ParamSpec::new(ifact.clone()),
            ParamSpec::new(ifact.clone()),
        ],
    )?;
    let (_, c1) = mb.emit_const(tr, ConstVal::Int(Int::from(1)), ifact.clone(), sp)?;
    let (_, next_i) = mb.emit_prim(tr, PrimOp::Add, &[tps[0], c1], ifact.clone(), sp)?;
    let (_, acc1) = mb.emit_prim(tr, PrimOp::Add, &[tps[1], tps[2]], ifact.clone(), sp)?;
    let (_, cont) = mb.emit_prim(tr, PrimOp::Lt, &[next_i, tps[3]], bfact, sp)?;
    mb.set_region_results(tr, &[cont, next_i, acc1, tps[2], tps[3]])?;
    let (_, tout) = mb.emit_theta(
        mr,
        tr,
        &[ci0, alen, a0, mps[0]],
        &[ifact.clone(), ifact.clone(), ifact.clone(), ifact],
        sp,
    )?;
    let fuel_atom = zed_intern::SymId(JitConfig::default().atoms.fuel_exhausted);
    let rfact = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(fuel_atom)),
    ]));
    let (_, ret) = mb.emit_prim(mr, PrimOp::Add, &[tout[1], ci0], rfact, sp)?;
    mb.set_region_results(mr, &[ret])?;

    let zir = mb.finish();
    let rc = plan_module_rc(&zir)?;
    let mut fuel = FuelLimits::default();
    fuel.insert(mf, 3);

    for enable_proof_opts in [false, true] {
        let jit = JitModule::compile_with_fuel(
            &zir,
            &rc,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts,
                ..JitConfig::default()
            },
            &fuel,
        )?;
        if enable_proof_opts {
            let st = jit.ump_stats();
            assert!(
                st.arena_regions_lowered >= 1 && st.arena_allocs_lowered >= 1,
                "expected arena lowering on main's array, got {st:?}"
            );
        }
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        ctx.heap.set_assert_unique_poison(true);
        let arg = OwnedWord::int(50);
        let out = jit.call_func_owned(mf, &mut ctx, &[&arg])?;
        assert!(out.as_atom().is_some(), "expected #fuelExhausted atom");
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0, "po={enable_proof_opts}");
        assert_eq!(ctx.heap.arena_live_objects(), 0, "po={enable_proof_opts}");
        assert_eq!(ctx.heap.unique_poison_trips(), 0, "po={enable_proof_opts}");
    }
    Ok(())
}
