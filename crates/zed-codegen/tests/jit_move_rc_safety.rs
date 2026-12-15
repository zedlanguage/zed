//! Regression tests for Perceus RC rollback soundness in `JitModule::call_func_move`
//! (`stage_move_args`).

use std::error::Error;
use std::sync::atomic::Ordering;

use zed_codegen::{AtomTable, JitArg, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_rt::{OwnedWord, RC_COUNT_MASK, RcHeader, RtContext};
use zed_span::Span;
use zed_zir::{
    EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

#[expect(
    unsafe_code,
    reason = "test helper allocating a FlatI64 OwnedWord via RtHeap"
)]
fn alloc_flat_i64_owned(ctx: &mut RtContext, vals: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let w = ctx.heap.alloc_flat_i64(vals, vals.len())?;
    // SAFETY: `w` was just freshly allocated on `ctx.heap` with `rc == 1`.
    Ok(unsafe { OwnedWord::from_raw_word(&ctx.heap, w)? })
}

#[test]
#[expect(
    unsafe_code,
    reason = "regression test inspecting and saturating RcHeader.refcount to trigger inc_rc overflow"
)]
fn stage_move_args_does_not_decrement_unretained_borrowed_arg_on_inc_rc_error() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t);

    // Function taking three `OwnershipMode::Owned` array parameters (all consumed by ArrayConcat).
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("concat_three");
    let (fid, region, ps) = b.begin_function(
        f_sym,
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, merged) = b.emit_prim(
        region,
        PrimOp::ArrayConcat,
        &[ps[0], ps[1]],
        arr_f.clone(),
        sp,
    )?;
    let (_, out) = b.emit_prim(region, PrimOp::ArrayConcat, &[merged, ps[2]], arr_f, sp)?;
    b.set_region_results(region, &[out])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;

    let mut ctx = RtContext::default();
    let first = alloc_flat_i64_owned(&mut ctx, &[1, 2])?;
    let saturated = alloc_flat_i64_owned(&mut ctx, &[3, 4])?;
    let moved = alloc_flat_i64_owned(&mut ctx, &[5, 6])?;

    let first_hdr = first.as_raw_word().payload() as *const RcHeader;
    let sat_hdr = saturated.as_raw_word().payload() as *const RcHeader;

    // Saturate `saturated`'s refcount so `ctx.heap.inc_rc` fails closed with overflow on arg 1.
    // SAFETY: `sat_hdr` and `first_hdr` point to live `RcHeader`s owned by `ctx.heap`.
    unsafe {
        (*sat_hdr).refcount.store(RC_COUNT_MASK, Ordering::Relaxed);
    }

    let err = jit.call_func_move(
        fid,
        &mut ctx,
        &mut [
            JitArg::Borrow(&first),
            JitArg::Borrow(&saturated),
            JitArg::Move(moved),
        ],
    );
    assert!(err.is_err(), "inc_rc overflow must return an error");

    // SAFETY: `first_hdr` and `sat_hdr` are still live on `ctx.heap`.
    let (first_rc, sat_rc) = unsafe {
        let f_rc = (*first_hdr).refcount.load(Ordering::Relaxed);
        let s_rc = (*sat_hdr).refcount.load(Ordering::Relaxed);
        // Restore `sat_hdr` to 1 so cleanup releases it cleanly regardless of assertion outcome.
        (*sat_hdr).refcount.store(1, Ordering::Relaxed);
        (f_rc, s_rc)
    };

    assert_eq!(
        first_rc, 1,
        "arg 0 retained before failure must be rolled back to rc == 1"
    );
    assert_eq!(
        sat_rc, RC_COUNT_MASK,
        "arg 1 failed inc_rc and must NOT be decremented by error rollback"
    );

    ctx.heap.release(first)?;
    ctx.heap.release(saturated)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
