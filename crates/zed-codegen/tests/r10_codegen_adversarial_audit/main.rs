//! Adversarial regression tests for `zed-codegen` bounds elision, DCE, RC, and WASI Wasm.
#![forbid(unsafe_code)]

mod wasm_abi;
mod wasm_runtime;

use std::error::Error;
use std::process::Command;
use zed_codegen::{
    AtomTable, JitConfig, JitModule, OptLevel, analyze_module_opts,
    wasm::{WasmHost, compile_wasm},
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ValueId, ZirType, plan_module_rc,
};

type Res<T = ()> = Result<T, Box<dyn Error>>;

fn bounded_int(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn param_of(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn build_post_test_theta_bounds_module(
    check_next_iv: bool,
) -> Res<(zed_zir::ZirModule, zed_zir::NodeId)> {
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let (fid, r, params) = b.begin_function(
        names.intern("scan"),
        &[ParamSpec::typed(Some(names.intern("arr")), arr_ty.clone())],
        true,
        Span::synthetic(),
    )?;
    let arr_p = params[0];
    let c0 = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(0)),
            bounded_int(0, 0),
            Span::synthetic(),
        )?
        .1;
    let len_v = b
        .emit_prim(
            r,
            PrimOp::ArrayLen,
            &[arr_p],
            bounded_int(0, 1000),
            Span::synthetic(),
        )?
        .1;
    let guard = b
        .emit_prim(
            r,
            PrimOp::Lt,
            &[c0, len_v],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1;

    // False branch: returns 0
    let (br_f, _) = b.create_region(
        RegionKind::GammaBranch,
        &[
            param_of(EdgeFact::typed(arr_ty.clone())),
            param_of(bounded_int(0, 1000)),
            param_of(bounded_int(0, 0)),
        ],
    )?;
    let zf = b
        .emit_const(
            br_f,
            ConstVal::Int(Int::from(0)),
            bounded_int(0, 0),
            Span::synthetic(),
        )?
        .1;
    b.set_region_results(br_f, &[zf])?;

    // True branch: Theta(i = 0, arr, len)
    let (br_t, bt_params) = b.create_region(
        RegionKind::GammaBranch,
        &[
            param_of(EdgeFact::typed(arr_ty.clone())),
            param_of(bounded_int(0, 1000)),
            param_of(bounded_int(0, 0)),
        ],
    )?;
    let (_bt_arr, bt_len, bt_z) = (bt_params[0], bt_params[1], bt_params[2]);

    let (body, b_params) = b.create_region(
        RegionKind::ThetaBody,
        &[
            param_of(bounded_int(0, 1000)),
            param_of(EdgeFact::typed(arr_ty.clone())),
            param_of(bounded_int(0, 1000)),
        ],
    )?;
    let (p_i, p_arr, p_len) = (b_params[0], b_params[1], b_params[2]);
    let (get_nid, _got_v) = b.emit_prim(
        body,
        PrimOp::ArrayGet,
        &[p_arr, p_i],
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let one = b
        .emit_const(
            body,
            ConstVal::Int(Int::from(1)),
            bounded_int(1, 1),
            Span::synthetic(),
        )?
        .1;
    let next_i = b
        .emit_prim(
            body,
            PrimOp::Add,
            &[p_i, one],
            bounded_int(1, 1001),
            Span::synthetic(),
        )?
        .1;
    let cmp_lhs = if check_next_iv { next_i } else { p_i };
    let cond = b
        .emit_prim(
            body,
            PrimOp::Lt,
            &[cmp_lhs, p_len],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1;
    b.set_region_results(body, &[cond, next_i, p_arr, p_len])?;

    let (_, theta_outs) = b.emit_theta(
        br_t,
        body,
        &[bt_z, arr_p, bt_len],
        &[
            bounded_int(0, 1001),
            EdgeFact::typed(arr_ty),
            bounded_int(0, 1000),
        ],
        Span::synthetic(),
    )?;
    b.set_region_results(br_t, &[theta_outs[0]])?;

    let (_, g_outs) = b.emit_gamma(
        r,
        guard,
        &[arr_p, len_v, c0],
        &[br_f, br_t],
        &[bounded_int(0, 1001)],
        Span::synthetic(),
    )?;
    b.set_region_results(r, &[g_outs[0]])?;
    b.set_entry(fid);
    Ok((b.finish(), get_nid))
}

#[test]
fn t01_theta_post_test_pre_increment_cond_must_not_elide_bounds() -> Res {
    // Adversarial case: cond tests pre-increment `p_i < len` in a post-test Theta.
    let (bad_mod, bad_get) = build_post_test_theta_bounds_module(false)?;
    let bad_rc = plan_module_rc(&bad_mod)?;
    let bad_opt = analyze_module_opts(&bad_mod, &bad_rc, true);
    assert!(
        !bad_opt.node(bad_get).elide_bounds,
        "post-test Theta with pre-increment condition `i < len` MUST NOT elide bounds checks!"
    );

    // Positive control: cond tests post-increment `next_i < len`, which IS sound to elide!
    let (ok_mod, ok_get) = build_post_test_theta_bounds_module(true)?;
    let ok_rc = plan_module_rc(&ok_mod)?;
    let ok_opt = analyze_module_opts(&ok_mod, &ok_rc, true);
    assert!(
        ok_opt.node(ok_get).elide_bounds,
        "post-test Theta with post-increment condition `next_i < len` SHOULD elide bounds checks"
    );
    Ok(())
}

#[test]
fn t02_cascade_pure_dce_must_not_kill_write_hole_slot_or_its_const_index() -> Res {
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let (fid, r, _) = b.begin_function(names.intern("patch"), &[], true, Span::synthetic())?;
    let cell = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(10)),
            bounded_int(10, 10),
            Span::synthetic(),
        )?
        .1;
    let (idx_nid, idx_v) = b.emit_const(
        r,
        ConstVal::Int(Int::from(1)),
        bounded_int(1, 1),
        Span::synthetic(),
    )?;
    let child = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(42)),
            bounded_int(42, 42),
            Span::synthetic(),
        )?
        .1;
    let (wh_nid, _unit_out) = b.emit_prim(
        r,
        PrimOp::WriteHoleSlot,
        &[cell, idx_v, child],
        EdgeFact::typed(ZirType::Unit),
        Span::synthetic(),
    )?;
    b.set_region_results(r, &[cell])?;
    b.set_entry(fid);
    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    let opt = analyze_module_opts(&module, &rc, true);
    assert!(
        !opt.node(wh_nid).is_dead,
        "WriteHoleSlot has a side effect and must NEVER be marked is_dead"
    );
    assert!(
        !opt.node(idx_nid).is_dead,
        "Const(slot_idx) consumed by WriteHoleSlot must NEVER be killed by cascade_pure_dce"
    );
    Ok(())
}

#[test]
fn t03_gamma_short_circuit_with_state_output_has_zero_rc_leaks() -> Res {
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let err_sym = names.intern("err");
    let io_sym = names.intern("io");
    let sel_ty = ZirType::Unknown;
    let (fid, r, fparams) = b.begin_function(
        names.intern("main"),
        &[param_of(EdgeFact::typed(ZirType::State(io_sym)))],
        true,
        Span::synthetic(),
    )?;

    // Build payloaded heap atom `#err(42)` as Gamma selector!
    let c42 = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(42)),
            bounded_int(42, 42),
            Span::synthetic(),
        )?
        .1;
    let sel = b
        .emit_prim(
            r,
            PrimOp::AtomWrap(err_sym),
            &[c42],
            EdgeFact::typed(sel_ty),
            Span::synthetic(),
        )?
        .1;
    let tok = fparams[0];

    let (br_f, bf_params) = b.create_region(
        RegionKind::GammaBranch,
        &[param_of(EdgeFact::typed(ZirType::State(io_sym)))],
    )?;
    let z0 = b
        .emit_const(
            br_f,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Unknown),
            Span::synthetic(),
        )?
        .1;
    b.set_region_results(br_f, &[z0, bf_params[0]])?;

    let (br_t, bt_params) = b.create_region(
        RegionKind::GammaBranch,
        &[param_of(EdgeFact::typed(ZirType::State(io_sym)))],
    )?;
    let z1 = b
        .emit_const(
            br_t,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Unknown),
            Span::synthetic(),
        )?
        .1;
    b.set_region_results(br_t, &[z1, bt_params[0]])?;

    let (_, g_outs) = b.emit_gamma(
        r,
        sel,
        &[tok],
        &[br_f, br_t],
        &[
            EdgeFact::typed(ZirType::Unknown),
            EdgeFact::typed(ZirType::State(io_sym)),
        ],
        Span::synthetic(),
    )?;
    let _ = g_outs[0];
    let done = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(0)),
            bounded_int(0, 0),
            Span::synthetic(),
        )?
        .1;
    b.set_region_results(r, &[done])?;
    b.set_entry(fid);

    let module = b.finish();
    let atoms = AtomTable::from_interner(&mut names);
    let rc = plan_module_rc(&module)?;
    let jit = JitModule::compile(
        &module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut ctx = RtContext::new(256);
    let arg = zed_rt::OwnedWord::unit();
    let owned = jit.call_by_name_owned(names.intern("main"), &mut ctx, &[&arg])?;
    let word = owned.into_raw_word();
    assert_eq!(word.as_int(), Some(0));
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "Gamma short-circuit with State(UnboxedUnit) output leaked heap atom references!"
    );
    Ok(())
}
