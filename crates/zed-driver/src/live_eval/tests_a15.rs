//! Audit-15 remediation regression tests for `zed_driver::live_eval`
//! (`P0-4`, `P2-2`, `P1-1`, `P1-2`, `P1-3`, `P1-5`, `P1-10`, `P1-12` + coverage edge cases).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, Value};
use zed_num::{CanonF64, Int, Rat};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_stage::StageLimits;
use zed_stage::rt_compile::InputTaint;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, NodeKind, ParBoolOp,
    ParamSpec, PortOp, PrimOp, RegionKind, ZirType,
};

use super::cap::{EvalCap, ExecutionTier, LivePatchCap, LiveTableConfig};
use super::interp::{eval_zir_func, eval_zir_func_with_topo};
use super::interp_prim::estimate_value_bytes;
use super::interp_topo::compute_module_topo_orders;
use super::table::LiveCodeTable;
use super::types::LiveEvalError;
use super::wx_page::value_matches_zir_type;
use super::{
    compile_source_to_native, compile_source_to_zir, compile_source_to_zir_named,
    compile_zir_to_native, interpret_zir, run_native_handle, run_native_handle_i64_zero_alloc,
    verify_external_zir,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn a15_p0_4_live_bytes_long_loop_and_growing_negative_control() -> TestRes {
    let loop_cap = EvalCap::pure(100, "a15-p0-4").with_limits(StageLimits {
        work_limit: 5_000_000,
        mem_limit_bytes: 1_048_576,
    });
    let sum_src = "sum_n(n: int) -> int = loop i { while i < n; initial .s = 0; s' = s + i; }.s;";
    let sum_zir = compile_source_to_zir_named(&loop_cap, sum_src, "sum_n")?;
    assert_eq!(
        interpret_zir(&loop_cap, &sum_zir, &[Value::Int(Int::from(50_000))])?,
        Value::Int(Int::from(1_249_975_000i64))
    );

    let tight_cap = EvalCap::pure(101, "a15-p0-4-neg").with_limits(StageLimits {
        work_limit: 5_000_000,
        mem_limit_bytes: 65_536,
    });
    let grow_src = "grow(n: int) -> int = loop i { while i < n; initial .a: [int] = []; a' = a.push(i); }.a.len;";
    let grow_zir = compile_source_to_zir_named(&loop_cap, grow_src, "grow")?;
    assert!(matches!(
        interpret_zir(&tight_cap, &grow_zir, &[Value::Int(Int::from(10_000))]),
        Err(LiveEvalError::EvalLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn a15_p2_2_empty_theta_work_metering_and_deep_value_bytes() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let so = interner.intern("stackOverflow");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, f_reg, _) = mb.begin_function(interner.intern("inf_theta"), &[], true, sp)?;
    let (_, c_true) = mb.emit_const(
        f_reg,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (body_r, b_params) = mb.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Bool)],
    )?;
    mb.set_region_results(body_r, &[b_params[0], b_params[0]])?;
    let (_, outs) = mb.emit_theta(
        f_reg,
        body_r,
        &[c_true],
        &[EdgeFact::typed(ZirType::Bool)],
        sp,
    )?;
    mb.set_region_results(f_reg, &[outs[0]])?;
    let lim = StageLimits {
        work_limit: 1_000,
        mem_limit_bytes: 1_048_576,
    };
    assert!(matches!(
        eval_zir_func(&mb.finish(), fid, &[], atoms, so, lim, 64),
        Err(LiveEvalError::EvalLimitExceeded { .. })
    ));

    let f_sym = interner.intern("k");
    let mut v = Value::Atom {
        name: f_sym,
        payload: vec![Value::Int(Int::from(1))],
    };
    for i in 0..256 {
        v = if i % 2 == 0 {
            Value::Tuple(vec![v])
        } else {
            Value::Record(BTreeMap::from([(f_sym, v)]))
        };
    }
    assert!(estimate_value_bytes(&v) > 256 * 16);
    Ok(())
}

#[test]
fn a15_p1_1_unsupported_op_fail_closed_and_auto_promote() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, f_reg, _) = mb.begin_function(interner.intern("mk_map"), &[], true, sp)?;
    let (_, mv) = mb.emit_prim(
        f_reg,
        PrimOp::MapMake,
        &[],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    mb.set_region_results(f_reg, &[mv])?;
    let eval_cap = EvalCap::pure(110, "a15-p1-1").with_limits(StageLimits {
        work_limit: 1,
        mem_limit_bytes: 65_536,
    });
    let art = verify_external_zir(
        &eval_cap,
        mb.finish(),
        None,
        None,
        interner,
        Some(fid),
        InputTaint::Clean,
    )?;
    assert!(matches!(
        interpret_zir(&eval_cap, &art, &[]),
        Err(LiveEvalError::InvalidZir { ref reason }) if reason.contains("#unsupported")
    ));

    let clean = EvalCap::pure(111, "a15-map");
    let map_src =
        "main(x: int) -> int = { m = Map().set(\"k\", x); m.get(\"k\") else #notFound -> 0 };";
    let map_zir = compile_source_to_zir(&clean, map_src)?;
    let no_nat = LivePatchCap::new(111, "no-nat").with_native_codegen(false);
    let mut tbl = LiveCodeTable::new(LiveTableConfig::default());
    assert!(matches!(
        tbl.live_add_fn(&no_nat, map_zir.clone(), ExecutionTier::InterpretedZir),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    let nat_cap = LivePatchCap::new(112, "yes-nat");
    let slot = tbl.live_add_fn(&nat_cap, map_zir, ExecutionTier::InterpretedZir)?;
    assert_eq!(tbl.slot_snapshot(slot)?.tier, ExecutionTier::NativeCodePage);
    assert_eq!(
        tbl.live_invoke(slot, &[Value::Int(Int::from(42))])?,
        Value::Int(Int::from(42))
    );
    Ok(())
}

#[test]
fn a15_p1_2_direct_call_lexical_scoping() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let so = interner.intern("stackOverflow");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (caller_f, caller_r, _) = mb.begin_function(interner.intern("caller"), &[], true, sp)?;
    let (_, caller_secret) = mb.emit_const(
        caller_r,
        ConstVal::Int(Int::from(99)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (callee_f, callee_r, _) = mb.begin_function(interner.intern("callee"), &[], false, sp)?;
    mb.set_region_results(callee_r, &[caller_secret])?;
    let (_, call_outs) = mb.emit_apply(
        caller_r,
        ApplyTarget::Direct(callee_f),
        &[],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    mb.set_region_results(caller_r, &[call_outs[0]])?;
    assert!(matches!(
        eval_zir_func(
            &mb.finish(),
            caller_f,
            &[],
            atoms,
            so,
            StageLimits::default(),
            32
        ),
        Err(LiveEvalError::InvalidZir { .. } | LiveEvalError::RuntimeError { .. })
    ));
    Ok(())
}

#[test]
fn a15_p1_3_failsafe_promotion_fallback_and_epoch_drain() -> TestRes {
    let eval_cap = EvalCap::pure(120, "a15-tbl").with_limits(StageLimits {
        work_limit: 100_000,
        mem_limit_bytes: 512 * 1024,
    });
    let patch_cap = LivePatchCap::new(120, "a15-tbl").with_eval_cap(eval_cap.clone());
    let mut cfg = LiveTableConfig::default().with_jit_threshold(2);
    cfg.eval_limits = StageLimits {
        work_limit: 50_000,
        mem_limit_bytes: 256 * 1024,
    };
    let mut tbl = LiveCodeTable::new(cfg);
    let zir = compile_source_to_zir_named(&eval_cap, "f(x: int) -> int = x * 2 + 1;", "f")?;
    let s = tbl.live_add_fn(&patch_cap, zir.clone(), ExecutionTier::InterpretedZir)?;
    tbl.set_force_promotion_failure(true);
    let a10 = [Value::Int(Int::from(10))];
    assert_eq!(tbl.live_invoke(s, &a10)?, Value::Int(Int::from(21)));
    assert_eq!(tbl.live_invoke(s, &a10)?, Value::Int(Int::from(21)));
    assert_eq!(tbl.slot_snapshot(s)?.tier, ExecutionTier::InterpretedZir);
    assert_eq!(tbl.stats().promotion_failures, 1);
    assert_eq!(tbl.live_invoke(s, &a10)?, Value::Int(Int::from(21)));
    assert_eq!(tbl.stats().promotion_failures, 1);

    tbl.set_force_promotion_failure(false);
    let _ = tbl.live_replace_fn(
        &patch_cap,
        s,
        zir.clone(),
        Some(ExecutionTier::InterpretedZir),
    )?;
    assert_eq!(tbl.live_invoke(s, &a10)?, Value::Int(Int::from(21)));
    assert_eq!(tbl.live_invoke(s, &a10)?, Value::Int(Int::from(21)));
    assert_eq!(tbl.slot_snapshot(s)?.tier, ExecutionTier::NativeCodePage);
    assert_eq!(tbl.stats().promotions, 1);

    // Multi-pin epoch drain: same epoch pinned twice, blocked until both unpinned!
    let p1 = tbl.pin_epoch();
    let p2 = tbl.pin_epoch();
    let _ = tbl.live_replace_fn(&patch_cap, s, zir, Some(ExecutionTier::NativeCodePage))?;
    assert_eq!(tbl.retired_code_pages(), 1);
    assert_eq!(tbl.drain_epochs(), 0);
    assert!(tbl.unpin_epoch(p1));
    assert_eq!(tbl.drain_epochs(), 0);
    assert!(tbl.unpin_epoch(p2));
    assert!(!tbl.unpin_epoch(super::cap::EpochPin(999)));
    assert_eq!(tbl.drain_epochs(), 1);
    assert_eq!(tbl.reclaimed_code_pages(), 1);
    Ok(())
}

#[test]
fn a15_p1_5_cap_getters_validation_limits_and_revocation() -> TestRes {
    let mut ec = EvalCap::pure(121, "cap-test")
        .with_port("stdout")
        .with_source_taint(InputTaint::Untrusted)
        .with_secret_access(true);
    assert_eq!(
        (ec.grant_id(), ec.issuer(), ec.is_revoked()),
        (121, "cap-test", false)
    );
    assert!(ec.allowed_ports().contains("stdout") && ec.allow_secret_access());
    assert_eq!(ec.source_taint(), InputTaint::Untrusted);
    assert_eq!(ec.max_limits(), StageLimits::default());
    ec.revoke();
    assert!(ec.is_revoked());
    assert!(ec.validate(StageLimits::default()).is_err());

    let mut pc = LivePatchCap::new(122, "pc-test").with_table_mutation(false);
    assert_eq!(
        (pc.grant_id(), pc.issuer(), pc.is_revoked()),
        (122, "pc-test", false)
    );
    assert!(pc.allow_native_codegen() && !pc.allow_table_mutation());
    assert!(pc.validate_table_mutation().is_err());
    pc.revoke();
    assert!(pc.is_revoked() && pc.validate_native().is_err());
    assert!(
        EvalCap::pure(1, "  ")
            .validate(StageLimits::default())
            .is_err()
    );
    assert!(
        EvalCap::pure(1, "bad\n")
            .validate(StageLimits::default())
            .is_err()
    );
    assert!(
        EvalCap::pure(1, "ok")
            .validate(StageLimits {
                work_limit: 0,
                mem_limit_bytes: 1
            })
            .is_err()
    );
    assert!(LivePatchCap::new(1, "bad\x00").validate_native().is_err());

    let eval_cap = EvalCap::pure(123, "ok");
    let tight = LivePatchCap::new(124, "tight").with_eval_cap(
        EvalCap::pure(124, "tight").with_limits(StageLimits {
            work_limit: 10,
            mem_limit_bytes: 65_536,
        }),
    );
    let mut tbl = LiveCodeTable::new(LiveTableConfig::default());
    let loop_z = compile_source_to_zir_named(
        &eval_cap,
        "spin(n: int) -> int = loop i { while i < n; initial .s = 0; s' = s + i; }.s;",
        "spin",
    )?;
    let s_lim = tbl.live_add_fn(&tight, loop_z.clone(), ExecutionTier::InterpretedZir)?;
    assert!(matches!(
        tbl.live_invoke(s_lim, &[Value::Int(Int::from(500))]),
        Err(LiveEvalError::EvalLimitExceeded { .. })
    ));
    tbl.revoke_grant(tight.grant_id());
    assert!(
        tbl.live_add_fn(&tight, loop_z.clone(), ExecutionTier::InterpretedZir)
            .is_err()
    );
    assert!(tbl.live_replace_fn(&tight, s_lim, loop_z, None).is_err());
    assert!(tbl.live_remove_fn(&tight, s_lim).is_err());
    Ok(())
}

#[test]
fn a15_p1_10_secret_m3_prohibition_and_native_enforced() -> TestRes {
    let sec_eval = EvalCap::pure(125, "sec").with_secret_access(true);
    let sec_zir = compile_source_to_zir(
        &sec_eval,
        "@cryptosafe\nmix(a: int, b: int) -> int = bitXor(a, b);",
    )?;
    let args = [Value::Int(Int::from(5)), Value::Int(Int::from(3))];
    assert!(matches!(
        interpret_zir(&sec_eval, &sec_zir, &args),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let mut tbl = LiveCodeTable::new(LiveTableConfig::default());
    let sec_no_nat = LivePatchCap::new(125, "sec")
        .with_eval_cap(sec_eval.clone())
        .with_native_codegen(false);
    assert!(matches!(
        tbl.live_add_fn(&sec_no_nat, sec_zir.clone(), ExecutionTier::InterpretedZir),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let sec_patch = LivePatchCap::new(126, "sec").with_eval_cap(sec_eval);
    let s_sec = tbl.live_add_fn(&sec_patch, sec_zir, ExecutionTier::InterpretedZir)?;
    assert_eq!(
        tbl.slot_snapshot(s_sec)?.tier,
        ExecutionTier::NativeCodePage
    );
    assert_eq!(tbl.live_invoke(s_sec, &args)?, Value::Int(Int::from(6)));
    Ok(())
}

#[test]
fn a15_p1_12_stale_handle_and_compound_native_type_checks() -> TestRes {
    let eval_cap = EvalCap::pure(130, "p1-12");
    let patch_cap = LivePatchCap::new(130, "p1-12");
    let mut tbl = LiveCodeTable::new(LiveTableConfig::default());
    let h_int = compile_source_to_native(&patch_cap, "g(x: int) -> int = x + 1;", &mut tbl)?;
    assert_eq!(h_int.tier(), ExecutionTier::NativeCodePage);
    assert!(h_int.epoch() == 0 && h_int.page_id().0 > 0);
    assert_eq!(
        run_native_handle(&tbl, &h_int, &[Value::Int(Int::from(4))])?,
        Value::Int(Int::from(5))
    );
    for bad in [
        Value::Str("w".into()),
        Value::Bool(true),
        Value::F64(CanonF64::new(1.5)),
    ] {
        assert!(run_native_handle(&tbl, &h_int, &[bad]).is_err());
    }
    let z_v2 = compile_source_to_zir_named(&eval_cap, "g(x: int) -> int = x + 9;", "g")?;
    let _ = tbl.live_replace_fn(
        &patch_cap,
        h_int.slot(),
        z_v2,
        Some(ExecutionTier::NativeCodePage),
    )?;
    assert!(matches!(
        run_native_handle(&tbl, &h_int, &[Value::Int(Int::from(4))]),
        Err(LiveEvalError::StaleHandle { .. })
    ));
    let mut rt = RtContext::default();
    assert!(matches!(
        run_native_handle_i64_zero_alloc(&tbl, &h_int, &mut rt, &OwnedWord::int(4)),
        Err(LiveEvalError::StaleHandle { .. })
    ));
    assert_eq!(
        LiveEvalError::StaleHandle {
            slot: h_int.slot(),
            handle_version: 1,
            current_version: 2
        }
        .failure_atom(),
        "#staleHandle"
    );

    let z_comp = compile_source_to_zir_named(
        &eval_cap,
        "comp(b: bool, f: f64, s: Utf8String, bs: Bytes, xs: [int], p: (int, bool)) -> int = match p { (a, ok) -> if b && ok { xs.len + bs.len + a } else { 0 } };",
        "comp",
    )?;
    let h_comp = compile_zir_to_native(&patch_cap, &z_comp, &mut tbl)?;
    assert!(matches!(
        run_native_handle_i64_zero_alloc(&tbl, &h_comp, &mut rt, &OwnedWord::int(1)),
        Err(LiveEvalError::ArityMismatch {
            expected: 6,
            got: 1
        })
    ));
    let good = [
        Value::Bool(true),
        Value::F64(CanonF64::new(2.0)),
        Value::Str("hi".into()),
        Value::Bytes(vec![1, 2, 3]),
        Value::Tuple(vec![Value::Int(Int::from(7))]),
        Value::Tuple(vec![Value::Int(Int::from(4)), Value::Bool(true)]),
    ];
    assert_eq!(
        run_native_handle(&tbl, &h_comp, &good)?,
        Value::Int(Int::from(8))
    );
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn a15_wx_page_value_matches_zir_type_deep_matrix() -> TestRes {
    let mut interner = Interner::new();
    let fa = interner.intern("a");
    let fb = interner.intern("b");
    let ok_sym = interner.intern("ok");
    let err_sym = interner.intern("err");
    assert!(value_matches_zir_type(&Value::Unit, &ZirType::Unit));
    assert!(value_matches_zir_type(
        &Value::Int(Int::from(1)),
        &ZirType::Unknown
    ));
    assert!(value_matches_zir_type(
        &Value::Rat(Rat::from_int(Int::from(3))),
        &ZirType::Rat
    ));
    let union_ty = ZirType::Union(vec![ZirType::Bool, ZirType::Int]);
    assert!(value_matches_zir_type(&Value::Int(Int::from(5)), &union_ty));
    assert!(!value_matches_zir_type(&Value::Str("no".into()), &union_ty));

    let tup2 = ZirType::Tuple(vec![ZirType::Int, ZirType::Bool]);
    assert!(!value_matches_zir_type(
        &Value::Tuple(vec![Value::Int(Int::from(1))]),
        &tup2
    ));
    assert!(!value_matches_zir_type(
        &Value::Tuple(vec![Value::Int(Int::from(1)), Value::Int(Int::from(2))]),
        &tup2,
    ));
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    assert!(value_matches_zir_type(
        &Value::Tuple(vec![Value::Int(Int::from(1))]),
        &arr_ty
    ));
    assert!(!value_matches_zir_type(
        &Value::Tuple(vec![Value::Bool(false)]),
        &arr_ty
    ));

    let rec_ty = ZirType::Record(vec![(fa, ZirType::Int), (fb, ZirType::Bool)]);
    let good_rec = Value::Record(BTreeMap::from([
        (fa, Value::Int(Int::from(1))),
        (fb, Value::Bool(true)),
    ]));
    assert!(value_matches_zir_type(&good_rec, &rec_ty));
    assert!(!value_matches_zir_type(
        &Value::Record(BTreeMap::from([(fa, Value::Int(Int::from(1)))])),
        &rec_ty,
    ));
    assert!(!value_matches_zir_type(
        &Value::Record(BTreeMap::from([
            (fa, Value::Int(Int::from(1))),
            (ok_sym, Value::Bool(true)),
        ])),
        &rec_ty,
    ));
    assert!(value_matches_zir_type(
        &Value::atom(ok_sym),
        &ZirType::Atom(Some(ok_sym))
    ));
    assert!(!value_matches_zir_type(
        &Value::atom(err_sym),
        &ZirType::Atom(Some(ok_sym))
    ));
    Ok(())
}

#[test]
fn a15_interp_ctrl_par_bool_else_default_and_indirect_apply() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let so = interner.intern("stackOverflow");
    let boom = interner.intern("boom");
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);

    let mut mb = ModuleBuilder::new();
    let (fid, r_fn, _) = mb.begin_function(interner.intern("pb_else"), &[], true, sp)?;
    let (r_body, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    let (pb0, _) = mb.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, a_boom) = mb.emit_const(pb0, ConstVal::Atom(boom), fb.clone(), sp)?;
    mb.set_region_results(pb0, &[a_boom])?;
    let (pb1, _) = mb.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, c_f) = mb.emit_const(pb1, ConstVal::Bool(false), fb.clone(), sp)?;
    mb.set_region_results(pb1, &[c_f])?;
    let (_, pb_out) = mb.emit_par_bool(r_body, ParBoolOp::Or, true, &[], &[pb0, pb1], fb, sp)?;
    mb.set_region_results(r_body, &[pb_out])?;
    let (r_def, _) = mb.create_region(RegionKind::ElseHandler, &[])?;
    let (_, c99) = mb.emit_const(r_def, ConstVal::Int(Int::from(99)), fi.clone(), sp)?;
    mb.set_region_results(r_def, &[c99])?;
    let (_, eh_outs) = mb.emit_else_handle(
        r_fn,
        r_body,
        &[ElseArm {
            atom: so,
            handler: r_def,
        }],
        Some(r_def),
        &[],
        std::slice::from_ref(&fi),
        sp,
    )?;
    mb.set_region_results(r_fn, &[eh_outs[0]])?;
    let res = eval_zir_func(
        &mb.finish(),
        fid,
        &[],
        atoms,
        so,
        StageLimits::default(),
        32,
    )?;
    assert_eq!(res, Value::Int(Int::from(99)));

    let mut mb2 = ModuleBuilder::new();
    let (f2, r2, _) = mb2.begin_function(interner.intern("bad_ind"), &[], true, sp)?;
    let (_, c7) = mb2.emit_const(r2, ConstVal::Int(Int::from(7)), fi.clone(), sp)?;
    let (_, io) = mb2.emit_apply(r2, ApplyTarget::Indirect, &[c7], &[fi], sp)?;
    mb2.set_region_results(r2, &[io[0]])?;
    assert!(matches!(
        eval_zir_func(
            &mb2.finish(),
            f2,
            &[],
            atoms,
            so,
            StageLimits::default(),
            32
        ),
        Err(LiveEvalError::RuntimeError { .. })
    ));
    Ok(())
}

#[test]
fn a15_interp_ctrl_else_none_and_gamma_atom_propagation() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let so = interner.intern("stackOverflow");
    let boom = interner.intern("boom");
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);

    let mut mb3 = ModuleBuilder::new();
    let (f3, r3, _) = mb3.begin_function(interner.intern("atom_prop"), &[], true, sp)?;
    let (eb, _) = mb3.create_region(RegionKind::ElseBody, &[])?;
    let (_, a_b) = mb3.emit_const(eb, ConstVal::Atom(boom), fi.clone(), sp)?;
    let (g0, _) = mb3.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z0) = mb3.emit_const(g0, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    mb3.set_region_results(g0, &[z0])?;
    let (g1, _) = mb3.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z1) = mb3.emit_const(g1, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    mb3.set_region_results(g1, &[z1])?;
    let (_, go) = mb3.emit_gamma(eb, a_b, &[], &[g0, g1], std::slice::from_ref(&fi), sp)?;
    mb3.set_region_results(eb, &[go[0]])?;
    let (eh_h, _) = mb3.create_region(RegionKind::ElseHandler, &[])?;
    let (_, z2) = mb3.emit_const(eh_h, ConstVal::Int(Int::from(2)), fi.clone(), sp)?;
    mb3.set_region_results(eh_h, &[z2])?;
    let (_, eo) = mb3.emit_else_handle(
        r3,
        eb,
        &[ElseArm {
            atom: so,
            handler: eh_h,
        }],
        None,
        &[],
        std::slice::from_ref(&fi),
        sp,
    )?;
    mb3.set_region_results(r3, &[eo[0]])?;
    assert_eq!(
        eval_zir_func(
            &mb3.finish(),
            f3,
            &[],
            atoms,
            so,
            StageLimits::default(),
            32
        )?,
        Value::atom(boom)
    );

    // Indirect Apply with failure atom as callee propagates the failure atom cleanly!
    let mut mb4 = ModuleBuilder::new();
    let (f4, r4, _) = mb4.begin_function(interner.intern("atom_call"), &[], true, sp)?;
    let (_, a_c) = mb4.emit_const(r4, ConstVal::Atom(boom), fi.clone(), sp)?;
    let (_, io) = mb4.emit_apply(
        r4,
        ApplyTarget::Indirect,
        &[a_c],
        std::slice::from_ref(&fi),
        sp,
    )?;
    mb4.set_region_results(r4, &[io[0]])?;
    assert_eq!(
        eval_zir_func(
            &mb4.finish(),
            f4,
            &[],
            atoms,
            so,
            StageLimits::default(),
            32
        )?,
        Value::atom(boom)
    );
    Ok(())
}

#[test]
fn a15_interp_ctrl_theta_par_bool_gamma_and_f32_edges() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let so = interner.intern("stackOverflow");
    let boom = interner.intern("boom");
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);

    // 1. Theta returning atom condition propagates atom; returning non-bool int errors.
    for is_atom in [true, false] {
        let mut mb = ModuleBuilder::new();
        let (f, r, _) = mb.begin_function(interner.intern("th"), &[], true, sp)?;
        let (tb, _) = mb.create_region(RegionKind::ThetaBody, &[])?;
        let cv = if is_atom {
            ConstVal::Atom(boom)
        } else {
            ConstVal::Int(Int::from(7))
        };
        let (_, c) = mb.emit_const(tb, cv, fi.clone(), sp)?;
        mb.set_region_results(tb, &[c])?;
        let (_, to) = mb.emit_theta(r, tb, &[], std::slice::from_ref(&fi), sp)?;
        mb.set_region_results(r, &[to[0]])?;
        let out = eval_zir_func(&mb.finish(), f, &[], atoms, so, StageLimits::default(), 32);
        if is_atom {
            assert_eq!(out?, Value::atom(boom));
        } else {
            assert!(matches!(out, Err(LiveEvalError::RuntimeError { .. })));
        }
    }

    // 2. ParBool short-circuit on atom (`full_scan = false`) and non-bool branch error.
    for is_atom in [true, false] {
        let mut mb = ModuleBuilder::new();
        let (f, r, _) = mb.begin_function(interner.intern("pb"), &[], true, sp)?;
        let (b0, _) = mb.create_region(RegionKind::ParBoolBranch, &[])?;
        let cv = if is_atom {
            ConstVal::Atom(boom)
        } else {
            ConstVal::Int(Int::from(3))
        };
        let (_, c) = mb.emit_const(b0, cv, fb.clone(), sp)?;
        mb.set_region_results(b0, &[c])?;
        let (_, po) = mb.emit_par_bool(r, ParBoolOp::And, false, &[], &[b0], fb.clone(), sp)?;
        mb.set_region_results(r, &[po])?;
        let out = eval_zir_func(&mb.finish(), f, &[], atoms, so, StageLimits::default(), 32);
        if is_atom {
            assert_eq!(out?, Value::atom(boom));
        } else {
            assert!(matches!(out, Err(LiveEvalError::RuntimeError { .. })));
        }
    }

    // 3. Gamma out-of-range int selector & string selector errors + ConstVal::F32.
    Ok(())
}

#[test]
fn a15_interp_ctrl_gamma_errors_and_const_f32() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let so = interner.intern("stackOverflow");
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    for bad_sel in [ConstVal::Int(Int::from(5)), ConstVal::Str("x".to_owned())] {
        let mut mb = ModuleBuilder::new();
        let (f, r, _) = mb.begin_function(interner.intern("gm"), &[], true, sp)?;
        let (_, sel) = mb.emit_const(r, bad_sel, fi.clone(), sp)?;
        let (g0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c0) = mb.emit_const(g0, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
        mb.set_region_results(g0, &[c0])?;
        let (_, go) = mb.emit_gamma(r, sel, &[], &[g0], std::slice::from_ref(&fi), sp)?;
        mb.set_region_results(r, &[go[0]])?;
        assert!(matches!(
            eval_zir_func(&mb.finish(), f, &[], atoms, so, StageLimits::default(), 32),
            Err(LiveEvalError::RuntimeError { .. })
        ));
    }
    let mut mbf = ModuleBuilder::new();
    let (ff, rf, _) = mbf.begin_function(interner.intern("f32fn"), &[], true, sp)?;
    let (_, cf) = mbf.emit_const(
        rf,
        ConstVal::F32(zed_num::CanonF32::new(1.5)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mbf.set_region_results(rf, &[cf])?;
    assert_eq!(
        eval_zir_func(
            &mbf.finish(),
            ff,
            &[],
            atoms,
            so,
            StageLimits::default(),
            32
        )?,
        Value::F64(zed_num::CanonF64::new(1.5))
    );
    Ok(())
}

#[test]
fn a15_interp_ctrl_unsupported_node_and_closure_errors() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let so = interner.intern("stackOverflow");
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);

    // 1. Unsupported control node (`PortCall`) routed directly to `step_ctrl` `_ => Err(...)`.
    let mut mb = ModuleBuilder::new();
    let (f1, r1, _) = mb.begin_function(interner.intern("unsup"), &[], true, sp)?;
    let (nid, c1) = mb.emit_const(r1, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    mb.set_region_results(r1, &[c1])?;
    let mut m1 = mb.finish();
    if let Some(n) = m1.nodes.get_mut(nid) {
        n.kind = NodeKind::PortCall {
            port: so,
            op: PortOp::Read,
        };
    }
    let topo = compute_module_topo_orders(&m1);
    assert!(matches!(
        eval_zir_func_with_topo(&m1, &topo, f1, &[], atoms, so, StageLimits::default(), 32),
        Err(LiveEvalError::RuntimeError { .. })
    ));

    // 2. Returning bare closure hits `EvalVal::into_value` error; using closure as Gamma selector hits `EvalVal::as_value`.
    let mut mb2 = ModuleBuilder::new();
    let (f2, r2, _) = mb2.begin_function(interner.intern("ret_clo"), &[], true, sp)?;
    let (lr, _) = mb2.create_region(RegionKind::Lambda, &[])?;
    let (_, z) = mb2.emit_const(lr, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    mb2.set_region_results(lr, &[z])?;
    let (_, clo) = mb2.emit_lambda(r2, lr, 0, 1, &[], EdgeFact::typed(ZirType::Unknown), sp)?;
    mb2.set_region_results(r2, &[clo])?;
    assert!(matches!(
        eval_zir_func(
            &mb2.finish(),
            f2,
            &[],
            atoms,
            so,
            StageLimits::default(),
            32
        ),
        Err(LiveEvalError::RuntimeError { .. })
    ));

    let mut mb3 = ModuleBuilder::new();
    let (f3, r3, _) = mb3.begin_function(interner.intern("sel_clo"), &[], true, sp)?;
    let (lr3, _) = mb3.create_region(RegionKind::Lambda, &[])?;
    let (_, z3) = mb3.emit_const(lr3, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    mb3.set_region_results(lr3, &[z3])?;
    let (_, clo3) = mb3.emit_lambda(r3, lr3, 0, 1, &[], EdgeFact::typed(ZirType::Unknown), sp)?;
    let (g0, _) = mb3.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g0v) = mb3.emit_const(g0, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    mb3.set_region_results(g0, &[g0v])?;
    let (_, go) = mb3.emit_gamma(r3, clo3, &[], &[g0], std::slice::from_ref(&fi), sp)?;
    mb3.set_region_results(r3, &[go[0]])?;
    assert!(matches!(
        eval_zir_func(
            &mb3.finish(),
            f3,
            &[],
            atoms,
            so,
            StageLimits::default(),
            32
        ),
        Err(LiveEvalError::RuntimeError { .. })
    ));
    Ok(())
}

#[test]
fn a15_interp_ctrl_empty_apply_theta_and_par_bool_errors() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let so = interner.intern("stackOverflow");
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);

    // 1. Direct Apply to missing callee FuncId(99).
    let mut mb1 = ModuleBuilder::new();
    let (f1, r1, _) = mb1.begin_function(interner.intern("d_miss"), &[], true, sp)?;
    let (_, o1) = mb1.emit_apply(
        r1,
        ApplyTarget::Direct(FuncId(99)),
        &[],
        std::slice::from_ref(&fi),
        sp,
    )?;
    mb1.set_region_results(r1, &[o1[0]])?;
    assert!(matches!(
        eval_zir_func(
            &mb1.finish(),
            f1,
            &[],
            atoms,
            so,
            StageLimits::default(),
            32
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));

    // 2. Indirect Apply missing closure operand (`ins = &[]`).
    let mut mb2 = ModuleBuilder::new();
    let (f2, r2, _) = mb2.begin_function(interner.intern("i_empty"), &[], true, sp)?;
    let (_, o2) = mb2.emit_apply(
        r2,
        ApplyTarget::Indirect,
        &[],
        std::slice::from_ref(&fi),
        sp,
    )?;
    mb2.set_region_results(r2, &[o2[0]])?;
    assert!(matches!(
        eval_zir_func(
            &mb2.finish(),
            f2,
            &[],
            atoms,
            so,
            StageLimits::default(),
            32
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));

    // 3. ParBool with empty branches list, and ParBool branch producing empty results.
    Ok(())
}

#[test]
fn a15_interp_ctrl_empty_par_bool_and_theta_errors() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let so = interner.intern("stackOverflow");
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let mut mb3 = ModuleBuilder::new();
    let (f3, r3, _) = mb3.begin_function(interner.intern("pb_none"), &[], true, sp)?;
    let (_, o3) = mb3.emit_par_bool(r3, ParBoolOp::And, false, &[], &[], fb.clone(), sp)?;
    mb3.set_region_results(r3, &[o3])?;
    assert!(matches!(
        eval_zir_func(
            &mb3.finish(),
            f3,
            &[],
            atoms,
            so,
            StageLimits::default(),
            32
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));

    let mut mb4 = ModuleBuilder::new();
    let (f4, r4, _) = mb4.begin_function(interner.intern("pb_empty_res"), &[], true, sp)?;
    let (b0, _) = mb4.create_region(RegionKind::ParBoolBranch, &[])?;
    mb4.set_region_results(b0, &[])?;
    let (_, o4) = mb4.emit_par_bool(r4, ParBoolOp::And, false, &[], &[b0], fb, sp)?;
    mb4.set_region_results(r4, &[o4])?;
    assert!(matches!(
        eval_zir_func(
            &mb4.finish(),
            f4,
            &[],
            atoms,
            so,
            StageLimits::default(),
            32
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));

    // 4. Theta body yielding empty result tuple.
    let mut mb5 = ModuleBuilder::new();
    let (f5, r5, _) = mb5.begin_function(interner.intern("th_empty"), &[], true, sp)?;
    let (tb, _) = mb5.create_region(RegionKind::ThetaBody, &[])?;
    mb5.set_region_results(tb, &[])?;
    let (_, o5) = mb5.emit_theta(r5, tb, &[], std::slice::from_ref(&fi), sp)?;
    mb5.set_region_results(r5, &[o5[0]])?;
    assert!(matches!(
        eval_zir_func(
            &mb5.finish(),
            f5,
            &[],
            atoms,
            so,
            StageLimits::default(),
            32
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    Ok(())
}
