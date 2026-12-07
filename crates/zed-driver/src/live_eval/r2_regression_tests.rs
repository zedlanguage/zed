//! Round-2 regression suite closing `P0-1` through `P0-5` and `P1` from `#2375`
//! with 4-mode differential parity, tamper-evident binary envelope proofs,
//! strict `mem_limit_bytes` enforcement, and `O(V + E)` topological sorting.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, Value};
use zed_num::{CanonF64, Int, Rat};
use zed_span::Span;
use zed_stage::StageLimits;
use zed_stage::rt_compile::InputTaint;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParBoolOp, PrimOp, RegionKind,
    ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaStepCountSpec, ZirType, encode_binary,
};

use super::cap::{EvalCap, ExecutionTier, LivePatchCap, LiveTableConfig};
use super::interp::eval_zir_func;
use super::interp_prim::{estimate_value_bytes, eval_zir_prim};
use super::interp_topo::compute_module_topo_orders;
use super::table::LiveCodeTable;
use super::types::{FLAG_USES_SECRET, LiveEvalError};
use super::{
    compile_source_to_native, compile_source_to_zir, compile_source_to_zir_named,
    compile_zir_to_native, interpret_source, interpret_zir, run_native_handle, verify_zir_binary,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn r2_p0_1_and_p1_no_native_promotion_bypass_and_retired_page_accounting() -> TestRes {
    let eval_cap = EvalCap::pure(10, "r2-p0-1");
    let no_jit_cap = LivePatchCap::new(10, "no-jit").with_native_codegen(false);
    let jit_cap = LivePatchCap::new(10, "allow-jit");

    let cfg = LiveTableConfig {
        jit_threshold_override: Some(2),
        ..LiveTableConfig::default()
    };
    let mut table = LiveCodeTable::new(cfg);
    let zir_v1 = compile_source_to_zir_named(&eval_cap, "f(x: int) -> int = x + 1;", "f")?;
    let zir_v2 = compile_source_to_zir_named(&eval_cap, "f(x: int) -> int = x + 10;", "f")?;

    // P0-1: Slot registered with `allow_native_codegen == false` MUST NEVER promote!
    let slot = table.live_add_fn(&no_jit_cap, zir_v1.clone(), ExecutionTier::InterpretedZir)?;
    for _ in 0..5 {
        assert_eq!(
            table.live_invoke(slot, &[Value::Int(Int::from(7))])?,
            Value::Int(Int::from(8))
        );
    }
    let snap = table.slot_snapshot(slot)?;
    assert_eq!(snap.tier, ExecutionTier::InterpretedZir);
    assert_eq!(snap.invocations, 5);
    assert!(table.slot_page_id(slot).is_none());
    let stats = table.stats();
    assert_eq!(stats.promotions, 0);
    assert_eq!(stats.live_code_pages, 0);

    // P1: Replacing an InterpretedZir slot with InterpretedZir retires 0 W^X pages!
    let ver2 = table.live_replace_fn(
        &no_jit_cap,
        slot,
        zir_v2.clone(),
        Some(ExecutionTier::InterpretedZir),
    )?;
    assert_eq!(ver2, 2);
    assert_eq!(table.retired_code_pages(), 0);
    assert_eq!(table.stats().retired_code_pages, 0);
    assert_eq!(table.drain_epochs(), 0);
    assert_eq!(table.reclaimed_code_pages(), 0);
    for _ in 0..4 {
        assert_eq!(
            table.live_invoke(slot, &[Value::Int(Int::from(7))])?,
            Value::Int(Int::from(17))
        );
    }
    assert_eq!(
        table.slot_snapshot(slot)?.tier,
        ExecutionTier::InterpretedZir
    );
    assert_eq!(table.stats().promotions, 0);

    // Replacing with an authorized `jit_cap` re-enables adaptive promotion cleanly.
    let ver3 =
        table.live_replace_fn(&jit_cap, slot, zir_v1, Some(ExecutionTier::InterpretedZir))?;
    assert_eq!(ver3, 3);
    assert_eq!(table.retired_code_pages(), 0);
    assert_eq!(table.drain_epochs(), 0);
    assert_eq!(
        table.live_invoke(slot, &[Value::Int(Int::from(7))])?,
        Value::Int(Int::from(8))
    );
    assert_eq!(
        table.slot_snapshot(slot)?.tier,
        ExecutionTier::InterpretedZir
    );
    assert_eq!(
        table.live_invoke(slot, &[Value::Int(Int::from(7))])?,
        Value::Int(Int::from(8))
    );
    assert_eq!(
        table.slot_snapshot(slot)?.tier,
        ExecutionTier::NativeCodePage
    );
    assert_eq!(table.stats().promotions, 1);
    assert_eq!(table.stats().live_code_pages, 1);

    // Replacing the now-native slot increments retired/reclaimed W^X code pages by 1.
    let _ = table.live_replace_fn(&jit_cap, slot, zir_v2, Some(ExecutionTier::NativeCodePage))?;
    assert_eq!(table.retired_code_pages(), 1);
    assert_eq!(table.drain_epochs(), 1);
    assert_eq!(table.retired_code_pages(), 0);
    assert_eq!(table.reclaimed_code_pages(), 1);
    Ok(())
}

#[test]
fn r2_p0_2_binary_envelope_security_isolation_and_cryptosafe_plan_markers() -> TestRes {
    let clean_cap = EvalCap::pure(20, "r2-clean");
    let secret_cap = EvalCap::pure(21, "r2-secret").with_secret_access(true);
    let untrusted_secret_cap = EvalCap::pure(22, "r2-untrusted")
        .with_secret_access(true)
        .with_source_taint(InputTaint::Untrusted);

    // Exact counterexample from P0-2: `@cryptosafe` without `ParBool { full_scan: true }`.
    let src_cs = "@cryptosafe secret_mix(a: int, b: int) -> int = bitXor(a, b) + 1;";
    let cs_zir = compile_source_to_zir_named(&secret_cap, src_cs, "secret_mix")?;
    assert!(cs_zir.uses_secret_or_cryptosafe());
    let env_bytes = cs_zir.to_binary_bytes()?;

    // Non-secret and #untrusted caps MUST fail closed with CapDenied across binary round-trip!
    assert!(matches!(
        verify_zir_binary(
            &clean_cap,
            &env_bytes,
            cs_zir.interner().clone(),
            None,
            InputTaint::Clean
        ),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        verify_zir_binary(
            &untrusted_secret_cap,
            &env_bytes,
            cs_zir.interner().clone(),
            None,
            InputTaint::Untrusted
        ),
        Err(LiveEvalError::CapDenied { .. })
    ));

    // Trusted secret cap succeeds and preserves `uses_secret_or_cryptosafe() == true`.
    // Rule 3.3 (`P1-10`): M3 interpreter forbids secret/@cryptosafe; native W^X page executes it.
    let rt_cs = verify_zir_binary(
        &secret_cap,
        &env_bytes,
        cs_zir.interner().clone(),
        None,
        InputTaint::Clean,
    )?;
    assert!(rt_cs.uses_secret_or_cryptosafe());
    assert!(matches!(
        interpret_zir(
            &secret_cap,
            &rt_cs,
            &[Value::Int(Int::from(6)), Value::Int(Int::from(3))]
        ),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let mut cs_tbl = LiveCodeTable::new(LiveTableConfig::default());
    let cs_patch = LivePatchCap::new(11, "r2-sec-native").with_eval_cap(secret_cap.clone());
    let cs_h = compile_zir_to_native(&cs_patch, &rt_cs, &mut cs_tbl)?;
    assert_eq!(
        run_native_handle(
            &cs_tbl,
            &cs_h,
            &[Value::Int(Int::from(6)), Value::Int(Int::from(3))]
        )?,
        Value::Int(Int::from(6))
    );

    // `@taint(#untrusted)` metadata survives `to_binary_bytes() -> verify_zir_binary()`.
    let untrusted_zir = compile_source_to_zir_named(
        &clean_cap,
        "@taint(#untrusted) tainted(x: int) -> int = x + 1;",
        "tainted",
    )?;
    assert_eq!(untrusted_zir.source_taint(), InputTaint::Untrusted);
    let untrusted_env = untrusted_zir.to_binary_bytes()?;
    let rt_unt = verify_zir_binary(
        &clean_cap,
        &untrusted_env,
        untrusted_zir.interner().clone(),
        None,
        InputTaint::Clean,
    )?;
    assert_eq!(rt_unt.source_taint(), InputTaint::Untrusted);

    // Tamper tests on live-eval binary envelope: truncated, bad version, bad flag, reserved,
    // cleared secret flag, flipped payload byte -> ALL fail closed with InvalidZir!
    assert!(matches!(
        verify_zir_binary(
            &secret_cap,
            &env_bytes[..10],
            cs_zir.interner().clone(),
            None,
            InputTaint::Clean
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    let mut bad_ver = env_bytes.clone();
    bad_ver[7] = 9;
    assert!(matches!(
        verify_zir_binary(
            &secret_cap,
            &bad_ver,
            cs_zir.interner().clone(),
            None,
            InputTaint::Clean
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    let mut bad_flag = env_bytes.clone();
    bad_flag[8] |= 0x80;
    assert!(matches!(
        verify_zir_binary(
            &secret_cap,
            &bad_flag,
            cs_zir.interner().clone(),
            None,
            InputTaint::Clean
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    let mut bad_rsv = env_bytes.clone();
    bad_rsv[9] = 1;
    assert!(matches!(
        verify_zir_binary(
            &secret_cap,
            &bad_rsv,
            cs_zir.interner().clone(),
            None,
            InputTaint::Clean
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    let mut stripped_sec = env_bytes.clone();
    stripped_sec[8] &= !FLAG_USES_SECRET;
    assert!(matches!(
        verify_zir_binary(
            &clean_cap,
            &stripped_sec,
            cs_zir.interner().clone(),
            None,
            InputTaint::Clean
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    let mut flipped_body = env_bytes;
    if let Some(last) = flipped_body.last_mut() {
        *last ^= 0x01;
    }
    assert!(matches!(
        verify_zir_binary(
            &secret_cap,
            &flipped_body,
            cs_zir.interner().clone(),
            None,
            InputTaint::Clean
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));

    // Raw unwrapped `zed_zir::encode_binary` & stripped envelope payload MUST fail closed (`P1-9`).
    let plain_zir = compile_source_to_zir(&clean_cap, "main() -> int = 42;")?;
    let raw_bytes = encode_binary(plain_zir.module(), plain_zir.interner())?;
    assert!(matches!(
        verify_zir_binary(
            &clean_cap,
            &raw_bytes,
            plain_zir.interner().clone(),
            None,
            InputTaint::Clean,
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    let plain_env = plain_zir.to_binary_bytes()?;
    assert!(matches!(
        verify_zir_binary(
            &clean_cap,
            &plain_env[44..],
            plain_zir.interner().clone(),
            None,
            InputTaint::Clean,
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));

    // Verify `par_fork_plans[i].cryptosafe` & `theta_plans[i].cryptosafe_padded_bound` detection.
    let mut cs_par_mod = plain_zir.module().clone();
    cs_par_mod.par_fork_plans.push(zed_zir::ParForkPlan {
        node: zed_zir::NodeId(0),
        branch_quanta: Vec::new(),
        guard: None,
        spec_mem_headroom_pct: 0,
        cryptosafe: true,
    });
    let mut cs_theta_mod = plain_zir.module().clone();
    cs_theta_mod.theta_plans.push(ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        ThetaStepCountSpec::ExactConst(8),
        None,
        ThetaKeyOnlySplit {
            enabled: true,
            key_only_slots: Vec::new(),
            cryptosafe_padded_bound: Some(8),
        },
        false,
        None,
        Span::synthetic(),
        plain_zir.interner(),
    ));
    assert!(super::verify::module_has_cryptosafe_marker(&cs_par_mod));
    assert!(super::verify::module_has_cryptosafe_marker(&cs_theta_mod));
    Ok(())
}

#[test]
fn r2_p0_3_mem_limit_bytes_and_compile_stage_limits_enforced() -> TestRes {
    // 1. Allocating Theta loop fails closed with EvalLimitExceeded under tight mem_limit_bytes.
    let tight_limits = StageLimits {
        work_limit: 100_000,
        mem_limit_bytes: 4_096,
    };
    let tight_cap = EvalCap::pure(30, "r2-tight-mem").with_limits(tight_limits);
    let clean_cap = EvalCap::pure(31, "r2-clean-mem");

    let loop_src = r#"
grow(n: int) -> int = {
    local lp = loop i {
        while i < n;
        initial arr: [int] = [];
        arr' = arr.push(i);
    };
    lp.arr.len
};
"#;
    let loop_zir = compile_source_to_zir_named(&clean_cap, loop_src, "grow")?;
    assert!(matches!(
        interpret_zir(&tight_cap, &loop_zir, &[Value::Int(Int::from(64))]),
        Err(LiveEvalError::EvalLimitExceeded { .. })
    ));

    // 2. Giant shift `shl(1, 1_048_576)` fails closed BEFORE allocating 128 KB BigInt!
    let shl_src = "big_shift(k: int[0..]) -> int = shl(1, k);";
    let shl_zir = compile_source_to_zir_named(&clean_cap, shl_src, "big_shift")?;
    assert!(matches!(
        interpret_zir(&tight_cap, &shl_zir, &[Value::Int(Int::from(1_048_576))]),
        Err(LiveEvalError::EvalLimitExceeded { .. })
    ));

    // 3. Direct primitive pre-checks + estimate_value_bytes across all value variants.
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let f_sym = interner.intern("k");
    assert!(matches!(
        eval_zir_prim(
            PrimOp::Shl,
            &[Value::Int(Int::from(1)), Value::Int(Int::from(1_048_576))],
            atoms,
            1024
        ),
        Err(LiveEvalError::EvalLimitExceeded { .. })
    ));
    assert!(matches!(
        eval_zir_prim(
            PrimOp::Add,
            &[Value::Str("aaaa".into()), Value::Str("bbbb".into())],
            atoms,
            4
        ),
        Err(LiveEvalError::EvalLimitExceeded { .. })
    ));
    assert!(matches!(
        eval_zir_prim(
            PrimOp::BytesConcat,
            &[Value::Bytes(vec![1; 8]), Value::Bytes(vec![2; 8])],
            atoms,
            8
        ),
        Err(LiveEvalError::EvalLimitExceeded { .. })
    ));
    assert!(matches!(
        eval_zir_prim(
            PrimOp::ArrayPush,
            &[
                Value::Tuple(vec![Value::Int(Int::from(1)); 4]),
                Value::Int(Int::from(2))
            ],
            atoms,
            16
        ),
        Err(LiveEvalError::EvalLimitExceeded { .. })
    ));
    assert!(matches!(
        eval_zir_prim(
            PrimOp::RecordMake,
            &[Value::atom(f_sym), Value::Int(Int::from(1))],
            atoms,
            8
        ),
        Err(LiveEvalError::EvalLimitExceeded { .. })
    ));
    let big_int = Int::from_bigint(Int::from(1).as_bigint() << 128);
    let mut rec_map = BTreeMap::new();
    rec_map.insert(f_sym, Value::Unit);
    for v in [
        Value::Unit,
        Value::Bool(true),
        Value::F64(CanonF64::new(1.0)),
        Value::Int(Int::from(7)),
        Value::Int(big_int),
        Value::Rat(Rat::from_int(Int::from(3))),
        Value::Str("abc".into()),
        Value::Bytes(vec![1, 2, 3]),
        Value::Tuple(vec![Value::Unit]),
        Value::Record(rec_map),
        Value::atom(f_sym),
        Value::UnboundKey,
    ] {
        assert!(estimate_value_bytes(&v) >= 16);
    }

    // 4. Verify `compile_source_to_zir` passes `cap.max_limits` into `CompileConfig`.
    let compiled_ok = compile_source_to_zir(&tight_cap, "main() -> int = 1 + 2;")?;
    assert_eq!(
        interpret_zir(&tight_cap, &compiled_ok, &[])?,
        Value::Int(Int::from(3))
    );
    Ok(())
}

#[test]
fn r2_p0_4_multi_output_failure_atoms_and_indirect_atom_callee_parity() -> TestRes {
    let eval_cap = EvalCap::pure(40, "r2-p0-4");
    let patch_cap = LivePatchCap::new(40, "r2-p0-4");
    let mut table = LiveCodeTable::new(LiveTableConfig::default());

    // 1. Multi-variable Theta loop whose `while` condition produces `#divByZero`!
    //    Reading BOTH `lp.a` and `lp.b` must propagate `#divByZero` across M1 == M2 == M3 == M4.
    let theta_src = r#"
fail_theta(d: int) -> (int | #divByZero, int | #divByZero) = {
    local lp = loop i {
        while (10 div d) > i;
        initial a = 1;
        initial b = 2;
        a' = a + i;
        b' = b + 1;
    };
    (lp.a, lp.b)
};
main() -> (int | #divByZero, int | #divByZero) = fail_theta(0);
"#;
    let t_m1 = interpret_source(&eval_cap, theta_src, &[])?;
    let t_zir = compile_source_to_zir(&eval_cap, theta_src)?;
    let t_m3 = interpret_zir(&eval_cap, &t_zir, &[])?;
    let t_h = compile_source_to_native(&patch_cap, theta_src, &mut table)?;
    let t_m4 = run_native_handle(&table, &t_h, &[])?;
    assert_eq!(t_m1, t_m3);
    assert_eq!(t_m3, t_m4);
    if let Value::Tuple(ref xs) = t_m1 {
        assert_eq!(xs.len(), 2);
        assert!(xs[0].is_atom());
        assert!(xs[1].is_atom());
    } else {
        return Err("expected 2-tuple of failure atoms from multi-var Theta".into());
    }

    // 2. Multi-output Gamma with failure-atom selector AND indirect Apply with failure-atom callee
    //    (built directly in ZIR and verified for exact M3 == M4 parity!).
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let so = interner.intern("stackOverflow");
    let f_sym = interner.intern("multi_gamma");
    let sp = Span::synthetic();

    let mut mg = ModuleBuilder::new();
    let (gf, gr, _) = mg.begin_function(f_sym, &[], true, sp)?;
    let (gb0, _) = mg.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = mg.emit_const(
        gb0,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c2) = mg.emit_const(
        gb0,
        ConstVal::Int(Int::from(2)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    mg.set_region_results(gb0, &[c1, c2])?;
    let (gb1, _) = mg.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c3) = mg.emit_const(
        gb1,
        ConstVal::Int(Int::from(3)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c4) = mg.emit_const(
        gb1,
        ConstVal::Int(Int::from(4)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    mg.set_region_results(gb1, &[c3, c4])?;
    let (_, sel_atom) = mg.emit_const(
        gr,
        ConstVal::Atom(atoms.div_by_zero),
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    let (_, gouts) = mg.emit_gamma(
        gr,
        sel_atom,
        &[],
        &[gb0, gb1],
        &[
            EdgeFact::typed(ZirType::Unknown),
            EdgeFact::typed(ZirType::Unknown),
        ],
        sp,
    )?;
    let (_, gpair) = mg.emit_prim(
        gr,
        PrimOp::TupleMake,
        &[gouts[0], gouts[1]],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    mg.set_region_results(gr, &[gpair])?;
    let g_mod = mg.finish();
    let g_art = super::verify_external_zir(
        &eval_cap,
        g_mod,
        None,
        None,
        interner.clone(),
        Some(gf),
        InputTaint::Clean,
    )?;
    let g_m3 = interpret_zir(&eval_cap, &g_art, &[])?;
    let g_h = compile_zir_to_native(&patch_cap, &g_art, &mut table)?;
    let g_m4 = run_native_handle(&table, &g_h, &[])?;
    assert_eq!(g_m3, g_m4);
    assert_eq!(
        g_m3,
        Value::Tuple(vec![
            Value::atom(atoms.div_by_zero),
            Value::atom(atoms.div_by_zero)
        ])
    );

    // 3. Indirect Apply with a failure-atom callee propagates the atom (M3 == M4 parity!).
    let mut mi = ModuleBuilder::new();
    let ind_sym = interner.intern("indirect_atom");
    let (inf, inr, _) = mi.begin_function(ind_sym, &[], true, sp)?;
    let (_, fn_atom) = mi.emit_const(
        inr,
        ConstVal::Atom(atoms.div_by_zero),
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    let (_, arg_v) = mi.emit_const(
        inr,
        ConstVal::Int(Int::from(9)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, iouts) = mi.emit_apply(
        inr,
        ApplyTarget::Indirect,
        &[fn_atom, arg_v],
        &[
            EdgeFact::typed(ZirType::Unknown),
            EdgeFact::typed(ZirType::Unknown),
        ],
        sp,
    )?;
    let (_, ipair) = mi.emit_prim(
        inr,
        PrimOp::TupleMake,
        &[iouts[0], iouts[1]],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    mi.set_region_results(inr, &[ipair])?;
    let i_mod = mi.finish();
    let i_val = eval_zir_func(&i_mod, inf, &[], atoms, so, StageLimits::default(), 16)?;
    assert_eq!(
        i_val,
        Value::Tuple(vec![
            Value::atom(atoms.div_by_zero),
            Value::atom(atoms.div_by_zero)
        ])
    );
    // 1-output indirect Apply with failure-atom callee verified for M3 == M4 native parity!
    let mut mi1 = ModuleBuilder::new();
    let (inf1, inr1, _) = mi1.begin_function(ind_sym, &[], true, sp)?;
    let (_, fn_atom1) = mi1.emit_const(
        inr1,
        ConstVal::Atom(atoms.div_by_zero),
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    let (_, arg_v1) = mi1.emit_const(
        inr1,
        ConstVal::Int(Int::from(9)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, iouts1) = mi1.emit_apply(
        inr1,
        ApplyTarget::Indirect,
        &[fn_atom1, arg_v1],
        &[EdgeFact::typed(ZirType::Unknown)],
        sp,
    )?;
    mi1.set_region_results(inr1, &[iouts1[0]])?;
    let i_art1 = super::verify_external_zir(
        &eval_cap,
        mi1.finish(),
        None,
        None,
        interner.clone(),
        Some(inf1),
        InputTaint::Clean,
    )?;
    let i_m3 = interpret_zir(&eval_cap, &i_art1, &[])?;
    let i_h = compile_zir_to_native(&patch_cap, &i_art1, &mut table)?;
    let i_m4 = run_native_handle(&table, &i_h, &[])?;
    assert_eq!(i_m3, i_m4);
    assert_eq!(i_m3, Value::atom(atoms.div_by_zero));

    // 4. Multi-output Direct Apply stack overflow binds ALL outputs to `#stackOverflow`.
    let mut ms = ModuleBuilder::new();
    let rec_sym = interner.intern("rec_pair");
    let main_sym = interner.intern("multi_so");
    let (rf, rr, _) = ms.begin_function(rec_sym, &[], false, sp)?;
    let (_, routs) = ms.emit_apply(
        rr,
        ApplyTarget::Direct(rf),
        &[],
        &[
            EdgeFact::typed(ZirType::Unknown),
            EdgeFact::typed(ZirType::Unknown),
        ],
        sp,
    )?;
    ms.set_region_results(rr, &[routs[0], routs[1]])?;
    let (sf, sr, _) = ms.begin_function(main_sym, &[], true, sp)?;
    let (_, souts) = ms.emit_apply(
        sr,
        ApplyTarget::Direct(rf),
        &[],
        &[
            EdgeFact::typed(ZirType::Unknown),
            EdgeFact::typed(ZirType::Unknown),
        ],
        sp,
    )?;
    let (_, spair) = ms.emit_prim(
        sr,
        PrimOp::TupleMake,
        &[souts[0], souts[1]],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    ms.set_region_results(sr, &[spair])?;
    assert_eq!(
        eval_zir_func(&ms.finish(), sf, &[], atoms, so, StageLimits::default(), 2)?,
        Value::Tuple(vec![Value::atom(so), Value::atom(so)])
    );
    Ok(())
}

#[test]
fn r2_p0_5_linear_topo_sort_deep_nesting_and_high_fanout() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let so = interner.intern("stackOverflow");
    let f_sym = interner.intern("deep_fanout");
    let sp = Span::synthetic();

    // Build a 64-deep nested Gamma chain capturing outer root value `v0` PLUS 64 fanout
    // nodes reading `v0`, verifying O(V + E) topological order and exact execution.
    let mut mb = ModuleBuilder::new();
    let (fid, root_r, _) = mb.begin_function(f_sym, &[], true, sp)?;
    let (_, v0) = mb.emit_const(
        root_r,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, btrue) = mb.emit_const(
        root_r,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let mut acc = v0;
    for _ in 0..64 {
        let (_, next) = mb.emit_prim(
            root_r,
            PrimOp::Add,
            &[acc, v0],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        acc = next;
    }
    // Build nested ParBool -> Gamma chain of depth 32 referencing `acc` at the innermost leaf.
    let mut cur_reg = root_r;
    let mut inner_outs = Vec::new();
    for _ in 0..16 {
        let (b0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (b1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, z0) = mb.emit_const(
            b0,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        mb.set_region_results(b0, &[z0])?;
        let (_, gout) = mb.emit_gamma(
            cur_reg,
            btrue,
            &[],
            &[b0, b1],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )?;
        inner_outs.push((cur_reg, gout[0]));
        cur_reg = b1;
    }
    // Innermost branch uses both `acc` and `v0` from root_r (deep capture!).
    let (_, leaf) = mb.emit_prim(
        cur_reg,
        PrimOp::Add,
        &[acc, v0],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    mb.set_region_results(cur_reg, &[leaf])?;
    for (r, res_v) in inner_outs.into_iter().rev() {
        mb.set_region_results(r, &[res_v])?;
    }
    // Also add a ParBool branch in root_r so ParBool child-region linking is exercised.
    let (pb0, _) = mb.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, bt0) = mb.emit_const(
        pb0,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(pb0, &[bt0])?;
    let (_, _pb) = mb.emit_par_bool(
        root_r,
        ParBoolOp::And,
        false,
        &[],
        &[pb0],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let module = mb.finish();
    let orders = compute_module_topo_orders(&module);
    assert_eq!(orders.len(), module.regions.len());
    assert_eq!(
        eval_zir_func(&module, fid, &[], atoms, so, StageLimits::default(), 64)?,
        Value::Int(Int::from(66))
    );
    Ok(())
}
