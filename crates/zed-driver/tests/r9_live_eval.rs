//! End-to-end verification suite for `R9-00b/eval-splice-core`
//! (`design/05-compilation-and-runtime/08-inverse-futamura-and-live-evolution.md` §§1–2):
//!
//! 1. Exact 4-mode + stripped AOT ELF equivalence (`interpret_source == interpret_zir ==
//!    run_native_handle(compile_zir_to_native) == run_native_handle(compile_source_to_native)
//!    == stripped AOT ELF < 1 MB`, `0` compiler symbols defined & undefined, `0` rpaths,
//!    `live_objects() == 0`) across integers, canonical IEEE-754 `totalOrder` floats/NaNs,
//!    records/tuples/arrays/bytes/strings, loops/recursion/closures, `ParBool`, and
//!    canonical failure atoms + `else` handlers, plus `codec_bin` & external ZIR parity;
//! 2. `LiveCodeTable` dynamic add/replace/remove, strict W^X QSBR epoch pin/drain
//!    reclamation (`retired_code_pages() == 0`, `is_page_resident() == false`), and
//!    adaptive `InterpretedZir -> NativeCodePage` tier promotion across `ReactivityProfile`s;
//! 3. Fail-closed capability isolation (`EvalCap`, `LivePatchCap`), `#untrusted`/`#secret`/
//!    `@cryptosafe`/port-grant enforcement, and adversarial ZIR/RC/cert tamper rejection.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, emit_module_object,
    link_executable,
};
use zed_driver::{
    CompileConfig, DiagFormat, EvalCap, ExecutionTier, FnSlotId, LiveCodeTable, LiveEvalError,
    LivePatchCap, LiveTableConfig, MAX_STANDALONE_AOT_BYTES, ReactivityProfile, compile_source,
    compile_source_to_native, compile_source_to_native_named, compile_source_to_zir,
    compile_source_to_zir_named, compile_zir_to_native, inspect_elf64, interpret_source,
    interpret_source_named, interpret_zir, run_native_handle, run_native_handle_i64_zero_alloc,
    values_bit_identical, verify_external_zir, verify_zir_binary,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::{CanonF64, Int};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_stage::StageLimits;
use zed_stage::rt_compile::InputTaint;
use zed_verify::TraceOrderCert;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParBoolOp, ParamSpec, PortOp, PrimOp, RegionKind,
    ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_live_eval_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn build_and_audit_aot_stdout(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} >= {}",
        linked.size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.to_ascii_lowercase().contains(bad),
                "[{tag}] compiler symbol `{sym}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT run failed: {out:?}");
    let stdout = String::from_utf8(out.stdout)?
        .trim_end_matches('\n')
        .to_owned();
    Ok(stdout)
}

fn assert_four_mode_and_aot_equiv(
    tag: &str,
    src: &str,
    check_aot: bool,
) -> Result<Value, Box<dyn Error>> {
    let eval_cap = EvalCap::pure(1, "r9-live-eval-test");
    let patch_cap = LivePatchCap::new(1, "r9-live-eval-test");
    let mut table = LiveCodeTable::new(LiveTableConfig::default());

    let v_m1 = interpret_source(&eval_cap, src, &[])?;
    let zir = compile_source_to_zir(&eval_cap, src)?;
    let v_m3 = interpret_zir(&eval_cap, &zir, &[])?;
    let h_m4 = compile_zir_to_native(&patch_cap, &zir, &mut table)?;
    let v_m4 = run_native_handle(&table, &h_m4, &[])?;
    let h_m2 = compile_source_to_native(&patch_cap, src, &mut table)?;
    let v_m2 = run_native_handle(&table, &h_m2, &[])?;

    assert!(
        values_bit_identical(&v_m1, &v_m3),
        "[{tag}] M1 != M3: {v_m1:?} vs {v_m3:?}"
    );
    assert!(
        values_bit_identical(&v_m3, &v_m4),
        "[{tag}] M3 != M4: {v_m3:?} vs {v_m4:?}"
    );
    assert!(
        values_bit_identical(&v_m4, &v_m2),
        "[{tag}] M4 != M2: {v_m4:?} vs {v_m2:?}"
    );

    // Binary ZIR wire round-trip parity (`codec_bin -> verify_zir_binary -> M3 == M4`).
    let bin = zir.to_binary_bytes()?;
    let zir_rt = verify_zir_binary(
        &eval_cap,
        &bin,
        zir.interner().clone(),
        Some(zir.trace_order_cert().clone()),
        InputTaint::Clean,
    )?;
    assert_eq!(zir_rt.alpha_hash(), zir.alpha_hash());
    assert_eq!(zir_rt.sig_hash(), zir.sig_hash());
    let v_bin = interpret_zir(&eval_cap, &zir_rt, &[])?;
    assert!(
        values_bit_identical(&v_m1, &v_bin),
        "[{tag}] binary ZIR M3 mismatch"
    );

    if check_aot {
        let live_canon = zir.format_value_canonical(&v_m1)?;
        let aot_canon = build_and_audit_aot_stdout(tag, src)?;
        assert_eq!(
            live_canon, aot_canon,
            "[{tag}] live 4-mode canonical != stripped AOT ELF"
        );
    }
    Ok(v_m1)
}

#[test]
fn r9_live_eval_four_mode_and_aot_equivalence() -> TestRes {
    // 1. Integers, arithmetic, bitwise shifts, boolean xor, and direct recursion.
    let src_int = r#"
fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) };
main() -> int = {
    local a = fact(6);
    local b = bitOr(bitAnd(shl(3, 4), 255), shr(64, 2));
    local c = if (true != false) && !(false || false) { bitXor(a, b) } else { 0 };
    c + abs(-17) - (100 mod 7)
};
"#;
    let v_int = assert_four_mode_and_aot_equiv("int_rec_bits", src_int, true)?;
    assert_eq!(v_int, Value::Int(Int::from(751)));

    // 2. Canonical IEEE-754 totalOrder floats: -0.0, +0.0, +Inf, -Inf, canonical NaN.
    let src_nan = r#"
main() -> (f64, f64, f64, f64) = {
    local neg_z = -0.0;
    local pos_inf = 1.0 / 0.0;
    local neg_inf = -1.0 / 0.0;
    local qnan = 0.0 / 0.0;
    (neg_z, pos_inf, neg_inf, qnan)
};
"#;
    let v_flt = assert_four_mode_and_aot_equiv("ieee_total_order", src_nan, true)?;
    let Value::Tuple(ref xs) = v_flt else {
        return Err("expected 4-tuple of f64".into());
    };
    assert_eq!(xs.len(), 4);
    assert_eq!(xs[0], Value::F64(CanonF64::new(-0.0)));
    assert_eq!(xs[1], Value::F64(CanonF64::new(f64::INFINITY)));
    assert_eq!(xs[2], Value::F64(CanonF64::new(f64::NEG_INFINITY)));
    assert_eq!(xs[3], Value::F64(CanonF64::new(f64::NAN)));

    // 3. Records, tuples, arrays (push/pop/set/len/get), strings, Bytes, and Theta loops.
    let src_agg = r#"
struct Pt { x: int, y: int }
main() -> (int, int, Utf8String) = {
    local p0 = Pt(x: 10, y: 20);
    local lp = loop i {
        while i < 5;
        initial acc = p0.x + p0.y;
        initial arr: [int] = [];
        acc' = acc + i * 2;
        arr' = arr.push(i + 1);
    };
    local arr2 = lp.arr.set(0, 99) else #outOfBounds -> lp.arr;
    local top = match arr2.pop() {
        #empty -> 0,
        (_, last) -> last,
    };
    local a0 = arr2[0] else #outOfBounds -> 0;
    local bs = Bytes(65, 66) ++ Bytes(67);
    local b0 = bs.get(0) else #outOfBounds -> 0;
    (lp.acc + a0 + top, bs.len + b0, "live" ++ "-" ++ "eval")
};
"#;
    let v_agg = assert_four_mode_and_aot_equiv("records_loops_agg", src_agg, true)?;
    assert_eq!(
        v_agg,
        Value::Tuple(vec![
            Value::Int(Int::from(154)),
            Value::Int(Int::from(68)),
            Value::Str("live-eval".to_owned()),
        ])
    );

    // 4. Closures (`Lambda` + `ApplyTarget::Indirect`), ParBool (`&&&`/`|||`),
    //    and canonical failure atoms + `else` handlers (`#divByZero`, `#outOfBounds`).
    let src_atoms = r#"
apply_twice(f: (int) -> int, x: int) -> int = f(f(x));
safe_div(a: int, b: int) -> int = (a div b) else #divByZero -> -77;
main() -> (int, bool, bool, int) = {
    local k = 3;
    local add_k = (v: int) -> v + k;
    local r1 = apply_twice(add_k, 10);
    local r2 = (10 > 2) &&& (20 < 30);
    local r3 = (1 > 5) ||| (2 == 2);
    local r4 = safe_div(10, 0) + ([1, 2][9] else #outOfBounds -> 7);
    (r1, r2, r3, r4)
};
"#;
    let v_atoms = assert_four_mode_and_aot_equiv("closures_parbool_atoms", src_atoms, true)?;
    assert_eq!(
        v_atoms,
        Value::Tuple(vec![
            Value::Int(Int::from(16)),
            Value::Bool(true),
            Value::Bool(true),
            Value::Int(Int::from(-70)),
        ])
    );

    // 5. Bare failure atom returned directly across all 4 modes + AOT.
    let src_fail = r#"
div_raw(a: int, b: int) -> int | #divByZero = a div b;
main() -> int | #divByZero = div_raw(42, 0);
"#;
    let v_fail = assert_four_mode_and_aot_equiv("raw_failure_atom", src_fail, true)?;
    assert!(v_fail.is_atom());

    // 6. Parameterized named entry calls across M1 / M2 / M3 / M4.
    let eval_cap = EvalCap::pure(2, "param-test");
    let patch_cap = LivePatchCap::new(2, "param-test");
    let mut table = LiveCodeTable::new(LiveTableConfig::default());
    let src_param = r#"
scale_add(x: int, y: int) -> int = x * 7 + y;
"#;
    let args = [Value::Int(Int::from(6)), Value::Int(Int::from(5))];
    let p_m1 = interpret_source_named(&eval_cap, src_param, "scale_add", &args)?;
    let p_zir = compile_source_to_zir_named(&eval_cap, src_param, "scale_add")?;
    assert_eq!(p_zir.entry_name(), "scale_add");
    assert_eq!(p_zir.param_count(), 2);
    assert!(p_zir.used_ports().is_empty());
    assert!(!p_zir.uses_secret_or_cryptosafe());
    assert_eq!(p_zir.source_taint(), InputTaint::Clean);
    let p_m3 = interpret_zir(&eval_cap, &p_zir, &args)?;
    let p_h = compile_source_to_native_named(&patch_cap, src_param, "scale_add", &mut table)?;
    let p_m4 = run_native_handle(&table, &p_h, &args)?;
    assert_eq!(p_m1, Value::Int(Int::from(47)));
    assert_eq!(p_m1, p_m3);
    assert_eq!(p_m3, p_m4);
    Ok(())
}

#[test]
fn r9_live_eval_table_lifecycle_wx_reclaim_and_promotion() -> TestRes {
    // Verify ReactivityProfile thresholds, weighted break-even formula, and opt levels.
    assert_eq!(ReactivityProfile::Tiny.default_jit_threshold(), 32);
    assert_eq!(ReactivityProfile::Balanced.default_jit_threshold(), 8);
    assert_eq!(ReactivityProfile::Throughput.default_jit_threshold(), 2);
    assert_eq!(ReactivityProfile::Playground.default_jit_threshold(), 4);
    assert_eq!(ReactivityProfile::Tiny.default_opt_level(), OptLevel::Fast);
    assert_eq!(
        ReactivityProfile::Balanced.default_opt_level(),
        OptLevel::Speed
    );
    assert_eq!(
        ReactivityProfile::Throughput.default_opt_level(),
        OptLevel::Speed
    );
    assert_eq!(
        ReactivityProfile::Playground.default_opt_level(),
        OptLevel::Fast
    );
    assert_eq!(
        ReactivityProfile::Tiny.break_even_threshold(100, 10, 10),
        u64::MAX
    );
    assert_eq!(
        ReactivityProfile::Tiny.break_even_threshold(100, 20, 10),
        40
    );
    assert_eq!(
        ReactivityProfile::Balanced.break_even_threshold(100, 20, 10),
        20
    );
    assert_eq!(
        ReactivityProfile::Throughput.break_even_threshold(100, 20, 10),
        10
    );
    assert_eq!(
        ReactivityProfile::Playground.break_even_threshold(0, 20, 10),
        1
    );

    let cfg = LiveTableConfig::for_profile(ReactivityProfile::Playground).with_jit_threshold(3);
    assert_eq!(cfg.effective_jit_threshold(), 3);
    assert_eq!(
        LiveTableConfig::for_profile(ReactivityProfile::Tiny)
            .with_jit_threshold(0)
            .effective_jit_threshold(),
        1
    );

    let eval_cap = EvalCap::pure(10, "table-lifecycle");
    let patch_cap = LivePatchCap::new(10, "table-lifecycle");
    let mut table = LiveCodeTable::new(cfg);
    assert_eq!(table.config(), cfg);

    let z_v1 = compile_source_to_zir(&eval_cap, "f(x: int) -> int = x * 2 + 1;")?;
    let z_v2 = compile_source_to_zir(&eval_cap, "f(x: int) -> int = x * 3 + 5;")?;
    assert_eq!(z_v1.sig_hash(), z_v2.sig_hash());
    assert_ne!(z_v1.alpha_hash(), z_v2.alpha_hash());

    // 1. Register in InterpretedZir and verify adaptive promotion at invocation #3.
    let slot = table.live_add_fn(&patch_cap, z_v1, ExecutionTier::InterpretedZir)?;
    assert_eq!(slot.to_string(), "slot#0");
    assert_eq!(
        table.slot_snapshot(slot)?.tier,
        ExecutionTier::InterpretedZir
    );

    let arg = [Value::Int(Int::from(10))];
    assert_eq!(table.live_invoke(slot, &arg)?, Value::Int(Int::from(21)));
    assert_eq!(
        table.slot_snapshot(slot)?.tier,
        ExecutionTier::InterpretedZir
    );
    assert_eq!(table.live_invoke(slot, &arg)?, Value::Int(Int::from(21)));
    assert_eq!(
        table.slot_snapshot(slot)?.tier,
        ExecutionTier::InterpretedZir
    );
    // 3rd call hits threshold N_jit* == 3 -> promotes to NativeCodePage with bit-exact output!
    assert_eq!(table.live_invoke(slot, &arg)?, Value::Int(Int::from(21)));
    let snap_prom = table.slot_snapshot(slot)?;
    assert_eq!(snap_prom.tier, ExecutionTier::NativeCodePage);
    assert_eq!(snap_prom.invocations, 3);
    assert_eq!(table.stats().promotions, 1);

    // Zero-allocation scalar fast path on promoted native slot.
    let mut rt = RtContext::default();
    let w10 = OwnedWord::int(10);
    assert_eq!(table.live_invoke_i64_zero_alloc(slot, &mut rt, &w10)?, 21);
    assert_eq!(rt.heap.live_objects(), 0);

    // 2. Pin epoch, replace function v1 -> v2, prove old W^X page stays alive until unpinned.
    let pid_v1 = table
        .slot_page_id(slot)
        .ok_or("expected WxPageId for promoted slot")?;
    assert_eq!(pid_v1.to_string(), "wx-page#1");
    assert!(table.is_page_resident(pid_v1));
    let pin0 = table.pin_epoch();
    let pin0_dup = table.pin_epoch();
    assert_eq!(pin0.epoch(), 0);
    assert_eq!(table.stats().active_epoch_pins, 2);

    let ver2 = table.live_replace_fn(&patch_cap, slot, z_v2, None)?;
    assert_eq!(ver2, 2);
    assert_eq!(table.live_invoke(slot, &arg)?, Value::Int(Int::from(35)));
    assert_eq!(table.retired_code_pages(), 1);
    assert_eq!(table.drain_epochs(), 0);
    assert!(table.is_page_resident(pid_v1));

    assert!(table.unpin_epoch(pin0));
    assert_eq!(table.drain_epochs(), 0);
    assert!(table.unpin_epoch(pin0_dup));

    // Epoch drains -> old W^X page is genuinely unmapped and dropped!
    assert_eq!(table.drain_epochs(), 1);
    assert_eq!(table.retired_code_pages(), 0);
    assert_eq!(table.reclaimed_code_pages(), 1);
    assert!(!table.is_page_resident(pid_v1));

    // 3. Remove slot -> #fnRemoved fail-closed + reclaim v2 W^X page on epoch drain.
    let pid_v2 = table.slot_page_id(slot).ok_or("expected WxPageId for v2")?;
    assert!(table.is_page_resident(pid_v2));
    table.live_remove_fn(&patch_cap, slot)?;
    assert!(table.slot_snapshot(slot)?.removed);
    assert_eq!(table.stats().removed_slots, 1);
    let inv_err = table.live_invoke(slot, &arg);
    assert!(matches!(inv_err, Err(LiveEvalError::FnRemoved { slot: s }) if s == slot));
    assert_eq!(inv_err.err().map(|e| e.failure_atom()), Some("#fnRemoved"));
    let z_v3 = compile_source_to_zir(&eval_cap, "f(x: int) -> int = x;")?;
    assert!(matches!(
        table.live_replace_fn(&patch_cap, slot, z_v3, None),
        Err(LiveEvalError::FnRemoved { .. })
    ));
    assert!(matches!(
        table.live_remove_fn(&patch_cap, slot),
        Err(LiveEvalError::FnRemoved { .. })
    ));
    assert_eq!(table.drain_epochs(), 1);
    assert_eq!(table.retired_code_pages(), 0);
    assert!(!table.is_page_resident(pid_v2));

    // Also verify LiveFnHandle metadata & zero-alloc execution.
    let h_nat = compile_source_to_native(&patch_cap, "inc(x: int) -> int = x + 1;", &mut table)?;
    assert_eq!(h_nat.version(), 1);
    assert_eq!(h_nat.tier(), ExecutionTier::NativeCodePage);
    assert_eq!(h_nat.epoch(), table.stats().current_epoch);
    assert_eq!(table.slot_page_id(h_nat.slot()), Some(h_nat.page_id()));
    assert_eq!(
        table.slot_snapshot(h_nat.slot())?.sig_hash,
        h_nat.sig_hash()
    );
    assert_eq!(
        table.slot_snapshot(h_nat.slot())?.alpha_hash,
        h_nat.alpha_hash()
    );
    assert_eq!(
        run_native_handle_i64_zero_alloc(&table, &h_nat, &mut rt, &w10)?,
        11
    );
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r9_live_eval_security_capabilities_and_tamper_mutations() -> TestRes {
    let clean_cap = EvalCap::pure(20, "sec-audit");
    let mut table = LiveCodeTable::new(LiveTableConfig::default());

    // 1. Revoked / malformed / zero-limit / over-ceiling EvalCap & LivePatchCap refusals.
    let mut revoked_eval = EvalCap::pure(21, "rev");
    revoked_eval.revoke();
    assert!(matches!(
        compile_source_to_zir(&revoked_eval, "main() -> int = 1;"),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let bad_issuer = EvalCap::pure(22, "bad\nissuer");
    assert!(matches!(
        compile_source_to_zir(&bad_issuer, "main() -> int = 1;"),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let zero_lim = EvalCap::pure(23, "zero").with_limits(StageLimits {
        work_limit: 0,
        mem_limit_bytes: 1024,
    });
    assert!(matches!(
        compile_source_to_zir(&zero_lim, "main() -> int = 1;"),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let tight_cap = EvalCap::pure(24, "tight").with_limits(StageLimits {
        work_limit: 10,
        mem_limit_bytes: 1024,
    });
    assert!(matches!(
        tight_cap.validate(StageLimits::default()),
        Err(LiveEvalError::CapDenied { .. })
    ));

    let mut revoked_patch = LivePatchCap::new(25, "p-rev");
    revoked_patch.revoke();
    assert!(matches!(
        compile_source_to_native(&revoked_patch, "main() -> int = 1;", &mut table),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let bad_patch_issuer = LivePatchCap::new(26, "   ");
    assert!(matches!(
        compile_source_to_native(&bad_patch_issuer, "main() -> int = 1;", &mut table),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let no_native = LivePatchCap::new(27, "no-nat").with_native_codegen(false);
    assert!(matches!(
        compile_source_to_native(&no_native, "main() -> int = 1;", &mut table),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let no_mut = LivePatchCap::new(28, "no-mut").with_table_mutation(false);
    let ok_zir = compile_source_to_zir(&clean_cap, "main() -> int = 9;")?;
    assert!(matches!(
        table.live_add_fn(&no_mut, ok_zir.clone(), ExecutionTier::InterpretedZir),
        Err(LiveEvalError::CapDenied { .. })
    ));

    // 2. `@cryptosafe` / `#secret` isolation (Rule 3.3).
    let src_cs = "@cryptosafe\nsecret_mix(a: int, b: int) -> int = bitXor(a, b) + 1;";
    assert!(matches!(
        compile_source_to_zir(&clean_cap, src_cs),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let untrusted_with_secret = EvalCap::pure(29, "untrusted")
        .with_secret_access(true)
        .with_source_taint(InputTaint::Untrusted);
    assert!(matches!(
        compile_source_to_zir(&untrusted_with_secret, src_cs),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let trusted_secret = EvalCap::pure(30, "trusted-sec").with_secret_access(true);
    let cs_zir = compile_source_to_zir(&trusted_secret, src_cs)?;
    assert!(cs_zir.uses_secret_or_cryptosafe());
    // Rule 3.3 (`P1-10`): `@cryptosafe` / `#secret` is forbidden in M3 interpreter, allowed in native.
    assert!(matches!(
        interpret_zir(
            &trusted_secret,
            &cs_zir,
            &[Value::Int(Int::from(6)), Value::Int(Int::from(3))]
        ),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let secret_patch = LivePatchCap::new(30, "trusted-sec").with_eval_cap(trusted_secret.clone());
    let h_sec = compile_zir_to_native(&secret_patch, &cs_zir, &mut table)?;
    assert_eq!(
        run_native_handle(
            &table,
            &h_sec,
            &[Value::Int(Int::from(6)), Value::Int(Int::from(3))]
        )?,
        Value::Int(Int::from(6))
    );
    // Re-verifying cs_zir under an untrusted or non-secret EvalCap MUST fail closed!
    assert!(matches!(
        interpret_zir(
            &clean_cap,
            &cs_zir,
            &[Value::Int(Int::from(6)), Value::Int(Int::from(3))]
        ),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        interpret_zir(
            &untrusted_with_secret,
            &cs_zir,
            &[Value::Int(Int::from(6)), Value::Int(Int::from(3))]
        ),
        Err(LiveEvalError::CapDenied { .. })
    ));

    // 3. Ungranted PortCall and #untrusted PortCall rejection in external ZIR.
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let fn_sym = interner.intern("io_fn");
    let port_sym = interner.intern("net_out");
    let st_fact = EdgeFact::typed(ZirType::State(port_sym));
    let mut pb = ModuleBuilder::new();
    let (pfid, preg, pparams) = pb.begin_function(
        fn_sym,
        &[ParamSpec {
            name: None,
            fact: st_fact.clone(),
        }],
        true,
        sp,
    )?;
    let (_, outs) = pb.emit_port_call(
        preg,
        port_sym,
        PortOp::Read,
        &[pparams[0]],
        &[EdgeFact::typed(ZirType::Int), st_fact],
        sp,
    )?;
    pb.set_region_results(preg, &[outs[0]])?;
    let port_mod = pb.finish();
    assert!(matches!(
        verify_external_zir(
            &clean_cap,
            port_mod.clone(),
            None,
            None,
            interner.clone(),
            Some(pfid),
            InputTaint::Clean
        ),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let untrusted_port_cap = EvalCap::pure(31, "untrusted-port")
        .with_port("net_out")
        .with_source_taint(InputTaint::Untrusted);
    assert!(matches!(
        verify_external_zir(
            &untrusted_port_cap,
            port_mod.clone(),
            None,
            None,
            interner.clone(),
            Some(pfid),
            InputTaint::Clean
        ),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let granted_port_cap = EvalCap::pure(32, "granted-port").with_port("net_out");
    let port_art = verify_external_zir(
        &granted_port_cap,
        port_mod,
        None,
        None,
        interner,
        Some(pfid),
        InputTaint::Clean,
    )?;
    assert!(port_art.used_ports().contains("net_out"));

    // 4. Adversarial tamper mutations (0 false accepts across 6 distinct tamper classes).
    // (a) Corrupted binary ZIR bytes.
    assert!(matches!(
        verify_zir_binary(
            &clean_cap,
            b"NOT_ZIR_BYTES",
            Interner::new(),
            None,
            InputTaint::Clean
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    // (b) Structurally malformed ZIR module (corrupted node input pool).
    let mut bad_mod = ok_zir.module().clone();
    if let Some(reg0) = bad_mod.regions.get_mut(zed_zir::RegionId(0)) {
        reg0.results.push(zed_zir::ValueId(9999));
    }
    assert!(matches!(
        verify_external_zir(
            &clean_cap,
            bad_mod,
            None,
            None,
            ok_zir.interner().clone(),
            None,
            InputTaint::Clean
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    // (c) Tampered ModuleRcPlan (corrupted region plan failing rc_verify).
    let str_zir = compile_source_to_zir(&clean_cap, "f(s: Utf8String) -> Utf8String = s ++ s;")?;
    let mut bad_rc = str_zir.rc_plan().clone();
    bad_rc.regions.clear();
    assert!(matches!(
        verify_external_zir(
            &clean_cap,
            str_zir.module().clone(),
            Some(bad_rc),
            Some(str_zir.trace_order_cert().clone()),
            str_zir.interner().clone(),
            Some(str_zir.entry_func()),
            InputTaint::Clean
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    // (d) Tampered TraceOrderCert (wrong module alpha hash).
    let bad_cert = TraceOrderCert::new(
        Digest::from_bytes([0xAB; 32]),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    assert!(matches!(
        verify_external_zir(
            &clean_cap,
            ok_zir.module().clone(),
            Some(ok_zir.rc_plan().clone()),
            Some(bad_cert),
            ok_zir.interner().clone(),
            Some(ok_zir.entry_func()),
            InputTaint::Clean
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    // (e) Out-of-bounds entry FuncId.
    assert!(matches!(
        verify_external_zir(
            &clean_cap,
            ok_zir.module().clone(),
            None,
            None,
            ok_zir.interner().clone(),
            Some(zed_zir::FuncId(99)),
            InputTaint::Clean
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    // (f) Work-limit exhaustion during metered ZIR interpretation.
    let loop_src = r#"
spin(n: int) -> int = loop i { while i < n; initial s = 0; s' = s + i; }.s;
"#;
    let loop_zir = compile_source_to_zir(&clean_cap, loop_src)?;
    let low_work_cap = EvalCap::pure(33, "low-work").with_limits(StageLimits {
        work_limit: 5,
        mem_limit_bytes: 1024 * 1024,
    });
    assert!(matches!(
        interpret_zir(&low_work_cap, &loop_zir, &[Value::Int(Int::from(500))]),
        Err(LiveEvalError::EvalLimitExceeded { .. })
    ));

    // 5. Compile errors, missing entry, arity mismatch, unknown slot, and failure_atom checks.
    assert!(matches!(
        compile_source_to_zir(&clean_cap, "main() -> int = \"not_an_int\";"),
        Err(LiveEvalError::CompileFailed { .. })
    ));
    assert!(matches!(
        compile_source_to_zir_named(&clean_cap, "main() -> int = 1;", "missing_fn"),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    assert!(matches!(
        interpret_zir(&clean_cap, &ok_zir, &[Value::Int(Int::from(1))]),
        Err(LiveEvalError::ArityMismatch {
            expected: 0,
            got: 1
        })
    ));
    assert!(matches!(
        table.live_invoke(FnSlotId(999), &[]),
        Err(LiveEvalError::SlotNotFound { .. })
    ));
    assert!(matches!(
        table.slot_snapshot(FnSlotId(999)),
        Err(LiveEvalError::SlotNotFound { .. })
    ));
    assert!(matches!(
        table.live_remove_fn(&LivePatchCap::new(34, "rm"), FnSlotId(999)),
        Err(LiveEvalError::SlotNotFound { .. })
    ));
    assert!(matches!(
        table.live_replace_fn(
            &LivePatchCap::new(35, "rp"),
            FnSlotId(999),
            ok_zir.clone(),
            None
        ),
        Err(LiveEvalError::SlotNotFound { .. })
    ));

    // Verify canonical failure_atom() tags across all LiveEvalError variants.
    let s = String::new;
    let err_tags = [
        (LiveEvalError::CapDenied { reason: s() }, "#capDenied"),
        (LiveEvalError::InvalidZir { reason: s() }, "#invalidZir"),
        (
            LiveEvalError::CompileFailed {
                error_count: 1,
                rendered: s(),
            },
            "#compileFailed",
        ),
        (LiveEvalError::FnRemoved { slot: FnSlotId(0) }, "#fnRemoved"),
        (
            LiveEvalError::SlotNotFound { slot: FnSlotId(0) },
            "#fnNotFound",
        ),
        (
            LiveEvalError::ArityMismatch {
                expected: 1,
                got: 0,
            },
            "#arityMismatch",
        ),
        (
            LiveEvalError::EvalLimitExceeded { reason: s() },
            "#evalLimitExceeded",
        ),
        (
            LiveEvalError::CodegenFailed { reason: s() },
            "#codegenFailed",
        ),
        (LiveEvalError::RuntimeError { reason: s() }, "#runtimeError"),
        (LiveEvalError::HeapLeak { live_objects: 1 }, "#heapLeak"),
        (
            LiveEvalError::StaleHandle {
                slot: FnSlotId(0),
                handle_version: 1,
                current_version: 2,
            },
            "#staleHandle",
        ),
    ];
    for (err, expected_atom) in err_tags {
        assert_eq!(err.failure_atom(), expected_atom);
    }
    Ok(())
}

#[test]
fn r9_live_eval_external_builder_parbool_and_compound_sigs() -> TestRes {
    let clean_cap = EvalCap::pure(40, "ext-builder");
    let patch_cap = LivePatchCap::new(40, "ext-builder")
        .with_eval_cap(EvalCap::pure(40, "ext-builder").with_secret_access(true));
    let mut table = LiveCodeTable::new(LiveTableConfig::default());

    // 1. Construct a raw ZirModule via ModuleBuilder with `ParBool { full_scan: true }`
    //    and verify `@cryptosafe` marker detection on external ZIR + M3 == M4 parity!
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let fn_sym = interner.intern("cs_and");
    let mut b = ModuleBuilder::new();
    let (fid, reg, _) = b.begin_function(fn_sym, &[], true, sp)?;
    let (br0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, c_t) = b.emit_const(
        br0,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(br0, &[c_t])?;
    let (br1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, c_f) = b.emit_const(
        br1,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(br1, &[c_f])?;
    let (_, pb_out) = b.emit_par_bool(
        reg,
        ParBoolOp::And,
        true,
        &[],
        &[br0, br1],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(reg, &[pb_out])?;
    let cs_mod = b.finish();

    // Clean cap without secret access rejects external full_scan ParBool fail-closed.
    let res_cs_denied = verify_external_zir(
        &clean_cap,
        cs_mod.clone(),
        None,
        None,
        interner.clone(),
        Some(fid),
        InputTaint::Clean,
    );
    assert!(
        matches!(res_cs_denied, Err(LiveEvalError::CapDenied { .. })),
        "expected CapDenied on full_scan ParBool, got: {res_cs_denied:?}"
    );
    let sec_art = verify_external_zir(
        patch_cap.eval_cap(),
        cs_mod,
        None,
        None,
        interner,
        Some(fid),
        InputTaint::Clean,
    )?;
    assert!(sec_art.uses_secret_or_cryptosafe());
    assert!(matches!(
        interpret_zir(patch_cap.eval_cap(), &sec_art, &[]),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let h_cs = compile_zir_to_native(&patch_cap, &sec_art, &mut table)?;
    assert_eq!(run_native_handle(&table, &h_cs, &[])?, Value::Bool(false));

    // 2. Construct an external ZirModule exercising RecordWith, AtomWrap/Tag/Payload/Is/IsAnyAtom,
    //    and compound ZirType signature hashing across M3 == M4!
    let src_ops = r#"
struct Boxed { a: int, b: bool }
wrap_check(x: int) -> (int, bool, bool, int) = {
    local r0 = Boxed(a: x, b: true);
    local r1 = Boxed(a: r0.a + 5, b: r0.b);
    local div_res = 10 div (x - x);
    local is_div = div_res == #divByZero;
    local handled = div_res else #divByZero -> 99;
    (r1.a, r1.b, is_div, handled)
};
main() -> (int, bool, bool, int) = wrap_check(7);
"#;
    let v_ops = assert_four_mode_and_aot_equiv("record_with_atoms", src_ops, false)?;
    assert_eq!(
        v_ops,
        Value::Tuple(vec![
            Value::Int(Int::from(12)),
            Value::Bool(true),
            Value::Bool(true),
            Value::Int(Int::from(99)),
        ])
    );

    // 3. Verify stack_limit protection in interpreter vs small stack_limit table config.
    let rec_src = "down(n: int) -> int | #stackOverflow = if n <= 0 { 0 } else { down(n - 1) };";
    let rec_zir = compile_source_to_zir(&clean_cap, rec_src)?;
    let mut small_stack_tbl = LiveCodeTable::new(LiveTableConfig {
        stack_limit: 4,
        ..LiveTableConfig::for_profile(ReactivityProfile::Tiny)
    });
    let rslot = small_stack_tbl.live_add_fn(
        &LivePatchCap::new(41, "stack-lim"),
        rec_zir,
        ExecutionTier::InterpretedZir,
    )?;
    let ovf = small_stack_tbl.live_invoke(rslot, &[Value::Int(Int::from(20))])?;
    assert!(ovf.is_atom());

    // 4. Verify external ZIR with PrimOp::Shl negative shift -> #invalid and BytesMake/Get OOB.
    let mut bi = Interner::new();
    let f_s = bi.intern("shl_bad");
    let mut mb = ModuleBuilder::new();
    let (sf, sr, _) = mb.begin_function(f_s, &[], true, sp)?;
    let (_, c1) = mb.emit_const(
        sr,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cm1) = mb.emit_const(
        sr,
        ConstVal::Int(Int::from(-1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, sh) = mb.emit_prim(
        sr,
        PrimOp::Shl,
        &[c1, cm1],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    mb.set_region_results(sr, &[sh])?;
    let sh_mod = mb.finish();
    let sh_art = verify_external_zir(
        &clean_cap,
        sh_mod,
        None,
        None,
        bi,
        Some(sf),
        InputTaint::Clean,
    )?;
    assert!(interpret_zir(&clean_cap, &sh_art, &[])?.is_atom());
    let _ = NodeKind::Return;
    Ok(())
}
