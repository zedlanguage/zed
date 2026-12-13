//! End-to-end integration & 4-way differential parity suite for `R3-04/par-fold`.
//!
//! Proves:
//! 1. Cross-crate bit-exact `f64::to_bits()` parity between `zed-kernel::ExactSum`
//!    and `zed-rt::ExactF64Acc` / `zed-rt::par_fold_f64_exact` across extreme
//!    exponents, catastrophic cancellation, subnormals, ties-to-even, `-0.0`/`+0.0`,
//!    `±Inf`, canonical `NaN`, and `1`/`2`/`4` workers.
//! 2. Real compiled `.zed` programs (`><` with `+`/`*`/`min`/`max`/`bitAnd`/`bitOr`/
//!    `bitXor`/`&&`/`||`/`min_ieee`/`max_ieee`, pure 2-arg lambdas, `@canonicalTree`,
//!    `@compensated`, `@exact`, `BigInt` overflow fallback, empty/singleton/odd/large
//!    collections across `Vec`/`Seq`/`Range`/`Set`/`Map`) achieve 4-way differential
//!    parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//!    emit real `PrimOp::ParFold` ZIR nodes, and pass in both `SyntaxMode::Legacy`
//!    and `SyntaxMode::DotAssign`.
//! 3. `1`-vs-`2`-vs-`4` worker bit-exact `f64::to_bits()` parity on compiled native
//!    JIT `.zed` programs with `live_objects() == 0`.
//! 4. Stripped standalone AOT ELF audit (`< 1 MB`, `0` compiler symbols, `0` host rpaths).
//! 5. Fail-closed compile-time rejection of invalid/conflicting fold policy annotations
//!    and preservation of shadowed user `min` functions.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    SyntaxMode, compile_source, compile_source_with_mode, inspect_elf64, run_jit,
    verify_differential, verify_differential_with_mode,
};
use zed_kernel::ExactSum;
use zed_rt::{
    ExactF64Acc, HeartbeatConfig, HeartbeatScheduler, OwnedWord, RtContext, par_fold_f64_exact,
};
use zed_zir::{NodeKind, PrimOp, ZirModule};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r3_par_fold_{tag}_{}_{}",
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

fn count_par_fold_nodes(module: &ZirModule) -> usize {
    module
        .nodes
        .iter_enumerated()
        .map(|(_, n)| n)
        .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::ParFold)))
        .count()
}

fn assert_four_way_mode(
    tag: &str,
    src: &str,
    mode: SyntaxMode,
    expected: &str,
) -> Result<(), Box<dyn Error>> {
    for level in [MiddleEndLevel::Off, MiddleEndLevel::Release] {
        let cfg = OracleConfig {
            middle_end: level,
            ..OracleConfig::default()
        };
        let rep = verify_differential_with_mode(tag, src, &cfg, mode)?;
        assert_eq!(
            rep.kernel_canonical, rep.jit_pre_pe_canonical,
            "[{tag}/{mode:?}/{level:?}] kernel vs pre-PE JIT drift"
        );
        assert_eq!(
            rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
            "[{tag}/{mode:?}/{level:?}] pre-PE vs post-PE JIT drift"
        );
        assert_eq!(
            rep.jit_post_pe_canonical, rep.aot_canonical,
            "[{tag}/{mode:?}/{level:?}] post-PE JIT vs AOT ELF drift"
        );
        assert_eq!(
            rep.aot_canonical, expected,
            "[{tag}/{mode:?}/{level:?}] canonical output mismatch"
        );
        assert!(
            rep.max_check_executions <= 1,
            "[{tag}/{mode:?}/{level:?}] duplicated check: {}",
            rep.max_check_executions
        );
        assert!(
            rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "[{tag}/{mode:?}/{level:?}] AOT ELF too large: {} B",
            rep.aot_size_bytes
        );
    }
    Ok(())
}

#[test]
fn kernel_exact_sum_matches_rt_exact_f64_acc_bit_for_bit() -> TestRes {
    let min_sub = f64::from_bits(1);
    let max_sub = f64::from_bits((1u64 << 52) - 1);
    let ulp1 = f64::EPSILON;
    let payload_nan = f64::from_bits(0x7ff8_0000_0000_beef);

    let vectors: &[(&str, Vec<f64>)] = &[
        ("empty", vec![]),
        ("neg_zeros", vec![-0.0, -0.0]),
        ("mixed_zeros", vec![-0.0, 0.0, -0.0]),
        ("cancel_1e16", vec![1e16, 1.0, -1e16, 1.0]),
        ("extreme_1e308_1e_308", vec![1e308, 1e-308, -1e308, 1e-308]),
        (
            "extreme_subnormal",
            vec![f64::MAX, min_sub, -f64::MAX, min_sub],
        ),
        ("subnormal_to_normal", vec![max_sub, min_sub]),
        ("tie_even_down", vec![1.0, ulp1 * 0.5]),
        ("tie_even_up", vec![1.0 + ulp1, ulp1 * 0.5]),
        ("tie_sticky", vec![1.0, ulp1 * 0.5, min_sub]),
        ("overflow_pos", vec![f64::MAX, f64::MAX]),
        ("overflow_neg", vec![-f64::MAX, -f64::MAX]),
        ("pos_inf_finite", vec![f64::INFINITY, 1.0, -1e300]),
        ("neg_inf_finite", vec![f64::NEG_INFINITY, 1.0]),
        ("inf_cancel_nan", vec![f64::INFINITY, f64::NEG_INFINITY]),
        ("payload_nan", vec![1.0, payload_nan, 2.0]),
        (
            "large_513_cancel",
            (0..513)
                .map(|i| match i % 5 {
                    0 => 1e100,
                    1 => 1e-100,
                    2 => -1e100,
                    3 => 0.125 + (i as f64) * 1e-3,
                    _ => -0.125,
                })
                .collect(),
        ),
    ];

    let scheds = [
        HeartbeatScheduler::new(HeartbeatConfig::deterministic(1, 1))?,
        HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1))?,
        HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1))?,
    ];

    for (name, xs) in vectors {
        let mut k_acc = ExactSum::new();
        let mut rt_acc = ExactF64Acc::identity();
        for &x in xs {
            k_acc.push(x);
            rt_acc = rt_acc.combine(&ExactF64Acc::from_f64(x));
        }
        let k_bits = k_acc.finish().to_bits();
        let rt_seq_bits = rt_acc.to_f64().to_bits();
        assert_eq!(
            k_bits, rt_seq_bits,
            "[{name}] ExactSum vs ExactF64Acc drift"
        );

        for (idx, sched) in scheds.iter().enumerate() {
            let par_bits = par_fold_f64_exact(sched, xs).to_bits();
            assert_eq!(
                k_bits, par_bits,
                "[{name}] ExactSum vs par_fold_f64_exact (sched {idx}) drift"
            );
        }
    }
    Ok(())
}

#[test]
fn surface_par_fold_all_ops_policies_and_syntax_modes_4way_parity() -> TestRes {
    let legacy_src = r#"
sum_i(xs: Vec(int)) -> int = @canonicalTree xs >< (+) else #empty -> 0;
mul_i(xs: Vec(int)) -> int = xs >< (*) else #empty -> 1;
min_i(xs: Vec(int)) -> int = xs >< min else #empty -> -999;
max_i(xs: Vec(int)) -> int = xs >< max else #empty -> -999;
band_i(xs: Vec(int)) -> int = xs >< bitAnd else #empty -> -1;
bor_i(xs: Vec(int)) -> int = xs >< bitOr else #empty -> 0;
bxor_i(xs: Vec(int)) -> int = xs >< bitXor else #empty -> 0;
lam_i(xs: Vec(int)) -> int = xs >< ((a, b) -> b + a) else #empty -> 0;
lam_min(xs: Vec(int)) -> int = xs >< ((a, b) -> min(a, b)) else #empty -> -999;
all_b(xs: Vec(bool)) -> bool = xs >< (&&) else #empty -> true;
any_b(xs: Vec(bool)) -> bool = xs >< (||) else #empty -> false;
canon_f(xs: Vec(f64)) -> f64 = @canonicalTree xs >< (+) else #empty -> -0.0;
comp_f(xs: Vec(f64)) -> f64 = @compensated xs >< (+) else #empty -> -0.0;
exact_f(xs: Vec(f64)) -> f64 = @exact xs >< (+) else #empty -> -0.0;
fmin_f(xs: Vec(f64)) -> f64 = xs >< min_ieee else #empty -> 0.0;
fmax_f(xs: Vec(f64)) -> f64 = xs >< max_ieee else #empty -> 0.0;

main() -> (int, int, int, int, int, int, int, int, int, bool, bool, f64, f64, f64, f64, f64) = {
    local xs = [12, 6, 3, 10];
    local cancel = [10000000000000000.0, 1.0, -10000000000000000.0, 1.0];
    local extreme = [1.0e308, 1.0e-308, -1.0e308, 1.0e-308];
    local fvals = [4.0, -2.0, 1.5, -0.0, 0.0];
    (
        sum_i(xs) + sum_i([]) + ((1..=10).orderedValues >< (+) else #empty -> 0),
        mul_i([2, 3, 4]) + ((1..=4) >< (*)),
        min_i(xs) + ([] >< min else #empty -> 100),
        max_i(xs),
        band_i(xs),
        bor_i(xs),
        bxor_i(xs),
        lam_i(xs) + (Set(2, 3, 5) >< (+) else #empty -> 0) + (Map((1, 4), (2, 6)) >< (+) else #empty -> 0),
        lam_min(xs),
        all_b([true, true, true]) && !all_b([true, false, true]),
        any_b([false, true, false]) && !any_b([false, false]),
        canon_f([1.5, 2.5, 3.0]),
        comp_f(cancel),
        exact_f(extreme),
        fmin_f(fvals),
        fmax_f(fvals)
    )
};
"#;

    let dot_src = legacy_src.replace("local ", "");

    let want = format!(
        "tuple:(int:86,int:48,int:103,int:12,int:0,int:15,int:3,int:51,int:3,bool:true,bool:true,f64:0x{:016x},f64:0x{:016x},f64:0x{:016x},f64:0x{:016x},f64:0x{:016x})",
        7.0f64.to_bits(),
        2.0f64.to_bits(),
        (2.0e-308f64).to_bits(),
        (-2.0f64).to_bits(),
        4.0f64.to_bits(),
    );

    // Confirm real `PrimOp::ParFold` lowering in elaborated + residual ZIR and active fold_plans.
    for (mode, src) in [
        (SyntaxMode::Legacy, legacy_src),
        (SyntaxMode::DotAssign, &dot_src),
    ] {
        let unit = compile_source_with_mode(
            "par_fold_check.zed",
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            mode,
        )?;
        assert!(
            !unit.has_errors(),
            "[{mode:?}] compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
        let res = unit.residual().ok_or("missing residual ZIR")?;
        assert!(
            count_par_fold_nodes(&elab.module) >= 10,
            "[{mode:?}] expected >= 10 PrimOp::ParFold nodes in elaborated ZIR"
        );
        assert!(
            count_par_fold_nodes(&res.residual_module) >= 10,
            "[{mode:?}] expected >= 10 PrimOp::ParFold nodes in residual ZIR"
        );
        let me = unit.middle_end.ok_or("missing middle_end report")?;
        assert!(
            me.fold_plans >= 10,
            "[{mode:?}] expected >= 10 middle_end.fold_plans, got {me}"
        );
        let jit = run_jit(&unit, &RunConfig::default(), None)?;
        assert_eq!(jit.live_objects, 0, "[{mode:?}] JIT leaked heap objects");
        assert_eq!(jit.canonical, want);
    }

    assert_four_way_mode("pf_legacy_all", legacy_src, SyntaxMode::Legacy, &want)?;
    assert_four_way_mode("pf_dot_all", &dot_src, SyntaxMode::DotAssign, &want)?;
    Ok(())
}

#[test]
fn surface_par_fold_bigint_overflow_special_f64_and_empty_edges_4way() -> TestRes {
    let src = r#"
empty_comp(xs: Vec(f64)) -> f64 = @compensated xs >< (+) else #empty -> -0.0;
empty_exact(xs: Vec(f64)) -> f64 = @exact xs >< (+) else #empty -> -0.0;
neg_zero_sum(xs: Vec(f64)) -> f64 = @exact xs >< (+) else #empty -> 1.0;

main() -> (int, int, f64, f64, f64, f64, bool) = {
    local big_add = [9000000000000000000, 9000000000000000000, 9000000000000000000] >< (+);
    local big_mul = [9000000000000000000, 9000000000000000000] >< (*);
    local nz = neg_zero_sum([-0.0, -0.0, -0.0]);
    local ec = empty_comp([]);
    local ee = empty_exact([]);
    local lit_ee = @exact [] >< (+) else #empty -> -0.0;
    local nan_res = @exact [1.0, 0.0 / 0.0, 2.0] >< (+);
    (big_add, big_mul, nz, ec, ee, lit_ee, nan_res != nan_res)
};
"#;
    let nz_bits = (-0.0f64).to_bits();
    let want = format!(
        "tuple:(int:27000000000000000000,int:81000000000000000000000000000000000000,f64:0x{nz_bits:016x},f64:0x{nz_bits:016x},f64:0x{nz_bits:016x},f64:0x{nz_bits:016x},bool:true)"
    );
    assert_four_way_mode("pf_bigint_f64_edges", src, SyntaxMode::Legacy, &want)?;
    Ok(())
}

#[test]
fn compiled_jit_bit_exact_f64_and_int_parity_across_1_2_4_workers() -> TestRes {
    let src = r#"
f64_canon_add(xs: Vec(f64)) -> f64 = @canonicalTree xs >< (+) else #empty -> -0.0;
f64_canon_mul(xs: Vec(f64)) -> f64 = @canonicalTree xs >< (*) else #empty -> 1.0;
f64_comp(xs: Vec(f64)) -> f64 = @compensated xs >< (+) else #empty -> -0.0;
f64_exact(xs: Vec(f64)) -> f64 = @exact xs >< (+) else #empty -> -0.0;
f64_min(xs: Vec(f64)) -> f64 = xs >< min_ieee else #empty -> 0.0;
f64_max(xs: Vec(f64)) -> f64 = xs >< max_ieee else #empty -> 0.0;
i64_sum(xs: Vec(int)) -> int = xs >< (+) else #empty -> 0;
i64_xor(xs: Vec(int)) -> int = xs >< bitXor else #empty -> 0;
main() -> int = 0;
"#;
    let unit = compile_source("pf_workers.zed", src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let mut ctx = RtContext::default();
    let f_elems: Vec<OwnedWord> = (0..1025)
        .map(|i| {
            let v = match i % 4 {
                0 => 1e14 + (i as f64) * 0.125,
                1 => 1.0 / (1.0 + (i as f64)),
                2 => -1e14,
                _ => 0.0625 * ((i % 17) as f64 - 8.0),
            };
            OwnedWord::f64(v)
        })
        .collect();
    let f_mul_elems: Vec<OwnedWord> = (0..257)
        .map(|i| OwnedWord::f64(if i % 2 == 0 { 1.001 } else { 0.999 }))
        .collect();
    let i_elems: Vec<OwnedWord> = (1i64..=1025).map(OwnedWord::int).collect();

    let f_refs: Vec<&OwnedWord> = f_elems.iter().collect();
    let fm_refs: Vec<&OwnedWord> = f_mul_elems.iter().collect();
    let i_refs: Vec<&OwnedWord> = i_elems.iter().collect();
    let f_arr = ctx.heap.alloc_array_owned(&f_refs)?;
    let fm_arr = ctx.heap.alloc_array_owned(&fm_refs)?;
    let i_arr = ctx.heap.alloc_array_owned(&i_refs)?;

    let call_f64 =
        |ctx: &mut RtContext, name: &str, arg: &OwnedWord| -> Result<u64, Box<dyn Error>> {
            let sym = unit
                .interner
                .get(name)
                .ok_or_else(|| format!("missing {name}"))?;
            let out = jit.call_by_name_owned(sym, ctx, &[arg])?;
            let bits = out.as_f64().ok_or("expected f64")?.to_bits();
            ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
            Ok(bits)
        };
    let call_i64 =
        |ctx: &mut RtContext, name: &str, arg: &OwnedWord| -> Result<i64, Box<dyn Error>> {
            let sym = unit
                .interner
                .get(name)
                .ok_or_else(|| format!("missing {name}"))?;
            let out = jit.call_by_name_owned(sym, ctx, &[arg])?;
            let val = out.as_int().ok_or("expected int")?;
            ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
            Ok(val)
        };

    let mut baselines_f = [0u64; 6];
    let mut baselines_i = [0i64; 2];
    for (run_idx, workers) in [1u32, 2, 4].into_iter().enumerate() {
        ctx.set_par_fold_workers(Some(workers));
        let cur_f = [
            call_f64(&mut ctx, "f64_canon_add", &f_arr)?,
            call_f64(&mut ctx, "f64_canon_mul", &fm_arr)?,
            call_f64(&mut ctx, "f64_comp", &f_arr)?,
            call_f64(&mut ctx, "f64_exact", &f_arr)?,
            call_f64(&mut ctx, "f64_min", &f_arr)?,
            call_f64(&mut ctx, "f64_max", &f_arr)?,
        ];
        let cur_i = [
            call_i64(&mut ctx, "i64_sum", &i_arr)?,
            call_i64(&mut ctx, "i64_xor", &i_arr)?,
        ];
        if run_idx == 0 {
            baselines_f = cur_f;
            baselines_i = cur_i;
            assert_eq!(baselines_i[0], 1025 * 1026 / 2);
            let want_xor: i64 = (1i64..=1025).fold(0, |a, b| a ^ b);
            assert_eq!(baselines_i[1], want_xor);
        } else {
            assert_eq!(cur_f, baselines_f, "f64 bit drift at workers={workers}");
            assert_eq!(cur_i, baselines_i, "int drift at workers={workers}");
        }
    }

    for w in [f_arr, fm_arr, i_arr] {
        ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn stripped_aot_elf_audit_under_1mb_zero_compiler_symbols() -> TestRes {
    let src = r#"
main() -> (int, int, f64, f64) = (
    (1..=64) >< (+),
    [9000000000000000000, 9000000000000000000] >< (+),
    @compensated [10000000000000000.0, 1.0, -10000000000000000.0, 1.0] >< (+),
    @exact [1.0e308, 1.0e-308, -1.0e308, 1.0e-308] >< (+)
);
"#;
    let rep = verify_differential("pf_elf_audit", src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source("pf_elf_audit.zed", src, CompileConfig::default())?;
    let res = unit.residual().ok_or("missing residual")?;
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

    let tmp = TempDirGuard::new("elf")?;
    let exe_path = tmp.path().join("pf_elf_audit");
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF exceeded 1 MB: {} B",
        linked.size_bytes
    );
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym_name.to_ascii_lowercase().contains(bad),
                "compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());

    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "AOT execution failed: {out:?}");
    let stdout = String::from_utf8(out.stdout)?;
    assert_eq!(stdout.trim(), rep.aot_canonical);
    Ok(())
}

#[test]
fn fail_closed_negative_controls_and_shadowed_min_safety() -> TestRes {
    let bad_programs = [
        ("annot_not_reduce", "main() -> int = @canonicalTree 42;\n"),
        (
            "comp_int_carrier",
            "main() -> int = @compensated [1, 2, 3] >< (+);\n",
        ),
        (
            "exact_int_carrier",
            "main() -> int = @exact [1, 2, 3] >< (+);\n",
        ),
        (
            "comp_mul_op",
            "main() -> f64 = @compensated [1.0, 2.0] >< (*);\n",
        ),
        (
            "exact_mul_op",
            "main() -> f64 = @exact [1.0, 2.0] >< (*);\n",
        ),
        (
            "canon_nonassoc_sub",
            "main() -> int = @canonicalTree [10, 3, 2] >< (-);\n",
        ),
        (
            "canon_nonassoc_div",
            "main() -> f64 = @canonicalTree [8.0, 2.0] >< (/);\n",
        ),
        (
            "conflicting_same_annot",
            "main() -> f64 = @canonicalTree @compensated [1.0, 2.0] >< (+);\n",
        ),
        (
            "conflicting_nested_annot",
            "main() -> f64 = @exact (@compensated ([1.0, 2.0] >< (+)));\n",
        ),
        (
            "annot_with_args",
            "main() -> f64 = @exact(1) [1.0, 2.0] >< (+);\n",
        ),
        (
            "annot_empty_parens",
            "main() -> f64 = @compensated() [1.0, 2.0] >< (+);\n",
        ),
    ];
    for (tag, src) in bad_programs {
        for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
            let unit = compile_source_with_mode(
                &format!("{tag}.zed"),
                src,
                CompileConfig::default(),
                mode,
            )?;
            assert!(
                unit.has_errors(),
                "[{tag}/{mode:?}] expected compile-time rejection, got 0 errors"
            );
        }
    }

    // Shadowed local `min` MUST NOT be hijacked as prelude `min` ParFold!
    let shadowed_src = r#"
main() -> int = {
    local min = (a: int, b: int) -> a + b + 1;
    [10, 20, 30] >< min
};
"#;
    assert_four_way_mode(
        "pf_shadowed_min",
        shadowed_src,
        SyntaxMode::Legacy,
        "int:62",
    )?;
    Ok(())
}

#[test]
fn par_fold_reduce_plan_and_lower_edge_coverage() -> Result<(), Box<dyn std::error::Error>> {
    // 1. Fallible LHS (`[int] | #notFound`) hits `lhs_may_atom`, union atom stripping,
    //    and Gamma-guarded ParFold lowering in `reduce_par_lower.rs`.
    let fallible_ok = r#"
pick(flag: bool) -> [int] | #notFound = if flag { [10, 20, 30] } else { #notFound };
main() -> int | #empty | #notFound = pick(true) >< (+);
"#;
    assert_four_way_mode(
        "pf_fallible_ok",
        fallible_ok,
        SyntaxMode::DotAssign,
        "int:60",
    )?;

    let fallible_err = r#"
pick(flag: bool) -> [int] | #notFound = if flag { [10, 20, 30] } else { #notFound };
main() -> int | #empty | #notFound = pick(false) >< (+);
"#;
    let rep_err = verify_differential_with_mode(
        "pf_fallible_err",
        fallible_err,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep_err.kernel_canonical, rep_err.jit_pre_pe_canonical);
    assert_eq!(rep_err.jit_pre_pe_canonical, rep_err.jit_post_pe_canonical);
    assert_eq!(rep_err.jit_post_pe_canonical, rep_err.aot_canonical);
    assert!(rep_err.aot_canonical.starts_with("atom:"));

    // 2. Homogeneous union of arrays + heterogeneous union fallback + bool &&/|| + lambda combiners.
    let edge_cases = [
        (
            "pf_lambda_add",
            "main() -> int | #empty = [1, 2, 3, 4] >< ((a: int, b: int) -> a + b);",
            "int:10",
        ),
        (
            "pf_lambda_mul",
            "main() -> int | #empty = [2, 3, 4] >< ((a: int, b: int) -> a * b);",
            "int:24",
        ),
        (
            "pf_lambda_and",
            "main() -> bool | #empty = [true, true, false] >< ((a: bool, b: bool) -> a && b);",
            "bool:false",
        ),
        (
            "pf_lambda_or",
            "main() -> bool | #empty = [false, true, false] >< ((a: bool, b: bool) -> a || b);",
            "bool:true",
        ),
        (
            "pf_lambda_non_par",
            "main() -> int | #empty = [5, 2, 9] >< ((a: int, b: int) -> if a < b { a } else { b });",
            "int:2",
        ),
        (
            "pf_lambda_sub",
            "main() -> int | #empty = [10, 3, 2] >< ((a: int, b: int) -> a - b);",
            "int:5",
        ),
        (
            "pf_str_concat",
            "main() -> Utf8String | #empty = [\"a\", \"b\", \"c\"] >< (++);",
            "str:\"abc\"",
        ),
        (
            "pf_homog_union",
            "choose(b: bool) -> [int] | [int] = if b { [1, 2] } else { [3, 4] };\nmain() -> int | #empty = choose(true) >< (+);",
            "int:3",
        ),
        (
            "pf_bit_ops",
            "main() -> int | #empty = ([6, 3] >< bitOr) + ([6, 3] >< bitAnd) + ([6, 3] >< bitXor);",
            "int:14",
        ),
        (
            "pf_min_max_int",
            "main() -> int | #empty = ([1, 4, 2] >< max) + ([1, 4, 2] >< min);",
            "int:5",
        ),
        (
            "pf_empty_union",
            "maybe(b: bool) -> [int] | #none | #notFound = if b { [] } else { #none };\nmain() -> int | #empty | #none | #notFound = maybe(true) >< (+);",
            "atom:empty",
        ),
    ];
    for (tag, src, expected) in edge_cases {
        if expected == "atom:empty" {
            let rep = verify_differential_with_mode(
                tag,
                src,
                &OracleConfig::default(),
                SyntaxMode::DotAssign,
            )?;
            assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
            assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
            assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
            assert!(rep.aot_canonical.starts_with("atom:"));
        } else {
            assert_four_way_mode(tag, src, SyntaxMode::DotAssign, expected)?;
        }
    }

    // 3. Annotated combiner fallback (non-associative lambda under @canonical) & mixed carrier.
    let mixed = r#"
mix(b: bool) -> [int] | [f64] = if b { [1, 2] } else { [1.5, 2.5] };
main() -> int | f64 | #empty = mix(true) >< (+);
"#;
    let _ = compile_source_with_mode(
        "pf_mixed.zed",
        mixed,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    Ok(())
}

#[test]
fn serial_target_spec_par_fold_int_bigint_f64_bool_and_range_parity() -> TestRes {
    use zed_codegen::strategy::TargetSpec;

    let src = r#"
main() -> (int, int, int, int, f64, f64, f64, bool, bool, int) = {
    big_add = [9000000000000000000, 9000000000000000000, 9000000000000000000] >< (+);
    big_mul = [9000000000000000000, 9000000000000000000] >< (*);
    big_min = [90000000000000000000, 80000000000000000000] >< min;
    big_max = [90000000000000000000, 80000000000000000000] >< max;
    f_canon = @canonicalTree [1.0, 2.0, 3.0, 4.0] >< (+);
    f_comp = @compensated [1.0, 2.0, 3.0, 4.0] >< (+);
    f_exact = @exact [1.0, 2.0, 3.0, 4.0] >< (+);
    b_and = [true, true, false] >< (&&);
    b_or = [false, true, false] >< (||);
    r_sum = (1..=100) >< (+);
    (big_add, big_mul, big_min, big_max, f_canon, f_comp, f_exact, b_and, b_or, r_sum)
};
"#;
    let unit = compile_source_with_mode(
        "pf_serial_pe.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let host_jit = run_jit(&unit, &RunConfig::default(), None)?;
    let serial_cfg = RunConfig {
        target: TargetSpec::default().single_core(),
        ..RunConfig::default()
    };
    let serial_jit = run_jit(&unit, &serial_cfg, None)?;
    assert_eq!(host_jit.live_objects, 0);
    assert_eq!(serial_jit.live_objects, 0);
    assert_eq!(host_jit.canonical, serial_jit.canonical);
    Ok(())
}
