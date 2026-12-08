//! End-to-end `zed-driver` tests for the pure short-circuit `ParBool` inlining
//! and exhaustive typed-atom `ElseHandle` unboxing refinements: CLIF/repr
//! inspection of hot self-tail-recursive loops against their already-unboxed
//! twins, soundness negative controls (escaping typed atoms, fallible lanes,
//! untracked `#stackOverflow` taint), and 4-way differential parity
//! (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    EmitKind, InspectConfig, OptLevel, ValRepr, analyze_module_opts, inspect_function_codegen,
};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source, verify_differential,
};
use zed_zir::NodeKind;

type TestRes = Result<(), Box<dyn Error>>;

const PAR: &str = r#"
scan_par(pos: int[0..=1000000], end_pos: int[0..=1000000], acc: int[0..=255]) -> int[0..=255] =
    if pos >= end_pos { acc } else {
        local np = if pos < 1000000 then pos + 1 else 1000000;
        local hit = (pos > 3 &&& pos < 100) ||| pos == 7;
        scan_par(np, end_pos, if hit then (acc + 1) mod 256 else acc)
    };

main() -> int = scan_par(0, 300, 0);
"#;

const PAR_TWIN: &str = r#"
scan_par(pos: int[0..=1000000], end_pos: int[0..=1000000], acc: int[0..=255]) -> int[0..=255] =
    if pos >= end_pos { acc } else {
        local np = if pos < 1000000 then pos + 1 else 1000000;
        local hit = (pos > 3 && pos < 100) || pos == 7;
        scan_par(np, end_pos, if hit then (acc + 1) mod 256 else acc)
    };

main() -> int = scan_par(0, 300, 0);
"#;

const TYPED: &str = r#"
get_at(xs: [int[0..=255]], i: int[0..=1000000]) -> int[0..=255] | #outOfBounds = xs[i];

scan_typed(xs: [int[0..=255]], pos: int[0..=1000000], end_pos: int[0..=1000000], acc: int[0..=255]) -> int[0..=255] =
    if pos >= end_pos { acc } else {
        local b = get_at(xs, pos) else #outOfBounds -> 32;
        local np = if pos < 1000000 then pos + 1 else 1000000;
        scan_typed(xs, np, end_pos, (acc + b) mod 256)
    };

main() -> int = scan_typed([1, 2, 3], 0, 5, 0);
"#;

const TYPED_TWIN: &str = r#"
get_at(xs: [int[0..=255]], i: int[0..=1000000]) -> int[0..=255] | #outOfBounds = xs[i];

scan_typed(xs: [int[0..=255]], pos: int[0..=1000000], end_pos: int[0..=1000000], acc: int[0..=255]) -> int[0..=255] =
    if pos >= end_pos { acc } else {
        local b = get_at(xs, pos) else _ -> 32;
        local np = if pos < 1000000 then pos + 1 else 1000000;
        scan_typed(xs, np, end_pos, (acc + b) mod 256)
    };

main() -> int = scan_typed([1, 2, 3], 0, 5, 0);
"#;

const NEG_ELSE: &str = r#"
get_two(xs: [int[0..=255]], i: int[0..=1000000]) -> int[0..=255] | #outOfBounds | #bad =
    if i == 5 then #bad else xs[i];

scan_neg(xs: [int[0..=255]], pos: int[0..=1000000], end_pos: int[0..=1000000], acc: int[0..=255]) -> int[0..=255] | #bad =
    if pos >= end_pos { acc } else {
        local b = get_two(xs, pos) else #outOfBounds -> 32;
        local np = if pos < 1000000 then pos + 1 else 1000000;
        scan_neg(xs, np, end_pos, (acc + b) mod 256)
    };

main() -> int[0..=255] | #bad = scan_neg([1, 2, 3, 4, 5, 6, 7], 0, 7, 0);
"#;

const NEG_PAR: &str = r#"
scan_npar(xs: [int[0..=255]], d: int[0..=3], pos: int[0..=1000000], end_pos: int[0..=1000000], acc: int[0..=255]) -> int[0..=255] =
    if pos >= end_pos { acc } else {
        local np = if pos < 1000000 then pos + 1 else 1000000;
        local hit = (((xs[pos] else _ -> 0) > 3) &&& (pos div d > 0)) else #divByZero -> false;
        scan_npar(xs, d, np, end_pos, if hit then (acc + 1) mod 256 else acc)
    };

main() -> (int, int) = (scan_npar([5, 6, 7], 2, 0, 3, 0), scan_npar([5, 6, 7], 0, 0, 3, 0));
"#;

const COMBINED: &str = r#"
scan_both(xs: [int[0..=255]], pos: int[0..=1000000], end_pos: int[0..=1000000], acc: int[0..=255]) -> int[0..=255] =
    if pos >= end_pos { acc } else {
        local b = xs[pos] else #outOfBounds -> 0;
        local ok1 = (b > 3 && b < 200) || b == 1;
        local ok2 = (pos > 0 &&& pos < 100) ||| b == 2;
        local np = if pos < 1000000 then pos + 1 else 1000000;
        local add = if ok1 &&& ok2 then b else 0;
        scan_both(xs, np, end_pos, (acc + add) mod 256)
    };

main() -> int = scan_both([1, 2, 10, 250, 50], 0, 7, 0);
"#;

const NESTED_ELSE: &str = r#"
unrelated(k: int) -> int | #parseErr = if k == 0 then #parseErr else k;

get_two(xs: [int[0..=255]], i: int[0..=1000000]) -> int[0..=255] | #outOfBounds | #bad =
    if i == 2 then #bad else xs[i];

scan_nested(xs: [int[0..=255]], pos: int[0..=1000000], end_pos: int[0..=1000000], acc: int[0..=255]) -> int[0..=255] =
    if pos >= end_pos { acc } else {
        local b = (get_two(xs, pos) else #outOfBounds -> 32) else #bad -> 64;
        local np = if pos < 1000000 then pos + 1 else 1000000;
        scan_nested(xs, np, end_pos, (acc + b) mod 256)
    };

main() -> int = scan_nested([1, 2, 3, 4], 0, 6, 0);
"#;

const UNTRACKED: &str = r#"
build(n: int) -> [int[0..=255]] =
    if n <= 0 { [] } else { build(n - 1) ++ [7] };

scan_u(xs: [int[0..=255]], pos: int[0..=1000000], end_pos: int[0..=1000000], acc: int[0..=255]) -> int[0..=255] =
    if pos >= end_pos { acc } else {
        local b = xs[pos] else #outOfBounds -> 0;
        local np = if pos < 1000000 then pos + 1 else 1000000;
        scan_u(xs, np, end_pos, (acc + b) mod 256)
    };

main() -> int = scan_u(build(5), 0, 5, 0);
"#;

/// Lowered-code summary of one function: `(call count, code bytes, unboxed scalars)`.
type FnSummary = (usize, usize, usize);

/// Node-kind filter applied to [`output_reprs`].
#[derive(Clone, Copy)]
enum Probe {
    /// Default-free `ElseHandle` outputs.
    ArmOnlyElse,
    /// Temporal (`full_scan == false`) `ParBool` outputs.
    TemporalParBool,
}

fn summarize(src: &str, fname: &str) -> Result<FnSummary, Box<dyn Error>> {
    let mut unit = compile_source("perf.zed", src, CompileConfig::default())?;
    if unit.has_errors() {
        return Err(unit
            .render_diagnostics(zed_driver::DiagFormat::Plain)
            .into());
    }
    let sym = unit.interner.intern(fname);
    let res = unit.residual().ok_or("missing residual")?;
    let cfg = InspectConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        emit: EmitKind::Clif,
    };
    let info = inspect_function_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        Some(&unit.interner),
        sym,
        cfg,
    )?;
    let calls = info.clif.lines().filter(|l| l.contains(" call ")).count();
    Ok((calls, info.code_bytes, info.opt_stats.unboxed_scalars))
}

/// Returns the residual-module representation of every output matching `probe`.
fn output_reprs(src: &str, probe: Probe) -> Result<Vec<ValRepr>, Box<dyn Error>> {
    let unit = compile_source("perf.zed", src, CompileConfig::default())?;
    if unit.has_errors() {
        return Err(unit
            .render_diagnostics(zed_driver::DiagFormat::Plain)
            .into());
    }
    let res = unit.residual().ok_or("missing residual")?;
    let zir = &res.residual_module;
    let plan = analyze_module_opts(zir, &res.residual_rc_plan, true);
    let mut out = Vec::new();
    for (nid, node) in zir.nodes.iter_enumerated() {
        let hit = match probe {
            Probe::ArmOnlyElse => matches!(
                node.kind,
                NodeKind::ElseHandle {
                    default_arm: None,
                    ..
                }
            ),
            Probe::TemporalParBool => matches!(
                node.kind,
                NodeKind::ParBool {
                    full_scan: false,
                    ..
                }
            ),
        };
        if hit && let Some(&v) = zir.node_outputs(nid).and_then(|o| o.first()) {
            out.push(plan.repr(v));
        }
    }
    Ok(out)
}

fn assert_parity(tag: &str, src: &str, want: Option<&str>) -> Result<String, Box<dyn Error>> {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag} pre-PE"
    );
    assert_eq!(
        rep.kernel_canonical, rep.jit_post_pe_canonical,
        "{tag} post-PE"
    );
    assert_eq!(rep.kernel_canonical, rep.aot_canonical, "{tag} AOT");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag} AOT ELF too large"
    );
    if let Some(w) = want {
        assert_eq!(rep.kernel_canonical, w, "{tag}");
    }
    Ok(rep.kernel_canonical)
}

#[test]
fn pure_par_bool_hot_loop_matches_short_circuit_twin_and_parity() -> TestRes {
    let reprs = output_reprs(PAR, Probe::TemporalParBool)?;
    assert!(!reprs.is_empty(), "expected temporal ParBool nodes");
    assert!(
        reprs.iter().all(|&r| r == ValRepr::UnboxedBool),
        "pure &&& / ||| must stay unboxed: {reprs:?}"
    );
    let (par_calls, par_bytes, par_unboxed) = summarize(PAR, "scan_par")?;
    let (twin_calls, twin_bytes, twin_unboxed) = summarize(PAR_TWIN, "scan_par")?;
    println!(
        "scan_par: &&&={par_calls}/{par_bytes}B/{par_unboxed} &&={twin_calls}/{twin_bytes}B/{twin_unboxed}"
    );
    assert_eq!(
        par_calls, twin_calls,
        "zero runtime lane calls beyond the && twin"
    );
    assert!(
        par_bytes <= twin_bytes + twin_bytes / 2,
        "inline code size stays near the twin"
    );
    assert_parity("perf_par", PAR, Some("int:96"))?;
    assert_parity("perf_par_twin", PAR_TWIN, Some("int:96"))?;
    Ok(())
}

#[test]
fn exhaustive_typed_else_hot_loop_matches_default_twin_and_parity() -> TestRes {
    let reprs = output_reprs(TYPED, Probe::ArmOnlyElse)?;
    assert!(!reprs.is_empty(), "expected arm-only ElseHandle nodes");
    assert!(
        reprs.iter().all(|&r| r == ValRepr::UnboxedI64),
        "exhaustive typed else must stay unboxed: {reprs:?}"
    );
    let (calls, bytes, unboxed) = summarize(TYPED, "scan_typed")?;
    let (twin_calls, twin_bytes, twin_unboxed) = summarize(TYPED_TWIN, "scan_typed")?;
    println!(
        "scan_typed: arm={calls}/{bytes}B/{unboxed} default={twin_calls}/{twin_bytes}B/{twin_unboxed}"
    );
    assert_eq!(calls, twin_calls, "arm-only else must not add boxing calls");
    assert!(
        unboxed >= twin_unboxed,
        "arm-only else must not lose unboxed scalars"
    );
    assert_parity("perf_typed", TYPED, Some("int:70"))?;
    assert_parity("perf_typed_twin", TYPED_TWIN, Some("int:70"))?;
    Ok(())
}

#[test]
fn escaping_typed_atom_keeps_else_boxed_and_bubbles_across_tiers() -> TestRes {
    let reprs = output_reprs(NEG_ELSE, Probe::ArmOnlyElse)?;
    assert!(!reprs.is_empty());
    assert!(reprs.iter().all(|&r| r == ValRepr::BoxedWord), "{reprs:?}");
    let canon = assert_parity("perf_neg_else", NEG_ELSE, None)?;
    assert!(
        canon.starts_with("atom:"),
        "uncaught #bad must bubble out: {canon}"
    );
    Ok(())
}

#[test]
fn fallible_lane_keeps_par_bool_boxed_and_catches_div_by_zero() -> TestRes {
    let reprs = output_reprs(NEG_PAR, Probe::TemporalParBool)?;
    assert!(!reprs.is_empty());
    assert!(reprs.iter().all(|&r| r == ValRepr::BoxedWord), "{reprs:?}");
    assert_parity("perf_neg_par", NEG_PAR, Some("tuple:(int:1,int:0)"))?;
    Ok(())
}

#[test]
fn untracked_stack_guard_taint_keeps_arm_only_else_boxed() -> TestRes {
    let reprs = output_reprs(UNTRACKED, Probe::ArmOnlyElse)?;
    assert!(
        reprs.contains(&ValRepr::BoxedWord),
        "array flowing from a stack-guarded callee may carry #stackOverflow: {reprs:?}"
    );
    assert_parity("perf_untracked", UNTRACKED, Some("int:35"))?;
    Ok(())
}

#[test]
fn combined_else_and_par_bool_hot_loop_zero_boxing_and_parity() -> TestRes {
    let else_reprs = output_reprs(COMBINED, Probe::ArmOnlyElse)?;
    let par_reprs = output_reprs(COMBINED, Probe::TemporalParBool)?;
    assert!(!else_reprs.is_empty() && !par_reprs.is_empty());
    assert!(
        else_reprs.iter().all(|&r| r == ValRepr::UnboxedI64),
        "{else_reprs:?}"
    );
    assert!(
        par_reprs.iter().all(|&r| r == ValRepr::UnboxedBool),
        "{par_reprs:?}"
    );
    let mut unit = compile_source("combined.zed", COMBINED, CompileConfig::default())?;
    assert!(!unit.has_errors());
    let sym = unit.interner.intern("scan_both");
    let res = unit.residual().ok_or("missing residual")?;
    let info = inspect_function_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        Some(&unit.interner),
        sym,
        InspectConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            emit: EmitKind::Clif,
        },
    )?;
    // Zero arithmetic boxing (`zed_rt_prim_binary`) and zero parallel lane thunks!
    assert!(
        !info.clif.contains("zed_rt_prim_binary"),
        "CLIF:\n{}",
        info.clif
    );
    assert!(!info.clif.contains("func_addr"), "CLIF:\n{}", info.clif);
    assert_eq!(info.opt_stats.tail_calls_lowered, 1);
    assert_parity("perf_combined", COMBINED, Some("int:60"))?;
    Ok(())
}

#[test]
fn nested_arm_else_unboxes_despite_unrelated_sibling_atom_and_parity() -> TestRes {
    let reprs = output_reprs(NESTED_ELSE, Probe::ArmOnlyElse)?;
    assert!(
        reprs.contains(&ValRepr::UnboxedI64),
        "outer nested arm-only else must unbox despite unrelated #parseErr: {reprs:?}"
    );
    // (1 + 2 + 64 + 4 + 32 + 32) mod 256 = 135
    assert_parity("perf_nested_else", NESTED_ELSE, Some("int:135"))?;
    Ok(())
}
