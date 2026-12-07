//! Architectural Layer `R2` baseline ZIR snapshot and 4-way differential parity
//! harness (`R2-04` Part 2 `tail-codegen`).
//!
//! Proves `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF (< 1 MB,
//! 0 compiler symbols)`, `max_check_executions == 1`, and `live_objects() == 0`
//! across the complete Layer `R2` feature set:
//! 1. Structs, defaults, sibling defaults, `import`, width subtyping, `with`,
//!    UFCS methods, and coherent overloads (`R2-01`).
//! 2. Algebraic unions, discriminated records/payload atoms, `br_table` `match`,
//!    or-patterns, `where` guards, and multi-arm `else` recovery (`R2-02`).
//! 3. Multi-file workspace units, transitive capability grants, and `@hash` pins (`R2-03`).
//! 4. Embedded standard prelude (`core.zed` / `math.zed`), contified local
//!    tail-lambdas (zero closure allocs), deep `100,000`-step tail recursion under
//!    `stack_limit = 32` (while non-tail trips `#stackOverflow`), and α-invariant
//!    ZIR BLAKE3 hash snapshots (`R2-04`).

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, check_standalone_elf, dump_module_clif};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig,
    build_workspace_aot, compile_source, compile_workspace_file, embedded_prelude_hash,
    pin_workspace, run_jit, run_workspace_jit, verify_differential, verify_native_parity,
};
use zed_zir::{
    alpha_hash_module, apply_alias_facts, contify_module_in_place, plan_module_rc, validate_module,
    verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;
static PARITY_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempWorkspace(PathBuf);

impl TempWorkspace {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = PARITY_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r2-parity-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn write(&self, rel: &str, content: &str) -> Result<PathBuf, Box<dyn Error>> {
        let full = self.0.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&full, content)?;
        Ok(full)
    }
}

impl Drop for TempWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn r2_full_layer_4way_differential_oracle_structs_unions_prelude_contify_and_tail() -> TestRes {
    let src = r#"
struct Base { id: int = 7 }
struct Item { import Base, x: int, y: int = x * 2 }

Item.norm() -> int = this.x + this.y + this.id;

type Shape =
    { kind: #circle, r: int }
    | { kind: #rect, w: int, h: int }
    | { kind: #sq, s: int }
    | { kind: #dot, p: int };

type Event = #add(int) | #mul(int) | #reset | #note(Utf8String);

score_shape(sh: Shape) -> int = match sh {
    { kind: #circle, r: } -> r * r * 3,
    { kind: #rect, w:, h: } -> w * h,
    { kind: #sq, s: } -> s * s,
    { kind: #dot, p: } -> p,
};

apply_event(acc: int, ev: Event) -> int = match ev {
    #add(k) -> acc + k,
    #mul(k) -> acc * k,
    #reset -> 0,
    #note(s) -> acc + len(s),
};

sum_tail(n: int, acc: int) -> int =
    if n <= 0 { acc } else { sum_tail(n - 1, acc + n) };

contify_branch(n: int, tag: Utf8String) -> (int, Utf8String) = {
    local finish = (v: int) -> (v.clamp(0, 100), tag);
    if n < 0 { finish(-n * 10) } else { finish(n * 3) }
};

main() -> (int, int, int, int, int, (int, Utf8String), f64, Pair) = {
    local it = Item(x: 4);
    local it2 = it with { x = 10 };
    local sh_sum = score_shape({ kind: #circle, r: 3 })
        + score_shape({ kind: #rect, w: 4, h: 5 })
        + score_shape({ kind: #sq, s: 6 })
        + score_shape({ kind: #dot, p: 2 });
    local ev_val = apply_event(apply_event(apply_event(10, #add(5)), #mul(2)), #note("zed"));
    local prel_val = gcd(48, 18) + lcm(12, 18) + pow_int(2, 8)
        + unwrap_or(#none, 9) + result_or(#err("bad"), 11)
        + ordering_to_int(compare(9, 4).flip_ordering());
    local t_sum = sum_tail(30, 0);
    local c_out = contify_branch(-15, "clamped");
    local swapped = Pair(first: it.norm(), second: it2.norm()).swap_pair();
    (it.norm(), it2.norm(), sh_sum, ev_val, prel_val + t_sum, c_out, identity(-0.0), swapped)
};
"#;
    let compiled = compile_source("r2_full.zed", src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "{}",
        compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    assert!(compiled.prelude_used);
    let res = compiled.residual().ok_or("missing residual ZIR")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        compiled.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        clif.contains("br_table"),
        "expected br_table switch:\n{clif}"
    );
    assert!(
        clif.contains("lambdas=0"),
        "expected contified lambdas=0:\n{clif}"
    );
    assert!(
        !clif.contains("call_indirect"),
        "unexpected closure call:\n{clif}"
    );

    let run_out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(run_out.live_objects, 0);
    assert!(run_out.opt_stats.contified_lambdas >= 1);
    let pre_run = run_jit(
        &compiled,
        &RunConfig {
            use_residual: false,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(pre_run.live_objects, 0);
    assert!(pre_run.opt_stats.tail_calls_lowered >= 2); // sum_tail + prelude gcd_pos

    let speed = verify_differential("r2_full_speed", src, &OracleConfig::default())?;
    let fast = verify_differential(
        "r2_full_fast",
        src,
        &OracleConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..OracleConfig::default()
        },
    )?;
    assert_eq!(speed.max_check_executions, 1);
    assert!(speed.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(speed.kernel_canonical, speed.aot_canonical);
    assert_eq!(speed.kernel_canonical, fast.kernel_canonical);
    assert!(speed.kernel_canonical.contains("f64:0x8000000000000000"));
    assert!(speed.kernel_canonical.contains("str:\"clamped\""));
    Ok(())
}

#[test]
fn r2_deep_100k_tail_recursion_under_limit_32_and_non_tail_stack_overflow() -> TestRes {
    let tail_src = r#"
struct Counter { total: int, label: Utf8String }

sum_tail(n: int, acc: int) -> int =
    if n <= 0 { acc } else { sum_tail(n - 1, acc + n) };

state_machine(n: int, st: int, acc: int) -> int =
    if n <= 0 {
        acc
    } else {
        match st {
            0 -> state_machine(n - 1, 1, acc + 1),
            1 -> state_machine(n - 1, 2, acc + 2),
            2 -> state_machine(n - 1, 3, acc + 3),
            3 -> state_machine(n - 1, 0, acc + 4),
            _ -> state_machine(n - 1, 0, acc + 5),
        }
    };

probe(n: int, acc: int) -> int | #retry(Utf8String) | #skip =
    if n <= 0 { acc } else if (n mod 2) == 0 { #retry("ok") } else { #skip };

retry_tail(n: int, acc: int) -> int =
    probe(n, acc)
        else #retry(msg) -> retry_tail(n - 1, acc + len(msg))
        else #skip -> retry_tail(n - 1, acc + 1);

rec_loop(n: int, c: Counter) -> int =
    if n <= 0 { c.total + len(c.label) } else { rec_loop(n - 1, c with { total = c.total + 1 }) };

main() -> (int, int, int, int, int) = (
    sum_tail(100000, 0),
    state_machine(100000, 0, 0),
    retry_tail(100000, 0),
    rec_loop(10000, Counter(total: 0, label: "zed")),
    gcd(1071, 462),
);
"#;
    let tight = OracleConfig {
        stack_limit: 32,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        ..OracleConfig::default()
    };
    let rep = verify_native_parity("r2_tail_100k", tail_src, &tight)?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(
        rep.aot_canonical,
        "tuple:(int:5000050000,int:250000,int:150000,int:10003,int:21)"
    );

    // Same program at moderate depth proves full 4-way kernel parity too.
    let small_src = tail_src.replace("100000", "40").replace("10000,", "40,");
    let small_rep = verify_differential("r2_tail_4way_small", &small_src, &tight)?;
    assert_eq!(small_rep.kernel_canonical, small_rep.aot_canonical);
    assert_eq!(small_rep.max_check_executions, 1);

    // Non-tail recursion MUST still trip #stackOverflow cleanly under stack_limit = 32.
    let caught_ovf = r#"
burn(n: int) -> int | #stackOverflow = if n <= 0 { 0 } else { 1 + burn(n - 1) };
main() -> int = burn(200) else #stackOverflow -> 999;
"#;
    let rep_caught = verify_native_parity("r2_nontail_caught", caught_ovf, &tight)?;
    assert_eq!(rep_caught.aot_canonical, "int:999");

    let uncaught_ovf = r#"
burn(n: int) -> int | #stackOverflow = if n <= 0 { 0 } else { 1 + burn(n - 1) };
main() -> int | #stackOverflow = burn(200);
"#;
    let rep_uncaught = verify_native_parity("r2_nontail_uncaught", uncaught_ovf, &tight)?;
    assert_eq!(rep_uncaught.aot_canonical, "atom:4");
    Ok(())
}

#[test]
fn r2_multi_file_workspace_grants_pins_prelude_tail_and_aot_under_1mb() -> TestRes {
    let pkg = TempWorkspace::new("workspace")?;
    pkg.write(
        "zed.manifest",
        "version = \"0.1.0\";\ngrants = \"util: clock\";\n",
    )?;
    pkg.write(
        "util.zed",
        r#"
struct Metric { label: Utf8String, total: int = 0 }

bump(m: Metric, delta: int) -> Metric = m with { total = m.total + delta };

tail_sum(n: int, acc: int) -> int =
    if n <= 0 { acc } else { tail_sum(n - 1, acc + n) };

bounded_gcd(a: int, b: int) -> int = gcd(a, b).clamp(1, 50);
"#,
    )?;
    let main_path = pkg.write(
        "main.zed",
        r#"
import util.{Metric, bump, tail_sum, bounded_gcd};

main() -> (int, int, Utf8String) = {
    local m = Metric(label: "ok").bump(5).bump(7);
    local finish = (v: int) -> (v + bounded_gcd(144, 60), m.total, m.label);
    finish(tail_sum(100000, 0))
};
"#,
    )?;

    // Generate & verify deterministic `@hash` pins in `zed.pins`.
    let pin_rep = pin_workspace(&main_path, false, false)?;
    assert!(pin_rep.mismatches.is_empty());
    assert!(pin_rep.pins_path.is_file());
    let verify_rep = pin_workspace(&main_path, true, false)?;
    assert!(verify_rep.mismatches.is_empty());

    let compiled_ws = compile_workspace_file(&main_path, PackageConfig::default())?;
    assert!(
        !compiled_ws.diagnostics.has_errors(),
        "workspace diags:\n{}",
        compiled_ws.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let compiled_unit = compiled_ws
        .compiled
        .as_ref()
        .ok_or("missing compiled unit")?;
    assert_eq!(compiled_unit.metrics().max_check_executions, 1);

    let run_cfg = RunConfig {
        stack_limit: 32,
        opt_level: OptLevel::Speed,
        ..RunConfig::default()
    };
    let jit_out = run_workspace_jit(&main_path, PackageConfig::default(), &run_cfg, None)?;
    assert_eq!(jit_out.live_objects, 0);
    assert!(jit_out.opt_stats.contified_lambdas >= 1);
    let pre_ws_out = run_workspace_jit(
        &main_path,
        PackageConfig::default(),
        &RunConfig {
            use_residual: false,
            ..run_cfg.clone()
        },
        None,
    )?;
    assert_eq!(pre_ws_out.live_objects, 0);
    assert!(pre_ws_out.opt_stats.tail_calls_lowered >= 2);
    assert_eq!(
        jit_out.canonical,
        "tuple:(int:5000050012,int:12,str:\"ok\")"
    );

    let exe_path = pkg.0.join("r2_app_bin");
    let build_cfg = BuildConfig {
        stack_limit: 32,
        strip: true,
        opt_level: OptLevel::Speed,
        ..BuildConfig::new(&exe_path)
    };
    let build = build_workspace_aot(&main_path, PackageConfig::default(), &build_cfg)?;
    assert!(build.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&build.binary.path)?;
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;

    let aot_run = Command::new(&build.binary.path).output()?;
    assert_eq!(aot_run.status.code(), Some(0));
    let aot_stdout = String::from_utf8(aot_run.stdout)?
        .trim_end_matches('\n')
        .to_owned();
    assert_eq!(aot_stdout, jit_out.canonical);
    Ok(())
}

#[test]
fn r2_alpha_invariant_zir_blake3_snapshots_are_deterministic_and_rename_invariant() -> TestRes {
    let prog_a = r#"
struct Vec2 { x: int, y: int }

sum_loop(n: int, acc: int) -> int =
    if n <= 0 { acc } else { sum_loop(n - 1, acc + n) };

run_join(val: int) -> int = {
    local k = (u: int) -> u * 2 + 1;
    if val < 0 { k(-val) } else { k(val) }
};

main() -> int = {
    local p = Vec2(x: 3, y: 4);
    sum_loop(p.x + p.y, 0) + run_join(p.x) + clamp(99, 0, 10)
};
"#;
    // Alpha-equivalent variant: every parameter, local variable, and lambda param renamed!
    let prog_b = r#"
struct Vec2 { x: int, y: int }

sum_loop(steps: int, total: int) -> int =
    if steps <= 0 { total } else { sum_loop(steps - 1, total + steps) };

run_join(input: int) -> int = {
    local cont = (z: int) -> z * 2 + 1;
    if input < 0 { cont(-input) } else { cont(input) }
};

main() -> int = {
    local pt = Vec2(x: 3, y: 4);
    sum_loop(pt.x + pt.y, 0) + run_join(pt.x) + clamp(99, 0, 10)
};
"#;
    let prog_diff = prog_a.replace("u * 2 + 1", "u * 2 + 2");

    let ua1 = compile_source("snap_a1.zed", prog_a, CompileConfig::default())?;
    let ua2 = compile_source("snap_a2.zed", prog_a, CompileConfig::default())?;
    let ub = compile_source("snap_b.zed", prog_b, CompileConfig::default())?;
    let ud = compile_source("snap_d.zed", &prog_diff, CompileConfig::default())?;
    assert!(!ua1.has_errors() && !ua2.has_errors() && !ub.has_errors() && !ud.has_errors());

    // 1. PreSpecZir α-invariant BLAKE3 hash is deterministic and invariant under α-renaming!
    let pre_a1 = alpha_hash_module(&ua1.elaborated().ok_or("a1")?.module, &ua1.interner)?;
    let pre_a2 = alpha_hash_module(&ua2.elaborated().ok_or("a2")?.module, &ua2.interner)?;
    let pre_b = alpha_hash_module(&ub.elaborated().ok_or("b")?.module, &ub.interner)?;
    let pre_d = alpha_hash_module(&ud.elaborated().ok_or("d")?.module, &ud.interner)?;
    assert_eq!(pre_a1, pre_a2);
    assert_eq!(pre_a1, pre_b);
    assert_ne!(pre_a1, pre_d);
    assert_eq!(ua1.staged.pre_spec_hash, Some(pre_a1));
    assert_eq!(ua1.residual().ok_or("res a1")?.pre_spec_hash, pre_a1);

    // 2. Post-contification ZIR + RC-verified α-invariant BLAKE3 hash is also α-invariant!
    let mut ca = ua1.residual().ok_or("res a1")?.residual_module.clone();
    let mut cb = ub.residual().ok_or("res b")?.residual_module.clone();
    let sa = contify_module_in_place(&mut ca)?;
    let sb = contify_module_in_place(&mut cb)?;
    assert_eq!(sa.lambdas_contified, sb.lambdas_contified);
    assert!(sa.lambdas_contified >= 1);
    validate_module(&ca)?;
    validate_module(&cb)?;
    let rca = plan_module_rc(&ca)?;
    let rcb = plan_module_rc(&cb)?;
    apply_alias_facts(&mut ca, &rca);
    apply_alias_facts(&mut cb, &rcb);
    verify_rc_balance(&ca, &rca)?;
    verify_rc_balance(&cb, &rcb)?;
    let post_a = alpha_hash_module(&ca, &ua1.interner)?;
    let post_b = alpha_hash_module(&cb, &ub.interner)?;
    assert_eq!(post_a, post_b);

    // 3. Embedded prelude hash is deterministic across calls.
    assert_eq!(embedded_prelude_hash(), embedded_prelude_hash());
    Ok(())
}
