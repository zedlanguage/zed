//! Integration, 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` debug
//! bytes, `0` compiler symbols, `live_objects() == 0` under `ZED_RT_ASSERT_UNIQUE=1`),
//! Core-0 Hardware-PMU `1x -> 8x` scaling + retired-instruction speedup, and
//! fail-closed negative controls for `contify_scc` tail-spill elimination.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, WorkExpectation, WorkMetric,
    black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, build_aot,
    compile_source, inspect_elf64, verify_differential,
};
use zed_opt::{ContifySccConfig, contify_scc_module};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_verify::{Grade, verify_contify_scc_cert};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_perf_contify_scc_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// 12-param mutually tail-recursive `nbody`-style integrator with reordered
/// pass-through constants (`dt`, `gm1`, `gm2`, `eps`, `damp`, `scale`).
const NBODY_12PARAM_SRC: &str = r#"
local nbody_a(
    n: int, x: int, y: int, vx: int, vy: int, acc: int,
    dt: int, gm1: int, gm2: int, eps: int, damp: int, scale: int
) -> int =
    if n <= 0 { acc + x + y } else {
        nx = (x + vx * dt) mod 100003;
        ny = (y + vy * dt) mod 100003;
        nvx = (vx - ((nx * gm1) mod 997) + eps) mod 10007;
        nvy = (vy - ((ny * gm2) mod 997) + scale) mod 10007;
        nbody_b(gm1, scale, n - 1, nx, ny, dt, nvx, nvy, (acc + nx - ny) mod 1000003, eps, gm2, damp)
    };

local nbody_b(
    gm1: int, scale: int, n: int, x: int, y: int, dt: int,
    vx: int, vy: int, acc: int, eps: int, gm2: int, damp: int
) -> int =
    if n <= 0 { acc + vx + vy } else {
        nvx = ((vx * damp) mod 991) + scale;
        nvy = ((vy * damp) mod 991) - eps;
        nx = (x + nvx) mod 100003;
        ny = (y + nvy) mod 100003;
        nbody_a(n - 1, nx, ny, nvx, nvy, (acc + nvx + nvy) mod 1000003, dt, gm1, gm2, eps, damp, scale)
    };

bench_nbody(n: int) -> int = nbody_a(n, 10, 20, 3, 2, 0, 1, 7, 5, 11, 9, 10);

main() -> int = bench_nbody(200);
"#;

/// 10-param 3-way `word_freq_hash` / `json_escape_scan` style state machine.
const WORDFREQ_JSON_10PARAM_SRC: &str = r#"
local scan_rec(
    n: int, rem: int, h: int, esc: int, tok: int, acc: int, p1: int, p2: int, m1: int, m2: int
) -> int =
    if n <= 0 { acc + h + esc + tok } else {
        nh = (h * p1 + n * p2 + rem) mod 65521;
        nacc = (acc + (nh mod 97) + m1 - m2) mod 1000003;
        if (nh mod 5) == 0 {
            flush_rec(n - 1, nh, esc + 1, tok + 1, nacc, p1, p2, m1, m2)
        } else {
            hash_step(p2, n - 1, 6, nh, esc, tok + 1, nacc, m1, p1, m2)
        }
    };

local hash_step(
    p2: int, n: int, rem: int, h: int, esc: int, tok: int, acc: int, m1: int, p1: int, m2: int
) -> int =
    if rem <= 0 { flush_rec(n, h, esc, tok, acc + h, p1, p2, m1, m2) } else {
        nh = (h * p1 + rem * p2) mod 65521;
        nesc = if (nh mod 3) == 0 { esc + 1 } else { esc };
        nacc = (acc + (nh mod 97) + m1 - m2) mod 1000003;
        hash_step(p2, n, rem - 1, nh, nesc, tok, nacc, m1, p1, m2)
    };

local flush_rec(
    n: int, h: int, esc: int, tok: int, acc: int, p1: int, p2: int, m1: int, m2: int
) -> int =
    if n <= 0 { acc + h + esc + tok + m1 + m2 } else {
        nh = (h * p2 + esc * p1 + 7) mod 65521;
        nacc = (acc + nh + tok) mod 1000003;
        scan_rec(n, 0, nh, esc, tok + 1, nacc, p1, p2, m1, m2)
    };

run_wordfreq(n: int) -> int = scan_rec(n, 0, 17, 0, 0, 0, 31, 13, 65521, 97);
main() -> int = run_wordfreq(40);
"#;

/// 8-param `graph_dijkstra` + `mandelbrot` mutual tail-call SCCs.
const DIJKSTRA_MANDEL_SRC: &str = r#"
local dijk_pop(n: int, u: int, d0: int, d1: int, d2: int, w: int, modv: int, acc: int) -> int =
    if n <= 0 { acc + d0 + d1 + d2 } else {
        dijk_relax(modv, n - 1, (u + 1) mod 3, d0, d1, d2, w, acc + d0)
    };

local dijk_relax(modv: int, n: int, u: int, d0: int, d1: int, d2: int, w: int, acc: int) -> int =
    if u == 0 {
        dijk_pop(n, u, (d1 + w) mod 997, d1, d2, w, modv, acc + 1)
    } else if u == 1 {
        dijk_pop(n, u, d0, (d2 + w) mod 997, d2, w, modv, acc + 2)
    } else {
        dijk_pop(n, u, d0, d1, (d0 + w) mod 997, w, modv, acc + 3)
    };

local mandel_iter(n: int, zr: int, zi: int, cr: int, ci: int, lim: int, acc: int) -> int =
    if n <= 0 { acc + zr + zi } else {
        nzr = ((zr * zr - zi * zi) mod 1000) + cr;
        nzi = ((2 * zr * zi) mod 1000) + ci;
        mandel_check(lim, n - 1, nzr, nzi, cr, ci, acc + 1)
    };

local mandel_check(lim: int, n: int, zr: int, zi: int, cr: int, ci: int, acc: int) -> int =
    if (zr * zr + zi * zi) > lim { acc } else { mandel_iter(n, zr, zi, cr, ci, lim, acc + 1) };

run_dm(n: int) -> int = dijk_pop(n, 0, 5, 11, 17, 7, 997, 0) + mandel_iter(n, 0, 0, 250, 125, 4000000, 0);
main() -> int = run_dm(60);
"#;

/// Tail-position `ElseHandle` exit + handler tail-call mutual SCC.
const ELSE_HANDLE_SCC_SRC: &str = r#"
local check_done(n: int, acc: int) -> int | #step =
    if n <= 0 { acc } else { #step };

local eh_a(n: int, acc: int, k: int) -> int =
    check_done(n, acc) else #step -> {
        nacc = (acc + k * n + 3) mod 1000003;
        eh_b(n - 1, nacc, k)
    };

local eh_b(n: int, acc: int, k: int) -> int =
    if n <= 0 { acc + k } else {
        nacc = (acc + n * 5 + k) mod 1000003;
        if (n mod 4) == 0 { eh_b(n - 1, nacc + 1, k) } else { eh_a(n - 1, nacc + 2, k) }
    };

run_eh(n: int) -> int = eh_a(n, 0, 3);
main() -> int = run_eh(120);
"#;

fn audit_aot_elf(tag: &str, src: &str, min_sccs: usize) -> TestRes {
    let unit = compile_source(tag, src, CompileConfig::at(MiddleEndLevel::Release))?;
    let me = unit
        .middle_end
        .as_ref()
        .ok_or("missing middle-end report")?;
    assert!(
        me.contify_sccs_fused >= min_sccs,
        "{tag}: expected >= {min_sccs} fused SCCs, got {}",
        me.contify_sccs_fused
    );

    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.0.join(format!("{tag}_aot"));
    let built = build_aot(&unit, &BuildConfig::new(&exe_path))?;
    let bytes = fs::read(&built.binary.path)?;
    let elf = inspect_elf64(&bytes)?;
    assert_eq!(
        elf.debug_bytes, 0,
        "{tag}: stripped ELF must have 0 debug bytes"
    );
    let bad_syms: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| {
            n.contains("zed_opt")
                || n.contains("zed_check")
                || n.contains("cranelift")
                || n.contains("zed_driver")
        })
        .collect();
    assert!(
        bad_syms.is_empty(),
        "{tag}: compiler symbols leaked into stripped ELF: {bad_syms:?}"
    );
    eprintln!(
        "[4way+ELF] {tag}: sccs={} canonical={} aot_bytes={} debug_bytes={}",
        me.contify_sccs_fused, rep.aot_canonical, built.binary.size_bytes, elf.debug_bytes
    );
    Ok(())
}

#[test]
fn four_way_parity_multiparam_sccs_and_else_handle_elf_audit() -> TestRes {
    audit_aot_elf("nbody_12param", NBODY_12PARAM_SRC, 1)?;
    audit_aot_elf("wordfreq_json_10param", WORDFREQ_JSON_10PARAM_SRC, 1)?;
    audit_aot_elf("dijkstra_mandel", DIJKSTRA_MANDEL_SRC, 2)?;
    audit_aot_elf("else_handle_scc", ELSE_HANDLE_SCC_SRC, 1)?;
    Ok(())
}

#[test]
fn pmu_core0_scaling_retired_instruction_speedup_and_expect_zero() -> TestRes {
    let opt_unit = compile_source(
        "nbody_opt.zed",
        NBODY_12PARAM_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
    )?;
    let me = opt_unit
        .middle_end
        .as_ref()
        .ok_or("missing middle-end report")?;
    assert_eq!(me.contify_sccs_fused, 1, "nbody 12-param SCC must fuse");
    let res = opt_unit.residual().ok_or("missing residual ZIR")?;
    let opt_jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: opt_unit.atoms,
        },
    )?;

    let base_unit = compile_source(
        "nbody_base.zed",
        NBODY_12PARAM_SRC,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    let base_res = base_unit.residual().ok_or("missing base residual ZIR")?;
    let base_jit = JitModule::compile(
        &base_res.residual_module,
        &base_res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: base_unit.atoms,
        },
    )?;

    let opt_sym = opt_unit
        .interner
        .get("bench_nbody")
        .ok_or("missing bench_nbody")?;
    let opt_fid = opt_jit
        .func_by_name(opt_sym)
        .ok_or("missing opt bench_nbody")?;
    let base_sym = base_unit
        .interner
        .get("bench_nbody")
        .ok_or("missing base bench_nbody")?;
    let base_fid = base_jit
        .func_by_name(base_sym)
        .ok_or("missing base bench_nbody")?;

    // Verify exact parity before PMU measurement.
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let check_arg = OwnedWord::int(2_000);
    let opt_val = opt_jit.call_func_owned(opt_fid, &mut ctx, &[&check_arg])?;
    let base_val = base_jit.call_func_owned(base_fid, &mut ctx, &[&check_arg])?;
    assert_eq!(
        opt_val.as_int(),
        base_val.as_int(),
        "contified vs uncontified result mismatch"
    );
    let _ = ctx.heap.release(opt_val);
    let _ = ctx.heap.release(base_val);
    assert_eq!(ctx.heap.live_objects(), 0);

    // Core-0 Hardware-PMU 1x -> 8x scaling on contified 12-param SCC.
    let opt_rep = check_scaling(
        "contify_scc_nbody_12param_opt",
        2_000,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out = opt_jit.call_func_owned(opt_fid, &mut ctx, &[black_box(arg)]);
            assert!(out.is_ok(), "opt JIT call failed: {out:?}");
            if let Ok(w) = out {
                let _ = ctx.heap.release(w);
            }
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(opt_rep.metric, WorkMetric::RetiredInstructions);
    opt_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    opt_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        opt_rep.work_ratio <= HARD_LIMIT_RATIO,
        "work ratio {:.3}x > {:.2}x",
        opt_rep.work_ratio,
        HARD_LIMIT_RATIO
    );

    // Measure uncontified baseline at the exact same 1x -> 8x scale for speedup proof.
    let base_rep = check_scaling(
        "contify_scc_nbody_12param_uncontified",
        2_000,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out = base_jit.call_func_owned(base_fid, &mut ctx, &[black_box(arg)]);
            assert!(out.is_ok(), "base JIT call failed: {out:?}");
            if let Ok(w) = out {
                let _ = ctx.heap.release(w);
            }
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(base_rep.metric, WorkMetric::RetiredInstructions);
    let speedup = (base_rep.work_large as f64) / (opt_rep.work_large.max(1) as f64);
    eprintln!(
        "[PMU 1x->8x] opt: small={} large={} ratio={:.3}x bytes=({},{}) | base_large={} | speedup={:.2}x",
        opt_rep.work_small,
        opt_rep.work_large,
        opt_rep.work_ratio,
        opt_rep.bytes_small,
        opt_rep.bytes_large,
        base_rep.work_large,
        speedup
    );
    assert!(
        opt_rep.work_large < base_rep.work_large,
        "expected contified retired instructions ({}) < uncontified ({})",
        opt_rep.work_large,
        base_rep.work_large
    );
    Ok(())
}

#[test]
fn negative_controls_fail_closed_cryptosafe_fuel_slot_cap_cert_and_pmu() -> TestRes {
    // 1. @cryptosafe guard: must NOT contify.
    let crypto_src = r#"
@cryptosafe
local cs_a(n: int, acc: int) -> int = if n <= 0 { acc } else { cs_b(n - 1, acc + n) };
@cryptosafe
local cs_b(n: int, acc: int) -> int = if n <= 0 { acc } else { cs_a(n - 1, acc + 1) };
main() -> int = cs_a(10, 0);
"#;
    let cu = compile_source(
        "crypto.zed",
        crypto_src,
        CompileConfig::at(MiddleEndLevel::Release),
    )?;
    assert_eq!(
        cu.middle_end.as_ref().map(|m| m.contify_sccs_fused),
        Some(0),
        "@cryptosafe SCC must not contify"
    );

    // 2. @fuel guard: must NOT contify.
    let fuel_src = r#"
@fuel(500)
local fl_a(n: int, acc: int) -> int | #fuelExhausted = if n <= 0 { acc } else { fl_b(n - 1, acc + n) };
@fuel(500)
local fl_b(n: int, acc: int) -> int | #fuelExhausted = if n <= 0 { acc } else { fl_a(n - 1, acc + 1) };
main() -> int | #fuelExhausted = fl_a(10, 0);
"#;
    let fu = compile_source(
        "fuel.zed",
        fuel_src,
        CompileConfig::at(MiddleEndLevel::Release),
    )?;
    assert_eq!(
        fu.middle_end.as_ref().map(|m| m.contify_sccs_fused),
        Some(0),
        "@fuel SCC must not contify"
    );

    // 3. > 32 params (33 params) must fail closed without contifying.
    let mut params_decl = String::new();
    let mut args_pass = String::new();
    let mut init_args = String::new();
    for i in 0..33 {
        if i > 0 {
            params_decl.push_str(", ");
            args_pass.push_str(", ");
            init_args.push_str(", ");
        }
        params_decl.push_str(&format!("p{i}: int"));
        if i == 0 {
            args_pass.push_str("p0 - 1");
            init_args.push_str("10");
        } else {
            args_pass.push_str(&format!("p{i}"));
            init_args.push('1');
        }
    }
    let src33 = format!(
        "local big_a({params_decl}) -> int = if p0 <= 0 {{ p1 }} else {{ big_b({args_pass}) }};\n\
         local big_b({params_decl}) -> int = if p0 <= 0 {{ p2 }} else {{ big_a({args_pass}) }};\n\
         main() -> int = big_a({init_args});\n"
    );
    let u33 = compile_source(
        "big33.zed",
        &src33,
        CompileConfig::at(MiddleEndLevel::Release),
    )?;
    assert_eq!(
        u33.middle_end.as_ref().map(|m| m.contify_sccs_fused),
        Some(0),
        "33-param SCC must fail closed"
    );

    // 4. Tampered ContifySccCert must fail closed in tiny-TCB verifier.
    let nbody_u = compile_source(
        "nbody_cert.zed",
        NBODY_12PARAM_SRC,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    let nbody_res = nbody_u.residual().ok_or("missing nbody residual ZIR")?;
    let mut nbody_zir_owned = nbody_res.residual_module.clone();
    nbody_zir_owned.ddg_ranks.clear();
    let nbody_zir = &nbody_zir_owned;
    let opt = contify_scc_module(nbody_zir, &nbody_u.interner, &ContifySccConfig::release())?;
    assert_eq!(opt.stats.sccs_contified, 1, "nbody SCC must contify");
    let rep = verify_contify_scc_cert(nbody_zir, &opt.module, &opt.cert, &nbody_u.interner)?;
    assert_eq!(rep.grade, Grade::Proved);
    let mut tampered = opt.cert.clone();
    tampered.groups.clear();
    assert!(verify_contify_scc_cert(nbody_zir, &opt.module, &tampered, &nbody_u.interner).is_err());

    // 5. PMU negative control: O(n^2) must fail closed with WorkLimitExceeded.
    let quad = check_scaling(
        "neg_ctrl_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i * j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 6. PMU negative control: hidden heap allocation must fail ExpectZero.
    let alloc_rep = check_scaling(
        "neg_ctrl_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
