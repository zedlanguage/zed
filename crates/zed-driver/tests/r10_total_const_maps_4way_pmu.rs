//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`), `live_objects() == 0`, `0 B` heap verification,
//! and Core-0 hardware-PMU `1x -> 8x` scaling + negative controls for total
//! singleton-key constant maps (`{ #bic -> 0, #orn -> 1, #eon -> 2 }`,
//! `{ 0 -> "a", 1 -> "b" }`, `{ "GET" -> 1, "POST" -> 2 }`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res = Result<(), Box<dyn Error>>;

const SCALE_SMALL_N: usize = 512;
const SAMPLES: usize = 5;
const O1_MAX_RATIO: f64 = 1.5;

const TOTAL_MAP_SRC: &str = r#"
local A64_LOGIC = {
  #bic -> 0,
  #orn -> 1,
  #eon -> 2,
};

local INT_CODES = {
  0 -> 10,
  1 -> 20,
  2 -> 30,
  3 -> 40,
};

local INT_LABELS = {
  0 -> "a",
  1 -> "b",
};

local HTTP_METHODS = {
  "GET" -> 1,
  "POST" -> 2,
};

type LogicOp = #bic | #orn | #eon;
type MaybeOp = LogicOp | #other;

pick_logic(i: int) -> LogicOp {
  r = i mod 3;
  if r == 0 {
    #bic
  } else if r == 1 {
    #orn
  } else {
    #eon
  }
}

pick_maybe(i: int) -> MaybeOp {
  if i mod 4 == 3 {
    #other
  } else {
    pick_logic(i)
  }
}

bench_total_lookups(n: int) -> int {
  m_logic = A64_LOGIC;
  m_int = INT_CODES;
  m_http = HTTP_METHODS;
  loop {
    initial i = 0;
    initial .acc = 0;
    while i < n;
    op = pick_logic(i);
    k = i mod 4;
    v_atom = m_logic[op];
    v_const = m_logic[#bic] + m_http["GET"] + m_http["POST"];
    v_int = m_int[k];
    acc' = acc + v_atom + v_const + v_int;
    i' = i + 1;
  }.acc
}

bench_single_const(n: int) -> int = {
  _ = n;
  A64_LOGIC[#eon] + HTTP_METHODS["POST"] + INT_CODES[3]
};

eval_parity(n: int) -> int {
  lbl0 = INT_LABELS[0];
  lbl1 = INT_LABELS[1];
  s_hit = HTTP_METHODS["GET"] + HTTP_METHODS["POST"];
  s_miss = HTTP_METHODS["DELETE"] else #notFound -> 9;
  loop {
    initial i = 0;
    initial .acc = lbl0.len + lbl1.len + s_hit + s_miss;
    while i < n;
    op = pick_logic(i);
    mop = pick_maybe(i);
    v1 = A64_LOGIC[op];
    v2 = A64_LOGIC[mop] else #notFound -> 7;
    v3 = INT_CODES[i mod 4];
    acc' = acc + v1 + v2 + v3;
    i' = i + 1;
  }.acc
}

main() -> int = eval_parity(12);
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_total_const_maps_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_post_pe_jit(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "r10_total_const_maps_jit",
        src,
        CompileConfig::default(),
        DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let syms: Vec<SymId> = names
        .iter()
        .map(|n| {
            unit.interner
                .get(n)
                .ok_or_else(|| format!("missing function `{n}`"))
        })
        .collect::<Result<_, _>>()?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok((jit, syms))
}

fn assert_scaling_report(rep: &ScalingReport, expect_bytes: BytesExpectation, max_work: f64) {
    eprintln!(
        "[r10_const_map_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(expect_bytes).is_ok(),
        "{}: bytes expectation {expect_bytes:?} failed: {rep:?}",
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "{}: work ratio {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_work
    );
}

#[test]
fn test_01_total_const_maps_4way_differential_and_stripped_elf_under_1mb() -> Res {
    let rep = verify_differential_with_mode(
        "r10_total_const_maps_4way",
        TOTAL_MAP_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "kernel vs pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.kernel_canonical, rep.jit_post_pe_canonical,
        "kernel vs post-PE JIT mismatch"
    );
    assert_eq!(
        rep.kernel_canonical, rep.aot_canonical,
        "kernel vs AOT ELF mismatch"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let guard = TempDirGuard::new("elf_audit")?;
    let elf_path = guard.0.join("total_const_maps_bin");
    let unit = compile_source_with_mode(
        "r10_total_const_maps_elf",
        TOTAL_MAP_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    let mut build_cfg = BuildConfig::new(elf_path.clone());
    build_cfg.strip = true;
    let _ = build_aot(&unit, &build_cfg)?;
    let elf_bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "stripped ELF retained debug sections");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "stripped ELF contained RPATH/RUNPATH"
    );

    let run = Command::new(&elf_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(
        run.status.success(),
        "AOT binary failed: status={:?} stderr={}",
        run.status,
        String::from_utf8_lossy(&run.stderr)
    );
    let stdout = String::from_utf8_lossy(&run.stdout).trim().to_owned();
    assert_eq!(
        stdout, rep.kernel_canonical,
        "AOT ELF stdout ({stdout}) != kernel ({})",
        rep.kernel_canonical
    );

    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, rep.kernel_canonical);
    assert_eq!(jit_out.live_objects, 0, "live_objects() != 0");
    eprintln!(
        "[4way] r10_total_const_maps: canonical={} stripped_elf={} bytes debug={} rpaths=0 live_objects=0",
        rep.aot_canonical, audit.total_bytes, audit.debug_bytes
    );
    Ok(())
}

#[test]
fn test_02_total_const_maps_pmu_zero_heap_scaling() -> Res {
    let (jit, syms) = compile_post_pe_jit(
        TOTAL_MAP_SRC,
        &["bench_total_lookups", "bench_single_const"],
    )?;
    let (loop_sym, const_sym) = (syms[0], syms[1]);
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));

    let linear_rep = check_scaling(
        "total_const_maps_lookup_512_to_4096",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out = jit.call_by_name_owned(loop_sym, &mut ctx.borrow_mut(), &[arg]);
            assert!(out.is_ok(), "bench_total_lookups failed: {:?}", out.err());
            if let Ok(w) = out {
                black_box(&w);
                let rel = ctx.borrow_mut().heap.release(w);
                assert!(rel.is_ok(), "release failed: {:?}", rel.err());
            }
        },
    )?;
    assert_eq!(ctx.borrow().heap.live_objects(), 0, "linear scaling leaked");
    assert_scaling_report(&linear_rep, BytesExpectation::ExpectZero, PREFERRED_RATIO);

    let o1_rep = check_scaling(
        "total_const_maps_o1_single_const",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            for _ in 0..256 {
                let out = jit.call_by_name_owned(const_sym, &mut ctx.borrow_mut(), &[arg]);
                assert!(out.is_ok(), "bench_single_const failed: {:?}", out.err());
                if let Ok(w) = out {
                    black_box(&w);
                    let rel = ctx.borrow_mut().heap.release(w);
                    assert!(rel.is_ok(), "release failed: {:?}", rel.err());
                }
            }
        },
    )?;
    assert_eq!(ctx.borrow().heap.live_objects(), 0, "o1 scaling leaked");
    assert_scaling_report(&o1_rep, BytesExpectation::ExpectZero, O1_MAX_RATIO);
    Ok(())
}

#[test]
fn test_03_fail_closed_pmu_negative_controls() -> Res {
    let quad_res = check_scaling(
        "neg_ctrl_quadratic_work",
        128,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    match quad_res {
        Err(_) => {}
        Ok(rep) => {
            assert!(
                rep.work_ratio > HARD_LIMIT_RATIO,
                "negative control failed: quadratic work_ratio {:.2}x <= {:.1}x",
                rep.work_ratio,
                HARD_LIMIT_RATIO
            );
        }
    }

    let alloc_rep = check_scaling_allocating(
        "neg_ctrl_expect_zero_fails_on_alloc",
        1_024,
        SAMPLES,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "negative control failed: allocating closure passed ExpectZero"
    );

    let zero_rep = check_scaling(
        "neg_ctrl_must_alloc_fails_on_zero",
        2_048,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(black_box(i));
            }
            black_box(s)
        },
    )?;
    assert!(
        zero_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "negative control failed: zero-alloc closure passed MustAllocate"
    );
    Ok(())
}
