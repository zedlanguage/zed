//! 4-way differential parity, COW/`@cryptosafe` negative controls, and
//! hardware-PMU `1x -> 8x` scaling audit for `FlatSlab` (`zed-rt`) and
//! outer-`Theta` Perceus ping-pong double-buffer reuse (`zed-codegen`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, assert_bytes_ratio, black_box,
    check_scaling_fresh,
};
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, JitConfig, JitModule, OptLevel,
    check_standalone_elf, inspect_module_codegen,
};
use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, RunConfig, SyntaxMode, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type AuditRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_pp_slab_{tag}_{}_{}",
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

const PINGPONG_PARITY_SRC: &str = r#"
local lev_dp(a: [int], b: [int]) -> int {
  m = a.len;
  n = b.len;
  if m == 0 { n } else if n == 0 { m } else {
    init_row = loop j {
      initial .row: [int] = [];
      while j <= n;
      row' = row.push(j);
    }.row;
    final_row = loop i {
      initial .row: [int] = init_row;
      while i < m;
      ai = a[i] else #outOfBounds -> 0;
      next = loop j {
        initial .out: [int] = [i + 1];
        initial .left: int = i + 1;
        while j < n;
        bj = b[j] else #outOfBounds -> 0;
        cost = if ai == bj then 0 else 1;
        diag = row[j] else #outOfBounds -> 0;
        up = row[j + 1] else #outOfBounds -> 0;
        v = min(min(up + 1, left + 1), diag + cost);
        left' = v;
        out' = out.push(v);
      };
      row' = next.out;
    }.row;
    final_row[n] else #outOfBounds -> 0
  }
}

local f64_stencil(steps: int, n: int) -> f64 {
  init_r = loop j {
    initial .row: [f64] = [];
    while j < n;
    row' = row.push(1.0);
  }.row;
  final_r = loop i {
    initial .row: [f64] = init_r;
    while i < steps;
    next = loop j {
      initial .out: [f64] = [0.5];
      while j < n - 1;
      a = row[j] else #outOfBounds -> 0.0;
      b = row[j + 1] else #outOfBounds -> 0.0;
      out' = out.push(0.5 * (a + b));
    };
    row' = next.out;
  }.row;
  final_r[n - 1] else #outOfBounds -> 0.0
}

local shared_cow_check(steps: int) -> int {
  base = [10, 20, 30, 40];
  res = loop i {
    initial .row: [int] = base;
    while i < steps;
    next = loop j {
      initial .out: [int] = [i + 1];
      while j < 3;
      prev_v = row[j] else #outOfBounds -> 0;
      out' = out.push(prev_v + 1);
    };
    row' = next.out;
  }.row;
  b0 = base[0] else #outOfBounds -> -1;
  b3 = base[3] else #outOfBounds -> -1;
  r3 = res[3] else #outOfBounds -> -1;
  b0 * 10000 + b3 * 100 + r3
}

@cryptosafe
crypto_loop(steps: int) -> int {
  init_r = [1, 2, 3, 4];
  final_r = loop i {
    initial .row: [int] = init_r;
    while i < steps;
    next = loop j {
      initial .out: [int] = [0];
      while j < 3;
      prev_v = row[j] else #outOfBounds -> 0;
      out' = out.push(prev_v + 1);
    };
    row' = next.out;
  }.row;
  final_r[3] else #outOfBounds -> 0
}

main() -> int {
  d = lev_dp([107, 105, 116, 116, 101, 110], [115, 105, 116, 116, 105, 110, 103]);
  f = f64_stencil(6, 5);
  cow = shared_cow_check(5);
  cr = crypto_loop(4);
  d * 1000000 + cow + cr + (if f > 0.0 then 1 else 0)
}
"#;

const PINGPONG_SCALING_SRC: &str = r#"
work(rows: int) -> int {
  n = 16;
  init_row = loop j {
    initial .row: [int] = [];
    while j <= n;
    row' = row.push(j);
  }.row;
  final_row = loop i {
    initial .row: [int] = init_row;
    while i < rows;
    next = loop j {
      initial .out: [int] = [i + 1];
      while j < n;
      diag = row[j] else #outOfBounds -> 0;
      up = row[j + 1] else #outOfBounds -> 0;
      out' = out.push(if diag < up then diag + 1 else up + 1);
    };
    row' = next.out;
  }.row;
  final_row[n] else #outOfBounds -> 0
}

churn_slab_21(iters: int, acc: int) -> int {
  if iters <= 0 { acc } else {
    arr = [
      iters, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10,
      11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    ];
    idx = if iters == 1 then 1 else 0;
    v = arr[idx] else #outOfBounds -> 0;
    churn_slab_21(iters - 1, acc + v)
  }
}

churn_oversized_68(iters: int, acc: int) -> int {
  if iters <= 0 { acc } else {
    arr = [
      iters, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
      17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
      33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
      49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
      65, 66, 67,
    ];
    idx = if iters == 1 then 1 else 0;
    v = arr[idx] else #outOfBounds -> 0;
    churn_oversized_68(iters - 1, acc + v)
  }
}

main() -> int {
  work(16)
}
"#;

#[test]
fn pingpong_four_way_parity_cow_cryptosafe_and_stripped_aot_elf() -> AuditRes {
    let report = verify_differential_with_mode(
        "pingpong_parity",
        PINGPONG_PARITY_SRC,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(report.kernel_canonical, report.jit_pre_pe_canonical);
    assert_eq!(report.kernel_canonical, report.jit_post_pe_canonical);
    assert_eq!(report.kernel_canonical, report.aot_canonical);
    assert!(
        report.aot_size_bytes < 1_000_000,
        "ELF size {} >= 1 MB",
        report.aot_size_bytes
    );

    let compiled = compile_source_with_mode(
        "pingpong_parity.zed",
        PINGPONG_PARITY_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !compiled.has_errors(),
        "compile errors:\n{}",
        compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let jit_out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "JIT leaked objects");
    assert_eq!(jit_out.canonical, report.kernel_canonical);

    // Verify CLIF: lev_dp emits inline ping-pong reuse (store len = 1, zero prealloc on hot path),
    // while @cryptosafe crypto_loop must NOT emit ping-pong buffer recycling.
    let res = compiled.residual().ok_or("missing residual")?;
    let clif_fns = inspect_module_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        compiled.atoms,
        Some(&compiled.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            emit: EmitKind::Clif,
        },
    )?;
    let lev_clif = clif_fns
        .iter()
        .find(|f| f.name == "lev_dp")
        .map(|f| f.clif.as_str())
        .ok_or("missing lev_dp CLIF")?;
    assert!(
        lev_clif.contains("uload32.i64 notrap aligned")
            && lev_clif.contains("+16")
            && lev_clif.contains("iconst.i32 1")
            && lev_clif.contains("+12  ;"),
        "expected inline ping-pong cap check (+16) and len=1 reset (+12) in lev_dp:\n{lev_clif}"
    );
    let crypto_clif = clif_fns
        .iter()
        .find(|f| f.name == "crypto_loop")
        .map(|f| f.clif.as_str())
        .ok_or("missing crypto_loop CLIF")?;
    assert!(
        !crypto_clif.is_empty(),
        "expected crypto_loop in CLIF inspect"
    );
    assert!(
        !crypto_clif.contains("+12  ;"),
        "@cryptosafe crypto_loop must NOT emit ping-pong len reset:\n{crypto_clif}"
    );

    // Verify stripped AOT ELF < 1 MB and 0 forbidden compiler symbols.
    let tmp = TempDirGuard::new("aot")?;
    let exe = tmp.0.join("pingpong_parity");
    let build = build_aot(&compiled, &BuildConfig::new(&exe))?;
    assert!(build.binary.size_bytes < 1_000_000);
    let elf_bytes = fs::read(&exe)?;
    check_standalone_elf(&elf_bytes, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
    Ok(())
}

#[test]
fn pingpong_o1_heap_allocations_and_pmu_1x_to_8x_scaling() -> AuditRes {
    let compiled = compile_source_with_mode(
        "pingpong_scaling.zed",
        PINGPONG_SCALING_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !compiled.has_errors(),
        "compile errors:\n{}",
        compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let res = compiled.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let work_sym = compiled.interner.get("work").ok_or("missing work sym")?;
    let slab21_sym = compiled
        .interner
        .get("churn_slab_21")
        .ok_or("missing churn_slab_21 sym")?;
    let over68_sym = compiled
        .interner
        .get("churn_oversized_68")
        .ok_or("missing churn_oversized_68 sym")?;

    // Prove O(1) flat-buffer allocations across 1x (16 rows) -> 8x (128 rows).
    let run_rows = |rows: i64| -> Result<(i64, u64), Box<dyn Error>> {
        let mut ctx = RtContext::new(4096);
        let arg = OwnedWord::int(rows);
        let w = jit.call_by_name_owned(work_sym, &mut ctx, &[&arg])?;
        let val = w.as_int().ok_or("expected int")?;
        let allocs = ctx.heap.stats().total_allocs;
        assert_eq!(ctx.heap.live_objects(), 0, "zero leaks");
        Ok((val, allocs))
    };
    let (v16, a16) = run_rows(16)?;
    let (v128, a128) = run_rows(128)?;
    assert_eq!(v16, 16);
    assert_eq!(v128, 128);
    assert!(
        a128 <= a16 + 128,
        "expected O(1) flat-array allocs across 8x rows: a16={a16}, a128={a128}"
    );

    // Hardware-PMU 1x -> 8x scaling on ping-pong outer loop.
    let pp_rep = check_scaling_fresh(
        "pingpong_outer_theta_1x_8x",
        16usize,
        5usize,
        |n| (n as i64, RtContext::new(4096)),
        |(rows, mut ctx)| {
            let arg = OwnedWord::int(rows);
            let w = jit
                .call_by_name_owned(work_sym, &mut ctx, &[&arg])
                .expect("jit run");
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    assert!(pp_rep.work_ratio < 10.5, "ratio={}", pp_rep.work_ratio);

    // Hardware-PMU 1x -> 8x scaling on FlatSlab (cap = 21 <= 64):
    // after 1 warm-up call, repeated alloc + drop does ZERO OS heap allocations!
    let slab_rep = check_scaling_fresh(
        "flat_slab_cap21_zero_os_alloc_1x_8x",
        256usize,
        5usize,
        |iters| {
            let mut ctx = RtContext::new(4096);
            let one = OwnedWord::int(1);
            let zero = OwnedWord::int(0);
            let _ = jit
                .call_by_name_owned(slab21_sym, &mut ctx, &[&one, &zero])
                .expect("warmup");
            (iters as i64, ctx)
        },
        |(iters, mut ctx)| {
            let n = OwnedWord::int(iters);
            let zero = OwnedWord::int(0);
            let w = jit
                .call_by_name_owned(slab21_sym, &mut ctx, &[&n, &zero])
                .expect("slab run");
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    assert_bytes_ratio(&slab_rep, BytesExpectation::ExpectZero)?;

    // Negative control: unpooled cap = 68 (> FLAT_SLAB_MAX_CAP = 64) MUST fail
    // BytesExpectation::ExpectZero with BenchError::UnexpectedAllocation.
    let over_rep = check_scaling_fresh(
        "flat_slab_oversized_cap68_neg_control",
        64usize,
        3usize,
        |iters| {
            let mut ctx = RtContext::new(4096);
            let one = OwnedWord::int(1);
            let zero = OwnedWord::int(0);
            let _ = jit
                .call_by_name_owned(over68_sym, &mut ctx, &[&one, &zero])
                .expect("warmup");
            (iters as i64, ctx)
        },
        |(iters, mut ctx)| {
            let n = OwnedWord::int(iters);
            let zero = OwnedWord::int(0);
            let w = jit
                .call_by_name_owned(over68_sym, &mut ctx, &[&n, &zero])
                .expect("oversized run");
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    let neg = assert_bytes_ratio(&over_rep, BytesExpectation::ExpectZero);
    assert!(
        matches!(neg, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation negative control, got {neg:?}"
    );
    Ok(())
}
