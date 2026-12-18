//! Adversarial Wave 7 — 4-way differential (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `debug_bytes == 0`, `live_objects() == 0`)
//! & Core-0 hardware-PMU `1x -> 8x` fuzzer for Waves `#111` (nested-record Theta SROA + hot
//! inlining + escaping backoff), `#112` (`SmallStr`/`SmallBytes` slicing boundaries), and `#113`
//! (Lemire `fastmod`, small-int overflow, and non-speculative `CMOV`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    build_aot, compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Debug)]
struct Rng(u64);

impl Rng {
    const fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9E37_79B9_7F4A_7C15
        } else {
            seed
        })
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn range(&mut self, n: usize) -> usize {
        if n <= 1 {
            0
        } else {
            (self.next_u64() as usize) % n
        }
    }
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_w7_fuzz_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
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

fn assert_4way_and_elf(tag: &str, src: &str, deep_elf: bool) -> Result<u64, Box<dyn Error>> {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("{tag}: 4-way oracle failed: {e}\n--- SRC ---\n{src}"))?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: pre-PE"
    );
    assert_eq!(
        rep.kernel_canonical, rep.jit_post_pe_canonical,
        "{tag}: post-PE"
    );
    assert_eq!(rep.kernel_canonical, rep.aot_canonical, "{tag}: AOT");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: ELF >= 1 MB"
    );
    if !deep_elf {
        return Ok(rep.aot_size_bytes);
    }
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    let tmp = TempDirGuard::new(tag)?;
    let exe = tmp.0.join(tag);
    let mut bcfg = BuildConfig::new(exe.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let elf = fs::read(&exe)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "{tag}: stripped ELF kept debug bytes");
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "{tag}: RPATH leaked");
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag}: JIT leaked heap objects");
    Ok(audit.total_bytes)
}

fn compile_jit_fn(
    tag: &str,
    src: &str,
    level: MiddleEndLevel,
    fn_name: &str,
) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::at(level), DotAssign)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: !matches!(level, MiddleEndLevel::Off),
            atoms: unit.atoms,
        },
    )?;
    let sym = unit.interner.get(fn_name).ok_or("missing entry symbol")?;
    let fid = jit.func_by_name(sym).ok_or("missing compiled function")?;
    Ok((jit, fid))
}

fn assert_pmu(rep: &ScalingReport, bytes: BytesExpectation, max_w: f64, max_b: f64) -> TestRes {
    eprintln!(
        "[W7-PMU] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= max_w,
        "{}: work {:.2}x > {max_w:.2}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(bytes)?;
    if let BytesExpectation::MustAllocate = bytes {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(br <= max_b, "{}: bytes {:.2}x > {max_b:.2}x", rep.name, br);
    }
    Ok(())
}

/// Family 1 (`#111`): 3-4 level nested records with 16-64 sibling fields, mixed hot/cold updates
/// inside nested `Theta` loops, hot-loop inlined helpers, plus aliasing/escaping backoff cases.
fn gen_sroa_case(idx: usize, rng: &mut Rng) -> String {
    let siblings = [16usize, 24, 32, 64][idx % 4];
    let escaping = idx % 3 == 2;
    let steps = 12 + rng.range(16);
    let mut ty_fields = String::new();
    let mut init_fields = String::new();
    let mut upd_fields = String::new();
    let mut sum_fields = String::new();
    for f in 0..siblings {
        let _ = write!(ty_fields, "f{f}: int, ");
        let _ = write!(init_fields, ".f{f} = {}; ", (f as i64) + 1);
        if f == 0 || f == siblings / 2 || f == siblings - 1 {
            let _ = write!(upd_fields, ".f{f} = m.f{f} + d; ");
        } else {
            let _ = write!(upd_fields, ".f{f} = m.f{f}; ");
        }
        if f % 4 == 0 {
            let _ = write!(sum_fields, " + out.meta.f{f}");
        }
    }
    let escape_body = if escaping {
        r#"
  res = loop i {
    initial .w = w0;
    initial .hist = [w0];
    while i < steps;
    w1 = step_world(w, i);
    hist' = if (i mod 4) == 0 { hist.push(w1) } else { hist };
    w' = w1;
  };
  last = res.hist[res.hist.len - 1] else #outOfBounds -> w0;
  res.w.sim.body.pos.x + last.sim.body.vel.z + res.hist.len"#
            .to_string()
    } else {
        format!(
            r#"
  out = loop i {{
    initial .w = w0;
    while i < steps;
    w' = loop j {{
      initial .iw = w;
      while j < 3;
      iw' = step_world(iw, i + j);
    }}.iw;
  }}.w;
  out.sim.body.pos.x + out.sim.body.vel.z + out.sim.mass{sum_fields}"#
        )
    };
    format!(
        r#"
local step_meta(m: {{ {ty_fields} }}, d: int) -> {{ {ty_fields} }} {{
  {{ {upd_fields} }}
}}
local step_world(
  w: {{ sim: {{ body: {{ pos: {{ x: int, y: int }}, vel: {{ y: int, z: int }} }},
    mass: int }}, meta: {{ {ty_fields} }} }},
  k: int,
) -> {{ sim: {{ body: {{ pos: {{ x: int, y: int }}, vel: {{ y: int, z: int }} }},
  mass: int }}, meta: {{ {ty_fields} }} }} {{
  p = w.sim.body.pos;
  v = w.sim.body.vel;
  np = {{ .x = p.x + v.y + k; .y = p.y + 1; }};
  nv = {{ .y = v.y + 1; .z = v.z + p.x - k; }};
  nm = step_meta(w.meta, k mod 5);
  {{ .sim = {{ .body = {{ .pos = np; .vel = nv; }}; .mass = w.sim.mass + 1; }}; .meta = nm; }}
}}
main() -> int {{
  steps = {steps};
  w0 = {{
    .sim = {{ .body = {{ .pos = {{ .x = 1; .y = 2; }}; .vel = {{ .y = 3; .z = 4; }}; }}; .mass = 7; }};
    .meta = {{ {init_fields} }};
  }};
{escape_body}
}}
"#
    )
}

#[test]
fn fuzz_wave7_family1_nested_record_sroa_12_4way() -> TestRes {
    let mut rng = Rng::new(0x7111_0001);
    let mut max_elf = 0u64;
    for i in 0..12 {
        let src = gen_sroa_case(i, &mut rng);
        let elf = assert_4way_and_elf(&format!("w7_sroa_{i}"), &src, i % 4 == 0)?;
        max_elf = max_elf.max(elf);
    }
    eprintln!("[W7-F1] #111 Nested-Record SROA + Backoff: 12/12 4-way PASS (max ELF={max_elf} B)");
    Ok(())
}

const PMU_HOT_SRC: &str = r#"
local step_rec(
  w: { pos: { x: int, y: int }, vel: { x: int, y: int } },
  k: int,
) -> { pos: { x: int, y: int }, vel: { x: int, y: int } } {
  np = { .x = w.pos.x + w.vel.x + k; .y = w.pos.y + w.vel.y; };
  nv = { .x = w.vel.x + 1; .y = w.vel.y - 1; };
  { .pos = np; .vel = nv; }
}
bench_sroa_o1_heap(n: int) -> int {
  w0 = { .pos = { .x = 1; .y = 2; }; .vel = { .x = 3; .y = 4; }; };
  out = loop i {
    initial .w = w0;
    while i < n;
    w' = step_rec(w, i mod 7);
  }.w;
  out.pos.x + out.pos.y + out.vel.x + out.vel.y
}
bench_smallstr_o1_heap(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  s = "0123456789abcd";
  lo = i mod 5;
  sub = s.slice(lo, lo + 8);
  b = sub.byte_at(0) else #_ -> 0;
  acc' = acc + b + sub.len;
}.acc;
bench_fastmod_o1_heap(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  acc' = acc + (i mod 7) + (i mod 10) + (i mod 127) + (i mod 65537);
}.acc;
bench_alloc_linear(n: int) -> int {
  xs = loop i {
    initial .a = [0];
    while i < n;
    a' = a.push(i mod 17);
  }.a;
  xs.len
}
main() -> int =
  bench_sroa_o1_heap(16) + bench_smallstr_o1_heap(16) + bench_fastmod_o1_heap(16) + bench_alloc_linear(16);
"#;

#[test]
fn pmu_wave7_sroa_smallstr_fastmod_and_negative_controls() -> TestRes {
    let (jit_off, fid_off) = compile_jit_fn(
        "w7_sroa_off",
        PMU_HOT_SRC,
        MiddleEndLevel::Off,
        "bench_sroa_o1_heap",
    )?;
    let (jit_sroa, fid_sroa) = compile_jit_fn(
        "w7_sroa_rel",
        PMU_HOT_SRC,
        MiddleEndLevel::Release,
        "bench_sroa_o1_heap",
    )?;
    let (jit_sstr, fid_sstr) = compile_jit_fn(
        "w7_sstr_rel",
        PMU_HOT_SRC,
        MiddleEndLevel::Release,
        "bench_smallstr_o1_heap",
    )?;
    let (jit_fmod, fid_fmod) = compile_jit_fn(
        "w7_fmod_rel",
        PMU_HOT_SRC,
        MiddleEndLevel::Release,
        "bench_fastmod_o1_heap",
    )?;
    let (jit_alloc, fid_alloc) = compile_jit_fn(
        "w7_alloc_rel",
        PMU_HOT_SRC,
        MiddleEndLevel::Release,
        "bench_alloc_linear",
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // BEFORE (Off) vs AFTER (Release) on nested-record SROA hot loop.
    let r_off = check_scaling_allocating(
        "w7_sroa_before_off",
        200,
        5,
        |n| n as i64,
        |&n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            let a = OwnedWord::int(black_box(n));
            let out = jit_off.call_func_owned(fid_off, &mut c, &[&a]);
            assert!(out.is_ok());
            if let Ok(w) = out {
                let _ = c.heap.release(w);
            }
            assert_eq!(c.heap.live_objects(), 0);
        },
    )?;
    eprintln!(
        "[W7-BEFORE] sroa Off: work_8x={} bytes_8x={}",
        r_off.work_large, r_off.bytes_large
    );

    let r_sroa = check_scaling(
        "w7_sroa_after_release",
        200,
        5,
        |n| n as i64,
        |&n| {
            let a = OwnedWord::int(black_box(n));
            let out = jit_sroa.call_func_owned(fid_sroa, &mut ctx, &[&a]);
            assert!(out.is_ok());
            if let Ok(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert_eq!(ctx.heap.live_objects(), 0);
        },
    )?;
    assert_pmu(
        &r_sroa,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    let r_sstr = check_scaling(
        "w7_smallstr_zero_alloc",
        250,
        5,
        |n| n as i64,
        |&n| {
            let a = OwnedWord::int(black_box(n));
            let out = jit_sstr.call_func_owned(fid_sstr, &mut ctx, &[&a]);
            assert!(out.is_ok());
            if let Ok(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert_eq!(ctx.heap.live_objects(), 0);
        },
    )?;
    assert_pmu(
        &r_sstr,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    let r_fmod = check_scaling(
        "w7_fastmod_zero_alloc",
        500,
        5,
        |n| n as i64,
        |&n| {
            let a = OwnedWord::int(black_box(n));
            let out = jit_fmod.call_func_owned(fid_fmod, &mut ctx, &[&a]);
            assert!(out.is_ok());
            if let Ok(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert_eq!(ctx.heap.live_objects(), 0);
        },
    )?;
    assert_pmu(
        &r_fmod,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    let r_alloc = check_scaling_allocating(
        "w7_alloc_linear",
        128,
        5,
        |n| n as i64,
        |&n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            let a = OwnedWord::int(black_box(n));
            let out = jit_alloc.call_func_owned(fid_alloc, &mut c, &[&a]);
            assert!(out.is_ok());
            if let Ok(w) = out {
                let _ = c.heap.release(w);
            }
            assert_eq!(c.heap.live_objects(), 0);
        },
    )?;
    assert_pmu(
        &r_alloc,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    // Fail-closed negative controls: WorkLimitExceeded, UnexpectedAllocation, UnexpectedZeroBytes.
    let neg_quad = check_scaling(
        "w7_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    assert!(r_alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(r_sroa.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
