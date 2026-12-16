//! Wave O27: ML compiler-pushdown 4-way differential parity (`zed-kernel ==
//! Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`), zero compiler
//! symbols, `live_objects() == 0`, and hardware-PMU `1x -> 8x` dual-metric
//! scaling + negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r10_o27_{tag}_{}_{seq}", std::process::id()));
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

/// Pure-Zed ML suite exercising Q4xQ8 GEMV, FlatLinear (Fwd/Dw/Dx/Db),
/// RMSNorm, AdamW, ElemF64Map, TruncF64ToInt, Pow2IntToF64, ExpF64, and
/// MultiHeadAttnStep without any hardcoded benchmark names or sizes.
const ML_PARITY_SRC: &str = r#"
struct Q4Mat { rows: int, cols: int, scales: [f64], qs: [int] }
struct Q8Vec { scales: [f64], qs: [int] }
struct ParamOpt { w: [f64], m: [f64], v: [f64] }
struct KvCache { k: [f64], v: [f64] }
local get_f(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
local get_i(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> 0;
local trunc_i(x: f64) -> int {
  neg = x < 0.0; mag = if neg then 0.0 - x else x;
  top = loop step {
    initial .p = 1.0; initial .k = 0; initial .b = 1; while step < 53 && p * 2.0 <= mag; p' = p * 2.0;
    k' = k + 1; b' = b * 2; };
  res = loop step {
    initial rem = mag; initial p = top.p; initial .acc = 0; initial bit = top.b; while step <= top.k;
    take = rem >= p;
    rem' = if take then rem - p else rem; acc' = if take then acc + bit else acc; p' = p * 0.5;
    bit' = bit div 2; }.acc;
  if neg then 0 - res else res
}
local pow2_f(k: int) -> f64 {
  neg = k < 0; n = if neg then 0 - k else k; base = if neg then 0.5 else 2.0;
  loop step {
    initial .acc = 1.0; initial b = base; initial e = n; while step < 64 && e > 0;
    acc' = if bitAnd(e, 1) == 1 then acc * b else acc; b' = b * b; e' = shr(e, 1);
  }.acc
}
local exp_f(x: f64) -> f64 {
  cx = if x < -700.0 then -700.0 else if x > 700.0 then 700.0 else x; s = cx * 1.4426950408889634;
  k = trunc_i(if s >= 0.0 then s + 0.5 else s - 0.5); r = cx - f64(k) * 0.6931471805599453;
  p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * (1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * (1.0 / 362880.0 + r / 3628800.0)))))))));
  p * pow2_f(k)
}
local gemv_q4_q8(w: Q4Mat, x: Q8Vec) -> [f64] {
  nb = w.cols div 4;
  loop r {
    initial .out: [f64] = []; while r < w.rows;
    s = loop b {
      initial .acc = 0.0; while b < nb; dw = get_f(w.scales, r * nb + b); dx = get_f(x.scales, b);
      qb = (r * nb + b) * 2; xb = b * 4;
      isum = loop j {
        initial .tot = 0; while j < 2; byte = get_i(w.qs, qb + j);
        lo = bitAnd(byte, 15) - 8; hi = bitAnd(shr(byte, 4), 15) - 8;
        tot' = tot + lo * get_i(x.qs, xb + j * 2) + hi * get_i(x.qs, xb + j * 2 + 1);
      }.tot; acc' = acc + dw * dx * f64(isum); }.acc; out' = out.push(s);
  }.out
}
local rms_norm(x: [f64], w: [f64]) -> [f64] {
  n = x.len;
  ss = loop i {
    initial .s = 0.0; while i < n; v = get_f(x, i); s' = s + v * v; }.s;
  inv = 1.0 / sqrt(ss / f64(n) + 0.00001);
  loop i {
    initial .out: [f64] = []; while i < n; out' = out.push(get_f(x, i) * inv * get_f(w, i));
  }.out
}
local linear_fwd(x: [f64], w: [f64], b: [f64], batch: int, in_d: int, out_d: int) -> [f64] = loop bi {
  initial .y: [f64] = []; while bi < batch;
  y' = loop o {
    initial .yo = y; while o < out_d;
    s = loop k {
      initial .acc = get_f(b, o); while k < in_d;
      acc' = acc + get_f(x, bi * in_d + k) * get_f(w, k * out_d + o); }.acc; yo' = yo.push(s); }.yo;
}.y;
local linear_dw(x: [f64], dy: [f64], batch: int, in_d: int, out_d: int) -> [f64] = loop k {
  initial .dw: [f64] = []; while k < in_d;
  dw' = loop o {
    initial .dwo = dw; while o < out_d;
    s = loop bi {
      initial .acc = 0.0; while bi < batch;
      acc' = acc + get_f(x, bi * in_d + k) * get_f(dy, bi * out_d + o); }.acc; dwo' = dwo.push(s);
  }.dwo; }.dw;
local linear_dx(dy: [f64], w: [f64], batch: int, in_d: int, out_d: int) -> [f64] = loop bi {
  initial .dx: [f64] = []; while bi < batch;
  dx' = loop k {
    initial .dxk = dx; while k < in_d;
    s = loop o {
      initial .acc = 0.0; while o < out_d;
      acc' = acc + get_f(dy, bi * out_d + o) * get_f(w, k * out_d + o); }.acc; dxk' = dxk.push(s);
  }.dxk; }.dx;
local linear_db(dy: [f64], batch: int, out_d: int) -> [f64] = loop o {
  initial .db: [f64] = []; while o < out_d;
  s = loop bi {
    initial .acc = 0.0; while bi < batch; acc' = acc + get_f(dy, bi * out_d + o); }.acc;
  db' = db.push(s); }.db;
local pow_i(base: f64, e: int) -> f64 = loop i {
  initial .r = 1.0; while i < e; r' = r * base; }.r;
local adamw_step(po: ParamOpt, grad: [f64], step: int) -> ParamOpt {
  n = po.w.len; bc1 = 1.0 - pow_i(0.9, step); bc2 = 1.0 - pow_i(0.999, step);
  lp = loop i {
    initial .nw: [f64] = []; initial .nm: [f64] = []; initial .nv: [f64] = []; while i < n;
    g = get_f(grad, i); m1 = 0.9 * get_f(po.m, i) + 0.1 * g;
    v1 = 0.999 * get_f(po.v, i) + 0.001 * g * g; mh = m1 / bc1; vh = v1 / bc2;
    w1 = get_f(po.w, i) * (1.0 - 0.01 * 0.01) - 0.01 * mh / (sqrt(vh) + 1.0e-8);
    nw' = nw.push(w1); nm' = nm.push(m1); nv' = nv.push(v1); };
  ParamOpt(w: lp.nw, m: lp.nm, v: lp.nv)
}
local sq_map(xs: [f64]) -> [f64] = loop i {
  initial .out: [f64] = []; while i < xs.len; v = get_f(xs, i); out' = out.push(v * v + 0.5 * v); }.out;
local attn_step(q: [f64], kv: KvCache, win_len: int) -> [f64] {
  scale = 1.0 / sqrt(f64(2));
  loop h {
    initial .out: [f64] = []; while h < 2; ho = h * 2;
    sc = loop t {
      initial .arr: [f64] = []; initial .mx = -1.0e30; while t < win_len;
      dot = loop d {
        initial .s = 0.0; while d < 2; s' = s + get_f(q, ho + d) * get_f(kv.k, t * 4 + ho + d);
      }.s * scale; arr' = arr.push(dot); mx' = if dot > mx then dot else mx; };
    ex = loop t {
      initial .arr: [f64] = []; initial .esum = 0.0; while t < win_len;
      e = exp_f(get_f(sc.arr, t) - sc.mx); arr' = arr.push(e); esum' = esum + e; }; inv = 1.0 / ex.esum;
    out' = loop d {
      initial .o = out; while d < 2;
      val = loop t {
        initial .s = 0.0; while t < win_len;
        s' = s + get_f(ex.arr, t) * inv * get_f(kv.v, t * 4 + ho + d); }.s; o' = o.push(val); }.o;
  }.out
}
make_vec(n: int) -> [f64] = loop i {
  initial .out: [f64] = []; while i < n; out' = out.push(f64(i mod 17 - 8) * 0.125); }.out;
bench_rms(x: [f64], w: [f64]) -> int {
  y = rms_norm(x, w);
  trunc_i(get_f(y, 0) * 1000.0)
}
bench_exp_o1(n: int) -> int = trunc_i(exp_f(f64(n mod 7) * 0.1) * 1000.0);
main() -> int {
  w4 = Q4Mat(rows: 2, cols: 4, scales: [0.5, 0.25], qs: [137, 153, 121, 136]);
  x8 = Q8Vec(scales: [0.25], qs: [4, -2, 6, 3]); q4y = gemv_q4_q8(w4, x8); x = [1.0, 2.0, 3.0, 4.0];
  w = [0.5, 1.0, 1.5, 2.0]; rn = rms_norm(x, w);
  y = linear_fwd(x, [1.0, 0.5, 0.5, 1.0, 0.25, 0.75, 0.75, 0.25], [0.1, 0.2], 1, 4, 2);
  dw = linear_dw(x, y, 1, 4, 2);
  dx = linear_dx(y, [1.0, 0.5, 0.5, 1.0, 0.25, 0.75, 0.75, 0.25], 1, 4, 2); db = linear_db(y, 1, 2);
  ad = adamw_step(ParamOpt(w: x, m: [0.0, 0.0, 0.0, 0.0], v: [0.0, 0.0, 0.0, 0.0]), dx, 1);
  sm = sq_map(y);
  kv = KvCache(k: [0.5, 0.25, -0.5, 0.75, 0.25, 0.5, 0.75, -0.25], v: [1.0, 2.0, 3.0, 4.0, 2.0, 1.0, 4.0, 3.0]);
  at = attn_step(x, kv, 2);
  acc = get_f(q4y, 0) + get_f(q4y, 1) + get_f(rn, 0) + get_f(dw, 0) + get_f(db, 0)
    + get_f(ad.w, 0) + get_f(sm, 0) + get_f(at, 0) + exp_f(0.5);
  trunc_i(acc * 1000.0)
}
"#;

#[test]
fn wave_o27_four_way_differential_parity_and_sub1mb_aot() -> TestRes {
    let report = verify_differential_with_mode(
        "r10_wave_o27_ml_pushdown",
        ML_PARITY_SRC,
        &OracleConfig {
            strip_aot: true,
            ..OracleConfig::default()
        },
        DotAssign,
    )?;
    assert_eq!(report.max_check_executions, 1);
    assert_eq!(
        report.kernel_canonical, report.jit_pre_pe_canonical,
        "zed-kernel != Pre-PE JIT"
    );
    assert_eq!(
        report.jit_pre_pe_canonical, report.jit_post_pe_canonical,
        "Pre-PE JIT != Post-PE JIT"
    );
    assert_eq!(
        report.jit_post_pe_canonical, report.aot_canonical,
        "Post-PE JIT != stripped AOT ELF"
    );

    let unit = compile_source_with_mode(
        "r10_wave_o27.zed",
        ML_PARITY_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    let tmp = TempDirGuard::new("aot_elf")?;
    let exe = tmp.path().join("wave_o27_ml_aot");
    let mut bcfg = BuildConfig::new(&exe);
    bcfg.strip = true;
    let build = build_aot(&unit, &bcfg)?;
    let elf = fs::read(&build.binary.path)?;
    assert!(
        (elf.len() as u64) < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} bytes >= {MAX_STANDALONE_AOT_BYTES}",
        elf.len()
    );
    check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    Ok(())
}

struct VecPairFixture {
    ctx: RefCell<RtContext>,
    x: Option<OwnedWord>,
    w: Option<OwnedWord>,
    base_live: u64,
}

impl VecPairFixture {
    fn build(jit: &JitModule, make_sym: SymId, n: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let arg = OwnedWord::int(n as i64);
        let x_res = jit.call_by_name_owned(make_sym, &mut ctx, &[&arg]);
        assert!(x_res.is_ok(), "make_vec x failed");
        let w_res = jit.call_by_name_owned(make_sym, &mut ctx, &[&arg]);
        assert!(w_res.is_ok(), "make_vec w failed");
        let (x, w) = (x_res.ok(), w_res.ok());
        let base_live = ctx.heap.live_objects();
        Self {
            ctx: RefCell::new(ctx),
            x,
            w,
            base_live,
        }
    }
}

impl Drop for VecPairFixture {
    fn drop(&mut self) {
        let ctx = self.ctx.get_mut();
        if let Some(v) = self.x.take() {
            let _ = ctx.heap.release(v);
        }
        if let Some(v) = self.w.take() {
            let _ = ctx.heap.release(v);
        }
        assert_eq!(ctx.heap.live_objects(), 0, "VecPairFixture heap leak");
    }
}

fn compile_o27_jit() -> Result<(zed_driver::CompiledUnit, JitModule), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "r10_wave_o27_bench.zed",
        ML_PARITY_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((unit, jit))
}

fn assert_pmu_report(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    assert!(
        rep.work_ratio <= max_work,
        "{} work_ratio {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_work
    );
    match bytes {
        BytesExpectation::ExpectZero => {
            assert_eq!(rep.bytes_small, 0, "{} allocated bytes_small", rep.name);
            assert_eq!(rep.bytes_large, 0, "{} allocated bytes_large", rep.name);
        }
        BytesExpectation::MustAllocate => {
            assert!(rep.bytes_large > 0, "{} expected heap allocation", rep.name);
            if let Some(br) = rep.bytes_ratio {
                assert!(
                    br <= max_bytes,
                    "{} bytes_ratio {br:.2}x > {max_bytes:.2}x",
                    rep.name
                );
            }
        }
    }
    Ok(())
}

#[test]
fn wave_o27_pmu_linear_and_o1_scaling_with_negative_controls() -> TestRes {
    let (unit, jit) = compile_o27_jit()?;
    let make_vec = unit.interner.get("make_vec").ok_or("missing make_vec")?;
    let bench_rms = unit.interner.get("bench_rms").ok_or("missing bench_rms")?;
    let bench_exp = unit
        .interner
        .get("bench_exp_o1")
        .ok_or("missing bench_exp_o1")?;

    let rep_rms = check_scaling(
        "o27_rms_norm_256_to_2048",
        256,
        5,
        |n| VecPairFixture::build(&jit, make_vec, n),
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let (Some(x), Some(w)) = (fx.x.as_ref(), fx.w.as_ref()) else {
                return u64::MAX;
            };
            let res = jit.call_by_name_owned(bench_rms, &mut ctx, &[x, w]);
            assert!(res.is_ok(), "bench_rms failed");
            if let Ok(out) = res {
                let v = out
                    .as_ref(&ctx.heap)
                    .ok()
                    .and_then(|r| r.as_word().as_int())
                    .unwrap_or(0);
                assert!(ctx.heap.release(out).is_ok());
                assert_eq!(ctx.heap.live_objects(), fx.base_live);
                black_box(v as u64)
            } else {
                u64::MAX
            }
        },
    )?;
    rep_rms.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
    assert_pmu_report(
        &rep_rms,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    let rep_exp = check_scaling(
        "o27_exp_f64_inline_o1",
        256,
        5,
        |n| {
            (
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                OwnedWord::int(n as i64),
            )
        },
        |(ctx_cell, arg)| {
            let mut ctx = ctx_cell.borrow_mut();
            let res = jit.call_by_name_owned(bench_exp, &mut ctx, &[arg]);
            assert!(res.is_ok(), "bench_exp failed");
            if let Ok(out) = res {
                let v = out
                    .as_ref(&ctx.heap)
                    .ok()
                    .and_then(|r| r.as_word().as_int())
                    .unwrap_or(0);
                assert!(ctx.heap.release(out).is_ok());
                assert_eq!(ctx.heap.live_objects(), 0);
                black_box(v as u64)
            } else {
                u64::MAX
            }
        },
    )?;
    assert_pmu_report(&rep_exp, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // Negative control: quadratic O(n^2) workload must exceed linear cap.
    let neg_res = check_scaling(
        "o27_negative_quadratic",
        64,
        5,
        |n| vec![1.0f64; n],
        |xs| {
            let mut s = 0.0f64;
            for &a in xs {
                for &b in xs {
                    s += a * b;
                }
            }
            black_box(s.to_bits())
        },
    );
    assert!(
        matches!(neg_res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg_res:?}"
    );
    Ok(())
}
