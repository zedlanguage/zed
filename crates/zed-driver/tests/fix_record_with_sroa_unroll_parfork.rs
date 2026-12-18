//! Regression suite, 4-way bit-exact differential oracle, Core-0 Hardware-PMU
//! `1x -> 8x` scaling, and fail-closed negative controls for the Post-PE
//! `RecordWith` (`s with { ... }`) x UMP-3A SROA x 4x Loop Unroll x `ParFork`
//! miscompilation fix.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    build_aot, compile_source_with_mode, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct TempElfGuard(PathBuf);
impl TempElfGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_fix_sroa_{tag}_{}_{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}
impl Drop for TempElfGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct RtFixture {
    n: i64,
    ctx: RefCell<RtContext>,
}
impl RtFixture {
    fn new(n: usize) -> Self {
        Self {
            n: i64::try_from(n).unwrap_or(i64::MAX),
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
        }
    }
}

fn check_four_way(tag: &str, k: &str, pre: &str, post: &str, aot: &str) -> Result<(), String> {
    if k != pre || pre != post || post != aot {
        return Err(format!(
            "[{tag}] 4-way mismatch: k={k} pre={pre} post={post} aot={aot}"
        ));
    }
    Ok(())
}

fn check_elf(tag: &str, total: u64, debug: u64, rpaths: usize) -> Result<(), String> {
    if total >= MAX_STANDALONE_AOT_BYTES || debug != 0 || rpaths != 0 {
        return Err(format!(
            "[{tag}] ELF total={total} debug={debug} rpaths={rpaths}"
        ));
    }
    Ok(())
}

fn check_heap(tag: &str, live: u64, poison: u64) -> Result<(), String> {
    if live != 0 || poison != 0 {
        return Err(format!("[{tag}] live={live} poison={poison}"));
    }
    Ok(())
}

fn verify_case_4way(
    tag: &str,
    src: &str,
    want: Option<&str>,
    elf_audit: bool,
    strict_poison: bool,
) -> Result<String, Box<dyn Error>> {
    let mut unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if unit.has_errors() || unit.diagnostics.warning_count() > 0 {
        return Err(format!("[{tag}] {}", unit.render_diagnostics(DiagFormat::Plain)).into());
    }
    let rep = verify_unit_differential(tag, &mut unit, &OracleConfig::default())?;
    check_four_way(
        tag,
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    )?;
    if let Some(exp) = want
        && rep.aot_canonical != exp
    {
        return Err(format!("[{tag}] got={} want={exp}", rep.aot_canonical).into());
    }
    if rep.aot_size_bytes >= MAX_STANDALONE_AOT_BYTES {
        return Err(format!("[{tag}] AOT ELF {} B >= 1 MB", rep.aot_size_bytes).into());
    }
    let res = unit.residual().ok_or("missing residual unit")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let out = jit.call_entry_owned(&mut rt)?;
    let poison_canon = format_word_canonical(&rt, out.as_ref(&rt.heap)?);
    rt.heap.release(out)?;
    if poison_canon != rep.kernel_canonical {
        return Err(format!("[{tag}] poison mismatch: {poison_canon}").into());
    }
    let poison = if strict_poison {
        rt.heap.unique_poison_trips()
    } else {
        0
    };
    check_heap(tag, rt.heap.live_objects(), poison)?;
    if elf_audit {
        let guard = TempElfGuard::new(tag)?;
        let elf_path = guard.0.join(tag);
        let mut cfg = BuildConfig::new(elf_path.clone());
        cfg.strip = true;
        let _ = build_aot(&unit, &cfg)?;
        let bytes = fs::read(&elf_path)?;
        let audit = check_standalone_elf(
            &bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES),
        )?;
        let rpaths = extract_elf_rpaths(&bytes)?;
        check_elf(tag, audit.total_bytes, audit.debug_bytes, rpaths.len())?;
    }
    Ok(rep.aot_canonical)
}

fn compile_jit_entry(
    tag: &str,
    src: &str,
    entry: &str,
) -> Result<(JitModule, zed_intern::SymId), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual unit")?;
    let sym = unit
        .interner
        .get(entry)
        .ok_or_else(|| format!("entry `{entry}` missing"))?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok((jit, sym))
}

fn run_jit_entry(jit: &JitModule, sym: zed_intern::SymId, fix: &RtFixture) {
    let mut rt = fix.ctx.borrow_mut();
    let arg = OwnedWord::int(fix.n);
    let res = jit.call_by_name_owned(sym, &mut rt, &[&arg]);
    assert!(res.is_ok(), "JIT call failed: {:?}", res.err());
    if let Ok(out) = res {
        let v = out.as_raw_word().as_int().unwrap_or(0);
        assert!(rt.heap.release(out).is_ok());
        assert_eq!(rt.heap.live_objects(), 0);
        black_box(v);
    }
}

fn assert_pmu_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    cap: f64,
) -> Result<(), Box<dyn Error>> {
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > cap {
        return Err(format!("[{}] work {:.2}x > {cap:.2}x", rep.name, rep.work_ratio).into());
    }
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some()
        && rep.metric != WorkMetric::RetiredInstructions
    {
        return Err(format!("[{}] metric={:?}", rep.name, rep.metric).into());
    }
    eprintln!(
        "[PMU-FIX] {}: work={:.2}x ({:?}) bytes={} -> {} B",
        rep.name, rep.work_ratio, rep.metric, rep.bytes_small, rep.bytes_large
    );
    Ok(())
}

fn bug1_source(n: usize) -> String {
    format!(
        "type ScanState = {{ sum: int, hits: int, last: int }};\n\
         local mk_tbl(n: int) -> [int] = loop i {{\n\
           initial .out: [int] = []; while i < n;\n\
           out' = out.push((i * 17 + 5) mod 101);\n\
         }}.out;\n\
         local scan(tbl: [int]) -> int {{\n\
           st = loop i {{\n\
             initial .s: ScanState = {{ .sum = 0; .hits = 0; .last = 0; }};\n\
             while i < tbl.len;\n\
             cur = tbl[i] else #outOfBounds -> 0;\n\
             s' = s with {{ sum = s.sum + cur, hits = s.hits + 1, last = cur }};\n\
           }}.s;\n\
           st.sum + st.hits + st.last\n\
         }}\n\
         main() -> int {{ scan(mk_tbl({n})) }}\n"
    )
}

fn bug2_source(n: usize) -> String {
    format!(
        "type AccRec = {{ x: int, y: int, z: f64, flag: bool }};\n\
         local sroa_stage1(r: AccRec, k: int) -> AccRec =\n\
           r with {{ x = r.x + k + 4, z = r.z + sqrt(f64(k * k + 1)) }};\n\
         local sroa_stage2(r: AccRec) -> AccRec = {{\n\
           .x = r.x + (if r.flag {{ 3 }} else {{ -2 }});\n\
           .y = r.y + r.x; .z = f64(floor(r.z)) + 0.5; .flag = !r.flag;\n\
         }};\n\
         bench_bug2_zero(n: int) -> int {{\n\
           st = loop i {{\n\
             initial .r: AccRec = {{ .x = 4; .y = 0; .z = 1.25; .flag = true; }};\n\
             while i < n; r' = sroa_stage2(sroa_stage1(r, i));\n\
           }}.r;\n\
           st.x + st.y + ceil(st.z)\n\
         }}\n\
         main() -> int {{ bench_bug2_zero({n}) }}\n"
    )
}

const BUG3_PARFORK_SRC: &str = "\
type ScanState = { sum: int, hits: int, last: int };\n\
local mk_tbl(n: int) -> [int] = loop i {\n\
  initial .out: [int] = []; while i < n;\n\
  out' = out.push((i * 17 + 5) mod 101);\n\
}.out;\n\
local scan(tbl: [int]) -> int {\n\
  st = loop i {\n\
    initial .s: ScanState = { .sum = 0; .hits = 0; .last = 0; };\n\
    while i < tbl.len;\n\
    cur = tbl[i] else #outOfBounds -> 0;\n\
    s' = s with { sum = s.sum + cur, hits = s.hits + 1, last = cur };\n\
  }.s;\n\
  st.sum + st.hits + st.last\n\
}\n\
local branch_left(n: int) -> int = (scan(mk_tbl(n)) mod 100) + 19;\n\
main() -> int {\n\
  ok = (branch_left(4) > 0) &&& (branch_left(4) > 0);\n\
  if ok { branch_left(4) } else { 0 }\n\
}\n";

const METHOD_THIS_WITH_SRC: &str = "\
type Counter = { sum: int, hits: int, last: int };\n\
Counter.step(v: int) -> Counter =\n\
  this with { sum = this.sum + v, hits = this.hits + 1, last = v };\n\
bench_method_with(n: int) -> int {\n\
  st = loop i {\n\
    initial .c: Counter = { .sum = 0; .hits = 0; .last = 0; };\n\
    while i < n; cur = (i * 17 + 5) mod 101; _ = c*.step(cur);\n\
  }.c;\n\
  st.sum + st.hits + st.last\n\
}\n\
main() -> int = bench_method_with(12);\n";

const ESCAPING_WITH_SRC: &str = "\
type Pair = { a: int, b: int };\n\
main() -> int {\n\
  res = loop i {\n\
    initial .p: Pair = { .a = 1; .b = 2; }; initial .log: [Pair] = [];\n\
    while i < 8;\n\
    log' = log.push(p);\n\
    p' = p with { a = p.a + i, b = p.b + 1 };\n\
  };\n\
  last = res.log[7] else #outOfBounds -> res.p;\n\
  res.p.a + res.p.b + last.a * 3 + last.b\n\
}\n";

const BUG3_PARFORK_PURE_SRC: &str = "\
type ScanState = { sum: int, hits: int, last: int };\n\
local scan_pure(n: int) -> int {\n\
  st = loop i {\n\
    initial .s: ScanState = { .sum = 0; .hits = 0; .last = 0; };\n\
    while i < n; cur = (i * 17 + 5) mod 101;\n\
    s' = s with { sum = s.sum + cur, hits = s.hits + 1, last = cur };\n\
  }.s;\n\
  (st.sum + st.hits + st.last) mod 100 + 19\n\
}\n\
main() -> int {\n\
  ok = (scan_pure(16) > 0) &&& (scan_pure(16) > 0);\n\
  if ok { scan_pure(16) } else { 0 }\n\
}\n";

const PMU_BUG1_SRC: &str = "\
type ScanState = { sum: int, hits: int, last: int };\n\
bench_bug1_zero(n: int) -> int {\n\
  st = loop i {\n\
    initial .s: ScanState = { .sum = 0; .hits = 0; .last = 0; };\n\
    while i < n; cur = (i * 17 + 5) mod 101;\n\
    s' = s with { sum = s.sum + cur, hits = s.hits + 1, last = cur };\n\
  }.s;\n\
  st.sum + st.hits + st.last\n\
}\n\
main() -> int = bench_bug1_zero(16);\n";

const PMU_ALLOC_SRC: &str = "\
type ScanState = { sum: int, hits: int, last: int };\n\
local mk_tbl(n: int) -> [int] = loop i {\n\
  initial .out: [int] = []; while i < n;\n\
  out' = out.push((i * 17 + 5) mod 101);\n\
}.out;\n\
bench_bug1_alloc(n: int) -> int {\n\
  tbl = mk_tbl(n);\n\
  res = loop i {\n\
    initial .a = tbl;\n\
    initial .s: ScanState = { .sum = 0; .hits = 0; .last = 0; };\n\
    while i < a.len; cur = a[i] else #outOfBounds -> 0;\n\
    a' = a.set(i, cur + 1) else #outOfBounds -> a;\n\
    s' = s with { sum = s.sum + cur, hits = s.hits + 1, last = cur };\n\
  };\n\
  res.s.sum + res.s.hits + res.s.last + (res.a[0] else #outOfBounds -> 0)\n\
}\n\
main() -> int = bench_bug1_alloc(16);\n";

const PMU_QUAD_SRC: &str = "\
bench_quad(n: int) -> int = loop i {\n\
  initial .tot = 0; while i < n;\n\
  inner = loop j { initial .s = 0; while j < n; s' = s + ((i * 7 + j) mod 13); }.s;\n\
  tot' = tot + inner;\n\
}.tot;\n\
main() -> int = bench_quad(8);\n";

#[test]
fn bug1_bug2_bug3_method_and_escape_4way_bit_exact() -> TestRes {
    verify_case_4way(
        "bug1_n4_exact",
        &bug1_source(4),
        Some("int:182"),
        true,
        false,
    )?;
    for &n in &[0usize, 1, 3, 5, 8, 17] {
        verify_case_4way(&format!("bug1_n{n}"), &bug1_source(n), None, false, n == 0)?;
    }
    verify_case_4way("bug1_pure_u4", PMU_BUG1_SRC, None, true, true)?;
    verify_case_4way("bug2_n3_exact", &bug2_source(3), Some("int:73"), true, true)?;
    for &n in &[0usize, 1, 4, 8] {
        verify_case_4way(&format!("bug2_n{n}"), &bug2_source(n), None, false, true)?;
    }
    verify_case_4way(
        "bug3_parfork",
        BUG3_PARFORK_SRC,
        Some("int:101"),
        true,
        false,
    )?;
    verify_case_4way("bug3_parfork_pure", BUG3_PARFORK_PURE_SRC, None, true, true)?;
    verify_case_4way("method_this_with", METHOD_THIS_WITH_SRC, None, true, true)?;
    verify_case_4way("escaping_with", ESCAPING_WITH_SRC, None, true, false)?;
    Ok(())
}

#[test]
fn core0_pmu_1x_8x_zero_alloc_and_alloc_controls() -> TestRes {
    let bug2_bench = bug2_source(16);
    let zero_cases = [
        ("bug1_unroll4_sroa_zero", PMU_BUG1_SRC, "bench_bug1_zero"),
        (
            "bug2_2stage_sroa_zero",
            bug2_bench.as_str(),
            "bench_bug2_zero",
        ),
        (
            "method_this_with_zero",
            METHOD_THIS_WITH_SRC,
            "bench_method_with",
        ),
    ];
    for (name, src, entry) in zero_cases {
        let (jit, sym) = compile_jit_entry(name, src, entry)?;
        let rep = check_scaling(name, 256, 2048, RtFixture::new, |fix| {
            run_jit_entry(&jit, sym, fix);
        })?;
        assert_pmu_linear(&rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;
    }

    let (jit_a, sym_a) = compile_jit_entry("bug1_alloc", PMU_ALLOC_SRC, "bench_bug1_alloc")?;
    let rep_a = check_scaling_allocating("bug1_alloc", 256, 2048, RtFixture::new, |fix| {
        run_jit_entry(&jit_a, sym_a, fix);
    })?;
    assert_pmu_linear(&rep_a, BytesExpectation::MustAllocate, LINEAR_WORK_CAP)?;
    Ok(())
}

#[test]
fn fail_closed_negative_controls() -> TestRes {
    assert!(check_four_way("neg_4way", "int:182", "int:182", "atom:5", "atom:5").is_err());
    assert!(check_elf("neg_size", MAX_STANDALONE_AOT_BYTES, 0, 0).is_err());
    assert!(check_elf("neg_debug", 200_000, 64, 0).is_err());
    assert!(check_elf("neg_rpath", 200_000, 0, 1).is_err());
    assert!(check_heap("neg_live", 1, 0).is_err());
    assert!(check_heap("neg_poison", 0, 1).is_err());

    let (jq, sq) = compile_jit_entry("neg_quad", PMU_QUAD_SRC, "bench_quad")?;
    let quad = check_scaling("neg_quad", 64, 512, RtFixture::new, |fix| {
        run_jit_entry(&jq, sq, fix);
    });
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_ez = check_scaling_allocating(
        "neg_ez",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(rep_ez.assert_bytes(BytesExpectation::ExpectZero).is_err());

    let (jz, sz) = compile_jit_entry("neg_ma", PMU_BUG1_SRC, "bench_bug1_zero")?;
    let rep_ma = check_scaling("neg_ma", 64, 512, RtFixture::new, |fix| {
        run_jit_entry(&jz, sz, fix);
    })?;
    assert!(rep_ma.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
