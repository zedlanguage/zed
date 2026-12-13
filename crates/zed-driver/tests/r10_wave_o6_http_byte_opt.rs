//! Wave O6 integration suite: 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` host RPATHs,
//! `live_objects() == 0`), selfhost `ssa_byte_fast.zed` lockstep parity, and hardware-PMU
//! `1x -> 8x` `zed-benchkit` scaling + negative controls for inline checked boxed small-int
//! binary ops, zero-call `SmallString`/`RopeLeaf` `byte_len`/`byte_at`, and 2-slot `RecordGet`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, build_workspace_aot, compile_source_with_mode, inspect_elf64,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res<T> = Result<T, Box<dyn Error>>;

const O1_MAX_RATIO: f64 = 1.5;

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

impl TempDir {
    fn new(tag: &str) -> Res<Self> {
        static SEQ: AtomicUsize = AtomicUsize::new(0);
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../build")
            .join(format!(
                "wave-o6-{tag}-{}-{}",
                std::process::id(),
                SEQ.fetch_add(1, Ordering::Relaxed)
            ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

/// Exercises every Wave O6 fast path (`SmallString` 0..=14 B `< 6` and `>= 6`, `RopeLeaf` > 14 B,
/// `RopeConcat` fallback, `#outOfBounds` negative & `>= len`, 2-slot `ByteSpan` fast `RecordGet`,
/// 4-field `ReqMeta` cold fallback, boxed small-int `Add`/`Sub`/`Mul`/`BitAnd`/`BitOr`/`BitXor`/
/// `Shr`/`Lt`/`Le`/`Gt`/`Ge`/`Eq`/`Ne`, and cold `i64::MAX + 1` / `i64::MIN - 1` / `shr(_, 64)`).
const PROG_FOUR_WAY_PARITY: &str = r#"
struct ByteSpan { off: int, len: int }
struct ReqMeta { a: int, b: int, c: int, d: int }

sum_span_bytes(s: Utf8String, sp: ByteSpan) -> int = loop i {
  initial .acc = 0;
  while i < sp.len;
  b = s.byte_at(sp.off + i) else #outOfBounds -> -1;
  acc' = bitXor(bitOr(acc + b, bitAnd(b, 15)), shr(b, 2));
}.acc;

check_small_and_rope() -> bool {
  s0 = "";
  s5 = "GET /";
  s14 = "0123456789abcd";
  leaf = "GET /baseline11?a=10&b=32 HTTP/1.1\r\nHost: arena.zed\r\n\r\n";
  concat = leaf ++ "X-Extra: 1234567890abcdef\r\n";
  oob_neg = s5.byte_at(-1) else #outOfBounds -> -7;
  oob_hi = s14.byte_at(14) else #outOfBounds -> -9;
  oob_leaf = leaf.byte_at(leaf.byte_len) else #outOfBounds -> -11;
  b0 = s14.byte_at(0) else #outOfBounds -> -1;
  b5 = s14.byte_at(5) else #outOfBounds -> -1;
  b6 = s14.byte_at(6) else #outOfBounds -> -1;
  b13 = s14.byte_at(13) else #outOfBounds -> -1;
  bl = leaf.byte_at(16) else #outOfBounds -> -1;
  bc = concat.byte_at(leaf.byte_len) else #outOfBounds -> -1;
  s0.byte_len == 0 && s5.byte_len == 5 && s14.byte_len == 14
    && leaf.byte_len == 55 && concat.byte_len == 82
    && oob_neg == -7 && oob_hi == -9 && oob_leaf == -11
    && b0 == 48 && b5 == 53 && b6 == 54 && b13 == 100
    && bl == 97 && bc == 88
}

check_boxed_int_and_overflow() -> bool {
  big = 9223372036854775807;
  neg_big = -9223372036854775808;
  ov_add = big + 1;
  ov_sub = neg_big - 1;
  ov_mul = big * 2;
  sh_oob = shr(255, 64);
  cmp_ok = loop i {
    initial .ok = true;
    while i < 4;
    x = i * 3 - 2;
    y = i + 1;
    step = (x < y || x >= y) && (x <= y || x > y) && (x == x) && (x != x + 1);
    ok' = ok && step;
  }.ok;
  (ov_add - big == 1) && (neg_big - ov_sub == 1) && (ov_mul - big == big)
    && sh_oob == 0 && cmp_ok
}

check_records() -> bool {
  sp = ByteSpan(off: 4, len: 10);
  m = ReqMeta(a: 11, b: 22, c: 33, d: 44);
  s14 = "0123456789abcd";
  s_acc = sum_span_bytes(s14, sp);
  m.a + m.b + m.c + m.d == 110 && s_acc != 0
}

dyn_word(flag: bool) -> int | #none = if flag { 5 } else { #none };

check_dynamic_boxed_word_ops(flag: bool) -> bool {
  w = dyn_word(flag);
  match w {
    #none -> false,
    x -> {
      a1 = x + 3;
      a2 = 3 + x;
      a3 = x + x;
      s1 = x - 2;
      m1 = x * 4;
      ba = bitAnd(x, 3);
      bo = bitOr(x, 2);
      bx = bitXor(x, 6);
      sr = shr(x, 1);
      c_ok = (x < 9) && (x <= 5) && (x > 1) && (x >= 5) && (x == 5) && (x != 4);
      a1 == 8 && a2 == 8 && a3 == 10 && s1 == 3 && m1 == 20
        && ba == 1 && bo == 7 && bx == 3 && sr == 2 && c_ok
    },
  }
}

main() -> int = if check_small_and_rope()
  && check_boxed_int_and_overflow()
  && check_records()
  && check_dynamic_boxed_word_ops(true) {
  1
} else {
  0
};
"#;

const BENCH_SRC: &str = r#"
struct ByteSpan { off: int, len: int }
struct ScanIn { s: Utf8String, sp: ByteSpan }

prepare_scan(n: int) -> ScanIn {
  raw = loop i {
    initial .acc = "";
    while i < n;
    acc' = acc ++ "GET /hi HTTP/1.1";
  }.acc;
  s = (raw ++ " ").trim();
  ScanIn(s:, sp: ByteSpan(off: 0, len: s.byte_len))
}

scan_rope_zero_alloc(inp: ScanIn) -> int = loop i {
  initial .acc = 0;
  while i < inp.sp.len;
  b = inp.s.byte_at(inp.sp.off + i) else #outOfBounds -> 0;
  acc' = bitXor(acc + b, bitAnd(b, 7));
}.acc;

build_bytes_alloc(n: int) -> int {
  s = "GET /json HTTP/1.1\r\nHost: zed\r\n\r\n";
  arr = loop i {
    initial .a: [int] = [];
    while i < n;
    b = s.byte_at(bitAnd(i, 31)) else #outOfBounds -> 0;
    a' = a.push(b);
  }.a;
  arr.len
}

probe_o1_byte_at(inp: ScanIn) -> int {
  a = inp.s.byte_at(0) else #outOfBounds -> 0;
  b = inp.s.byte_at(inp.sp.len - 1) else #outOfBounds -> 0;
  a + b + inp.sp.len
}
"#;

fn compile_jit(tag: &str, src: &str) -> Res<(CompiledUnit, JitModule)> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated module")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((unit, jit))
}

fn call_i64(unit: &CompiledUnit, jit: &JitModule, name: &str, args: &[i64]) -> Res<i64> {
    let sym = unit.interner.get(name).ok_or("missing function")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned: Vec<OwnedWord> = args.iter().map(|&v| OwnedWord::int(v)).collect();
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let out = jit.call_by_name_owned(sym, &mut ctx, &refs)?;
    let res = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or("expected int result")?;
    ctx.heap.release(out)?;
    for w in owned {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak in {name}");
    Ok(res)
}

#[test]
fn wave_o6_four_way_differential_parity_sub1mb_elf_and_zero_leaks() -> Res<()> {
    let rep = verify_differential_with_mode(
        "wave_o6_parity",
        PROG_FOUR_WAY_PARITY,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical,
        ],
        ["int:1"; 4],
        "4-way mismatch: kernel={}, pre={}, post={}, aot={}",
        rep.kernel_canonical,
        rep.jit_pre_pe_canonical,
        rep.jit_post_pe_canonical,
        rep.aot_canonical
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES} B",
        rep.aot_size_bytes
    );

    let tmp = TempDir::new("elf_audit")?;
    let entry = tmp.0.join("entry.zed");
    let out_bin = tmp.0.join("wave_o6_bin");
    fs::write(&entry, PROG_FOUR_WAY_PARITY)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let audited = build_workspace_aot(&entry, pkg, &BuildConfig::new(&out_bin))?;
    assert!(audited.binary.stripped, "AOT ELF must be stripped");
    assert!(audited.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&out_bin)?;
    assert!((elf_bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let elf = inspect_elf64(&elf_bytes)?;
    for sym in elf
        .defined
        .iter()
        .map(|s| &s.name)
        .chain(elf.undefined.iter())
    {
        let lower = sym.to_ascii_lowercase();
        assert!(
            COMPILER_SYMBOL_DENYLIST
                .iter()
                .all(|bad| !lower.contains(bad)),
            "forbidden compiler symbol leaked into AOT ELF: {sym}"
        );
    }

    let (unit, jit) = compile_jit("wave_o6_leak", PROG_FOUR_WAY_PARITY)?;
    assert_eq!(call_i64(&unit, &jit, "main", &[])?, 1);
    Ok(())
}

#[test]
fn selfhost_ssa_byte_fast_mirror_matches_rust_invariants() -> Res<()> {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost/codegen/ssa_byte_fast.zed");
    let src = fs::read_to_string(&path)?;
    let (unit, jit) = compile_jit("ssa_byte_fast", &src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    let w_tag: i64 =
        6 | (8 << 8) | (65 << 16) | (66 << 24) | (67 << 32) | (68 << 40) | (69 << 48) | (70 << 56);
    let w_pay: i64 = 71 | (72 << 8);
    assert_eq!(
        call_i64(&unit, &jit, "small_str_byte_at_inline", &[w_tag, w_pay, 0])?,
        65
    );
    assert_eq!(
        call_i64(&unit, &jit, "small_str_byte_at_inline", &[w_tag, w_pay, 5])?,
        70
    );
    assert_eq!(
        call_i64(&unit, &jit, "small_str_byte_at_inline", &[w_tag, w_pay, 6])?,
        71
    );
    assert_eq!(
        call_i64(&unit, &jit, "small_str_byte_at_inline", &[w_tag, w_pay, 7])?,
        72
    );
    assert_eq!(
        call_i64(&unit, &jit, "small_str_byte_at_inline", &[w_tag, w_pay, 8])?,
        -1
    );
    assert_eq!(
        call_i64(&unit, &jit, "small_str_byte_at_inline", &[w_tag, w_pay, -1])?,
        -1
    );
    assert_eq!(
        call_i64(&unit, &jit, "small_str_byte_at_inline", &[2, 0, 0])?,
        -1
    );

    let sym = unit
        .interner
        .get("small_int_fast_eligible")
        .ok_or("missing small_int_fast_eligible")?;
    let args = [
        OwnedWord::int(0),
        OwnedWord::int(0),
        OwnedWord::bool(true),
        OwnedWord::int(500),
    ];
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_by_name_owned(sym, &mut ctx, &refs)?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_bool(), Some(true));
    ctx.heap.release(out)?;
    for w in args {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

fn log_scaling(rep: &ScalingReport) {
    eprintln!(
        "[r10_wave_o6_http_byte_opt] {}: work={:.3}x ({} -> {} instr), bytes={} -> {} B",
        rep.name, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_small, rep.bytes_large
    );
}

fn run_negative_controls(rep_alloc: &ScalingReport, rep_scan: &ScalingReport) -> Res<()> {
    let quad_err = check_scaling(
        "wave_o6_neg_ctrl_quadratic",
        96,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0_u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(black_box(a).wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad_err {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => assert!(ratio >= HARD_LIMIT_RATIO),
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        rep_scan.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

fn run_jit_loop(
    jit: &JitModule,
    sym: zed_intern::SymId,
    ctx: &mut RtContext,
    arg: &OwnedWord,
    reps: usize,
) -> i64 {
    let mut acc = 0_i64;
    for _ in 0..reps {
        let out = jit
            .call_by_name_owned(sym, ctx, &[arg])
            .unwrap_or_else(|_| OwnedWord::int(0));
        if let Some(v) = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
        {
            acc = acc.wrapping_add(v);
        }
        let _ = ctx.heap.release(out);
    }
    black_box(acc)
}

#[test]
fn wave_o6_benchkit_1x_8x_scaling_and_negative_controls() -> Res<()> {
    const BASE: usize = 8;
    const ALLOC_BASE: usize = 256;
    let (unit, jit) = compile_jit("wave_o6_bench", BENCH_SRC)?;
    let sym_prep = unit
        .interner
        .get("prepare_scan")
        .ok_or("missing prepare_scan")?;
    let sym_scan = unit
        .interner
        .get("scan_rope_zero_alloc")
        .ok_or("missing scan_rope_zero_alloc")?;
    let sym_alloc = unit
        .interner
        .get("build_bytes_alloc")
        .ok_or("missing build_bytes_alloc")?;
    let sym_o1 = unit
        .interner
        .get("probe_o1_byte_at")
        .ok_or("missing probe_o1_byte_at")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let in1 = jit.call_by_name_owned(sym_prep, &mut ctx, &[&OwnedWord::int(BASE as i64)])?;
    let in8 = jit.call_by_name_owned(sym_prep, &mut ctx, &[&OwnedWord::int((8 * BASE) as i64)])?;
    let scan_inputs = [in1, in8];

    // 1. O(N) zero-allocation RopeLeaf byte scan (128 B -> 1024 B) + boxed small-int + ByteSpan.
    let rep_scan = check_scaling(
        "wave_o6_scan_rope_zero_alloc_128B_to_1024B",
        BASE,
        5,
        |n| usize::from(n != BASE),
        |&idx| run_jit_loop(&jit, sym_scan, &mut ctx, &scan_inputs[idx], 32),
    )?;
    if std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1") {
        assert_eq!(rep_scan.metric, WorkMetric::RetiredInstructions);
    }
    log_scaling(&rep_scan);
    assert_eq!(
        rep_scan.bytes_small, rep_scan.bytes_large,
        "scan loop body must allocate 0 B/byte"
    );
    assert!(rep_scan.work_ratio <= PREFERRED_RATIO);

    // 2. O(N) allocating byte-array builder (MustAllocate, linear scaling).
    let alloc_n = [
        OwnedWord::int(ALLOC_BASE as i64),
        OwnedWord::int((8 * ALLOC_BASE) as i64),
    ];
    let rep_alloc = check_scaling(
        "wave_o6_build_bytes_alloc_256_to_2048",
        ALLOC_BASE,
        5,
        |n| usize::from(n != ALLOC_BASE),
        |&idx| run_jit_loop(&jit, sym_alloc, &mut ctx, &alloc_n[idx], 1),
    )?;
    log_scaling(&rep_alloc);
    rep_alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep_alloc.work_ratio <= PREFERRED_RATIO);

    // 3. O(1) zero-allocation byte_at + RecordGet probe on 1x vs 8x RopeLeaf.
    let rep_o1 = check_scaling(
        "wave_o6_probe_o1_byte_at_128B_to_1024B",
        BASE,
        5,
        |n| usize::from(n != BASE),
        |&idx| run_jit_loop(&jit, sym_o1, &mut ctx, &scan_inputs[idx], 64),
    )?;
    log_scaling(&rep_o1);
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_o1.assert_work(WorkExpectation::Sublinear {
        max_ratio: O1_MAX_RATIO,
    })?;

    run_negative_controls(&rep_alloc, &rep_scan)?;

    for w in scan_inputs {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
