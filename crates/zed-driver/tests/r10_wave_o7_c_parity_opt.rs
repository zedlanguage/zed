//! Wave O7 C-parity optimization differential parity, `live_objects() == 0`,
//! stripped AOT ELF (`< 1 MB`, `0` compiler symbols), `1x -> 8x` scaling, and
//! negative-control integration suite.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, WorkExpectation,
    black_box, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source_with_mode, verify_differential_with_mode,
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

const UNION_ARRAY_SWAP_SRC: &str = r#"
swap_loop(n: int[1..=8192]) -> int {
  arr0 = loop i {
    initial .a: [int] = [];
    while i < n;
    a' = a.push(i);
  }.a;
  final_a = loop k {
    initial .a = arr0;
    while k < n;
    j = (k * 7 + 3) mod n;
    vk = a[k] else #outOfBounds -> 0;
    vj = a[j] else #outOfBounds -> 0;
    a1: [int] = a.set(k, vj) else #outOfBounds -> [];
    a2: [int] = a1.set(j, vk) else #outOfBounds -> [];
    a' = a2;
  }.a;
  loop i {
    initial .s = 0;
    while i < n;
    v = final_a[i] else #outOfBounds -> 0;
    s' = s + v;
  }.s
}
main() -> int = swap_loop(64);
"#;

const LEAF_CALLEE_UNGUARDED_SRC: &str = r#"
align_pow2(x: int[1..=1000000], cur: int[1..=2000000]) -> int[1..=2000000] =
  if cur >= x then cur else align_pow2(x, min(cur * 2, 2000000));

caller_sum(n: int[1..=2000]) -> int {
  cap = align_pow2(n, 1);
  loop i {
    initial .acc = 0;
    while i < n;
    acc' = acc + (i mod cap);
  }.acc
}
main() -> int = caller_sum(512);
"#;

const FLAT_LICM_I64_F64_SRC: &str = r#"
dot_nested(n: int[1..=512]) -> int {
  xs = loop i {
    initial .a: [int] = [];
    while i < n;
    a' = a.push(i * 3 + 1);
  }.a;
  ys = loop i {
    initial .a: [int] = [];
    while i < n;
    a' = a.push(i * 2 + 5);
  }.a;
  fs = loop i {
    initial .a: [f64] = [];
    initial x = 0.5;
    while i < n;
    a' = a.push(x);
    x' = x + 1.0;
  }.a;
  si = loop r {
    initial .acc = 0;
    while r < 4;
    outer_x = xs[r] else #outOfBounds -> 0;
    inner = loop j {
      initial .s = acc;
      while j < n;
      vx = xs[j] else #outOfBounds -> 0;
      vy = ys[j] else #outOfBounds -> 0;
      s' = s + vx + vy;
    }.s;
    acc' = inner + outer_x;
  }.acc;
  sf = loop j {
    initial .s = 0.0;
    while j < n;
    vf = fs[j] else #outOfBounds -> 0.0;
    s' = s + vf;
  }.s;
  si + (if sf > 2000.0 then 2048 else 0)
}
main() -> int = dot_nested(64);
"#;

const FLAT_LICM_NEGATIVE_SRC: &str = r#"
neg_cases(flag: bool) -> int {
  mixed: [int | #none] = [10, #none, 30, 40];
  s1 = loop i {
    initial .acc = 0;
    while i < 6;
    v = mixed[i] else #outOfBounds -> -1;
    n = match v { #none -> 2, x -> x };
    acc' = acc + n;
  }.acc;
  arr_or_atom: [int] | #missing = if flag then [5, 7, 9] else #missing;
  s2 = loop i {
    initial .acc = 0;
    while i < 4;
    v = match arr_or_atom {
      #missing -> 1,
      a -> a[i] else #outOfBounds -> 3,
    };
    acc' = acc + v;
  }.acc;
  s1 + s2
}
main() -> int = neg_cases(true) * 1000 + neg_cases(false);
"#;

const FLAT_LICM_DIRECT_GET_SRC: &str = r#"
direct_sum(n: int[1..=128]) -> int {
  xs = loop i {
    initial .a: [int] = [];
    while i < n;
    a' = a.push(i + 1);
  }.a;
  loop i {
    initial .acc = 0;
    while i < n;
    v = match xs[i] { #outOfBounds -> 0, x -> x };
    acc' = acc + v;
  }.acc
}
main() -> int = direct_sum(64);
"#;

fn run_four_way_and_aot(src: &str, tag: &str, expected: i64) -> TestRes {
    let expected_canon = format!("int:{expected}");
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, expected_canon);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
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
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let got = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or("expected int")?;
    ctx.heap.release(out)?;
    assert_eq!(got, expected, "[{tag}] JIT result mismatch");
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin: PathBuf =
        std::env::temp_dir().join(format!("zed_o7_{tag}_{}_{seq}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected_canon);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

#[test]
fn wave_o7_four_way_parity_aot_and_zero_leaks() -> TestRes {
    run_four_way_and_aot(UNION_ARRAY_SWAP_SRC, "union_swap", 64 * 63 / 2)?;
    run_four_way_and_aot(LEAF_CALLEE_UNGUARDED_SRC, "leaf_unguarded", 512 * 511 / 2)?;
    let expected_dot: i64 = (0..64).map(|j| 4 * (5 * j + 6)).sum::<i64>()
        + (0..4).map(|r| r * 3 + 1).sum::<i64>()
        + 2048;
    run_four_way_and_aot(FLAT_LICM_I64_F64_SRC, "flat_licm", expected_dot)?;
    run_four_way_and_aot(FLAT_LICM_NEGATIVE_SRC, "flat_licm_neg", 104_084)?;
    run_four_way_and_aot(FLAT_LICM_DIRECT_GET_SRC, "flat_licm_direct", 64 * 65 / 2)?;
    Ok(())
}

struct IntFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl IntFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        }
    }
}

impl Drop for IntFixture {
    fn drop(&mut self) {
        assert_eq!(self.ctx.get_mut().heap.live_objects(), 0, "IntFixture leak");
    }
}

#[test]
fn wave_o7_union_array_swap_scales_linearly_1x_to_8x() -> TestRes {
    let unit = compile_source_with_mode(
        "o7_scale",
        UNION_ARRAY_SWAP_SRC,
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
    let swap_sym = unit.interner.get("swap_loop").ok_or("missing swap_loop")?;

    let rep = check_scaling(
        "wave_o7_union_array_swap_1x_to_8x",
        1024,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let out = jit
                .call_by_name_owned(swap_sym, &mut ctx, &[&fx.arg])
                .expect("swap_loop call");
            let v = out
                .as_ref(&ctx.heap)
                .expect("ref")
                .as_word()
                .as_int()
                .expect("int");
            ctx.heap.release(out).expect("release");
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v as u64)
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "work ratio {:.2}x > {LINEAR_WORK_CAP:.2}x",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= HARD_LIMIT_RATIO,
            "bytes ratio {:.2}x > {HARD_LIMIT_RATIO:.2}x",
            br
        );
    }
    Ok(())
}
