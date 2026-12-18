//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//! < 1 MB`, `debug_bytes == 0`, `0` RPATH, `0` compiler symbols, `ZED_RT_ASSERT_UNIQUE=1`,
//! `live_objects() == 0`), aliased (`RC > 1`) vs unique (`RC == 1`) soundness, and Core-0
//! Hardware-PMU `1x -> 8x` `ExpectZero` heap scaling + 3 fail-closed negative controls for
//! Perceus Reuse-Token Pairing (`reuse.rs`) and Pure Hoisting (`hoist/**`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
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

const REUSE_GAMMA_THETA_SRC: &str = r#"
step_pair(n: int[0..=100000]) -> int {
  res = loop i {
    initial .acc: (int, int) = (0, 1);
    while i < n;
    (a, b) = acc;
    next_a = if (i mod 2) == 0 then a + 3 else a + 1;
    acc' = (next_a, b + 1);
  };
  (ra, rb) = res.acc;
  ra + rb
}

aliased_vs_unique() -> int {
  orig = (10, 20);
  (o0, o1) = orig;
  // Shared (RC > 1): updating must preserve `orig` intact.
  (ca0, _) = (o0 + 5, o1);
  (_, cb1) = (o0, o1 + 7);
  // Unique (RC == 1) through pure Gamma arm:
  (u0, u1) = (1, 2);
  (r0, r1) = if u0 < u1 then (u0 + 10, u1 + 20) else (u0, u1);
  o0 + o1 + ca0 + cb1 + r0 + r1
}

@cryptosafe
ct_invariant_loop(n: int[0..=1000]) -> int {
  loop i {
    initial .s = 0;
    while i < n;
    k = 7 * 6;
    s' = s + k;
  }.s
}

main() -> int = step_pair(16) + aliased_vs_unique() + ct_invariant_loop(4);
"#;

const PURE_HOIST_RECORD_SRC: &str = r#"
struct Cfg { scale: int, bias: int }

hoist_loop(n: int[0..=100000], scale: int) -> int {
  loop i {
    initial .total = 0;
    while i < n;
    cfg = Cfg(scale: scale, bias: 5);
    total' = total + (i * cfg.scale + cfg.bias) mod 97;
  }.total
}

main() -> int = hoist_loop(32, 3);
"#;

fn verify_four_way_int(tag: &str, src: &str, expected: i64) -> TestRes {
    let canon = format!("int:{expected}");
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, canon, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, canon,
        "[{tag}] pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, canon,
        "[{tag}] post-PE JIT mismatch"
    );

    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned = jit.call_entry_owned(&mut ctx)?;
    ctx.heap.release(owned)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin = std::env::temp_dir().join(format!(
        "zed_reuse_hoist_aot_{tag}_{}_{seq}",
        std::process::id()
    ));
    let mut cfg = BuildConfig::new(&out_bin);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "[{tag}] stripped ELF has RPATH entries"
    );
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF exceeds 1 MB: {}",
        audit.total_bytes
    );
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), canon);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

struct CompiledFn {
    jit: JitModule,
    interner: Interner,
}

impl CompiledFn {
    fn build(tag: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source_with_mode(
            tag,
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            DotAssign,
        )?;
        if unit.has_errors() {
            return Err(unit.render_diagnostics(DiagFormat::Plain).into());
        }
        let res = unit.residual().ok_or("missing residual")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing symbol {name}").into())
    }

    fn call_i64(&self, ctx: &mut RtContext, sym: SymId, arg: i64) -> i64 {
        let w = OwnedWord::int(arg);
        let res = self.jit.call_by_name_owned(sym, ctx, &[&w]);
        assert!(res.is_ok(), "JIT call failed: {:?}", res.err());
        let Ok(out) = res else {
            return 0;
        };
        let v = out.as_int().unwrap_or(0);
        let _ = ctx.heap.release(out);
        v
    }
}

#[test]
fn reuse_gamma_theta_and_hoist_four_way_parity() -> TestRes {
    // step_pair(16): 8 even (+3) + 8 odd (+1) = 32; b = 1 + 16 = 17 => 49
    // aliased_vs_unique(): 10 + 20 + 15 + 27 + 11 + 22 = 105
    // ct_invariant_loop(4): 4 * 42 = 168 => total = 322
    verify_four_way_int("reuse_gamma_theta", REUSE_GAMMA_THETA_SRC, 322)?;
    let expected_hoist: i64 = (0..32).map(|i| (i * 3 + 5) % 97).sum();
    verify_four_way_int("pure_hoist_record", PURE_HOIST_RECORD_SRC, expected_hoist)
}

#[test]
fn reuse_theta_expect_zero_pmu_scaling_and_negative_controls() -> TestRes {
    let compiled = CompiledFn::build("reuse_pmu", REUSE_GAMMA_THETA_SRC)?;
    let sym = compiled.sym("step_pair")?;
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));

    let rep = check_scaling(
        "reuse_theta_step_pair_256_to_2048",
        256,
        5,
        |n| n as i64,
        |&n| {
            let mut c = ctx.borrow_mut();
            let v = compiled.call_i64(&mut c, sym, n);
            black_box(v);
        },
    )?;
    assert_eq!(
        ctx.borrow().heap.live_objects(),
        0,
        "heap leak after PMU run"
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "work ratio {:.2}x exceeded {LINEAR_WORK_CAP:.2}x",
        rep.work_ratio
    );

    Ok(())
}

#[test]
fn reuse_hoist_negative_controls_pmu() -> TestRes {
    // Negative control 1: allocating closure MUST fail ExpectZero.
    let neg_alloc = check_scaling(
        "neg_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating body must fail ExpectZero"
    );

    // Negative control 2: quadratic work MUST fail Linear budget.
    let neg_quad = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic work must fail Linear budget: {neg_quad:?}"
    );

    // Negative control 3: linear LCG work MUST fail Sublinear budget.
    let neg_sub = check_scaling(
        "neg_sub",
        1_024,
        3,
        |n| n,
        |&n| {
            let mut s: u64 = 1;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s);
        },
    )?;
    assert!(
        matches!(
            neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "linear LCG work must fail Sublinear budget: {neg_sub:?}"
    );
    Ok(())
}
