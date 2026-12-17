//! 4-way differential parity, CLIF audit, and Core-0 Hardware-PMU `1x -> 8x`
//! scaling benchmarks + fail-closed negative controls for `FastDiv`,
//! `bv_peephole`, `set_cold_block`, and small-int fast paths.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{
    AotConfig, AtomTable, COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, JitConfig, JitModule,
    LinkConfig, OptLevel, check_standalone_elf, emit_module_object, inspect_module_codegen,
    link_executable,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::SourceMap;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!("zed-fastdiv-{tag}-{}-{id}", std::process::id()));
        fs::create_dir_all(&p)?;
        Ok(Self(p))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct CompiledUnit {
    elab: zed_check::ElaboratedUnit,
    interner: Interner,
    atoms: AtomTable,
}

fn compile_zed(tag: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let mut sources = SourceMap::new();
    let fid = sources.add_file(format!("{tag}.zed"), src.to_owned())?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(
        p.errors.is_empty() && !r.has_errors() && !t.has_errors(),
        "{tag}: check failed: parse={:?} resolve={:?} type={:?}",
        p.errors,
        r.errors,
        t.diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    Ok(CompiledUnit {
        elab,
        interner,
        atoms,
    })
}

fn format_kernel_int(v: &Value) -> Result<String, Box<dyn Error>> {
    match v {
        Value::Int(n) => Ok(format!("int:{n}")),
        other => Err(format!("expected Int from kernel, got {other:?}").into()),
    }
}

fn format_owned_int(ctx: &RtContext, w: &OwnedWord) -> Result<String, Box<dyn Error>> {
    if let Some(k) = w.as_int() {
        return Ok(format!("int:{k}"));
    }
    let href = w.as_ref(&ctx.heap)?;
    let (sign, limbs) = ctx.heap.inspect_bigint(href)?;
    let s = match sign.cmp(&0) {
        std::cmp::Ordering::Less => num_bigint::Sign::Minus,
        std::cmp::Ordering::Equal => num_bigint::Sign::NoSign,
        std::cmp::Ordering::Greater => num_bigint::Sign::Plus,
    };
    let mut u32_limbs = Vec::with_capacity(limbs.len() * 2);
    for &limb in limbs {
        u32_limbs.push(limb as u32);
        u32_limbs.push((limb >> 32) as u32);
    }
    let bi = num_bigint::BigInt::new(s, u32_limbs);
    Ok(format!("int:{bi}"))
}

fn log_report(r: &ScalingReport) {
    eprintln!(
        "[pmu-fastdiv] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        r.name,
        r.metric,
        r.small_n,
        r.large_n,
        r.work_small,
        r.work_large,
        r.work_ratio,
        r.bytes_small,
        r.bytes_large,
        r.bytes_ratio
    );
}

fn assert_linear(r: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    log_report(r);
    r.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    r.assert_bytes(bytes)?;
    assert!(
        r.work_ratio < HARD_LIMIT_RATIO && !r.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        r.name,
        r.work_ratio,
        PREFERRED_RATIO,
        r.metric
    );
    Ok(())
}

struct CompiledJit {
    jit: JitModule,
    sym: SymId,
}

impl CompiledJit {
    fn compile(tag: &str, src: &str, entry: &str) -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_zed(tag, src)?;
        let sym = unit.interner.intern(entry);
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        };
        let jit = JitModule::compile(&unit.elab.module, &unit.elab.rc_plan, cfg)?;
        Ok(Self { jit, sym })
    }

    fn run_once(&self, ctx: &mut RtContext, arg: &OwnedWord) -> i64 {
        let res = self.jit.call_by_name_owned(self.sym, ctx, &[arg]);
        assert!(res.is_ok());
        let Ok(out) = res else { return 0 };
        let val = out.as_int().unwrap_or(0);
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
        val
    }
}

const LEMIRE_FASTMOD_LOOP_SRC: &str = r#"
type NonNeg = int[0..=1000000000];

fastmod_step(i: NonNeg, n: NonNeg, acc: NonNeg) -> int =
    if i >= n { acc } else {
        r5 = i mod 5;
        r7 = i mod 7;
        r10 = i mod 10;
        r1m = i mod 1000003;
        r1b = i mod 1000000007;
        p8 = i mod 8;
        p256 = i mod 256;
        p4096 = i mod 4096;
        raw = (acc + r5 + r7 + r10 + r1m + r1b + p8 + p256 + p4096) mod 1000000007;
        next_acc = if raw <= 1000000000 then raw else 0;
        ni = if i < 1000000000 then i + 1 else 1000000000;
        fastmod_step(ni, n, next_acc)
    };

fastmod_loop(n: NonNeg) -> int = fastmod_step(0, n, 0);
"#;

const BOXED_WORD_CONST_DIVMOD_SRC: &str = r#"
boxed_step(i: int, n: int, acc: int) -> int =
    if i >= n { acc } else {
        x = i - 50000;
        a = x mod 5;
        b = x mod 7;
        c = x div 10;
        d = x mod 1000003;
        e = x mod 1000000007;
        f = x mod 256;
        g = x div 8;
        boxed_step(i + 1, n, bitXor(acc, a + b + c + d + e + f + g))
    };

boxed_divmod_loop(n: int) -> int = boxed_step(0, n, 0);
"#;

const SMALL_INT_ARITH_CMP_SRC: &str = r#"
small_step(i: int, n: int, acc: int) -> int =
    if i >= n { acc } else {
        k = i + 3;
        m = (k * 7) - (i * 3);
        a = abs(m - 100);
        flag = if a < 500 then 1 else 0;
        next = (acc + a + flag + bitAnd(a, 255)) mod 1000000007;
        small_step(i + 1, n, next)
    };

small_int_loop(n: int) -> int = small_step(0, n, 1);
"#;

const BIGINT_OVERFLOW_SRC: &str = r#"
bigint_step(i: int, n: int, base: int, acc: int) -> int =
    if i >= n { acc } else {
        big = base * 4 + i;
        q = big div 1000003;
        bigint_step(i + 1, n, base, acc + (q mod 256))
    };

bigint_loop(n: int) -> int = bigint_step(0, n, 4611686018427387904, 0);
"#;

const FOUR_WAY_PARITY_SRC: &str = r#"
type I64 = int[-9223372036854775808..=9223372036854775807];
type NonNeg = int[0..=1000000000];
type Small = int[-1000000..=1000000];

mix(acc: int, v: int) -> int = bitXor(acc * 31 + 17, v);

unboxed_probe(a: I64) -> int = {
    h0 = mix(mix(0, a div 5), a mod 5);
    h1 = mix(mix(h0, a div 7), a mod 7);
    h2 = mix(mix(h1, a div 10), a mod 10);
    h3 = mix(mix(h2, a div 8), a mod 8);
    h4 = mix(mix(h3, a div 256), a mod 256);
    h5 = mix(mix(h4, a div 4096), a mod 4096);
    h6 = mix(mix(h5, a div 1000003), a mod 1000003);
    h7 = mix(mix(h6, a div 1000000007), a mod 1000000007);
    mix(mix(h7, a div (-7)), a div (-256))
};

nonneg_probe(a: NonNeg) -> int = {
    h0 = mix(mix(0, a mod 5), a mod 7);
    h1 = mix(mix(h0, a mod 10), a mod 1000003);
    h2 = mix(mix(h1, a mod 1000000007), a div 8);
    mix(mix(h2, a div 256), a div 4096)
};

boxed_probe(a: int) -> int = {
    h0 = mix(mix(0, a mod 5), a mod 7);
    h1 = mix(mix(h0, a mod 10), a div 10);
    h2 = mix(mix(h1, a mod 1000003), a mod 1000000007);
    h3 = mix(mix(h2, a mod 256), a div (-1));
    h4 = mix(mix(h3, a * (-1)), abs(a));
    h5 = mix(mix(h4, bitAnd(a, 0)), bitAnd(a, -1));
    mix(mix(mix(h5, bitOr(a, 0)), bitOr(a, -1)), bitXor(a, 0))
};

peephole_probe(x: Small, y: Small) -> int = {
    neg_x = 0 - x;
    blsr = bitXor(x, bitAnd(x, neg_x));
    a1 = x + (-y);
    a2 = x - (-y);
    mix(mix(blsr, a1), a2)
};

fold_xs(xs: [I64], i: int[0..=32], acc: int) -> int =
    if i >= xs.len { acc } else {
        v = xs[i] else #outOfBounds -> 0;
        h = bitXor(unboxed_probe(v), boxed_probe(v));
        ni = if i < 32 then i + 1 else 32;
        fold_xs(xs, ni, bitXor(acc, h))
    };

fold_ns(ns: [NonNeg], i: int[0..=16], acc: int) -> int =
    if i >= ns.len { acc } else {
        v = ns[i] else #outOfBounds -> 0;
        ni = if i < 16 then i + 1 else 16;
        fold_ns(ns, ni, bitXor(acc, nonneg_probe(v)))
    };

main() -> int = {
    min_i64: I64 = -9223372036854775807 - 1;
    max_i64: I64 = 9223372036854775807;
    xs: [I64] = [
        min_i64, -9223372036854775807, -4611686018427387904, -1000000007, -1000003,
        -4096, -256, -10, -7, -5, -1, 0, 1, 5, 7, 8, 10, 256, 4096,
        1000003, 1000000007, 4611686018427387904, max_i64,
    ];
    acc1 = fold_xs(xs, 0, 0);
    ns: [NonNeg] = [0, 1, 5, 7, 8, 10, 255, 256, 4096, 1000003, 999999999, 1000000000];
    acc2 = fold_ns(ns, 0, acc1);
    p = peephole_probe(42, -17) + peephole_probe(0, 99) + peephole_probe(-128, 33);
    z1 = 42 div 0 else #divByZero -> -11;
    z2 = 42 mod 0 else #divByZero -> -22;
    z3 = 42 mod (-5) else #divByZero -> -33;
    bitXor(acc2, p + z1 + z2 + z3)
};
"#;

fn run_jit_pmu(
    name: &str,
    src: &str,
    entry: &str,
    small_n: usize,
    large_n: usize,
    bytes: BytesExpectation,
) -> TestRes {
    let compiled = CompiledJit::compile(name, src, entry)?;
    let report = check_scaling(
        name,
        small_n,
        large_n,
        |n| {
            (
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                OwnedWord::int(n as i64),
            )
        },
        |(ctx, arg)| {
            black_box(compiled.run_once(&mut ctx.borrow_mut(), arg));
        },
    )?;
    assert_linear(&report, bytes)?;
    Ok(())
}

#[test]
fn pmu_lemire_fastmod_bounded_loop() -> TestRes {
    run_jit_pmu(
        "lemire_fastmod_bounded",
        LEMIRE_FASTMOD_LOOP_SRC,
        "fastmod_loop",
        5_000,
        40_000,
        BytesExpectation::ExpectZero,
    )
}
#[test]
fn pmu_boxed_word_const_div_mod_loop() -> TestRes {
    run_jit_pmu(
        "boxed_word_const_divmod",
        BOXED_WORD_CONST_DIVMOD_SRC,
        "boxed_divmod_loop",
        5_000,
        40_000,
        BytesExpectation::ExpectZero,
    )
}
#[test]
fn pmu_small_int_arith_cmp_loop() -> TestRes {
    run_jit_pmu(
        "small_int_arith_cmp",
        SMALL_INT_ARITH_CMP_SRC,
        "small_int_loop",
        5_000,
        40_000,
        BytesExpectation::ExpectZero,
    )
}
#[test]
fn pmu_bigint_overflow_must_allocate() -> TestRes {
    run_jit_pmu(
        "bigint_overflow_alloc",
        BIGINT_OVERFLOW_SRC,
        "bigint_loop",
        500,
        4_000,
        BytesExpectation::MustAllocate,
    )
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_quadratic_work",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i as u64).wrapping_mul(j as u64 ^ 0x5A));
                }
            }
            black_box(acc);
        },
    );
    assert!(
        quad.is_err()
            || quad.as_ref().is_ok_and(|r| r
                .assert_work(WorkExpectation::Linear { min_ratio: 3.0 })
                .is_err()),
        "negative control must reject O(n^2) work"
    );
    let hidden_alloc = check_scaling(
        "neg_hidden_alloc",
        128,
        1_024,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        hidden_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "negative control must reject unexpected heap allocation"
    );
    Ok(())
}

#[test]
fn four_way_parity_clif_audit_and_stripped_elf() -> TestRes {
    let mut unit = compile_zed("fastdiv_parity", FOUR_WAY_PARITY_SRC)?;
    let main_sym = unit.interner.intern("main");
    let k_val = unit
        .elab
        .kernel
        .eval_call(main_sym, &[], &mut unit.interner)?;
    let k_canon = format_kernel_int(&k_val)?;
    for (label, proof_opts) in [("Pre-PE JIT", false), ("Post-PE JIT", true)] {
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: proof_opts,
            atoms: unit.atoms,
        };
        let jit = JitModule::compile(&unit.elab.module, &unit.elab.rc_plan, cfg)?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        let w = jit.call_by_name_owned(main_sym, &mut rt, &[])?;
        let canon = format_owned_int(&rt, &w)?;
        rt.heap.release(w)?;
        assert_eq!(rt.heap.live_objects(), 0);
        assert_eq!(canon, k_canon, "{label} != zed-kernel");
    }
    let dir = TempDirGuard::new("aot")?;
    let aot = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        emit_dwarf: false,
        atoms: unit.atoms,
        ..AotConfig::default()
    };
    let obj = emit_module_object(
        &unit.elab.module,
        &unit.elab.rc_plan,
        None,
        Some(&unit.interner),
        &aot,
    )?;
    let exe_path = dir.0.join("parity");
    link_executable(&obj, &LinkConfig::new(&exe_path))?;
    let elf_bytes = fs::read(&exe_path)?;
    let audit = check_standalone_elf(&elf_bytes, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
    assert!(audit.total_bytes < 1_000_000, "ELF {}", audit.total_bytes);
    let out = Command::new(&exe_path).output()?;
    assert!(out.status.success(), "AOT failed: {:?}", out.stderr);
    assert_eq!(String::from_utf8(out.stdout)?.trim(), k_canon);
    let icfg = InspectConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        emit: EmitKind::Clif,
    };
    let clif = inspect_module_codegen(
        &unit.elab.module,
        &unit.elab.rc_plan,
        unit.atoms,
        Some(&unit.interner),
        icfg,
    )?;
    for fname in ["unboxed_probe", "nonneg_probe", "boxed_probe"] {
        let f = clif
            .iter()
            .find(|c| c.name == fname)
            .ok_or_else(|| format!("missing CLIF for {fname}"))?;
        assert!(
            !f.clif.contains("sdiv")
                && !f.clif.contains("srem")
                && !f.clif.contains("udiv")
                && !f.clif.contains("urem"),
            "{fname} must contain ZERO hardware div/rem:\n{}",
            f.clif
        );
    }
    Ok(())
}
