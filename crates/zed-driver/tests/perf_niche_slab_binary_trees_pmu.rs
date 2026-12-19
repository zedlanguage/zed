//! Compact pointer-niche slab (`#leaf | (Tree, Tree)`) audit, 4-way `< 1 MB` ELF parity,
//! before/after allocation & PMU reduction, and Core-0 `1x -> 8x` scaling + negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, keep, measure_with_threads,
};
use zed_codegen::abi_dual::{
    AbiBoundaryKind, DualNicheContext, DualNicheKind, TaggedWord, classify_dual_niche,
    decode_niche_word, emit_niche_boundary_clif, encode_niche_word, niche_raw_skips_rc,
};
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, JitConfig, JitModule, OptLevel,
    check_standalone_elf, inspect_function_codegen,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    build_aot, compile_source_with_mode, inspect_elf64, run_jit, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{ZirType, plan_module_rc};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const O1_CAP: f64 = 1.5;
const LIN_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const BT_FULL_SRC: &str = r#"
local type Tree = #leaf | (Tree, Tree);
local make_tree(depth: int[0..=20]) -> Tree =
  if depth == 0 { #leaf } else if depth == 1 { (#leaf, #leaf) }
  else { (make_tree(depth - 1), make_tree(depth - 1)) };
local check_tree(t: Tree, acc: int[0..]) -> int[0..] = match t {
  #leaf -> acc + 1,
  (#leaf, #leaf) -> acc + 3,
  (left, right) -> check_tree(right, check_tree(left, acc + 1)),
};
bench_bt(depth: int[0..=16], reps: int[1..=64]) -> int[0..] = loop i {
  initial .acc: int[0..] = 0; while i < reps; acc' = acc + check_tree(make_tree(depth), 0);
}.acc;
main() -> int[0..] {
  stretch = check_tree(make_tree(9), 0);
  long_lived = make_tree(8);
  shared = make_tree(4);
  stretch + check_tree(long_lived, 0) + check_tree(shared, 0) + check_tree(shared, 0) + bench_bt(6, 2)
}
"#;

const THETA_TREE_SRC: &str = r#"
local type Tree = #leaf | (Tree, Tree);
make_spine(n: int[0..=2048]) -> Tree =
  loop i { initial .t: Tree = #leaf; while i < n; t' = (t, #leaf); }.t;
local walk_spine(t: Tree) -> int[0..] = loop _step {
  initial .cur: Tree = t; initial .acc: int[0..] = 0; while !(cur is #leaf);
  cur' = match cur { #leaf -> #leaf, (l, _r) -> l }; acc' = acc + 1;
}.acc;
local count_tree(t: Tree, acc: int[0..]) -> int[0..] = match t {
  #leaf -> acc + 1,
  (l, r) -> count_tree(r, count_tree(l, acc + 1)),
};
bench_theta_spine(n: int[0..=2048]) -> int[0..] = walk_spine(make_spine(n));
main() -> int[0..] {
  held = make_spine(6);
  repeated = loop i { initial .sum: int[0..] = 0; while i < 4; sum' = sum + count_tree(held, 0); }.sum;
  bench_theta_spine(12) + repeated
}
"#;

const BOUNDARY_TREE_SRC: &str = r#"
type Tree = #leaf | (Tree, Tree);
make_tree(d: int[0..=8]) -> Tree = if d == 0 { #leaf } else if d == 1 {
  (#leaf, #leaf)
} else { (make_tree(d - 1), make_tree(d - 1)) };
main() -> Tree = make_tree(3);
"#;

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_nslab_{tag}_{}_{id}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn verify_4way_and_elf(tag: &str, src: &str, exp: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, exp, "{tag}: kernel");
    assert_eq!(rep.jit_pre_pe_canonical, exp, "{tag}: pre-PE");
    assert_eq!(rep.jit_post_pe_canonical, exp, "{tag}: post-PE");
    assert_eq!(rep.aot_canonical, exp, "{tag}: AOT");

    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    assert!(!unit.has_errors(), "{tag}: {:?}", unit.diagnostics);
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, exp, "{tag}: run_jit");
    assert_eq!(jit_out.live_objects, 0, "{tag}: Perceus RC leak");

    let tmp = TempDirGuard::new(tag)?;
    let mut bcfg = BuildConfig::new(tmp.0.join(tag));
    (bcfg.opt_level, bcfg.strip, bcfg.emit_dwarf) = (OptLevel::Speed, true, false);
    let built = build_aot(&unit, &bcfg)?;
    let elf = fs::read(&built.binary.path)?;
    check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(inspect_elf64(&elf)?.debug_bytes, 0, "{tag}: debug");
    let out = Command::new(&built.binary.path).output()?;
    assert!(out.status.success(), "{tag}: {:?}", out.status);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), exp);
    eprintln!("4WAY_ELF_OK {tag}: elf_bytes={} debug=0", elf.len());
    Ok(unit)
}

fn compile_jit(unit: &CompiledUnit, enable_proof_opts: bool) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let rc_plan = plan_module_rc(&res.residual_module)?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts,
        atoms: unit.atoms,
    };
    Ok(JitModule::compile(&res.residual_module, &rc_plan, cfg)?)
}

fn call_i64(
    jit: &JitModule,
    sym: SymId,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> Result<i64, Box<dyn Error>> {
    let out = jit.call_by_name_owned(sym, ctx, args)?;
    let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
    ctx.heap.release(out)?;
    Ok(val)
}

fn assert_pmu(
    rep: &ScalingReport,
    wexp: WorkExpectation,
    bexp: BytesExpectation,
    max_w: f64,
    max_b: f64,
) -> TestRes {
    eprintln!(
        "PMU {}: {:?} w={}->{} ({:.2}x) b={}->{} ({:?})",
        rep.name,
        rep.metric,
        rep.work_small,
        rep.work_large,
        rep.work_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.bytes_ratio
    );
    if std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_bytes(bexp)?;
    rep.assert_work(wexp)?;
    assert!(
        rep.work_ratio <= max_w,
        "{} {:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_b, "{} bytes {:.2}x", rep.name, br);
    }
    Ok(())
}

fn assert_niched_clif(unit: &CompiledUnit, fn_name: &str) -> TestRes {
    let res = unit.residual().ok_or("missing residual")?;
    let sym = unit.interner.get(fn_name).ok_or("missing symbol")?;
    let cfg = InspectConfig {
        emit: EmitKind::Clif,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
    };
    let info = inspect_function_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        Some(&unit.interner),
        sym,
        cfg,
    )?;
    assert!(
        info.clif.contains("-> i64 tail {"),
        "{fn_name}:\n{}",
        info.clif
    );
    assert!(
        info.clif.contains("iconst.i64 0"),
        "{fn_name}:\n{}",
        info.clif
    );
    Ok(())
}

#[test]
fn perf_niche_slab_abi_dual_recursive_tree_audit() -> TestRes {
    let leaf = SymId(42);
    let tree_ty = ZirType::Union(vec![
        ZirType::Atom(Some(leaf)),
        ZirType::Tuple(vec![ZirType::Unknown, ZirType::Unknown]),
    ]);
    let multi_ty = ZirType::Union(vec![
        ZirType::Atom(Some(leaf)),
        ZirType::Tuple(vec![ZirType::Atom(Some(leaf)), ZirType::Atom(Some(leaf))]),
        ZirType::Tuple(vec![ZirType::Unknown, ZirType::Unknown]),
    ]);
    let ext = DualNicheContext {
        boundary: AbiBoundaryKind::ExternalCAbi,
        ..DualNicheContext::default()
    };
    assert_eq!(
        classify_dual_niche(&multi_ty, None, DualNicheContext::default()).kind,
        DualNicheKind::StandardWord
    );
    let ty = &tree_ty;
    let plan = classify_dual_niche(ty, None, DualNicheContext::default());
    assert_eq!(plan.kind, DualNicheKind::NichedPtr { bare_atom_count: 1 });
    assert_eq!(plan.register_bytes, 8);
    assert!(plan.tag_bits_eliminated && plan.skips_rc_on_sentinels);
    assert!(plan.abi_boundary_materializes_word && plan.atoms() == [42]);
    let enc_leaf = encode_niche_word(&plan, TaggedWord::atom(42))?;
    assert_eq!(enc_leaf, 0);
    assert!(niche_raw_skips_rc(&plan, enc_leaf));
    assert_eq!(decode_niche_word(&plan, enc_leaf)?, TaggedWord::atom(42));
    let enc_ptr = encode_niche_word(&plan, TaggedWord::heap_ptr(0x2000))?;
    assert_eq!(enc_ptr, 0x2000);
    assert!(!niche_raw_skips_rc(&plan, enc_ptr));
    assert_eq!(
        decode_niche_word(&plan, enc_ptr)?,
        TaggedWord::heap_ptr(0x2000)
    );
    let clif = emit_niche_boundary_clif("tree_boundary", &plan)?;
    assert!(clif.verified && clif.param_count == 1 && clif.return_count == 2);
    assert_eq!(
        classify_dual_niche(ty, None, ext).kind,
        DualNicheKind::StandardWord
    );
    assert!(encode_niche_word(&plan, TaggedWord::heap_ptr(0)).is_err());
    assert!(encode_niche_word(&plan, TaggedWord::heap_ptr(0x2001)).is_err());
    assert!(encode_niche_word(&plan, TaggedWord::atom(99)).is_err());
    Ok(())
}

#[test]
fn perf_niche_slab_4way_parity_and_theta_loop_promotion() -> TestRes {
    let bt_unit = verify_4way_and_elf("bt_full", BT_FULL_SRC, "int:1850")?;
    assert_niched_clif(&bt_unit, "make_tree")?;
    let th_unit = verify_4way_and_elf("theta_tree", THETA_TREE_SRC, "int:64")?;
    assert_niched_clif(&th_unit, "make_spine")?;
    let bnd = verify_differential_with_mode(
        "bt_bnd_d3",
        BOUNDARY_TREE_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert!(bnd.kernel_canonical.starts_with("tuple:(tuple:("));
    let _ = verify_4way_and_elf("bt_bnd_d3", BOUNDARY_TREE_SRC, &bnd.kernel_canonical)?;
    Ok(())
}

#[test]
fn perf_niche_slab_before_after_bytes_and_pmu_reduction() -> TestRes {
    let unit = compile_source_with_mode(
        "bt_ba.zed",
        BT_FULL_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics);
    let sym = unit.interner.get("bench_bt").ok_or("missing bench_bt")?;
    let (jb, ja) = (compile_jit(&unit, false)?, compile_jit(&unit, true)?);
    let (d13, d12) = (OwnedWord::int(13), OwnedWord::int(12));
    let (r1, r8) = (OwnedWord::int(1), OwnedWord::int(8));

    let run_fresh = |jit: &JitModule| -> Result<_, Box<dyn Error>> {
        Ok(measure_with_threads(|| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let v = call_i64(jit, sym, &mut ctx, &[&d13, &r1]).unwrap_or(-1);
            debug_assert_eq!(v, 16383);
            debug_assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        })?
        .1)
    };
    let run_warm = |jit: &JitModule| -> Result<_, Box<dyn Error>> {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        assert_eq!(call_i64(jit, sym, &mut ctx, &[&d12, &r1])?, 8191);
        let cell = RefCell::new(ctx);
        let (_, mut best) = measure_with_threads(|| {
            let mut c = cell.borrow_mut();
            black_box(call_i64(jit, sym, &mut c, &[&d12, &r8]).unwrap_or(-1))
        })?;
        for _ in 0..2 {
            let (_, s) = measure_with_threads(|| {
                let mut c = cell.borrow_mut();
                black_box(call_i64(jit, sym, &mut c, &[&d12, &r8]).unwrap_or(-1))
            })?;
            if s.work < best.work {
                best = s;
            }
        }
        assert_eq!(cell.borrow().heap.live_objects(), 0);
        Ok(best)
    };
    let (bf, af) = (run_fresh(&jb)?, run_fresh(&ja)?);
    let (bw, aw) = (run_warm(&jb)?, run_warm(&ja)?);
    let br = bf.bytes as f64 / af.bytes.max(1) as f64;
    let wr = bw.work as f64 / aw.work.max(1) as f64;
    eprintln!(
        "BEFORE_AFTER bt(d=13 fresh, d=12 warm): fresh_bytes {} -> {} B ({br:.2}x), \
         warm_work {} -> {} ({wr:.2}x), warm_after_bytes={} B",
        bf.bytes, af.bytes, bw.work, aw.work, aw.bytes,
    );
    assert!(af.bytes < bf.bytes);
    assert_eq!(aw.bytes, 0);
    assert!(aw.work < bw.work);
    Ok(())
}

#[test]
fn perf_niche_slab_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let bt_u = compile_source_with_mode(
        "bt_pmu.zed",
        BT_FULL_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    let bt_j = compile_jit(&bt_u, true)?;
    let bt_s = bt_u.interner.get("bench_bt").ok_or("missing")?;
    let (d10, r1) = (OwnedWord::int(10), OwnedWord::int(1));
    let mut bt_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(call_i64(&bt_j, bt_s, &mut bt_ctx, &[&d10, &r1])?, 2047);
    let bt_cell = RefCell::new(bt_ctx);
    let r_bt = check_scaling(
        "niche_slab_bt_d10_warm_1x_to_8x",
        4,
        5,
        |n| OwnedWord::int(n as i64),
        |reps| {
            let mut c = bt_cell.borrow_mut();
            let v = call_i64(&bt_j, bt_s, &mut c, &[&d10, reps]).unwrap_or(-1);
            debug_assert_eq!(c.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    assert_pmu(
        &r_bt,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::ExpectZero,
        LIN_CAP,
        O1_CAP,
    )?;

    let th_u = compile_source_with_mode(
        "th_pmu.zed",
        THETA_TREE_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    let th_j = compile_jit(&th_u, true)?;
    let th_s = th_u.interner.get("bench_theta_spine").ok_or("missing")?;
    let mut th_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(
        call_i64(&th_j, th_s, &mut th_ctx, &[&OwnedWord::int(1024)])?,
        1024
    );
    let th_cell = RefCell::new(th_ctx);
    let r_th = check_scaling(
        "niche_slab_theta_spine_128_to_1024",
        128,
        5,
        |n| OwnedWord::int(n as i64),
        |d| {
            let mut c = th_cell.borrow_mut();
            let v = call_i64(&th_j, th_s, &mut c, &[d]).unwrap_or(-1);
            debug_assert_eq!(c.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    assert_pmu(
        &r_th,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::ExpectZero,
        LIN_CAP,
        O1_CAP,
    )?;

    let r_fr = check_scaling(
        "niche_slab_bt_fresh_1x_to_8x",
        1,
        3,
        |n| n,
        |&trees| {
            let mut sum = 0i64;
            for _ in 0..trees {
                let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
                sum += call_i64(&bt_j, bt_s, &mut ctx, &[&d10, &r1]).unwrap_or(0);
                debug_assert_eq!(ctx.heap.live_objects(), 0);
            }
            black_box(sum)
        },
    )?;
    assert_pmu(
        &r_fr,
        WorkExpectation::Linear { min_ratio: 4.5 },
        BytesExpectation::MustAllocate,
        LIN_CAP,
        LIN_CAP,
    )?;

    let neg_alloc = check_scaling(
        "niche_slab_neg_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            keep(&v);
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let neg_zero = check_scaling(
        "niche_slab_neg_zero",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(i);
            }
            black_box(s)
        },
    )?;
    assert!(
        neg_zero
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    let neg_quad = check_scaling(
        "niche_slab_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    assert!(check_standalone_elf(b"not-an-elf", COMPILER_SYMBOL_DENYLIST, None).is_err());
    Ok(())
}
