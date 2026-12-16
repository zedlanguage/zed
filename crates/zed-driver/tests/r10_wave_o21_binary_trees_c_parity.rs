//! Wave O21: `binary_trees` 4-way differential parity (`< 1 MB` stripped AOT ELF, `live_objects == 0`),
//! compressed `NichedPtr` inline RC CLIF audit, and Core-0 `ZED_BENCH_REQUIRE_PMU=1` `1x -> 8x`
//! hardware-PMU scaling + negative controls for `PairSlab` bump-cursor & batched teardown.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, keep,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, check_standalone_elf, dump_module_clif};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_rt::RtHeap;
use zed_rt::pair_slab_codec::OwnedNichedPair;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const O1_CAP: f64 = 1.5;
const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const BT_SRC: &str = r#"
local type Tree = #leaf | (Tree, Tree);

local make_tree(depth: int[0..=20]) -> Tree = if depth == 0 { #leaf } else if depth == 1 {
  (#leaf, #leaf)
} else { (make_tree(depth - 1), make_tree(depth - 1)) };

local check_tree(t: Tree, acc: int[0..]) -> int[0..] = match t {
  #leaf -> acc + 1,
  (#leaf, #leaf) -> acc + 3,
  (left, right) -> check_tree(right, check_tree(left, acc + 1)),
};

local run_bt(d: int[0..=16]) -> int[0..] {
  stretch = check_tree(make_tree(d + 1), 0);
  long_lived = make_tree(d);
  shared = make_tree(4);
  s1 = check_tree(shared, 0);
  s2 = check_tree(shared, 0);
  stretch + check_tree(long_lived, 0) + s1 + s2
}

main() -> int = run_bt(8);
"#;

fn tmp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let p = std::env::temp_dir().join(format!("zed_o21_{tag}_{}_{seq}", std::process::id()));
    fs::create_dir_all(&p)?;
    Ok(p)
}

fn assert_scaling(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    if std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn build_niched_tree(heap: &mut RtHeap, depth: usize) -> OwnedNichedPair {
    if depth == 0 {
        return OwnedNichedPair::leaf();
    }
    let l = build_niched_tree(heap, depth - 1);
    let r = build_niched_tree(heap, depth - 1);
    heap.alloc_niched_pair_owned(l, r)
        .unwrap_or_else(|_| OwnedNichedPair::leaf())
}

#[test]
fn o21_four_way_differential_parity_and_stripped_aot_elf() -> TestRes {
    // 1. 4-way differential parity: Kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF.
    //    Expected: stretch(9)=1023 + long(8)=511 + 2 * shared(4)=62 => 1596.
    let expected = "int:1596";
    let rep = verify_differential_with_mode(
        "r10_o21_bt_4way",
        BT_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.jit_pre_pe_canonical, expected);
    assert_eq!(rep.jit_post_pe_canonical, expected);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // 2. Compile, audit compressed NichedPtr inline RC CLIF, and verify live_objects() == 0.
    let unit = compile_source_with_mode(
        "r10_o21_bt_4way.zed",
        BT_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics);
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let rc_plan = zed_zir::plan_module_rc(&elab.module)?;
    let clif = dump_module_clif(&elab.module, &rc_plan, unit.atoms, OptLevel::Fast, true)?;
    assert!(
        clif.contains("0x3fff_ffff_ffff_fffe") || clif.contains("0x3fff_ffff_ffff_fffd"),
        "expected compressed unsigned RC range bound in NichedPtr CLIF"
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected);
    assert_eq!(jit_out.live_objects, 0, "Perceus RC leak in binary_trees");

    // 3. Stripped standalone AOT ELF < 1 MB with 0 compiler symbols.
    let dir = tmp_dir("aot")?;
    let mut bcfg = BuildConfig::new(dir.join("bt_o21"));
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    let built = build_aot(&unit, &bcfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn o21_benchkit_slab_reuse_zero_alloc_and_fresh_linear_scaling() -> TestRes {
    // 1. Pre-warmed PairSlab recycling repeated depth-7 trees (127 nodes/tree) -> ExpectZero OS bytes.
    let mut warm_heap = RtHeap::new();
    let warm = build_niched_tree(&mut warm_heap, 7);
    warm_heap.release_niched_pair(warm)?;
    assert_eq!(warm_heap.live_objects(), 0);

    let rep_zero = check_scaling(
        "o21_pair_slab_recycled_zero_os_alloc",
        32,
        5,
        |n| n,
        |&iters| {
            let mut acc = 0u64;
            for _ in 0..iters {
                let root = build_niched_tree(&mut warm_heap, 7);
                acc ^= root.raw();
                let _ = warm_heap.release_niched_pair(root);
            }
            black_box(acc)
        },
    )?;
    assert_eq!(warm_heap.live_objects(), 0);
    assert_scaling(
        &rep_zero,
        WorkExpectation::Linear { min_ratio: 5.5 },
        BytesExpectation::ExpectZero,
        LINEAR_CAP,
        O1_CAP,
    )?;

    // 2. Fresh-heap bump-cursor allocation scaling 1x -> 8x -> MustAllocate & linear work/bytes.
    let rep_fresh = check_scaling(
        "o21_pair_slab_fresh_bump_1x_to_8x",
        4096,
        3,
        |n| n,
        |&nodes| {
            let mut heap = RtHeap::new();
            let mut root = OwnedNichedPair::leaf();
            for _ in 0..nodes {
                root = heap
                    .alloc_niched_pair_owned(root, OwnedNichedPair::leaf())
                    .unwrap_or_else(|_| OwnedNichedPair::leaf());
            }
            keep(&root);
            let _ = heap.release_niched_pair(root);
            black_box(heap.live_objects())
        },
    )?;
    assert_scaling(
        &rep_fresh,
        WorkExpectation::Linear { min_ratio: 4.5 },
        BytesExpectation::MustAllocate,
        LINEAR_CAP,
        LINEAR_CAP,
    )?;
    Ok(())
}

#[test]
fn o21_benchkit_negative_controls() -> TestRes {
    let rep_neg_alloc = check_scaling(
        "o21_neg_unexpected_alloc",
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
        rep_neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let res_neg_quad = check_scaling(
        "o21_neg_quadratic_work",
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
        res_neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
