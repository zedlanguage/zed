//! Hardware-PMU `1x -> 8x` scaling verification and negative controls for `R9-00/zedc-rebind`
//! (`zed/selfhost/libzed_rebind/` executing over external 8-domain `libzed`).
//!
//! All JIT compilation and `RtContext` initialization run strictly outside measured closures;
//! teardown verifies `live_objects() == 0`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, compile_source_with_mode, discover_libzed_root,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_WORK_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct RtLeakGuard(RtContext);

impl RtLeakGuard {
    fn new() -> Self {
        Self(RtContext::new(DEFAULT_STACK_LIMIT))
    }
}

impl Drop for RtLeakGuard {
    fn drop(&mut self) {
        assert_eq!(
            self.0.heap.live_objects(),
            0,
            "RtContext leaked RC heap objects during scaling teardown"
        );
    }
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_sh_rebind_scale_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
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

fn selfhost_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost")
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> BenchRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let path = entry?.path();
        let target = dst.join(path.file_name().ok_or("missing file name")?);
        if path.is_dir() {
            copy_dir_recursive(&path, &target)?;
        } else {
            fs::copy(&path, &target)?;
        }
    }
    Ok(())
}

fn compile_selfhost_rebind_jit(tag: &str, main_src: &str) -> Result<JitModule, Box<dyn Error>> {
    let outer = TempDirGuard::new(tag)?;
    let libzed = discover_libzed_root(&selfhost_root())
        .ok_or("external `libzed` root not found; set ZED_LIBZED_DIR or keep sibling `libzed/`")?;
    symlink(&libzed, outer.path().join("libzed"))?;
    let pkg = outer.path().join("selfhost");
    fs::create_dir_all(&pkg)?;
    fs::copy(
        selfhost_root().join("zed.manifest"),
        pkg.join("zed.manifest"),
    )?;
    copy_dir_recursive(
        &selfhost_root().join("libzed_rebind"),
        &pkg.join("libzed_rebind"),
    )?;
    let entry = pkg.join("bench_entry.zed");
    fs::write(&entry, main_src)?;
    let pkg_cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg_cfg)?;
    assert!(
        !ws.has_errors(),
        "[{tag}] workspace load errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    let mut unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let rmod = res.residual_module.clone();
    let rrc = res.residual_rc_plan.clone();
    Ok(JitModule::compile(
        &rmod,
        &rrc,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: AtomTable::from_interner(&mut unit.interner),
            ..JitConfig::default()
        },
    )?)
}

fn assert_scaling(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_selfhost_libzed_rebind_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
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

#[test]
fn r9_selfhost_libzed_rebind_linear_pmu_scaling() -> BenchRes {
    let make_main = |n: usize| {
        format!(
            "//! Linear scaling bench over `zed/selfhost/libzed_rebind/` + external `libzed`.\n\
             import libzed_rebind.codec_vfs.{{rebind_codec_vfs_linear_bench}};\n\
             import libzed_rebind.core_math_algo.{{rebind_core_linear_bench}};\n\
             \n\
             /// Entry point.\n\
             main() -> int = rebind_core_linear_bench({n}) + rebind_codec_vfs_linear_bench({n});\n"
        )
    };
    let small_n = 128usize;
    let jit_small = compile_selfhost_rebind_jit("sh_rebind_lin_s", &make_main(small_n))?;
    let jit_large = compile_selfhost_rebind_jit("sh_rebind_lin_l", &make_main(small_n * 8))?;
    let mut rt = RtLeakGuard::new();
    let rep = check_scaling(
        "r9_selfhost_libzed_rebind_linear_128_to_1024",
        small_n,
        5,
        |n| if n == small_n { &jit_small } else { &jit_large },
        |jit| {
            let res = jit.call_entry(&mut rt.0);
            assert!(res.is_ok(), "linear JIT call failed: {:?}", res.err());
            black_box(res)
        },
    )?;
    assert_eq!(rt.0.heap.live_objects(), 0, "linear scaling leaked objects");
    assert_scaling(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn r9_selfhost_libzed_rebind_o1_pmu_scaling() -> BenchRes {
    let make_main = |n: usize| {
        format!(
            "//! O(1) zero-allocation scaling bench over `zed/selfhost/libzed_rebind/` + `libzed`.\n\
             import libzed_rebind.text_sys_proto.{{rebind_o1_dispatch_probe}};\n\
             \n\
             /// Entry point.\n\
             main() -> int = rebind_o1_dispatch_probe({n});\n"
        )
    };
    let small_n = 256usize;
    let jit_small = compile_selfhost_rebind_jit("sh_rebind_o1_s", &make_main(small_n))?;
    let jit_large = compile_selfhost_rebind_jit("sh_rebind_o1_l", &make_main(small_n * 8))?;
    let mut rt = RtLeakGuard::new();
    let rep = check_scaling(
        "r9_selfhost_libzed_rebind_o1_256_to_2048",
        small_n,
        7,
        |n| if n == small_n { &jit_small } else { &jit_large },
        |jit| {
            let res = jit.call_entry(&mut rt.0);
            assert!(res.is_ok(), "O(1) JIT call failed: {:?}", res.err());
            black_box(res)
        },
    )?;
    assert_eq!(rt.0.heap.live_objects(), 0, "O(1) scaling leaked objects");
    assert_scaling(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )
}

#[test]
fn r9_selfhost_libzed_rebind_negative_controls_3_of_3() -> BenchRes {
    // 1. Quadratic workload triggers `WorkLimitExceeded`.
    let quad = check_scaling(
        "r9_sh_rebind_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // 2. Allocating closure under `ExpectZero` triggers `UnexpectedAllocation`.
    let alloc_rep = check_scaling(
        "r9_sh_rebind_neg_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.len())
        },
    )?;
    let alloc_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc_err:?}"
    );

    // 3. Linear workload under `WorkExpectation::Sublinear` triggers `SublinearLimitExceeded`.
    let lin_rep = check_scaling(
        "r9_sh_rebind_neg_sublinear",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 1;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) ^ 0x9e37_79b9_7f4a_7c15);
            }
            black_box(acc)
        },
    )?;
    let const_err = lin_rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: O1_WORK_CAP,
    });
    assert!(
        matches!(const_err, Err(BenchError::SublinearLimitExceeded { .. })),
        "expected SublinearLimitExceeded, got {const_err:?}"
    );
    Ok(())
}
