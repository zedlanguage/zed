//! Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls for the
//! audited `zed/backend/x64_full/branch_relax.zed` and `zed/lib/arch/` fixes.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_be_scale_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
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

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn compile_staged_jit(
    rel_dir: &str,
    tag: &str,
    driver_src: &str,
    entry_fn: &str,
) -> Result<(JitModule, zed_intern::SymId), Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let src_dir = repo_root().join(rel_dir);
    let manifest = src_dir.join("zed.manifest");
    if manifest.exists() {
        fs::copy(&manifest, tmp.path().join("zed.manifest"))?;
        for entry in fs::read_dir(&src_dir)? {
            let p = entry?.path();
            if p.extension().is_some_and(|e| e == "zed") {
                let name = p.file_name().ok_or("missing filename")?;
                fs::copy(&p, tmp.path().join(name))?;
            }
        }
    } else {
        fs::copy(
            repo_root().join("zed/lib/zed.manifest"),
            tmp.path().join("zed.manifest"),
        )?;
        let sub = tmp.path().join("arch");
        fs::create_dir_all(&sub)?;
        for entry in fs::read_dir(&src_dir)? {
            let p = entry?.path();
            if p.extension().is_some_and(|e| e == "zed") {
                let name = p.file_name().ok_or("missing filename")?;
                fs::copy(&p, sub.join(name))?;
            }
        }
    }
    let entry = tmp.path().join("_scale_driver.zed");
    fs::write(&entry, driver_src)?;
    let ws = load_workspace_from_file(
        &entry,
        &PackageConfig {
            syntax_mode: DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !ws.has_errors(),
        "[{tag}] workspace errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(tag, &linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile diagnostics:\n{}",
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
    let sym = unit.interner.get(entry_fn).ok_or("missing entry_fn")?;
    Ok((jit, sym))
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[r10_be_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x > preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x > preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

#[test]
fn x64_branch_relax_validate_scaling() -> TestRes {
    let driver = r#"
import branch_relax.{x64_bbuf_jmp, x64_bbuf_label, x64_bbuf_new, x64_bbuf_push_nops, x64_relax_and_emit};

bench_relax(n: int) -> int {
  buf = loop i {
    initial .b = x64_bbuf_new(n);
    while i < n;
    b1 = x64_bbuf_jmp(b, i);
    b2 = x64_bbuf_push_nops(b1, 2);
    b' = x64_bbuf_label(b2, i);
  }.b;
  match x64_relax_and_emit(buf) {
    #invalidBranch -> -1,
    r -> r.bytes.len,
  }
}
"#;
    let (jit, sym) =
        compile_staged_jit("zed/backend/x64_full", "x64_relax", driver, "bench_relax")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        "x64_branch_relax_validate",
        256,
        2048,
        |n| n,
        |&n| {
            let arg = OwnedWord::int(i64::try_from(n).unwrap_or(0));
            let out = jit.call_by_name_owned(sym, &mut ctx, &[&arg]).ok();
            let len = out
                .as_ref()
                .and_then(|w| w.as_ref(&ctx.heap).ok())
                .and_then(|r| r.as_word().as_int())
                .unwrap_or(-1);
            if let Some(w) = out {
                let _ = ctx.heap.release(w);
            }
            black_box(len);
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn lib_arch_confined_path_and_utf16_scaling() -> TestRes {
    let driver = r#"
import arch.ffi_bridge.{utf8_to_utf16le_checked};
import arch.macos.{macos_check_confined_path};
import arch.windows.{windows_check_confined_path};

bench_arch(n: int) -> int {
  p = loop i {
    initial .out = [47];
    while i < n;
    out' = out.push(97);
  }.out;
  m = match macos_check_confined_path([47], p, false) { #ok -> 1, _ -> 0 };
  w = match windows_check_confined_path([67, 58, 92], [67, 58, 92, 97], false) { #ok -> 1, _ -> 0 };
  u = match utf8_to_utf16le_checked(p) { #invalidUtf8 -> 0, #embeddedNul -> 0, xs -> xs.len };
  m + w + u
}
"#;
    let (jit, sym) = compile_staged_jit("zed/lib/arch", "arch_scale", driver, "bench_arch")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        "lib_arch_confined_utf16",
        256,
        2048,
        |n| n,
        |&n| {
            let arg = OwnedWord::int(i64::try_from(n).unwrap_or(0));
            let out = jit.call_by_name_owned(sym, &mut ctx, &[&arg]).ok();
            let v = out
                .as_ref()
                .and_then(|w| w.as_ref(&ctx.heap).ok())
                .and_then(|r| r.as_word().as_int())
                .unwrap_or(-1);
            if let Some(w) = out {
                let _ = ctx.heap.release(w);
            }
            black_box(v);
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn scaling_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    let err_w = quad.and_then(|r| r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }));
    assert!(
        matches!(err_w, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control did not fail closed: {err_w:?}"
    );

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    let err_b = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(err_b, Err(BenchError::UnexpectedAllocation { .. })),
        "ExpectZero negative control did not fail closed: {err_b:?}"
    );
    Ok(())
}
