//! JIT fixture compilation and zero-leak prebuilt argument wrapper for `r10_mop_verify_scaling.rs`.

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::black_box;
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_mop_scale_{tag}_{}_{}",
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

pub(crate) struct MopVerifyJit {
    unit: CompiledUnit,
    pub(crate) jit: JitModule,
}

impl MopVerifyJit {
    pub(crate) fn build() -> Result<Self, Box<dyn Error>> {
        let src_dir =
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/backend/mop_verify");
        let tmp = TempDirGuard::new("mop")?;
        fs::copy(
            src_dir.join("zed.manifest"),
            tmp.path().join("zed.manifest"),
        )?;
        let mut files = Vec::new();
        for entry in fs::read_dir(&src_dir)? {
            let p = entry?.path();
            if p.extension().is_some_and(|e| e == "zed") {
                files.push(p);
            }
        }
        files.sort();
        for p in files {
            let name = p.file_name().ok_or("missing file name")?;
            fs::copy(&p, tmp.path().join(name))?;
        }
        let driver = r#"//! Scaling benchmark entry forwarding `mop_verify` builders and runners.
import bench.{
  BenchA64Case,
  mv_bench_build_a64_check,
  mv_bench_build_cert,
  mv_bench_build_x64_ct,
  mv_bench_run_a64_check,
  mv_bench_run_cert_roundtrip,
  mv_bench_run_x64_ct,
};
import mop.{MOp};

b_a64_build(n: int) -> BenchA64Case = mv_bench_build_a64_check(n);
b_a64_run(c: BenchA64Case) -> int = mv_bench_run_a64_check(c);
b_x64_build(n: int) -> [int] = mv_bench_build_x64_ct(n);
b_x64_run(code: [int]) -> int = mv_bench_run_x64_ct(code);
b_cert_build(n: int) -> [MOp] = mv_bench_build_cert(n);
b_cert_run(ms: [MOp]) -> int = mv_bench_run_cert_roundtrip(ms);
main() -> int = b_a64_run(b_a64_build(4));
"#;
        let entry = tmp.path().join("_bench_entry.zed");
        fs::write(&entry, driver)?;
        let ws = load_workspace_from_file(
            &entry,
            &PackageConfig {
                syntax_mode: DotAssign,
                ..PackageConfig::default()
            },
        )?;
        assert!(
            !ws.has_errors(),
            "workspace errors:\n{}",
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
        );
        let linked = link_workspace_to_source(&ws);
        let unit = compile_source_with_mode(
            "mop_verify_scaling.zed",
            &linked,
            CompileConfig::default(),
            DotAssign,
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.warning_count() == 0,
            "compile diagnostics:\n{}",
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
        Ok(Self { unit, jit })
    }

    pub(crate) fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`").into())
    }
}

pub(crate) struct PrebuiltFixture {
    ctx: RefCell<RtContext>,
    val: Option<OwnedWord>,
    base_live: u64,
}

impl PrebuiltFixture {
    pub(crate) fn build(
        jit: &JitModule,
        build_sym: SymId,
        n: usize,
    ) -> Result<Self, Box<dyn Error>> {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let arg = OwnedWord::int(n as i64);
        let val = jit.call_by_name_owned(build_sym, &mut ctx, &[&arg])?;
        let base_live = ctx.heap.live_objects();
        Ok(Self {
            ctx: RefCell::new(ctx),
            val: Some(val),
            base_live,
        })
    }

    pub(crate) fn release_and_assert_zero_leaks(mut self) -> Result<(), Box<dyn Error>> {
        if let Some(v) = self.val.take() {
            let mut ctx = self.ctx.borrow_mut();
            ctx.heap.release(v)?;
            assert_eq!(
                ctx.heap.live_objects(),
                0,
                "Perceus RC leak after fixture teardown"
            );
        }
        Ok(())
    }
}

impl Drop for PrebuiltFixture {
    fn drop(&mut self) {
        if let Some(v) = self.val.take() {
            let mut ctx = self.ctx.borrow_mut();
            let _ = ctx.heap.release(v);
        }
    }
}

pub(crate) fn invoke_prebuilt(
    jit: &JitModule,
    sym: SymId,
    fx: &PrebuiltFixture,
    min_val: i64,
) -> u64 {
    let mut ctx = fx.ctx.borrow_mut();
    let Some(ref prebuilt) = fx.val else {
        return u64::MAX;
    };
    let res = jit.call_by_name_owned(sym, &mut ctx, &[prebuilt]);
    assert!(res.is_ok(), "JIT prebuilt bench call failed");
    if let Ok(out) = res {
        let val = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|w| w.as_word().as_int())
            .unwrap_or(i64::MIN);
        assert!(val >= min_val, "unexpected bench result {val} < {min_val}");
        let rel = ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        let live = ctx.heap.live_objects();
        assert_eq!(live, fx.base_live, "Perceus RC leak during PMU scaling");
        black_box(val as u64 ^ live)
    } else {
        u64::MAX
    }
}
