//! Pinned hardware-PMU `1x -> 8x` scaling suite for the pure-Zed Shard 5A port of
//! `crates/zed-check/src/` (`zed/selfhost/check/**`).
//!
//! Covers:
//! 1. Linear `O(n)` (`<= 9.0x`, `MustAllocate`) `check_arrow_name_compat` over `n`-element tuples.
//! 2. Linear `O(n)` (`<= 9.0x`) `offset_stack_map_to_base` across `n`-layer offset stacks.
//! 3. Linear `O(n)` (`<= 9.0x`, `MustAllocate`) `compose_codec_chain` over `n` canonical layers.
//! 4. Constant `O(1)` (`<= 1.5x`, `BytesExpectation::ExpectZero`) `codec_class_rank` fast path.
//! 5. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and
//!    `SublinearLimitExceeded` all fail closed.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, PackageConfig, SyntaxMode, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

const STAGED_PKGS: [&str; 13] = [
    "check", "span", "intern", "hash", "ds", "num", "diag", "domains", "syntax", "types",
    "resolve", "zir", "kernel",
];

/// Minimal standalone module for `O(1)` zero-allocation `codec_class_rank` fast-path scaling.
const O1_RANK_GLUE: &str = r#"//! `O(1)` zero-allocation `codec_class_rank` fast-path probe.
import check.codec.{CodecClass, codec_class_rank};

/// Maps an integer selector to a `CodecClass` and returns its monotone rank + 1 (`O(1)`, 0 alloc).
probe_codec_rank_o1(k: int) -> int {
  cls: CodecClass = if k mod 3 == 0 {
    #canonicalCodec
  } else if k mod 3 == 1 {
    #codec
  } else {
    #lossyCodec
  };
  codec_class_rank(cls) + 1
}

/// Entry point required by workspace loader.
main() -> int = probe_codec_rank_o1(3);
"#;

fn selfhost_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost")
}

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            out.extend(zed_files(&path)?);
        } else if path.extension().is_some_and(|e| e == "zed") {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

struct BenchHarness {
    unit: CompiledUnit,
    jit: JitModule,
    _tmp: Option<PathBuf>,
}

impl Drop for BenchHarness {
    fn drop(&mut self) {
        if let Some(dir) = &self._tmp {
            let _ = fs::remove_dir_all(dir);
        }
    }
}

impl BenchHarness {
    fn compile_in_tree(rel: &str) -> Result<Self, Box<dyn Error>> {
        let path = selfhost_dir().join("check").join(rel);
        let ws = load_workspace_from_file(&path, &dot_pkg_config())?;
        if ws.has_errors() {
            return Err(render_diagnostics(
                ws.diagnostics.as_slice(),
                &ws.sources,
                DiagFormat::Plain,
            )
            .into());
        }
        Self::compile_linked(rel, &link_workspace_to_source(&ws), None)
    }

    fn compile_staged_glue(tag: &str, glue: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "zed-check-s5a-bench-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let sh = selfhost_dir();
        for pkg in STAGED_PKGS {
            let pd = sh.join(pkg);
            if !pd.exists() {
                continue;
            }
            for src in zed_files(&pd)? {
                let dst = root.join(src.strip_prefix(&sh)?);
                fs::create_dir_all(dst.parent().ok_or("no parent")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        let entry = root.join("bench_entry.zed");
        fs::write(&entry, glue)?;
        let ws = load_workspace_from_file(&entry, &dot_pkg_config())?;
        if ws.has_errors() {
            let _ = fs::remove_dir_all(&root);
            return Err(render_diagnostics(
                ws.diagnostics.as_slice(),
                &ws.sources,
                DiagFormat::Plain,
            )
            .into());
        }
        Self::compile_linked(tag, &link_workspace_to_source(&ws), Some(root))
    }

    fn compile_linked(
        tag: &str,
        linked: &str,
        tmp: Option<PathBuf>,
    ) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(tag, linked, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors() && unit.diagnostics.warning_count() == 0,
            "[{tag}] compile errors/warnings:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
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
            unit,
            jit,
            _tmp: tmp,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`").into())
    }

    fn call_owned(
        &self,
        rt: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        let sym = self.sym(name)?;
        Ok(self.jit.call_by_name_owned(sym, rt, args)?)
    }
}

fn measure_int(
    h: &BenchHarness,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> Result<ScalingReport, Box<dyn Error>> {
    let sym = h.sym(fn_name)?;
    let pick = |n: usize| if n == small_n { args[0] } else { args[1] };
    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let rep = check_scaling(label, small_n, reps, pick, |a| {
        let v = h
            .jit
            .call_by_name_owned(sym, rt, a)
            .ok()
            .and_then(|out| {
                let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                let _ = rt.heap.release(out);
                iv
            })
            .unwrap_or(-1);
        assert!(v > 0, "{fn_name} returned {v}");
        black_box(v)
    })?;
    eprintln!(
        "[r8_check_s5a_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.work_ratio < HARD_CAP,
        "{label} work {:.2}x >= {HARD_CAP}x",
        rep.work_ratio
    );
    Ok(rep)
}

fn check_linear(
    h: &BenchHarness,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
    expect_bytes: BytesExpectation,
) -> BenchRes {
    let rep = measure_int(h, rt, label, fn_name, small_n, args)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(expect_bytes)?;
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED,
        "{label} work {:.2}x > {PREFERRED}x",
        rep.work_ratio
    );
    if let Some(b) = rep.bytes_ratio {
        assert!(b <= PREFERRED, "{label} bytes {b:.2}x > {PREFERRED}x");
    }
    Ok(())
}

fn release_all(rt: &mut RtContext, words: Vec<OwnedWord>) -> BenchRes {
    for w in words {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_check_s5a_arrow_offset_codec_linear() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 16 } else { 32 };
    let large_n = small_n * 8;
    let h = BenchHarness::compile_in_tree("tests_s5a/probe_bench.zed")?;
    let mut rt = RtContext::default();

    let n_s = OwnedWord::int(small_n as i64);
    let n_l = OwnedWord::int(large_n as i64);

    let arr_s = h.call_owned(&mut rt, "setup_arrow_compat", &[&n_s])?;
    let arr_l = h.call_owned(&mut rt, "setup_arrow_compat", &[&n_l])?;
    check_linear(
        &h,
        &mut rt,
        &format!("check_s5a_arrow_compat_{small_n}_to_{large_n}"),
        "probe_arrow_compat_n",
        small_n,
        [&[&arr_s][..], &[&arr_l][..]],
        BytesExpectation::MustAllocate,
    )?;

    let off_s = h.call_owned(&mut rt, "setup_offset_stack", &[&n_s])?;
    let off_l = h.call_owned(&mut rt, "setup_offset_stack", &[&n_l])?;
    let rep_off = measure_int(
        &h,
        &mut rt,
        &format!("check_s5a_offset_stack_{small_n}_to_{large_n}"),
        "probe_offset_stack_n",
        small_n,
        [&[&off_s][..], &[&off_l][..]],
    )?;
    rep_off.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep_off.work_ratio <= PREFERRED,
        "offset_stack work {:.2}x > {PREFERRED}x",
        rep_off.work_ratio
    );

    let cod_s = h.call_owned(&mut rt, "setup_codec_chain", &[&n_s])?;
    let cod_l = h.call_owned(&mut rt, "setup_codec_chain", &[&n_l])?;
    check_linear(
        &h,
        &mut rt,
        &format!("check_s5a_codec_chain_{small_n}_to_{large_n}"),
        "probe_codec_chain_n",
        small_n,
        [&[&cod_s][..], &[&cod_l][..]],
        BytesExpectation::MustAllocate,
    )?;

    release_all(&mut rt, vec![arr_s, arr_l, off_s, off_l, cod_s, cod_l])
}

#[test]
fn scaling_check_s5a_codec_rank_o1_expect_zero() -> BenchRes {
    let small_n = 64;
    let large_n = small_n * 8;
    let h = BenchHarness::compile_staged_glue("o1_rank", O1_RANK_GLUE)?;
    let mut rt = RtContext::default();
    let k_s = OwnedWord::int(small_n as i64);
    let k_l = OwnedWord::int(large_n as i64);
    let rep = measure_int(
        &h,
        &mut rt,
        &format!("check_s5a_codec_rank_o1_{small_n}_to_{large_n}"),
        "probe_codec_rank_o1",
        small_n,
        [&[&k_s][..], &[&k_l][..]],
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_check_s5a_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_check_s5a_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "r8_check_s5a_neg_alloc",
        32,
        3,
        |n| n,
        |n| {
            let buf: Vec<u64> = (0..n).map(|i| i as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling(
        "r8_check_s5a_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| {
            let mut sum = 0_i64;
            for &x in v {
                sum = sum.wrapping_add(x);
            }
            black_box(sum)
        },
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
