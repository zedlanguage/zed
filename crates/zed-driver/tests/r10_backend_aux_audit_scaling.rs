//! Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls for the
//! audited `zed/backend/link/` (`ctor_audit`) and `zed/backend/mlir_llvm/` (`llvm_text`)
//! modules.

#![forbid(unsafe_code)]

use std::cell::RefCell;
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
            "zed_r10_aux_scale_{tag}_{}_{}",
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
    fns: &[&str],
) -> Result<(JitModule, Vec<zed_intern::SymId>), Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let src_dir = repo_root().join(rel_dir);
    for entry in fs::read_dir(&src_dir)? {
        let p = entry?.path();
        if p.is_file()
            && let Some(name) = p.file_name()
        {
            fs::copy(&p, tmp.path().join(name))?;
        }
    }
    if !tmp.path().join("zed.manifest").exists() {
        fs::write(
            tmp.path().join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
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
    let mut syms = Vec::with_capacity(fns.len());
    for name in fns {
        syms.push(
            unit.interner
                .get(name)
                .ok_or_else(|| format!("missing fn `{name}`"))?,
        );
    }
    Ok((jit, syms))
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[r10_aux_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

/// Hardware-PMU `1x -> 8x` scaling of `ctor_audit::audit_binary_ctors` over ELF64 binaries
/// with `64` vs `512` sections (pre-built outside the measured closure via `setup_fn`).
#[test]
fn ctor_audit_elf64_scaling() -> TestRes {
    let driver = r#"
import ctor_audit.{audit_binary_ctors};
import elf_consts.{
  ELF64_EHDR_SIZE, ELF64_SHDR_SIZE, ELFCLASS64, ELFDATA2LSB, ELFOSABI_SYSV,
  ELF_MAG0, ELF_MAG1, ELF_MAG2, ELF_MAG3, EV_CURRENT, SHT_PROGBITS, SHT_STRTAB,
};
import link_bytes.{push_u16, push_u32, push_u64, push_zeros};

build_elf(n: int) -> [int] {
  strtab = [0, 46, 116, 101, 120, 116, 0];
  shoff = ELF64_EHDR_SIZE + strtab.len;
  h0 = [ELF_MAG0, ELF_MAG1, ELF_MAG2, ELF_MAG3, ELFCLASS64, ELFDATA2LSB, EV_CURRENT, ELFOSABI_SYSV];
  h1 = push_zeros(h0, 32);
  h2 = push_u64(h1, shoff);
  h3 = push_zeros(h2, 10);
  h4 = push_u16(push_u16(push_u16(h3, ELF64_SHDR_SIZE), n + 2), 1);
  b1 = loop i { initial .o = h4; while i < strtab.len; o' = o.push(strtab[i] else #outOfBounds -> 0); }.o;
  b2 = push_zeros(b1, ELF64_SHDR_SIZE);
  b3 = push_zeros(
    push_u64(push_u64(push_zeros(push_u32(push_u32(b2, 0), SHT_STRTAB), 16), ELF64_EHDR_SIZE), strtab.len),
    24,
  );
  loop i {
    initial .o = b3;
    while i < n;
    o' = push_zeros(push_u64(push_u64(push_zeros(push_u32(push_u32(o, 1), SHT_PROGBITS), 16), 0), 8), 24);
  }.o
}

bench_audit(bs: [int]) -> int = match audit_binary_ctors(bs, false, false) {
  #clean -> 1,
  #waived(k) -> k,
  #rejected(_) -> -1,
  #malformed(_) -> -2,
};

main() -> int = bench_audit(build_elf(4));
"#;
    let (jit, syms) = compile_staged_jit(
        "zed/backend/link",
        "ctor_audit_scale",
        driver,
        &["build_elf", "bench_audit"],
    )?;
    let (build_sym, bench_sym) = (syms[0], syms[1]);
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let built_inputs: RefCell<Vec<OwnedWord>> = RefCell::new(Vec::new());
    let rep = check_scaling(
        "ctor_audit_elf64",
        64,
        512,
        |n| {
            let mut c = ctx.borrow_mut();
            let arg = OwnedWord::int(i64::try_from(n).unwrap_or(0));
            let elf = jit
                .call_by_name_owned(build_sym, &mut c, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let mut inputs = built_inputs.borrow_mut();
            let idx = inputs.len();
            inputs.push(elf);
            idx
        },
        |&idx| {
            let mut c = ctx.borrow_mut();
            let inputs = built_inputs.borrow();
            let inp = &inputs[idx];
            let out = jit.call_by_name_owned(bench_sym, &mut c, &[inp]).ok();
            let v = out
                .as_ref()
                .and_then(|w| w.as_ref(&c.heap).ok())
                .and_then(|r| r.as_word().as_int())
                .unwrap_or(-99);
            if let Some(w) = out {
                let _ = c.heap.release(w);
            }
            black_box(v);
        },
    )?;
    {
        let mut c = ctx.borrow_mut();
        for w in built_inputs.into_inner() {
            c.heap.release(w)?;
        }
        assert_eq!(c.heap.live_objects(), 0, "leaked objects");
    }
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

/// Hardware-PMU `1x -> 8x` scaling of `llvm_text::llvm_bench_emit_text_linear` (`64` -> `512` ops).
#[test]
fn llvm_text_emit_linear_scaling() -> TestRes {
    let driver = r#"
import llvm_text.{llvm_bench_emit_text_linear};

bench_llvm(n: int) -> int = llvm_bench_emit_text_linear(n).byte_len;

main() -> int = bench_llvm(8);
"#;
    let (jit, syms) = compile_staged_jit(
        "zed/backend/mlir_llvm",
        "llvm_text_scale",
        driver,
        &["bench_llvm"],
    )?;
    let bench_sym = syms[0];
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        "llvm_text_emit_linear",
        64,
        512,
        |n| n,
        |&n| {
            let arg = OwnedWord::int(i64::try_from(n).unwrap_or(0));
            let out = jit.call_by_name_owned(bench_sym, &mut ctx, &[&arg]).ok();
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
    assert_eq!(ctx.heap.live_objects(), 0, "leaked objects");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

/// Negative controls proving `WorkExpectation::Linear` and `BytesExpectation::ExpectZero`
/// fail closed on quadratic and allocating workloads.
#[test]
fn negative_controls_prove_checks_can_fail() -> TestRes {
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
