//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for `R8-01/zed-l1`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Compiles the actual self-hosted pure-Zed Layer-1 compiler modules
//! (`zed/compiler/syntax.zed`, `zed/compiler/zir.zed`) via Cranelift JIT once
//! outside the measured closures, pre-allocates `1x -> 8x` `Bytes` inputs on
//! `RtHeap` (zero fixture setup/teardown inside measured closures, `live_objects() == 0`
//! verified on `Drop`), and asserts:
//! 1. `O(N)` compiled self-hosted Zed lexer + Pratt parser (`lex_and_parse_checksum`,
//!    `32 -> 256` declarations, `MustAllocate`, `<= 9.0x` work & heap bytes);
//! 2. `O(V + E)` compiled self-hosted Zed ZIR decoder + validator + alpha-hasher +
//!    Perceus RC planner/verifier (`validate_and_rc_packed_zir`, `64 -> 512` RVSDG
//!    nodes, `MustAllocate`, `<= 9.0x` work & heap bytes);
//! 3. `O(V + E)` zero-allocation compiled self-hosted Zed packed ZIR structural
//!    validator (`validate_packed_zir_bytes`, `256 -> 2_048` nodes, `ExpectZero`
//!    `0 -> 0 B`, `<= 9.0x` work);
//! 4. Negative controls proving BOTH quadratic (`WorkLimitExceeded`) and unexpected
//!    allocation (`UnexpectedAllocation`) fail deterministically.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, SyntaxMode, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn compiler_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/compiler")
}

fn compile_l1_jit(
    module_file: &str,
    driver_main: &str,
) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let base = fs::read_to_string(compiler_dir().join(module_file))?;
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("zed-r8-l1-scale-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("syntax"))?;
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        dir.join("syntax/lex.zed"),
        fs::read_to_string(compiler_dir().join("syntax/lex.zed"))?,
    )?;
    let entry_path = dir.join("entry.zed");
    fs::write(&entry_path, format!("{base}\n\n{driver_main}\n"))?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry_path, &pkg)?;
    let _ = fs::remove_dir_all(&dir);
    assert!(
        !ws.has_errors(),
        "workspace load errors in `{module_file}`:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let src = link_workspace_to_source(&ws);
    let mut unit = compile_source_with_mode(
        module_file,
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors in `{module_file}`:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let entry = res.residual_module.entry.ok_or("missing entry function")?;
    let residual_mod = res.residual_module.clone();
    let residual_rc = res.residual_rc_plan.clone();
    let jit = JitModule::compile(
        &residual_mod,
        &residual_rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut unit.interner),
        },
    )?;
    Ok((jit, entry))
}

struct BytesJitFixture {
    ctx: RtContext,
    input: Option<OwnedWord>,
}

impl Drop for BytesJitFixture {
    fn drop(&mut self) {
        if let Some(w) = self.input.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "JIT fixture leaked RtHeap objects"
        );
    }
}

fn build_zed_source_bytes(n_decls: usize) -> Vec<u8> {
    let mut out = String::with_capacity(n_decls * 44);
    for i in 0..n_decls {
        let _ = writeln!(out, "f{i}(x, y) = x + y * {} - {};", (i % 7) + 2, i % 5);
    }
    out.into_bytes()
}

fn build_packed_zir_bytes(n_nodes: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(n_nodes * 4);
    for idx in 0..n_nodes {
        let (kind, repr, d0, d1): (u8, u8, u8, u8) = if idx == 0 {
            (2, 1, 0, 0) // zir_param, heap
        } else if idx % 4 == 1 {
            (6, 1, 0, 0) // zir_alloc, heap
        } else if idx % 4 == 2 {
            (7, 0, 1, 0) // zir_use_borrow(idx - 1), scalar
        } else if idx % 4 == 3 {
            (8, 0, 2, 1) // zir_use_consume(idx - 2, idx - 1), scalar
        } else {
            (3, 0, 1, 2) // zir_add(idx - 1, idx - 2), scalar
        };
        out.extend_from_slice(&[kind, repr, d0, d1]);
    }
    out
}

fn make_bytes_fixture(raw: &[u8]) -> RefCell<BytesJitFixture> {
    let mut ctx = RtContext::default();
    let input = ctx.heap.alloc_bytes_owned(raw).ok();
    RefCell::new(BytesJitFixture { ctx, input })
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> BenchRes {
    eprintln!(
        "[r8_zed_l1_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(bytes_exp)?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "{} work {:.2}x >= hard cap {:.1}x ({:?})",
        rep.name,
        rep.work_ratio,
        HARD_LIMIT_RATIO,
        rep.metric
    );
    if !cfg!(debug_assertions) {
        assert!(
            !rep.above_preferred,
            "{} work {:.2}x > preferred {:.1}x ({:?})",
            rep.name, rep.work_ratio, PREFERRED_RATIO, rep.metric
        );
        if let Some(br) = rep.bytes_ratio {
            assert!(
                br <= PREFERRED_RATIO,
                "{} bytes {:.2}x > preferred {:.1}x",
                rep.name,
                br,
                PREFERRED_RATIO
            );
        }
    }
    Ok(())
}

fn invoke_bytes_jit(jit: &JitModule, entry: FuncId, cell: &RefCell<BytesJitFixture>) -> i64 {
    let mut g = cell.borrow_mut();
    let BytesJitFixture { ctx, input } = &mut *g;
    assert!(input.is_some(), "fixture Bytes allocation failed");
    let Some(b_ref) = input.as_ref() else {
        return black_box(0i64);
    };
    let live_before = ctx.heap.live_objects();
    let out = jit.call_func_owned(entry, ctx, &[b_ref]).ok();
    let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
    if let Some(owned) = out {
        let _ = ctx.heap.release(owned);
    }
    assert!(val > 0, "JIT call returned non-positive checksum {val}");
    assert_eq!(
        ctx.heap.live_objects(),
        live_before,
        "JIT call leaked RtHeap objects beyond pre-allocated input"
    );
    black_box(val)
}

fn bench_syntax_lex_parse() -> BenchRes {
    let (jit, entry) = compile_l1_jit(
        "syntax.zed",
        "main(bs: Bytes) -> int = lex_and_parse_checksum(bs);",
    )?;
    let rep = check_scaling(
        "r8_l1_syntax_lex_pratt_parse_32_to_256",
        32,
        8,
        |n| make_bytes_fixture(&build_zed_source_bytes(n)),
        |cell| invoke_bytes_jit(&jit, entry, cell),
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn bench_zir_validate_rc() -> BenchRes {
    let (jit, entry) = compile_l1_jit(
        "zir.zed",
        "main(bs: Bytes) -> int = validate_and_rc_packed_zir(bs);",
    )?;
    let rep = check_scaling(
        "r8_l1_zir_validate_alpha_rc_64_to_512",
        64,
        8,
        |n| make_bytes_fixture(&build_packed_zir_bytes(n)),
        |cell| invoke_bytes_jit(&jit, entry, cell),
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn bench_zir_validate_zero_alloc() -> BenchRes {
    let (jit, entry) = compile_l1_jit(
        "zir.zed",
        "main(bs: Bytes) -> int = validate_packed_zir_bytes(bs);",
    )?;
    let rep = check_scaling(
        "r8_l1_zir_validate_zero_alloc_256_to_2048",
        256,
        8,
        |n| make_bytes_fixture(&build_packed_zir_bytes(n)),
        |cell| invoke_bytes_jit(&jit, entry, cell),
    )?;
    assert_linear(&rep, BytesExpectation::ExpectZero)
}

fn verify_negative_controls() -> BenchRes {
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_r8_zed_l1",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 31) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_under_expect_zero_r8_zed_l1",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn r8_zed_l1_self_hosted_syntax_and_zir_pmu_scaling() -> BenchRes {
    bench_syntax_lex_parse()?;
    bench_zir_validate_rc()?;
    bench_zir_validate_zero_alloc()?;
    verify_negative_controls()
}
