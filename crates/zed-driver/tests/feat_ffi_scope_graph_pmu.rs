//! End-to-end verification, 4-way `< 1 MB` stripped ELF parity, and Core-0 hardware-PMU
//! `1x -> 8x` `O(V + E)` scaling + fail-closed negative controls for Cross-Language FFI
//! Scope Graphs (`EVCS 2023`, `docs/TODO.md §10.2`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::live_patch::LivePatchEngine;
use zed_driver::lsp_session::features::{build_hover_info, build_span_index};
use zed_driver::{
    BuildConfig, CompileConfig, EditOp, EditOptions, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    RunConfig, build_aot, compile_source, compile_source_with_mode, edit_source, hash_source_hex,
    run_jit, verify_differential_with_mode,
};
use zed_intern::StringInterner;
use zed_resolve::{
    CaptureConflictKind, FfiEdgeKind, FfiRenameDecision, FfiScopeGraph, ForeignAbiKind,
    PreludeConfig, resolve_unit,
};
use zed_span::FileId;
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SCALE_N: usize = 32;
const SAMPLES: usize = 5;
const O1_MAX_RATIO: f64 = 1.5;

const PARITY_SRC: &str = r#"
@foreign("c", "strlen")
c_strlen(n: int) -> int = n + 1;

@foreign("wasi_snapshot_preview1", "fd_write", abi: "wasm")
wasi_write(fd: int) -> int = fd * 2;

@foreign("cuda", "launch_kernel", abi: "gpu", isolate: true)
gpu_launch(grid: int) -> int = grid + 3;

eval_ffi_wrappers(n: int) -> int {
  loop {
    initial i = 0;
    initial .acc = 0;
    while i < n;
    acc' = acc + c_strlen(i) + wasi_write(i) + gpu_launch(i);
    i' = i + 1;
  }.acc
}

main() -> int = eval_ffi_wrappers(16);
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_feat_ffi_sg_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn gen_ffi_module(n: usize) -> String {
    let mut s = String::with_capacity(n * 160 + 256);
    for i in 0..n {
        let (lib, abi) = match i % 3 {
            0 => ("libc_math", "c"),
            1 => ("wasi_preview1", "wasm"),
            _ => ("cuda_rt", "gpu"),
        };
        s.push_str(&format!(
            "@foreign(library: \"{lib}\", symbol: \"ext_{i}\", abi: \"{abi}\")\nf_{i}(x: int) -> int = x;\n"
        ));
    }
    s.push_str("dispatch(x: int) -> int = ");
    for i in 0..n {
        if i > 0 {
            s.push_str(" + ");
        }
        s.push_str(&format!("f_{i}(x)"));
    }
    s.push_str(";\n");
    s
}

#[test]
fn t01_cross_language_ffi_scope_graph_unifies_hover_goto_rename_and_abi() -> TestRes {
    let unit = compile_source("ffi_sg_e2e.zed", PARITY_SRC, CompileConfig::default())?;
    let graph = FfiScopeGraph::from_resolved(&unit.staged.resolved, &unit.interner);

    // 1. Read-only external C/Wasm/GPU header scope nodes & EVCS 2023 edges.
    assert_eq!(graph.headers().len(), 3);
    assert_eq!(graph.symbols().len(), 3);
    assert!(graph.headers().iter().all(|h| h.read_only));
    assert!(
        graph
            .edges()
            .iter()
            .filter(|e| e.kind == FfiEdgeKind::References)
            .count()
            >= 3
    );

    let c_sym = graph
        .lookup_symbol("c", "strlen")
        .ok_or("missing c::strlen")?;
    let wasm_sym = graph
        .lookup_symbol("wasi_snapshot_preview1", "fd_write")
        .ok_or("missing wasi::fd_write")?;
    let gpu_sym = graph
        .lookup_symbol("cuda", "launch_kernel")
        .ok_or("missing cuda::launch_kernel")?;

    // 2. Shared Hover agrees with LSP span-index hover card.
    let ffi_hover = graph
        .hover_for_def(c_sym.def_id)
        .ok_or("missing FFI hover card")?;
    let spans = build_span_index(&unit, PARITY_SRC.len());
    let live = LivePatchEngine::new();
    let lsp_entry = spans
        .iter()
        .find(|e| e.name == "c_strlen" && e.foreign_abi.is_some())
        .ok_or("missing LSP foreign span entry")?;
    let lsp_hover = build_hover_info(lsp_entry, &live, &[]);
    assert!(lsp_hover.markdown.contains(&ffi_hover.signature));
    assert!(ffi_hover.markdown.contains("ffi://c/c.h"));

    // 3. Shared Go-to-Definition resolves to pinned read-only external header scope.
    let goto_gpu = graph
        .goto_def_for_def(gpu_sym.def_id)
        .ok_or("missing gpu goto-def")?;
    assert_eq!(goto_gpu.header.header_uri, "ffi://gpu/cuda.h");
    assert_eq!(goto_gpu.symbol.sig.abi, ForeignAbiKind::Gpu);
    assert!(goto_gpu.symbol.sig.isolated);
    assert!(goto_gpu.header.read_only);

    // 4. Capture-safe Rename: rejects @foreign rename + local collision with @foreign,
    //    and aligns with `zed_driver::edit_source`.
    let wrapper_sym = unit
        .interner
        .get("eval_ffi_wrappers")
        .ok_or("missing eval_ffi_wrappers")?;
    assert!(matches!(
        graph.check_rename(
            &unit.staged.resolved,
            c_sym.scope,
            c_sym.def_id,
            wrapper_sym
        ),
        FfiRenameDecision::RejectedReadOnlyExternal {
            abi: ForeignAbiKind::C,
            ..
        }
    ));

    let (wrapper_def, wrapper_scope) = unit
        .staged
        .resolved
        .defs
        .iter_enumerated()
        .find_map(|(d, info)| {
            (unit.interner.resolve(info.name) == Some("eval_ffi_wrappers"))
                .then_some((d, info.scope))
        })
        .ok_or("missing eval_ffi_wrappers def")?;
    let wasm_local = unit
        .interner
        .get("wasi_write")
        .ok_or("missing wasi_write sym")?;
    match graph.check_rename(
        &unit.staged.resolved,
        wrapper_scope,
        wrapper_def,
        wasm_local,
    ) {
        FfiRenameDecision::RejectedCaptureConflict {
            conflict,
            collides_with_foreign,
        } => {
            assert_eq!(conflict.kind, CaptureConflictKind::SameScopeCollision);
            assert!(collides_with_foreign);
        }
        other => return Err(format!("expected capture conflict, got {other:?}").into()),
    }

    let hash = hash_source_hex(PARITY_SRC);
    let edit_err = edit_source(
        "ffi_sg_e2e.zed",
        PARITY_SRC,
        &EditOptions {
            expect_hash: hash.clone(),
            op: EditOp::Rename {
                old: "c_strlen".to_owned(),
                new: "renamed_c_strlen".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    );
    assert!(edit_err.is_err(), "edit_source must reject @foreign rename");

    let edit_ok = edit_source(
        "ffi_sg_e2e.zed",
        PARITY_SRC,
        &EditOptions {
            expect_hash: hash,
            op: EditOp::Rename {
                old: "eval_ffi_wrappers".to_owned(),
                new: "run_ffi_wrappers".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert!(edit_ok.formatted.contains("run_ffi_wrappers"));

    // 5. Shared `zedc abi` JSON interface carries all 3 pinned C/Wasm/GPU nodes.
    let abi_json = graph.render_abi_scope_json();
    assert!(abi_json.contains("ffi://c/c.h"));
    assert!(abi_json.contains("ffi://wasm/wasi_snapshot_preview1.wit"));
    assert!(abi_json.contains("ffi://gpu/cuda.h"));
    assert!(abi_json.contains(&wasm_sym.pinned_digest.to_hex()));
    Ok(())
}

#[test]
fn t02_four_way_differential_parity_and_stripped_elf_under_1mb() -> TestRes {
    let oracle = verify_differential_with_mode(
        "feat_ffi_sg_parity",
        PARITY_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(oracle.kernel_canonical, oracle.jit_pre_pe_canonical);
    assert_eq!(oracle.kernel_canonical, oracle.jit_post_pe_canonical);
    assert_eq!(oracle.kernel_canonical, oracle.aot_canonical);
    let expected = oracle.kernel_canonical.clone();

    let unit = compile_source_with_mode(
        "feat_ffi_sg_jit",
        PARITY_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    let pre_jit = run_jit(
        &unit,
        &RunConfig {
            use_residual: false,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(pre_jit.canonical, expected);
    assert_eq!(pre_jit.live_objects, 0, "pre-PE JIT leaked live objects");

    let post_jit = run_jit(
        &unit,
        &RunConfig {
            use_residual: true,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(post_jit.canonical, expected);
    assert_eq!(post_jit.live_objects, 0, "post-PE JIT leaked live objects");

    let tmp = TempDirGuard::new("aot")?;
    let elf_path = tmp.0.join("ffi_scope_graph.elf");
    let mut build_cfg = BuildConfig::new(elf_path.clone());
    build_cfg.opt_level = OptLevel::Speed;
    build_cfg.strip = true;
    build_cfg.emit_dwarf = false;
    let aot = build_aot(&unit, &build_cfg)?;
    assert!(
        aot.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped ELF {} >= 1 MB",
        aot.binary.size_bytes
    );
    let elf_bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "stripped ELF must have 0 debug bytes");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "stripped ELF must have 0 RPATHs"
    );
    let out = Command::new(&elf_path).output()?;
    assert!(out.status.success(), "AOT ELF failed: {:?}", out.status);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), expected);
    eprintln!(
        "[feat_ffi_scope_graph] 4-way PASS expected={expected} elf_bytes={} debug_bytes={}",
        aot.binary.size_bytes, audit.debug_bytes
    );
    Ok(())
}

#[test]
fn t03_core0_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. O(V + E) FfiScopeGraph::from_resolved scaling (1x -> 8x: 32 -> 256 @foreign decls + refs).
    let build_rep = check_scaling_allocating(
        "ffi_scope_graph_build_v_plus_e",
        SCALE_N,
        SAMPLES,
        |n| {
            let src = gen_ffi_module(n);
            let mut interner = StringInterner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty());
            let prel = PreludeConfig::standard(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prel);
            (resolved, interner)
        },
        |(resolved, interner)| {
            let g = FfiScopeGraph::from_resolved(resolved, interner);
            black_box((g.headers().len(), g.symbols().len(), g.edges().len()))
        },
    )?;
    eprintln!("[pmu] {build_rep:?}");
    build_rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        build_rep.work_ratio < 10.5,
        "build work_ratio={} >= 10.5",
        build_rep.work_ratio
    );
    build_rep.assert_bytes(BytesExpectation::MustAllocate)?;

    // 2. O(1) zero-allocation goto-def & abi-entry lookup across 1x -> 8x graph size.
    let lookup_rep = check_scaling(
        "ffi_scope_graph_goto_abi_o1",
        SCALE_N,
        SAMPLES,
        |n| {
            let src = gen_ffi_module(n);
            let mut interner = StringInterner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            let prel = PreludeConfig::standard(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prel);
            let graph = FfiScopeGraph::from_resolved(&resolved, &interner);
            let target_def = graph.symbols()[n / 2].def_id;
            (graph, target_def)
        },
        |(graph, target_def)| {
            let mut acc = 0usize;
            for _ in 0..256 {
                let g = graph.goto_def_for_def(*target_def);
                let a = graph.abi_entry_for_def(*target_def);
                acc = acc
                    .wrapping_add(g.map_or(0, |t| t.header.header_uri.len()))
                    .wrapping_add(a.map_or(0, |e| e.symbol.ref_count as usize));
            }
            black_box(acc)
        },
    )?;
    eprintln!("[pmu] {lookup_rep:?}");
    assert!(
        lookup_rep.work_ratio <= O1_MAX_RATIO,
        "O(1) lookup work_ratio={} > {O1_MAX_RATIO}",
        lookup_rep.work_ratio
    );
    lookup_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // 3. O(V + E) deterministic JSON manifest rendering for `zedc abi`.
    let json_rep = check_scaling_allocating(
        "ffi_scope_graph_abi_json_v_plus_e",
        SCALE_N,
        SAMPLES,
        |n| {
            let src = gen_ffi_module(n);
            let mut interner = StringInterner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            let prel = PreludeConfig::standard(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prel);
            FfiScopeGraph::from_resolved(&resolved, &interner)
        },
        |graph| black_box(graph.render_abi_scope_json().len()),
    )?;
    eprintln!("[pmu] {json_rep:?}");
    json_rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        json_rep.work_ratio < 10.5,
        "json work_ratio={} >= 10.5",
        json_rep.work_ratio
    );
    json_rep.assert_bytes(BytesExpectation::MustAllocate)?;

    // Negative control 1 (neg_sup): O(n^2) loop MUST fail linear scaling.
    let neg_sup = check_scaling(
        "ffi_sg_neg_sup_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(neg_sup.is_err(), "O(n^2) negative control must fail");

    // Negative control 2 (neg_sub): O(1) LCG MUST fail Linear { min_ratio: 1.5 }.
    let neg_sub = check_scaling(
        "ffi_sg_neg_sub_lcg",
        1024,
        5,
        |n| n as u64,
        |&seed| {
            let mut s = seed.wrapping_add(1);
            for i in 0..64usize {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 1.5 })
            .is_err(),
        "O(1) LCG negative control must fail Linear"
    );

    // Negative control 3 (neg_zero): heap allocation MUST fail ExpectZero.
    let neg_zero = check_scaling(
        "ffi_sg_neg_zero_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as u64)
        },
    )?;
    assert!(
        neg_zero.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "allocating negative control must fail ExpectZero"
    );
    neg_zero.assert_bytes(BytesExpectation::MustAllocate)?;
    Ok(())
}
