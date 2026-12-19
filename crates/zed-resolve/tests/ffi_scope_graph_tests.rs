//! Unit and coverage suite for EVCS 2023 Cross-Language FFI Scope Graphs
//! (`crates/zed-resolve/src/ffi_scope_graph.rs`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::StringInterner;
use zed_resolve::{
    CaptureConflictKind, DefId, FfiEdgeKind, FfiHeaderScopeId, FfiRenameDecision, FfiScopeGraph,
    FfiSymbolNodeId, ForeignAbiKind, PreludeConfig, canonical_header_uri, resolve_unit,
};
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn parse_and_resolve(src: &str) -> (zed_resolve::ResolvedUnit, StringInterner) {
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prel = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prel);
    (resolved, interner)
}

#[test]
fn ffi_scope_graph_models_c_wasm_gpu_headers_edges_hover_goto_rename_and_abi() -> TestRes {
    let src = r#"
@foreign("c", "strlen")
c_strlen(n: int) -> int = n;

@foreign("c", "memcmp")
c_memcmp(a: int, b: int) -> int = a + b;

@foreign("wasi_snapshot_preview1", "fd_write", abi: "wasm")
wasi_write(fd: int) -> int = fd;

@foreign("cuda", "launch_kernel", abi: "gpu", isolate: true)
gpu_launch(grid: int) -> int = grid;

@foreign("wasi_snapshot_preview1", abi: "wasm")
struct WasiFd { raw: int }

helper(x: int) -> int = c_strlen(x) + c_strlen(x) + c_memcmp(x, x) + wasi_write(x) + gpu_launch(x);

use_fd(h: WasiFd) -> int = h.raw;

local_fn(v: int) -> int = v + 1;
"#;
    let (resolved, interner) = parse_and_resolve(src);
    let graph = FfiScopeGraph::from_resolved(&resolved, &interner);

    assert_eq!(graph.headers().len(), 3);
    assert_eq!(graph.symbols().len(), 5);

    let c_hdr = graph
        .lookup_header("c", ForeignAbiKind::C)
        .ok_or("missing C header scope")?;
    assert_eq!(c_hdr.id, FfiHeaderScopeId(0));
    assert_eq!(c_hdr.header_uri, "ffi://c/c.h");
    assert!(c_hdr.read_only);
    assert_eq!(c_hdr.symbols.len(), 2);

    let wasm_hdr = graph
        .lookup_header("wasi_snapshot_preview1", ForeignAbiKind::Wasm)
        .ok_or("missing Wasm header scope")?;
    assert_eq!(wasm_hdr.header_uri, "ffi://wasm/wasi_snapshot_preview1.wit");
    assert!(wasm_hdr.read_only);
    assert_eq!(wasm_hdr.symbols.len(), 2);

    let gpu_hdr = graph
        .lookup_header("cuda", ForeignAbiKind::Gpu)
        .ok_or("missing GPU header scope")?;
    assert_eq!(gpu_hdr.header_uri, "ffi://gpu/cuda.h");
    assert!(gpu_hdr.read_only);
    assert_eq!(gpu_hdr.symbols.len(), 1);
    assert!(
        graph
            .lookup_header("nonexistent", ForeignAbiKind::C)
            .is_none()
    );

    let count_kind = |k| graph.edges().iter().filter(|e| e.kind == k).count();
    assert_eq!(count_kind(FfiEdgeKind::ImportHeader), 3);
    assert_eq!(count_kind(FfiEdgeKind::Declares), 5);
    assert_eq!(count_kind(FfiEdgeKind::BindsForeign), 5);
    assert!(count_kind(FfiEdgeKind::References) >= 5);

    let strlen_node = graph
        .lookup_symbol("c", "strlen")
        .ok_or("missing c::strlen")?;
    assert_eq!(strlen_node.id, FfiSymbolNodeId(0));
    assert_eq!(strlen_node.local_name, "c_strlen");
    assert_eq!(strlen_node.ref_count, 4);
    assert_eq!(graph.symbol_for_def(strlen_node.def_id), Some(strlen_node));
    assert!(graph.lookup_symbol("c", "missing").is_none());

    let hover = graph
        .hover_for_def(strlen_node.def_id)
        .ok_or("missing hover card")?;
    assert_eq!(hover.header_uri, "ffi://c/c.h");
    assert_eq!(hover.abi, ForeignAbiKind::C);
    assert!(hover.read_only);
    assert!(
        hover
            .signature
            .contains("@foreign(\"c\", \"strlen\") [c, read-only]")
    );
    assert!(
        hover
            .markdown
            .contains("External read-only header: `ffi://c/c.h`")
    );
    assert!(hover.markdown.contains(&hover.pinned_digest_hex));
    assert!(graph.hover_for_def(DefId(999_999)).is_none());

    let goto = graph
        .goto_def_for_def(strlen_node.def_id)
        .ok_or("missing goto-def target")?;
    assert_eq!(goto.header.header_uri, "ffi://c/c.h");
    assert_eq!(goto.symbol.sig.symbol, "strlen");
    assert!(goto.header.read_only);
    assert!(graph.goto_def_for_def(DefId(999_999)).is_none());

    let fresh_sym = interner.get("local_fn").ok_or("local_fn sym")?;
    match graph.check_rename(&resolved, strlen_node.scope, strlen_node.def_id, fresh_sym) {
        FfiRenameDecision::RejectedReadOnlyExternal {
            header_uri,
            symbol,
            abi,
        } => {
            assert_eq!(header_uri, "ffi://c/c.h");
            assert_eq!(symbol, "strlen");
            assert_eq!(abi, ForeignAbiKind::C);
        }
        other => return Err(format!("expected RejectedReadOnlyExternal, got {other:?}").into()),
    }

    let (local_def, local_scope) = resolved
        .defs
        .iter_enumerated()
        .find_map(|(id, info)| {
            (interner.resolve(info.name) == Some("local_fn")).then_some((id, info.scope))
        })
        .ok_or("missing local_fn def")?;
    let foreign_local_sym = interner.get("c_strlen").ok_or("c_strlen sym")?;
    match graph.check_rename(&resolved, local_scope, local_def, foreign_local_sym) {
        FfiRenameDecision::RejectedCaptureConflict {
            conflict,
            collides_with_foreign,
        } => {
            assert_eq!(conflict.kind, CaptureConflictKind::SameScopeCollision);
            assert!(collides_with_foreign);
        }
        other => return Err(format!("expected RejectedCaptureConflict, got {other:?}").into()),
    }

    let mut interner2 = interner;
    let unused_sym = interner2.intern("brand_new_local_name");
    assert_eq!(
        graph.check_rename(&resolved, local_scope, local_def, unused_sym),
        FfiRenameDecision::Allowed
    );

    let entries = graph.abi_entries();
    assert_eq!(entries.len(), 5);
    assert_eq!(
        graph.abi_entry_for_def(strlen_node.def_id),
        Some(entries[0])
    );
    let json = graph.render_abi_scope_json();
    assert!(json.contains("\"schema\":\"zed.ffi_scope_graph.v1\""));
    assert!(json.contains("\"uri\":\"ffi://c/c.h\""));
    assert!(json.contains("\"uri\":\"ffi://wasm/wasi_snapshot_preview1.wit\""));
    assert!(json.contains("\"uri\":\"ffi://gpu/cuda.h\""));
    assert!(json.contains("\"symbol\":\"launch_kernel\""));
    assert!(json.contains("\"isolated\":true"));
    assert!(json.contains("\"ref_count\":4"));
    assert_eq!(json, graph.render_abi_scope_json());
    Ok(())
}

#[test]
fn ffi_scope_graph_handles_empty_unit_uri_extensions_overloads_and_json_escaping() {
    let (empty_res, empty_int) = parse_and_resolve("f(x: int) -> int = x + 1;");
    let empty_graph = FfiScopeGraph::from_resolved(&empty_res, &empty_int);
    assert!(empty_graph.headers().is_empty());
    assert!(empty_graph.symbols().is_empty());
    assert!(empty_graph.edges().is_empty());
    assert_eq!(
        empty_graph.render_abi_scope_json(),
        "{\"schema\":\"zed.ffi_scope_graph.v1\",\"edge_count\":0,\"headers\":[],\"symbols\":[]}"
    );

    assert_eq!(
        canonical_header_uri("string.h", ForeignAbiKind::C),
        "ffi://c/string.h"
    );
    assert_eq!(
        canonical_header_uri("wasi.wit", ForeignAbiKind::Wasm),
        "ffi://wasm/wasi.wit"
    );
    assert_eq!(
        canonical_header_uri("shader.wgsl", ForeignAbiKind::Gpu),
        "ffi://gpu/shader.wgsl"
    );

    let src = r#"
@foreign("lib\"a\\b\nc\rd\te.h", "sym\"1")
esc_fn(a: int, b: int) -> int = a + b;

ov(x: int) -> int = x;
ov(x: int, y: int) -> int = x + y;

call_all(x: int) -> int = esc_fn(x, x) + ov(x) + missing_sym;
"#;
    let (resolved, interner) = parse_and_resolve(src);
    let graph = FfiScopeGraph::from_resolved(&resolved, &interner);
    assert_eq!(graph.symbols().len(), 1);
    let json = graph.render_abi_scope_json();
    assert!(json.contains("\\\"a\\\\b\\nc\\rd\\te.h"));
    assert!(json.contains("sym\\\"1"));
}

use std::fmt::Write as _;
use std::hint::black_box;
use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, check_scaling, check_scaling_allocating,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn gen_ffi_module(n: usize) -> String {
    let mut out = String::with_capacity(n * 112);
    for i in 0..n {
        let abi = match i % 3 {
            0 => ("c", "c_lib"),
            1 => ("wasm", "wasi_mod"),
            _ => ("gpu", "cuda_rt"),
        };
        let _ = writeln!(
            out,
            "@foreign(\"{}_{}\", \"sym_{i}\", abi: \"{}\")\nf_{i}(x: int) -> int = x;",
            abi.1,
            i % 8,
            abi.0
        );
    }
    out.push_str("driver(x: int) -> int = ");
    for i in 0..n {
        if i > 0 {
            out.push_str(" + ");
        }
        let _ = write!(out, "f_{i}(x)");
    }
    out.push_str(";\n");
    out
}

#[test]
fn ffi_scope_graph_core0_pmu_scaling_and_negative_controls() -> Result<(), Box<dyn Error>> {
    const SCALE_N: usize = 32;
    const SAMPLES: usize = 5;
    const O1_MAX_RATIO: f64 = 1.35;

    let build_rep = check_scaling_allocating(
        "ffi_scope_graph_build_v_plus_e",
        SCALE_N,
        SAMPLES,
        |n| {
            let src = gen_ffi_module(n);
            parse_and_resolve(&src)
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

    let lookup_rep = check_scaling(
        "ffi_scope_graph_goto_abi_o1",
        SCALE_N,
        SAMPLES,
        |n| {
            let src = gen_ffi_module(n);
            let (resolved, interner) = parse_and_resolve(&src);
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

    let json_rep = check_scaling_allocating(
        "ffi_scope_graph_abi_json_v_plus_e",
        SCALE_N,
        SAMPLES,
        |n| {
            let src = gen_ffi_module(n);
            let (resolved, interner) = parse_and_resolve(&src);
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
