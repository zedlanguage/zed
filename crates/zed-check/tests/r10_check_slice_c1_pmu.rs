//! Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls
//! for `zed-check` Slice C1 (`facet_wire::user_eval`, `typed_holes`,
//! `ufcs_coherence`, `introspect::ZirView`, and `O(1)` zero-allocation
//! `CodecErrorMask`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, assert_bytes_ratio, assert_work_expectation, black_box, check_scaling,
};
use zed_check::codec::CodecErrorMask;
use zed_check::{ZirView, check_module_source};
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_zir::{
    ConstVal, FuncDef, IdSpan, Node, NodeId, NodeKind, Region, RegionId, RegionKind, ZirModule,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    assert_work_expectation(rep, WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_bytes_ratio(rep, bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

fn build_facet_decls_source(n: usize) -> String {
    let mut out = String::with_capacity(n * 96);
    for i in 0..n {
        out.push_str(&format!(
            "f_{i}: Facet(int, int) = Facet(kind: #evidence, lattice: flat([#a_{i}], top: #t_{i}), holds: (e, x) -> x >= 0);\n"
        ));
    }
    out
}

fn build_typed_holes_source(n: usize) -> String {
    let mut out = String::with_capacity(n * 48);
    for i in 0..n {
        out.push_str(&format!("v_{i}: int = {i};\n"));
    }
    out.push_str("q() -> int = ?;\n");
    out
}

fn build_ufcs_overloads_source(n: usize) -> String {
    let mut out = String::with_capacity(n * 64);
    for i in 0..n {
        out.push_str(&format!(
            "int.m_{i}(self, x: int) -> int = self + x + {i};\n"
        ));
    }
    out
}

fn build_zir_module(n: usize) -> (ZirModule, Interner) {
    let mut interner = Interner::new();
    let mut m = ZirModule::new();
    let r_main = RegionId(0);
    let mut nodes = Vec::with_capacity(n);
    for i in 0..n {
        let cid = m.consts.push(ConstVal::Bool(i % 2 == 0));
        let nid = NodeId(m.nodes.len() as u32);
        m.nodes.push(Node {
            kind: NodeKind::Const(cid),
            region: r_main,
            inputs: IdSpan::EMPTY,
            outputs: IdSpan::EMPTY,
        });
        nodes.push(nid);
    }
    m.regions.push(Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes,
        results: Vec::new(),
    });
    let fname = interner.intern("pmu_zir_main");
    m.funcs.push(FuncDef {
        name: fname,
        body: r_main,
        exported: true,
        span: Span::synthetic(),
    });
    (m, interner)
}

#[test]
fn t01_pmu_facet_wire_and_user_eval_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "audit_c1_facet_wire_linear",
        20,
        3,
        build_facet_decls_source,
        |src| {
            let mut interner = Interner::new();
            let (parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
            assert!(parsed.errors.is_empty());
            let _ = black_box(typed.diags.len());
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t02_pmu_typed_holes_index_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "audit_c1_typed_holes_linear",
        200,
        3,
        build_typed_holes_source,
        |src| {
            let mut interner = Interner::new();
            let (parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
            assert!(parsed.errors.is_empty());
            let _ = black_box(typed.diags.len());
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t03_pmu_ufcs_coherence_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "audit_c1_ufcs_coherence_linear",
        40,
        3,
        build_ufcs_overloads_source,
        |src| {
            let mut interner = Interner::new();
            let (parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
            assert!(parsed.errors.is_empty());
            let _ = black_box(typed.diags.len());
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t04_pmu_introspect_zir_view_build_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "audit_c1_zir_view_build_linear",
        500,
        3,
        build_zir_module,
        |(m, interner)| {
            let view = ZirView::build(m, interner, Vec::new());
            let _ = black_box(view.node_digest(NodeId(0)));
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t05_pmu_codec_error_mask_union_is_o1_zero_alloc() -> TestRes {
    let a = CodecErrorMask::BAD_ENCODING;
    let b = CodecErrorMask::SYNTAX_ERROR;
    let c = CodecErrorMask::PARSE_ERROR;
    let rep = check_scaling(
        "audit_c1_codec_mask_o1_zero_alloc",
        1,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for _ in 0..4_000 {
                let m = black_box(a).union(black_box(b)).union(black_box(c));
                acc = acc.wrapping_add(u64::from(m == CodecErrorMask::ALL) ^ (n as u64));
            }
            let _ = black_box(acc);
        },
    )?;
    eprintln!("{rep:?}");
    assert_work_expectation(&rep, WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    assert_bytes_ratio(&rep, BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn t06_neg_ctrl_quadratic_fails_closed() -> TestRes {
    let res = check_scaling(
        "audit_c1_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {res:?}"
    );
    Ok(())
}

#[test]
fn t07_neg_ctrl_unexpected_alloc_fails_closed() -> TestRes {
    let rep = check_scaling(
        "audit_c1_neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            let _ = black_box(v.len());
        },
    )?;
    eprintln!("{rep:?}");
    let err = assert_bytes_ratio(&rep, BytesExpectation::ExpectZero);
    assert!(
        matches!(err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {err:?}"
    );
    Ok(())
}
