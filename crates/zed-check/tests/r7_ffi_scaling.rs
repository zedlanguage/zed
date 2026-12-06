//! Hardware-PMU `1x -> 8x` scaling benchmarks for [`zed_check::ffi`]
//! (`R7-03a/c-layout`):
//! 1. `O(|AST|)` iterative parsed-unit `check_unit_ffi` audit (`64 -> 512`
//!    `@foreign struct` + import + `@export("c")` groups, `MustAllocate`, `<= 9.0x`).
//! 2. `O(N)` linear handle-flow + `@erased` FFI struct verification
//!    (`128 -> 1,024` handles/structs, `MustAllocate`, `<= 9.0x`).
//! 3. `O(1)` steady-state zero-allocation `FfiUnitReport` & `is_c_abi_scalar_prim`
//!    queries (`1,024 -> 8,192` declarations, `ExpectZero 0 -> 0 B`, `<= 1.5x`).
//! 4. Quadratic `O(n^2)` and allocating `ExpectZero` negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::MustConsumeDecl;
use zed_check::ffi::{
    FfiFinalizerSpec, FfiHandleContract, FfiTargetAbi, FfiUnitReport, HandleFlowOp, check_unit_ffi,
    is_c_abi_scalar_prim, verify_handle_flow,
};
use zed_domains::{Bound, Congruence, IntDomain, Interval};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::{ParseOutput, parse_module};
use zed_types::{TypeArena, TypeId};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> BenchRes {
    eprintln!(
        "[r7_ffi_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

struct AstUnitFixture {
    parsed: ParseOutput,
    interner: Interner,
    expected_count: usize,
}

fn build_unit_fixture(n: usize) -> AstUnitFixture {
    let mut src = String::with_capacity(n * 192 + 64);
    src.push_str("@foreign\nstruct H {}\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "@foreign\n@erased(g)\nstruct S{i} {{ tag: u8 = 0, local g: int = 0, val: u64 = 0 }}\n\
             @foreign(\"lib\", \"f_{i}\")\nimp_{i}: (h: Ptr(H), s: S{i}) -> i32 | #lost;\n\
             @export(\"c\")\nexp_{i}(a: i32, b: u64) -> u64 = b;"
        );
    }
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    AstUnitFixture {
        parsed,
        interner,
        expected_count: n,
    }
}

struct HandleFlowFixture {
    interner: Interner,
    contracts: Vec<FfiHandleContract>,
    ops: Vec<HandleFlowOp>,
}

fn build_handle_flow_fixture(n: usize) -> HandleFlowFixture {
    let mut interner = Interner::new();
    let h_sym = interner.intern("CFile");
    let close_sym = interner.intern("fclose");
    let io_err = interner.intern("ioError");
    let sp = Span::new(FileId(0), BytePos(0), BytePos(8));
    let contract = FfiHandleContract {
        handle_name: h_sym,
        must_consume: Some(MustConsumeDecl {
            resource_tag: h_sym,
            consumers: vec![close_sym],
            else_msg: "close handle".to_owned(),
            on_abort: None,
            decl_span: sp,
        }),
        release_fn: None,
        finalizers: vec![FfiFinalizerSpec {
            name: close_sym,
            handle_param_consumes: true,
            consumes_unless: None,
            failure_atoms: vec![io_err],
            has_lost_atom: true,
            span: sp,
        }],
        decl_span: sp,
    };
    let mut ops = Vec::with_capacity(n * 3);
    for i in 0..n as u32 {
        ops.push(HandleFlowOp::Acquire {
            handle_id: i,
            contract_idx: 0,
            span: sp,
        });
        ops.push(HandleFlowOp::Use {
            handle_id: i,
            span: sp,
        });
        ops.push(HandleFlowOp::Consume {
            handle_id: i,
            finalizer: close_sym,
            handled_atoms: vec![io_err],
            span: sp,
        });
    }
    HandleFlowFixture {
        interner,
        contracts: vec![contract],
        ops,
    }
}

struct QueryFixture {
    report: FfiUnitReport,
    arena: TypeArena,
    prim_ids: Vec<TypeId>,
    queries: Vec<(SymId, SymId, SymId, SymId)>,
}

fn build_query_fixture(n: usize) -> QueryFixture {
    let mut src = String::with_capacity(n * 96);
    for i in 0..n {
        let _ = writeln!(
            src,
            "@foreign\n@erased(g)\nstruct S{i} {{ g: int = 0, v: u64 = 0 }}\n\
             @export(\"c\")\ne{i}(x: i32) -> i32 = x;"
        );
    }
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty());
    let report = check_unit_ffi(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        FfiTargetAbi::SysVAmd64,
    );
    assert!(report.is_ok());
    let g_sym = interner.intern("g");
    let queries = (0..512)
        .map(|q| {
            let idx = (q * 23) % n;
            let s = interner.intern(&format!("S{idx}"));
            let e = interner.intern(&format!("e{idx}"));
            (s, g_sym, e, s)
        })
        .collect();

    let mut arena = TypeArena::new();
    let iv = Interval::closed(Bound::Finite(Int::from(0)), Bound::Finite(Int::from(255)));
    let dom = IntDomain::reduce(iv, Congruence::top(), None).unwrap_or_else(IntDomain::top);
    let u8_t = arena.int_domain(dom);
    let prim_ids = vec![
        arena.bool_ty,
        arena.f32_ty,
        arena.f64_ty,
        u8_t,
        arena.int_ty,
    ];

    QueryFixture {
        report,
        arena,
        prim_ids,
        queries,
    }
}

#[test]
fn r7_ffi_hardware_pmu_scaling_suite() -> BenchRes {
    // 1. O(|AST|) iterative `check_unit_ffi` audit (`MustAllocate`, <= 9.0x).
    let ast_rep = check_scaling(
        "r7_ffi_check_unit_64_to_512",
        64,
        3,
        build_unit_fixture,
        |fx| {
            let rep = check_unit_ffi(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.interner,
                FfiTargetAbi::SysVAmd64,
            );
            assert!(rep.is_ok());
            assert_eq!(rep.verified_imports.len(), fx.expected_count);
            assert_eq!(rep.verified_exports.len(), fx.expected_count);
            black_box(rep)
        },
    )?;
    assert_linear(&ast_rep, BytesExpectation::MustAllocate)?;

    // 2. O(N) iterative linear handle-flow verification (`MustAllocate`, <= 9.0x).
    let flow_rep = check_scaling(
        "r7_ffi_handle_flow_128_to_1024",
        128,
        3,
        build_handle_flow_fixture,
        |fx| {
            let errs = verify_handle_flow(&fx.contracts, &fx.ops, &fx.interner);
            assert!(errs.is_empty());
            black_box(errs)
        },
    )?;
    assert_linear(&flow_rep, BytesExpectation::MustAllocate)?;

    // 3. O(1) steady-state zero-allocation FFI report + prim lookup (`ExpectZero`, <= 1.5x).
    let o1_rep = check_scaling(
        "r7_ffi_cached_lookup_o1_zero_alloc",
        1_024,
        3,
        build_query_fixture,
        |fx| {
            let mut acc = 0u64;
            for (idx, &(s, g, e, _)) in fx.queries.iter().enumerate() {
                let (sz, al) = fx.report.struct_size_align(s).unwrap_or((0, 0));
                let er = fx.report.is_struct_field_erased(s, g);
                let ex = fx.report.is_verified_export(e);
                let sc = is_c_abi_scalar_prim(&fx.arena, fx.prim_ids[idx % fx.prim_ids.len()]);
                acc = acc.wrapping_add(sz + al + u64::from(er) + u64::from(ex) + u64::from(sc));
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[r7_ffi_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={}->{} B",
        o1_rep.name,
        o1_rep.metric,
        o1_rep.work_ratio,
        o1_rep.work_small,
        o1_rep.work_large,
        o1_rep.bytes_small,
        o1_rep.bytes_large,
    );
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        o1_rep.work_ratio <= 1.5,
        "O(1) FFI lookup work_ratio {:.2}x exceeded 1.5x",
        o1_rep.work_ratio
    );

    // 4. Negative controls: quadratic work & ExpectZero allocation.
    let neg_quad = check_scaling(
        "r7_ffi_neg_control_quadratic",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x3c3c);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg_quad:?}"
    );
    let neg_alloc = check_scaling(
        "r7_ffi_neg_control_expect_zero",
        128,
        3,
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
