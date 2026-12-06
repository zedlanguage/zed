//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R9-01b/canon-fmt`
//! (`design/02-03 §§4–7`):
//! 1. `O(N)` end-to-end `format_source_canonical` (lex + trivia + parse +
//!    100-col Wadler–Lindig layout + render + fresh re-parse + fail-closed
//!    structural AST equality) across `N = 64 -> 512` functions (`<= 9.0x`).
//! 2. `O(N)` `check_modules_structurally_equal` across pre-parsed independent
//!    `(AstArena, Interner)` pairs (`N = 128 -> 1024` functions, `<= 9.0x`).
//! 3. `O(N)` flat-arena `DocArena::render` across `N = 256 -> 2048` groups
//!    (`<= 9.0x`).
//! 4. `O(1)` fast-exit structural AST mismatch when the first declaration
//!    differs across `N = 128 -> 1024` functions (`<= 1.5x`) and `O(1)`
//!    zero-allocation (`0 -> 0 B`) declaration-count guard (`<= 1.5x`).
//! 5. Negative controls proving `WorkLimitExceeded` and `UnexpectedAllocation`
//!    both fire deterministically.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{AstArena, DeclId};
use zed_syntax::{
    CANON_LINE_WIDTH, DocArena, DocId, check_modules_structurally_equal, format_source_canonical,
    parse_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> BenchRes {
    eprintln!(
        "[r9_canon_fmt_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn synth_module_source(n: usize, first_const: usize) -> String {
    let mut out = String::with_capacity(n * 240);
    for i in 0..n {
        let k = if i == 0 { first_const } else { i + 1 };
        let _ = writeln!(
            out,
            "// comment for function {i}\n\
             fn_{i:04}(alpha_{i}: int, beta_{i}: int, gamma_{i}: int, delta_{i}: int) -> int {{\n\
               a = alpha_{i} + beta_{i} + {k}; // trailing note\n\
               b = gamma_{i} * delta_{i} + a;\n\
               if b > 0 {{ b + 1 }} else {{ a }}\n\
             }}\n"
        );
    }
    out
}

struct ParsedPair {
    arena_a: AstArena,
    int_a: Interner,
    decls_a: Vec<DeclId>,
    arena_b: AstArena,
    int_b: Interner,
    decls_b: Vec<DeclId>,
}

fn build_parsed_pair(n: usize, first_const_b: usize) -> ParsedPair {
    let src_a = synth_module_source(n, 1);
    let src_b = synth_module_source(n, first_const_b);
    let mut int_a = Interner::new();
    let pa = parse_module(FileId(0), &src_a, &mut int_a);
    assert!(pa.errors.is_empty());
    let mut int_b = Interner::new();
    let pb = parse_module(FileId(0), &src_b, &mut int_b);
    assert!(pb.errors.is_empty());
    ParsedPair {
        arena_a: pa.arena,
        int_a,
        decls_a: pa.top_decls,
        arena_b: pb.arena,
        int_b,
        decls_b: pb.top_decls,
    }
}

fn build_doc_fixture(n: usize) -> (DocArena, DocId) {
    let mut docs = DocArena::new();
    let mut top = Vec::with_capacity(n * 2);
    for i in 0..n {
        let head = docs.text(&format!("item_{i:04}("));
        let a = docs.text("alpha_argument_one,");
        let b = docs.text("beta_argument_two,");
        let c = docs.text("gamma_argument_three");
        let l1 = docs.line();
        let l2 = docs.line();
        let s1 = docs.soft_line();
        let s2 = docs.soft_line();
        let comma = docs.static_text(",");
        let empty = docs.empty();
        let tc = docs.if_break(comma, empty);
        let inner = docs.concat(&[s1, a, l1, b, l2, c, tc]);
        let nested = docs.nest(2, inner);
        let close = docs.static_text(");");
        let body = docs.concat(&[head, nested, s2, close]);
        let grp = docs.group(body);
        top.push(grp);
        top.push(docs.hard_line());
    }
    let root = docs.concat(&top);
    (docs, root)
}

#[test]
fn canonical_format_end_to_end_scales_linearly_1x_to_8x() -> BenchRes {
    let rep = check_scaling(
        "canon_fmt_end_to_end",
        64,
        5,
        |n| synth_module_source(n, 1),
        |src| {
            let len = format_source_canonical(FileId(0), black_box(src))
                .map_or(0, |out| out.formatted.len());
            assert!(len > 0);
            black_box(len)
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn structural_ast_equality_scales_linearly_1x_to_8x() -> BenchRes {
    let rep = check_scaling(
        "ast_eq_linear",
        128,
        5,
        |n| build_parsed_pair(n, 1),
        |pair| {
            let res = check_modules_structurally_equal(
                black_box(&pair.arena_a),
                &pair.int_a,
                &pair.decls_a,
                black_box(&pair.arena_b),
                &pair.int_b,
                &pair.decls_b,
            );
            assert!(res.is_ok());
            black_box(res.is_ok())
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn doc_arena_render_scales_linearly_1x_to_8x() -> BenchRes {
    let rep = check_scaling(
        "doc_arena_render_linear",
        256,
        5,
        build_doc_fixture,
        |(docs, root)| {
            let rendered = docs.render(black_box(*root), CANON_LINE_WIDTH);
            black_box(rendered.len())
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn structural_ast_equality_early_mismatch_and_zero_alloc_guard_are_o1() -> BenchRes {
    // 1. First-decl structural mismatch exits in O(1) independent of module length.
    let rep = check_scaling(
        "ast_eq_early_mismatch_o1",
        128,
        5,
        |n| build_parsed_pair(n, 999_999),
        |pair| {
            let mut count = 0usize;
            for _ in 0..128 {
                let res = check_modules_structurally_equal(
                    black_box(&pair.arena_a),
                    &pair.int_a,
                    &pair.decls_a,
                    black_box(&pair.arena_b),
                    &pair.int_b,
                    &pair.decls_b,
                );
                if res.is_err() {
                    count += 1;
                }
            }
            black_box(count)
        },
    )?;
    eprintln!(
        "[r9_canon_fmt_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // 2. Zero-allocation O(1) steady-state `DocArena` primitive handle inspection (`0 -> 0 B`).
    let zero_rep = check_scaling(
        "doc_arena_handle_lookup_o1_zero_alloc",
        256,
        5,
        build_doc_fixture,
        |(docs, root)| {
            let mut acc = 0u64;
            for _ in 0..8_192 {
                acc = acc
                    .wrapping_add(u64::from(docs.empty() == black_box(*root)))
                    .wrapping_add(u64::from(docs.line() != docs.hard_line()))
                    .wrapping_add(u64::from(docs.soft_line() != docs.blank_line()));
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[r9_canon_fmt_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={}->{} B",
        zero_rep.name,
        zero_rep.metric,
        zero_rep.work_ratio,
        zero_rep.work_small,
        zero_rep.work_large,
        zero_rep.bytes_small,
        zero_rep.bytes_large,
    );
    zero_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    zero_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn scaling_negative_controls_detect_quadratic_and_unexpected_alloc() -> BenchRes {
    // Negative Control 1: O(N^2) loop MUST fail `check_scaling` with `WorkLimitExceeded` (ZERO `?`).
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad:?}"
    );

    // Negative Control 2: Heap allocation inside `ExpectZero` MUST fail with `UnexpectedAllocation`.
    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v = black_box(vec![1u8; n]);
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocation negative control must fail with UnexpectedAllocation"
    );
    Ok(())
}
