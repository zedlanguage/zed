//! Strict `O(n log n)` 1x-vs-8x scaling tests for `zed-check` `match`
//! exhaustiveness, Maranget non-exponential nested tuple-of-or-patterns (`k=64`
//! vs `8k=512`), flat, deeply nested, and guarded binder-carrying or-patterns,
//! and `n`-arm atom & record matches (`R2-02` `exhaust`).

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling_fresh,
};
use zed_check::diag::E_NON_EXHAUSTIVE_MATCH;
use zed_check::{TypedUnit, check_unit, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct PreparedUnit {
    source: String,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

fn prepare_unit(source: String) -> PreparedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &source, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    PreparedUnit {
        source,
        parsed,
        resolved,
        interner,
    }
}

fn check_prepared(mut prep: PreparedUnit) -> (TypedUnit, PreparedUnit) {
    let typed = check_unit(
        &prep.parsed.arena,
        &prep.parsed.top_decls,
        &prep.resolved,
        &mut prep.interner,
        Some(&prep.source),
    );
    (typed, prep)
}

fn assert_scaling(report: &ScalingReport) -> Result<(), Box<dyn Error>> {
    eprintln!(
        "[scale] {}: work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.bytes_ratio.is_some(),
        "{} expected observed heap allocation ratio",
        report.name
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(
        !report.above_preferred,
        "{} exceeded preferred {:.1}x ratio",
        report.name, PREFERRED_RATIO
    );
    Ok(())
}

fn gen_nested_tuple_sources(k: usize) -> (PreparedUnit, PreparedUnit) {
    let mut ok_src = String::from("type Bit = #zero | #one;\npick(t: (");
    for i in 0..k {
        if i > 0 {
            ok_src.push_str(", ");
        }
        ok_src.push_str("Bit");
    }
    ok_src.push_str(")) -> int = match t { (");
    for i in 0..k {
        if i > 0 {
            ok_src.push_str(", ");
        }
        ok_src.push_str("(#zero | #one)");
    }
    ok_src.push_str(") -> 1 };\n");

    let mut miss_src = String::from("type Bit = #zero | #one;\npick(t: (");
    for i in 0..k {
        if i > 0 {
            miss_src.push_str(", ");
        }
        miss_src.push_str("Bit");
    }
    miss_src.push_str(")) -> int = match t { (");
    for i in 0..k {
        if i > 0 {
            miss_src.push_str(", ");
        }
        if i + 1 == k {
            miss_src.push_str("#zero");
        } else {
            miss_src.push_str("(#zero | #one)");
        }
    }
    miss_src.push_str(") -> 1 };\n");
    (prepare_unit(ok_src), prepare_unit(miss_src))
}

fn gen_n_arms_atom_unit(n: usize) -> PreparedUnit {
    let mut src = String::from("type Tag = ");
    for i in 0..n {
        if i > 0 {
            src.push_str(" | ");
        }
        let _ = write!(src, "#t{i}");
    }
    src.push_str(";\nf(x: Tag) -> int = match x {\n");
    for i in 0..n {
        let _ = writeln!(src, "    #t{i} -> {i},");
    }
    src.push_str("};\n");
    prepare_unit(src)
}

fn gen_discriminated_records_unit(n: usize) -> PreparedUnit {
    let mut src = String::from("type Event = ");
    for i in 0..n {
        if i > 0 {
            src.push_str(" | ");
        }
        let _ = write!(src, "{{ tag: #e{i}, v: int }}");
    }
    src.push_str(";\nf(ev: Event) -> int = match ev {\n");
    for i in 0..n {
        let _ = writeln!(src, "    {{ tag: #e{i}, v: }} -> v + {i},");
    }
    src.push_str("};\n");
    prepare_unit(src)
}

fn gen_flat_or_unit(n: usize) -> PreparedUnit {
    let mut src = String::from("type E = ");
    for i in 0..n {
        if i > 0 {
            src.push_str(" | ");
        }
        let _ = write!(src, "#a{i}");
    }
    src.push_str(";\nf(x: E) -> int = match x { (");
    for i in 0..n {
        if i > 0 {
            src.push_str(" | ");
        }
        let _ = write!(src, "#a{i}");
    }
    src.push_str(") -> 1 };\n");
    prepare_unit(src)
}

fn gen_nested_or_unit(n: usize) -> PreparedUnit {
    let mut src = String::from("type E = ");
    for i in 0..n {
        if i > 0 {
            src.push_str(" | ");
        }
        let _ = write!(src, "#a{i}");
    }
    src.push_str(";\nf(x: E) -> int = match x { ");
    for i in 0..n {
        if i + 1 < n {
            let _ = write!(src, "(#a{i} | ");
        } else {
            let _ = write!(src, "#a{i}");
        }
    }
    for _ in 0..n.saturating_sub(1) {
        src.push(')');
    }
    src.push_str(" -> 1 };\n");
    prepare_unit(src)
}

fn gen_guarded_binder_or_unit(n: usize) -> PreparedUnit {
    let mut src = String::from("type E = ");
    for i in 0..n {
        if i > 0 {
            src.push_str(" | ");
        }
        let _ = write!(src, "#t{i}(int)");
    }
    src.push_str(";\nf(x: E) -> int = match x {\n    (");
    for i in 0..n {
        if i > 0 {
            src.push_str(" | ");
        }
        let _ = write!(src, "#t{i}(v)");
    }
    src.push_str(") where v > 0 -> v,\n    _ -> 0,\n};\n");
    prepare_unit(src)
}

#[test]
fn match_exhaust_o_n_log_n_scaling_suite() -> Result<(), Box<dyn Error>> {
    // 1. L2.7b: k=64 vs 8k=512 nested tuple-of-or-patterns `((#zero|#one), ..., (#zero|#one))`.
    let nested_tuple_rep = check_scaling_fresh(
        "match_nested_tuple_or_patterns_k64_vs_k512",
        64,
        3,
        gen_nested_tuple_sources,
        |(ok_prep, miss_prep)| {
            let (t1, p1) = check_prepared(ok_prep);
            assert!(
                !t1.has_errors(),
                "exhaustive k-tuple failed: {:?}",
                t1.diags.as_slice()
            );

            let (t2, p2) = check_prepared(miss_prep);
            assert_eq!(t2.diags.as_slice().len(), 1);
            assert_eq!(t2.diags.as_slice()[0].code, E_NON_EXHAUSTIVE_MATCH);
            assert!(t2.diags.as_slice()[0].headline.contains("#one)"));
            ((t1, p1), (t2, p2))
        },
    )?;
    assert_scaling(&nested_tuple_rep)?;

    // 2. L2.7a: n vs 8n arms over an n-variant atom union.
    let n_arms_rep = check_scaling_fresh(
        "match_n_arms_atom_union_n_vs_8n",
        64,
        3,
        gen_n_arms_atom_unit,
        |prep| {
            let (t, p) = check_prepared(prep);
            assert!(!t.has_errors());
            (t, p)
        },
    )?;
    assert_scaling(&n_arms_rep)?;

    // 3. L2.7c: n vs 8n arms over an n-variant atom-discriminated record union.
    let rec_arms_rep = check_scaling_fresh(
        "match_n_arms_discriminated_records_n_vs_8n",
        64,
        3,
        gen_discriminated_records_unit,
        |prep| {
            let (t, p) = check_prepared(prep);
            assert!(!t.has_errors());
            (t, p)
        },
    )?;
    assert_scaling(&rec_arms_rep)?;

    // 4. L2.7b: One flat or-pattern of n vs 8n atom alternatives.
    let flat_or_rep = check_scaling_fresh(
        "match_flat_or_pattern_n_vs_8n",
        64,
        3,
        gen_flat_or_unit,
        |prep| {
            let (t, p) = check_prepared(prep);
            assert!(!t.has_errors());
            (t, p)
        },
    )?;
    assert_scaling(&flat_or_rep)?;

    // 5. L2.7b: Deeply nested right-associated or-pattern `(#a0 | (#a1 | ...))` (n=64 vs 8n=512).
    let nested_or_rep = check_scaling_fresh(
        "match_deeply_nested_or_pattern_n_vs_8n",
        64,
        3,
        gen_nested_or_unit,
        |prep| {
            let (t, p) = check_prepared(prep);
            assert!(!t.has_errors());
            (t, p)
        },
    )?;
    assert_scaling(&nested_or_rep)?;

    // 6. L2.7b: Guarded binder-carrying or-pattern `(#t0(v) | ... | #tn(v)) where v > 0`.
    let guarded_or_rep = check_scaling_fresh(
        "match_guarded_binder_or_pattern_n_vs_8n",
        64,
        3,
        gen_guarded_binder_or_unit,
        |prep| {
            let (t, p) = check_prepared(prep);
            assert!(
                !t.has_errors(),
                "guarded binder or-pattern failed: {:?}",
                t.diags.as_slice()
            );
            (t, p)
        },
    )?;
    assert_scaling(&guarded_or_rep)?;
    Ok(())
}

#[test]
fn scaling_negative_controls_prove_harness_can_fail() -> Result<(), Box<dyn std::error::Error>> {
    let neg_quad = zed_benchkit::check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(zed_benchkit::black_box(i ^ j));
                }
            }
            zed_benchkit::black_box(acc)
        },
    );
    assert!(
        matches!(
            neg_quad,
            Err(zed_benchkit::BenchError::WorkLimitExceeded { .. })
        ),
        "expected quadratic negative control to fail WorkLimitExceeded, got {neg_quad:?}"
    );
    let neg_alloc = zed_benchkit::check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        2,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            zed_benchkit::black_box(buf.len())
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(zed_benchkit::BytesExpectation::ExpectZero),
            Err(zed_benchkit::BenchError::UnexpectedAllocation { .. })
        ),
        "expected allocating closure to fail ExpectZero"
    );
    Ok(())
}
