//! Strict `O(n log n)` 1x-vs-8x scaling tests for `zed-check` `match`
//! exhaustiveness, Maranget non-exponential nested tuple-of-or-patterns (`k=64`
//! vs `8k=512`), flat & deeply nested or-patterns, and `n`-arm atom & record
//! matches (`R2-02` `exhaust`).

use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_check::check_module_source;
use zed_check::diag::E_NON_EXHAUSTIVE_MATCH;
use zed_intern::Interner;
use zed_span::FileId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_scaling(report: &ScalingReport) {
    eprintln!(
        "[scale] {}: work={:.2}x ({} -> {}), bytes={:?}",
        report.name, report.work_ratio, report.work_small, report.work_large, report.bytes_ratio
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
}

#[test]
fn match_exhaust_o_n_log_n_scaling_suite() {
    // 1. L2.7b: k=64 vs 8k=512 nested tuple-of-or-patterns `((#zero|#one), ..., (#zero|#one))`.
    let nested_tuple_rep = check_scaling(
        "match_nested_tuple_or_patterns_k64_vs_k512",
        64,
        3,
        |k| {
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
            (ok_src, miss_src)
        },
        |(ok_src, miss_src)| {
            let mut i1 = Interner::new();
            let (_p1, _r1, t1) = check_module_source(FileId(0), ok_src, &mut i1);
            assert!(
                !t1.has_errors(),
                "exhaustive k-tuple failed: {:?}",
                t1.diags.as_slice()
            );

            let mut i2 = Interner::new();
            let (_p2, _r2, t2) = check_module_source(FileId(0), miss_src, &mut i2);
            assert_eq!(t2.diags.as_slice().len(), 1);
            assert_eq!(t2.diags.as_slice()[0].code, E_NON_EXHAUSTIVE_MATCH);
            assert!(t2.diags.as_slice()[0].headline.contains("#one)"));
            black_box((t1.arena.len(), t2.arena.len()));
        },
    )
    .unwrap();
    assert_scaling(&nested_tuple_rep);

    // 2. L2.7a: n vs 8n arms over an n-variant atom union.
    let n_arms_rep = check_scaling(
        "match_n_arms_atom_union_n_vs_8n",
        64,
        3,
        |n| {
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
            src
        },
        |src| {
            let mut interner = Interner::new();
            let (_p, _r, t) = check_module_source(FileId(0), src, &mut interner);
            assert!(!t.has_errors());
            black_box(t.arena.len());
        },
    )
    .unwrap();
    assert_scaling(&n_arms_rep);

    // 3. L2.7c: n vs 8n arms over an n-variant atom-discriminated record union.
    let rec_arms_rep = check_scaling(
        "match_n_arms_discriminated_records_n_vs_8n",
        64,
        3,
        |n| {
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
            src
        },
        |src| {
            let mut interner = Interner::new();
            let (_p, _r, t) = check_module_source(FileId(0), src, &mut interner);
            assert!(!t.has_errors());
            black_box(t.arena.len());
        },
    )
    .unwrap();
    assert_scaling(&rec_arms_rep);

    // 4. L2.7b: One flat or-pattern of n vs 8n atom alternatives.
    let flat_or_rep = check_scaling(
        "match_flat_or_pattern_n_vs_8n",
        64,
        3,
        |n| {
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
            src
        },
        |src| {
            let mut interner = Interner::new();
            let (_p, _r, t) = check_module_source(FileId(0), src, &mut interner);
            assert!(!t.has_errors());
            black_box(t.arena.len());
        },
    )
    .unwrap();
    assert_scaling(&flat_or_rep);

    // 5. L2.7b: Deeply nested right-associated or-pattern `(#a0 | (#a1 | ...))` (n=64 vs 8n=512).
    let nested_or_rep = check_scaling(
        "match_deeply_nested_or_pattern_n_vs_8n",
        64,
        3,
        |n| {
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
            src
        },
        |src| {
            let mut interner = Interner::new();
            let (_p, _r, t) = check_module_source(FileId(0), src, &mut interner);
            assert!(!t.has_errors());
            black_box(t.arena.len());
        },
    )
    .unwrap();
    assert_scaling(&nested_or_rep);
}
