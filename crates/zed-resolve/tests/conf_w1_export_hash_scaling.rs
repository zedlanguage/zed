//! Hardware-PMU `1x -> 8x` scaling benchmark proving export-address hashing
//! over types carrying parser side tables (`array_type_dims`,
//! `arrow_domain_upper`, `type_bounds`, `type_facets`) scales linearly
//! (`<= 9.0x` in both `RetiredInstructions` and heap bytes), plus a negative
//! control proving quadratic re-hashing fails `HARD_LIMIT_RATIO`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling_fresh,
};
use zed_intern::Interner;
use zed_resolve::compute_unit_export_address;
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct PreparedUnit {
    parsed: ParseOutput,
    interner: Interner,
}

fn prepare_side_table_unit(n: usize) -> PreparedUnit {
    let mut src = String::with_capacity(n * 192);
    for i in 0..n {
        let _ = writeln!(src, "local dim_{i} = {};", i + 1);
        let _ = writeln!(src, "type Arr_{i} = [int; rows: dim_{i}, cols: 4];");
        let _ = writeln!(
            src,
            "type Map_{i} = 0 .. int[0..={}] -> f64 with units(\"m\");",
            i + 1
        );
        let _ = writeln!(src, "type Bound_{i} = T for T in int[0..={}];", i + 1);
    }
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "side-table scaling workload had parse errors: {:?}",
        parsed.errors
    );
    PreparedUnit { parsed, interner }
}

fn assert_linear(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work {:.2}x failed Linear(min=4.0)",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} must observe heap allocations",
        rep.name
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(
        !rep.above_preferred,
        "{} exceeded preferred bound",
        rep.name
    );
}

#[test]
fn export_hash_with_type_side_tables_scales_linearly_64_to_512() -> TestRes {
    let rep = check_scaling_fresh(
        "export_hash_type_side_tables_64_to_512",
        64,
        3,
        prepare_side_table_unit,
        |prep| {
            let digest = compute_unit_export_address(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.interner,
            );
            black_box((prep, digest))
        },
    )?;
    assert_linear(&rep);
    Ok(())
}

#[test]
fn export_hash_negative_control_quadratic_rehash_is_rejected() {
    let res = check_scaling_fresh(
        "export_hash_neg_ctrl_quadratic_rehash_8_to_64",
        8,
        3,
        |n| (n, prepare_side_table_unit(n)),
        |(n, prep)| {
            let mut acc = 0u8;
            for _ in 0..n {
                let d = compute_unit_export_address(
                    &prep.parsed.arena,
                    &prep.parsed.top_decls,
                    &prep.interner,
                );
                acc ^= d.as_bytes()[0];
            }
            black_box((prep, acc))
        },
    );
    let rejected = match &res {
        Err(BenchError::WorkLimitExceeded { name, ratio, .. }) => {
            eprintln!("[neg-ctrl] {name}: rejected WorkLimitExceeded ratio={ratio:.2}x");
            *ratio >= HARD_LIMIT_RATIO
        }
        Err(BenchError::BytesLimitExceeded { name, ratio, .. }) => {
            eprintln!("[neg-ctrl] {name}: rejected BytesLimitExceeded ratio={ratio:.2}x");
            *ratio >= HARD_LIMIT_RATIO
        }
        _ => false,
    };
    assert!(
        rejected,
        "quadratic negative control must fail with WorkLimitExceeded/BytesLimitExceeded (>= {HARD_LIMIT_RATIO:.1}x), got {res:?}"
    );
}
