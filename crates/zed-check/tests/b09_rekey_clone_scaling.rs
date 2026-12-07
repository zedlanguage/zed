//! Hardware-PMU `1x -> 8x` scaling benchmark for scoped rekey witness lookup: proves `N`
//! `@injective` functions + `N` `@unique` structs + `N` `.rekey` calls scale
//! linearly (`<= 9.0x` in both `RetiredInstructions` and `CountingAllocator`
//! heap bytes) without cloning the full module-wide witness maps per call, plus
//! a negative control proving quadratic map cloning fails both checks.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling_fresh,
};
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct PreparedUnit {
    source: String,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

fn prepare_rekey_module(n: usize) -> PreparedUnit {
    let mut src = String::with_capacity(n * 240 + 256);
    for i in 0..n {
        let _ = writeln!(src, "@injective\ninj_{i}(k: int) -> int = k + {i};");
        let _ = writeln!(src, "@unique(id)\nstruct Key_{i} {{ id: int }}");
    }
    src.push_str("run(m: Map(int, int)) -> int = {\n");
    for i in 0..n {
        let _ = writeln!(src, "    local a_{i} = m.rekey(k -> k + {i});");
        let _ = writeln!(src, "    local b_{i} = m.rekey(k -> inj_{i}(k));");
        let _ = writeln!(src, "    _ = (a_{i}, b_{i});");
    }
    src.push_str("    0\n};\n");

    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let _ = interner.intern("divByZero");
    let _ = interner.intern("outOfBounds");
    let _ = interner.intern("notFound");
    let _ = interner.intern("collision");
    PreparedUnit {
        source: src,
        parsed,
        resolved,
        interner,
    }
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
fn b09_rekey_with_many_injective_and_unique_decls_scales_linearly_32_to_256() -> TestRes {
    let rep = check_scaling_fresh(
        "b09_rekey_no_table_clone_32_to_256",
        32,
        3,
        prepare_rekey_module,
        |mut prep| {
            let typed = check_unit(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &mut prep.interner,
                Some(&prep.source),
            );
            assert!(
                !typed.has_errors(),
                "rekey scaling workload had errors: {:?}",
                typed
                    .diags
                    .as_slice()
                    .iter()
                    .map(|d| &d.headline)
                    .collect::<Vec<_>>()
            );
            black_box((prep, typed))
        },
    )?;
    assert_linear(&rep);
    Ok(())
}

#[test]
fn b09_negative_control_full_map_clone_per_rekey_is_rejected() {
    // Models the old O(N^2) bug: cloning an N-entry witness map on each of N
    // `.rekey` sites must violate `zed-benchkit`'s `HARD_LIMIT_RATIO` (10.5x).
    let res = check_scaling_fresh(
        "b09_neg_ctrl_quadratic_map_clone_64_to_512",
        64,
        3,
        |n| {
            let mut tbl: FastHashMap<u32, u64> = FastHashMap::default();
            for i in 0..n {
                tbl.insert(i as u32, i as u64);
            }
            (n, tbl)
        },
        |(n, tbl)| {
            let mut copies = Vec::with_capacity(n);
            for i in 0..n {
                let cloned = tbl.clone();
                let hit = cloned.get(&(i as u32)).copied().unwrap_or(0);
                black_box(hit);
                copies.push(cloned);
            }
            black_box((tbl, copies))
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
        "quadratic map-clone negative control must fail with WorkLimitExceeded/BytesLimitExceeded (>= {HARD_LIMIT_RATIO:.1}x), got {res:?}"
    );
}
