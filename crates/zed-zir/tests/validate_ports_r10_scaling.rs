//! Hardware-PMU `1x -> 8x` scaling benchmarks for Round-10 port validation (`ZED_BENCH_REQUIRE_PMU=1`):
//! 1. `validate_ports_r10_one_port_callees_128_to_1024`: three accepted module families in which
//!    every called callable mints for exactly one port (`O(V + E)`, `<= 9.0x`).
//! 2. `validate_ports_r10_multi_port_callees_refused_in_linear_work_128_to_1024`: the same three
//!    families with `n` distinct ports refused by the one-port rule in linear work and bytes.
//! 3. `validate_ports_r10_must_consume_nested_gamma_128_to_1024`: `R10-U4` `d`-deep nested
//!    `Gamma` consuming `t` outer `State(StoreTxn)` tokens (`d=n, t=n` + controls `d=1, t=n`
//!    and `d=n, t=1`; previously `56.27x`, now `<= 9.0x`).
//! 4. `validate_ports_r10_negative_control`: quadratic controls prove both checks can fail.

#![forbid(unsafe_code)]

mod r10_mint;

use std::error::Error;
use std::hint::black_box;

use r10_mint::{Built, build_gamma_fanout, build_mint_chain, build_mint_ring, int, mint, sp};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_zir::validate::{MustConsumeSpec, validate_must_consume};
use zed_zir::{
    ApplyTarget, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ZirError, ZirModule, ZirType,
    validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const SMALL: usize = 128;
const LARGE: usize = 1024;
const MULTI: &str = "mints root port state tokens for more than one port";

fn assert_linear(report: &ScalingReport) -> Result<(), BenchError> {
    eprintln!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn is_multi_port_refusal(res: &Result<(), ZirError>) -> bool {
    matches!(res, Err(ZirError::PortStateViolation { reason, .. }) if reason.contains(MULTI))
}

fn check_family(name: &str, small: Built, large: Built, expect_reject: bool) -> BenchRes {
    let (small, large): (ZirModule, ZirModule) = (small?.0, large?.0);
    for m in [&small, &large] {
        let res = validate_module(m);
        if expect_reject {
            assert!(
                is_multi_port_refusal(&res),
                "{name}: must be rejected, got {res:?}"
            );
        } else {
            assert!(res.is_ok(), "{name}: must validate, got {res:?}");
        }
    }
    let report = check_scaling(
        name,
        SMALL,
        3,
        |n| n == SMALL,
        |&is_small| {
            let m = if is_small { &small } else { &large };
            black_box(validate_module(black_box(m)).is_err())
        },
    )?;
    assert_linear(&report)?;
    Ok(())
}

#[test]
fn validate_ports_r10_one_port_callees_128_to_1024() -> BenchRes {
    check_family(
        "validate_ports_r10_fanout_one_port",
        build_gamma_fanout(SMALL, 1),
        build_gamma_fanout(LARGE, 1),
        false,
    )?;
    check_family(
        "validate_ports_r10_chain_last_mints",
        build_mint_chain(SMALL, SMALL - 1),
        build_mint_chain(LARGE, LARGE - 1),
        false,
    )?;
    check_family(
        "validate_ports_r10_ring_one_port",
        build_mint_ring(SMALL, 1, false),
        build_mint_ring(LARGE, 1, false),
        false,
    )
}

#[test]
fn validate_ports_r10_multi_port_callees_refused_in_linear_work_128_to_1024() -> BenchRes {
    check_family(
        "validate_ports_r10_fanout_n_ports_refused",
        build_gamma_fanout(SMALL, SMALL),
        build_gamma_fanout(LARGE, LARGE),
        true,
    )?;
    check_family(
        "validate_ports_r10_chain_n_ports_refused",
        build_mint_chain(SMALL, 0),
        build_mint_chain(LARGE, 0),
        true,
    )?;
    check_family(
        "validate_ports_r10_ring_n_ports_refused",
        build_mint_ring(SMALL, SMALL, false),
        build_mint_ring(LARGE, LARGE, false),
        true,
    )
}

/// Builds a `d`-deep single-branch `Gamma` nest consuming `t` outer `State(StoreTxn)` tokens
/// in the innermost branch (`R10-U4` / `R10-E1`). Module size is `O(d + t)`.
fn build_nested_gamma_consume(
    depth: usize,
    tokens: usize,
) -> Result<(ZirModule, Vec<MustConsumeSpec>), Box<dyn Error>> {
    let mut i = Interner::new();
    let tag = i.intern("StoreTxn");
    let commit_sym = i.intern("commit");
    let st_f = EdgeFact::typed(ZirType::State(tag));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (cf, cr, _) = b.begin_function(commit_sym, &[ParamSpec::new(st_f.clone())], false, sp())?;
    let cz = int(&mut b, cr, 0)?;
    b.set_region_results(cr, &[cz])?;
    let mut params = Vec::with_capacity(1 + tokens);
    params.push(ParamSpec::new(bool_f));
    for _ in 0..tokens {
        params.push(ParamSpec::new(st_f.clone()));
    }
    let (mf, mr, mp) = b.begin_function(i.intern("main"), &params, true, sp())?;
    b.set_entry(mf);
    let (inner, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let mut last = int(&mut b, inner, 0)?;
    for &tok in &mp[1..] {
        let (_, co) = b.emit_apply(
            inner,
            ApplyTarget::Direct(cf),
            &[tok],
            std::slice::from_ref(&int_f),
            sp(),
        )?;
        last = co[0];
    }
    b.set_region_results(inner, &[last])?;
    let mut cur = inner;
    for lvl in 0..depth {
        let host = if lvl + 1 == depth {
            mr
        } else {
            b.create_region(RegionKind::GammaBranch, &[])?.0
        };
        let (_, go) = b.emit_gamma(host, mp[0], &[], &[cur], std::slice::from_ref(&int_f), sp())?;
        b.set_region_results(host, &[go[0]])?;
        cur = host;
    }
    let spec = MustConsumeSpec {
        resource_tag: tag,
        consumers: vec![commit_sym],
        else_msg: "commit StoreTxn before exit".to_string(),
        on_abort: None,
    };
    Ok((b.finish(), vec![spec]))
}

fn check_consume_family(name: &str, small: (usize, usize), large: (usize, usize)) -> BenchRes {
    let (ms, ss) = build_nested_gamma_consume(small.0, small.1)?;
    let (ml, sl) = build_nested_gamma_consume(large.0, large.1)?;
    validate_module(&ms)?;
    validate_module(&ml)?;
    assert!(validate_must_consume(&ms, &ss).is_ok());
    assert!(validate_must_consume(&ml, &sl).is_ok());
    let report = check_scaling(
        name,
        SMALL,
        3,
        |n| n == SMALL,
        |&is_small| {
            let (m, s) = if is_small { (&ms, &ss) } else { (&ml, &sl) };
            black_box(validate_must_consume(black_box(m), black_box(s)).is_ok())
        },
    )?;
    assert_linear(&report)?;
    Ok(())
}

#[test]
fn validate_ports_r10_must_consume_nested_gamma_128_to_1024() -> BenchRes {
    check_consume_family(
        "validate_must_consume_nested_gamma_d_eq_t",
        (SMALL, SMALL),
        (LARGE, LARGE),
    )?;
    check_consume_family(
        "validate_must_consume_nested_gamma_d1_tn",
        (1, SMALL),
        (1, LARGE),
    )?;
    check_consume_family(
        "validate_must_consume_nested_gamma_dn_t1",
        (SMALL, 1),
        (LARGE, 1),
    )
}

fn build_entry_mints(n: usize) -> Result<ZirModule, Box<dyn Error>> {
    let mut i = Interner::new();
    let mut b = ModuleBuilder::new();
    let (mf, mr, _) = b.begin_function(i.intern("main"), &[], true, sp())?;
    b.set_entry(mf);
    for k in 0..n {
        let pk = i.intern(&format!("p_{k}"));
        mint(&mut b, mr, pk)?;
    }
    let z = int(&mut b, mr, 0)?;
    b.set_region_results(mr, &[z])?;
    Ok(b.finish())
}

#[test]
fn validate_ports_r10_negative_control() -> BenchRes {
    let small = build_entry_mints(SMALL)?;
    let large = build_entry_mints(LARGE)?;
    validate_module(&small)?;
    validate_module(&large)?;
    let quad = check_scaling(
        "validate_ports_r10_quad_neg_ctrl",
        SMALL,
        3,
        |n| n == SMALL,
        |&is_small| {
            let (m, reps) = if is_small {
                (&small, SMALL / 16)
            } else {
                (&large, LARGE / 16)
            };
            let mut rejected = 0usize;
            for _ in 0..reps {
                rejected += usize::from(validate_module(black_box(m)).is_err());
            }
            black_box(rejected)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail PMU hard limit (got {quad:?})"
    );
    Ok(())
}
