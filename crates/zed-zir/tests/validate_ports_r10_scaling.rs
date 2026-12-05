//! Hardware-PMU `1x -> 8x` scaling benchmarks for Round-10 port validation (`ZED_BENCH_REQUIRE_PMU=1`):
//! 1. `validate_ports_r10_one_port_callees_128_to_1024`: three accepted module families in which
//!    every called callable mints for exactly one port (`O(V + E)`, `<= 9.0x`).
//! 2. `validate_ports_r10_multi_port_callees_refused_in_linear_work_128_to_1024`: the same three
//!    families with `n` distinct ports refused by the one-port rule in linear work and bytes.
//! 3. `validate_ports_r10_must_consume_nested_gamma_128_to_1024`: `R10-U4` `d`-deep nested
//!    `Gamma` consuming `t` outer `State(StoreTxn)` tokens (`d=n, t=n` + controls `d=1, t=n`
//!    and `d=n, t=1`; previously `56.27x`, now `<= 9.0x`), plus `R11-U3` `d=n, t=n` where every
//!    level also consumes one outer token of its own before its `Gamma` (verifying small-to-large
//!    parent merging in `mark_all_once`).
//! 4. `validate_ports_r11_must_consume_2br_gamma_mismatch_64_to_512` &
//!    `validate_ports_r11_must_consume_else_mismatch_64_to_512`: `R11-U1` nested 2-branch `Gamma`
//!    and `ElseHandle` mismatch paths (including multi-arm `k = t` `ElseHandle`), verifying
//!    `O(V + E)` non-cascading rejection (`<= 9.0x`, previously `71.62x` / `73.61x`).
//! 5. `validate_ports_r12_must_consume_theta_leak_64_to_512`: `d`-deep nested `Theta` whose
//!    innermost body consumes `t` outer tokens; each token is reported as `LeakedInLoop` once,
//!    at the innermost loop, in `O(V + E)` work (`<= 9.0x`; `d * t` reports before the fix).
//!    `validate_ports_r12_must_consume_else_handler_side_mismatch_64_to_512`: `d`-deep
//!    `ElseHandle` nest through the default handler whose innermost handler consumes `t` outer
//!    tokens; handler-side consumption is reported once and not propagated upward.
//! 6. `validate_ports_r10_negative_control`: quadratic controls prove both checks can fail.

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
use zed_zir::validate::{ConsumeViolationKind, MustConsumeSpec, validate_must_consume};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, RegionKind, ZirError,
    ZirModule, ZirType, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const SMALL: usize = 128;
const LARGE: usize = 1024;
const MISMATCH_SMALL: usize = 64;
const MISMATCH_LARGE: usize = 512;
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
/// in the innermost branch (`R10-U4`). With `own_per_level`, every nest level also consumes
/// one further outer token before its `Gamma` (`R11-U3`), so each parent merges a one-element
/// set of its own with the `t`-element set of its child. Module size is `O(d + t)`.
fn build_nested_gamma_consume(
    depth: usize,
    tokens: usize,
    own_per_level: bool,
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
    let own = if own_per_level { depth } else { 0 };
    let mut params = Vec::with_capacity(1 + tokens + own);
    params.push(ParamSpec::new(bool_f));
    for _ in 0..tokens + own {
        params.push(ParamSpec::new(st_f.clone()));
    }
    let (mf, mr, mp) = b.begin_function(i.intern("main"), &params, true, sp())?;
    b.set_entry(mf);
    let (inner, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let mut last = int(&mut b, inner, 0)?;
    for &tok in &mp[1..=tokens] {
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
        if own_per_level {
            b.emit_apply(
                host,
                ApplyTarget::Direct(cf),
                &[mp[1 + tokens + lvl]],
                std::slice::from_ref(&int_f),
                sp(),
            )?;
        }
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

fn check_consume_family(
    name: &str,
    small: (usize, usize),
    large: (usize, usize),
    own_per_level: bool,
) -> BenchRes {
    let (ms, ss) = build_nested_gamma_consume(small.0, small.1, own_per_level)?;
    let (ml, sl) = build_nested_gamma_consume(large.0, large.1, own_per_level)?;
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
        false,
    )?;
    check_consume_family(
        "validate_must_consume_nested_gamma_d_eq_t_own_token_per_level",
        (SMALL, SMALL),
        (LARGE, LARGE),
        true,
    )?;
    check_consume_family(
        "validate_must_consume_nested_gamma_d1_tn",
        (1, SMALL),
        (1, LARGE),
        false,
    )?;
    check_consume_family(
        "validate_must_consume_nested_gamma_dn_t1",
        (SMALL, 1),
        (LARGE, 1),
        false,
    )
}

/// Builds a `validate_module`-valid `d`-deep 2-branch `Gamma` nest where branch 0 commits `t`
/// outer `State(StoreTxn)` tokens and sibling branch 1 omits them (`R11-U1`). Size is `O(d + t)`.
fn build_nested_2br_gamma_mismatch(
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
        let (alt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let az = int(&mut b, alt, 0)?;
        b.set_region_results(alt, &[az])?;
        let (_, go) = b.emit_gamma(
            host,
            mp[0],
            &[],
            &[cur, alt],
            std::slice::from_ref(&int_f),
            sp(),
        )?;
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

/// Builds a `validate_module`-valid `d`-deep `ElseHandle` nest where `ElseBody` commits `t`
/// outer `State(StoreTxn)` tokens and `default_arm` omits them (`R11-U1`). Size is `O(d + t)`.
fn build_nested_else_mismatch(
    depth: usize,
    tokens: usize,
) -> Result<(ZirModule, Vec<MustConsumeSpec>), Box<dyn Error>> {
    let mut i = Interner::new();
    let tag = i.intern("StoreTxn");
    let commit_sym = i.intern("commit");
    let st_f = EdgeFact::typed(ZirType::State(tag));
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (cf, cr, _) = b.begin_function(commit_sym, &[ParamSpec::new(st_f.clone())], false, sp())?;
    let cz = int(&mut b, cr, 0)?;
    b.set_region_results(cr, &[cz])?;
    let params: Vec<ParamSpec> = (0..tokens).map(|_| ParamSpec::new(st_f.clone())).collect();
    let (mf, mr, mp) = b.begin_function(i.intern("main"), &params, true, sp())?;
    b.set_entry(mf);
    let (inner, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let mut last = int(&mut b, inner, 0)?;
    for &tok in &mp {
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
            b.create_region(RegionKind::ElseBody, &[])?.0
        };
        let (def_hr, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::unknown())],
        )?;
        let dz = int(&mut b, def_hr, 0)?;
        b.set_region_results(def_hr, &[dz])?;
        let (_, eo) = b.emit_else_handle(
            host,
            cur,
            &[],
            Some(def_hr),
            &[],
            std::slice::from_ref(&int_f),
            sp(),
        )?;
        b.set_region_results(host, &[eo[0]])?;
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

/// Builds a `validate_module`-valid `ElseHandle` with `arms_count` handler arms where `ElseBody`
/// commits `tokens` outer `State(StoreTxn)` tokens (`R11-U1` `O(k * t)` guard). Size is `O(k + t)`.
fn build_multi_arm_else_mismatch(
    arms_count: usize,
    tokens: usize,
) -> Result<(ZirModule, Vec<MustConsumeSpec>), Box<dyn Error>> {
    let mut i = Interner::new();
    let tag = i.intern("StoreTxn");
    let commit_sym = i.intern("commit");
    let st_f = EdgeFact::typed(ZirType::State(tag));
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (cf, cr, _) = b.begin_function(commit_sym, &[ParamSpec::new(st_f.clone())], false, sp())?;
    let cz = int(&mut b, cr, 0)?;
    b.set_region_results(cr, &[cz])?;
    let params: Vec<ParamSpec> = (0..tokens).map(|_| ParamSpec::new(st_f.clone())).collect();
    let (mf, mr, mp) = b.begin_function(i.intern("main"), &params, true, sp())?;
    b.set_entry(mf);
    let (body, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let mut last = int(&mut b, body, 0)?;
    for &tok in &mp {
        let (_, co) = b.emit_apply(
            body,
            ApplyTarget::Direct(cf),
            &[tok],
            std::slice::from_ref(&int_f),
            sp(),
        )?;
        last = co[0];
    }
    b.set_region_results(body, &[last])?;
    let mut arms = Vec::with_capacity(arms_count);
    for a in 0..arms_count {
        let (eh, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::unknown())],
        )?;
        let hz = int(&mut b, eh, 0)?;
        b.set_region_results(eh, &[hz])?;
        arms.push(ElseArm {
            atom: i.intern(&format!("arm_{a}")),
            handler: eh,
        });
    }
    let (_, eo) = b.emit_else_handle(
        mr,
        body,
        &arms,
        None,
        &[],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(mr, &[eo[0]])?;
    let spec = MustConsumeSpec {
        resource_tag: tag,
        consumers: vec![commit_sym],
        else_msg: "commit StoreTxn before exit".to_string(),
        on_abort: None,
    };
    Ok((b.finish(), vec![spec]))
}

fn check_mismatch_family(
    name: &str,
    small: (ZirModule, Vec<MustConsumeSpec>, usize),
    large: (ZirModule, Vec<MustConsumeSpec>, usize),
) -> BenchRes {
    validate_module(&small.0)?;
    validate_module(&large.0)?;
    check_violation_family(
        name,
        ConsumeViolationKind::BranchConsumptionMismatch,
        small,
        large,
    )
}

fn check_violation_family(
    name: &str,
    kind: ConsumeViolationKind,
    small: (ZirModule, Vec<MustConsumeSpec>, usize),
    large: (ZirModule, Vec<MustConsumeSpec>, usize),
) -> BenchRes {
    let (ms, ss, exp_s) = small;
    let (ml, sl, exp_l) = large;
    for (m, s, exp) in [(&ms, &ss, exp_s), (&ml, &sl, exp_l)] {
        let errs = validate_must_consume(m, s).err().unwrap_or_default();
        let got = errs.iter().filter(|v| v.kind == kind).count();
        assert_eq!(
            got, exp,
            "{name}: expected exactly {exp} non-cascading {kind:?} violations, got {got}"
        );
    }
    let report = check_scaling(
        name,
        MISMATCH_SMALL,
        3,
        |n| n == MISMATCH_SMALL,
        |&is_small| {
            let (m, s) = if is_small { (&ms, &ss) } else { (&ml, &sl) };
            black_box(validate_must_consume(black_box(m), black_box(s)).is_err())
        },
    )?;
    assert_linear(&report)?;
    Ok(())
}

#[test]
fn validate_ports_r11_must_consume_2br_gamma_mismatch_64_to_512() -> BenchRes {
    let (ms, ss) = build_nested_2br_gamma_mismatch(MISMATCH_SMALL, MISMATCH_SMALL)?;
    let (ml, sl) = build_nested_2br_gamma_mismatch(MISMATCH_LARGE, MISMATCH_LARGE)?;
    check_mismatch_family(
        "pmu11_4_2br_gamma_d_eq_t",
        (ms, ss, MISMATCH_SMALL),
        (ml, sl, MISMATCH_LARGE),
    )?;
    let (ms, ss) = build_nested_2br_gamma_mismatch(1, MISMATCH_SMALL)?;
    let (ml, sl) = build_nested_2br_gamma_mismatch(1, MISMATCH_LARGE)?;
    check_mismatch_family(
        "pmu11_4_ctrl_d1_tn",
        (ms, ss, MISMATCH_SMALL),
        (ml, sl, MISMATCH_LARGE),
    )?;
    let (ms, ss) = build_nested_2br_gamma_mismatch(MISMATCH_SMALL, 1)?;
    let (ml, sl) = build_nested_2br_gamma_mismatch(MISMATCH_LARGE, 1)?;
    check_mismatch_family("pmu11_4_ctrl_dn_t1", (ms, ss, 1), (ml, sl, 1))
}

#[test]
fn validate_ports_r11_must_consume_else_mismatch_64_to_512() -> BenchRes {
    let (ms, ss) = build_nested_else_mismatch(MISMATCH_SMALL, MISMATCH_SMALL)?;
    let (ml, sl) = build_nested_else_mismatch(MISMATCH_LARGE, MISMATCH_LARGE)?;
    check_mismatch_family(
        "pmu11_5_else_d_eq_t",
        (ms, ss, MISMATCH_SMALL),
        (ml, sl, MISMATCH_LARGE),
    )?;
    let (ms, ss) = build_nested_else_mismatch(1, MISMATCH_SMALL)?;
    let (ml, sl) = build_nested_else_mismatch(1, MISMATCH_LARGE)?;
    check_mismatch_family(
        "pmu11_5_ctrl_d1_tn",
        (ms, ss, MISMATCH_SMALL),
        (ml, sl, MISMATCH_LARGE),
    )?;
    let (ms, ss) = build_nested_else_mismatch(MISMATCH_SMALL, 1)?;
    let (ml, sl) = build_nested_else_mismatch(MISMATCH_LARGE, 1)?;
    check_mismatch_family("pmu11_5_ctrl_dn_t1", (ms, ss, 1), (ml, sl, 1))?;
    let (ms, ss) = build_multi_arm_else_mismatch(MISMATCH_SMALL, MISMATCH_SMALL)?;
    let (ml, sl) = build_multi_arm_else_mismatch(MISMATCH_LARGE, MISMATCH_LARGE)?;
    check_mismatch_family(
        "pmu11_5_else_multi_arm_k_eq_t",
        (ms, ss, MISMATCH_SMALL),
        (ml, sl, MISMATCH_LARGE),
    )
}

/// Builds a `validate_module`-valid `depth`-deep `ElseHandle` nest through the default handler:
/// every `ElseBody` is empty and the innermost handler commits `tokens` outer
/// `State(StoreTxn)` tokens (`R12-U1` handler-side `O(d * t)` guard). Size is `O(d + t)`.
fn build_nested_else_handler_mismatch(
    depth: usize,
    tokens: usize,
) -> Result<(ZirModule, Vec<MustConsumeSpec>), Box<dyn Error>> {
    let mut i = Interner::new();
    let tag = i.intern("StoreTxn");
    let commit_sym = i.intern("commit");
    let st_f = EdgeFact::typed(ZirType::State(tag));
    let int_f = EdgeFact::typed(ZirType::Int);
    let hp = [ParamSpec::new(EdgeFact::unknown())];
    let mut b = ModuleBuilder::new();
    let (cf, cr, _) = b.begin_function(commit_sym, &[ParamSpec::new(st_f.clone())], false, sp())?;
    let cz = int(&mut b, cr, 0)?;
    b.set_region_results(cr, &[cz])?;
    let params: Vec<ParamSpec> = (0..tokens).map(|_| ParamSpec::new(st_f.clone())).collect();
    let (mf, mr, mp) = b.begin_function(i.intern("main"), &params, true, sp())?;
    b.set_entry(mf);
    let (mut cur, _) = b.create_region(RegionKind::ElseHandler, &hp)?;
    let mut last = int(&mut b, cur, 0)?;
    for &tok in &mp {
        let (_, co) = b.emit_apply(
            cur,
            ApplyTarget::Direct(cf),
            &[tok],
            std::slice::from_ref(&int_f),
            sp(),
        )?;
        last = co[0];
    }
    b.set_region_results(cur, &[last])?;
    for lvl in 0..depth {
        let host = if lvl + 1 == depth {
            mr
        } else {
            b.create_region(RegionKind::ElseHandler, &hp)?.0
        };
        let (body, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let bz = int(&mut b, body, 0)?;
        b.set_region_results(body, &[bz])?;
        let (_, eo) = b.emit_else_handle(
            host,
            body,
            &[],
            Some(cur),
            &[],
            std::slice::from_ref(&int_f),
            sp(),
        )?;
        b.set_region_results(host, &[eo[0]])?;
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

#[test]
fn validate_ports_r12_must_consume_else_handler_side_mismatch_64_to_512() -> BenchRes {
    let (ms, ss) = build_nested_else_handler_mismatch(MISMATCH_SMALL, MISMATCH_SMALL)?;
    let (ml, sl) = build_nested_else_handler_mismatch(MISMATCH_LARGE, MISMATCH_LARGE)?;
    check_mismatch_family(
        "pmu12_2_else_handler_side_d_eq_t",
        (ms, ss, MISMATCH_SMALL),
        (ml, sl, MISMATCH_LARGE),
    )?;
    let (ms, ss) = build_nested_else_handler_mismatch(1, MISMATCH_SMALL)?;
    let (ml, sl) = build_nested_else_handler_mismatch(1, MISMATCH_LARGE)?;
    check_mismatch_family(
        "pmu12_2_ctrl_d1_tn",
        (ms, ss, MISMATCH_SMALL),
        (ml, sl, MISMATCH_LARGE),
    )?;
    let (ms, ss) = build_nested_else_handler_mismatch(MISMATCH_SMALL, 1)?;
    let (ml, sl) = build_nested_else_handler_mismatch(MISMATCH_LARGE, 1)?;
    check_mismatch_family("pmu12_2_ctrl_dn_t1", (ms, ss, 1), (ml, sl, 1))
}

/// Builds a `depth`-deep `Theta` nest whose innermost body commits `tokens` outer tokens. The
/// module is `validate_module`-valid while the tokens are typed `Unknown`; they are then retyped
/// to `State(StoreTxn)`, matching elaboration of must-consume seed values. Size is `O(d + t)`.
fn build_nested_theta_leak(
    depth: usize,
    tokens: usize,
) -> Result<(ZirModule, Vec<MustConsumeSpec>), Box<dyn Error>> {
    let mut i = Interner::new();
    let tag = i.intern("StoreTxn");
    let commit_sym = i.intern("commit");
    let unk_f = EdgeFact::unknown();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (cf, cr, _) =
        b.begin_function(commit_sym, &[ParamSpec::new(unk_f.clone())], false, sp())?;
    let cz = int(&mut b, cr, 0)?;
    b.set_region_results(cr, &[cz])?;
    let params: Vec<ParamSpec> = (0..tokens).map(|_| ParamSpec::new(unk_f.clone())).collect();
    let (mf, mr, mp) = b.begin_function(i.intern("main"), &params, true, sp())?;
    b.set_entry(mf);
    let (mut cur, _) = b.create_region(RegionKind::ThetaBody, &[])?;
    for &tok in &mp {
        b.emit_apply(
            cur,
            ApplyTarget::Direct(cf),
            &[tok],
            std::slice::from_ref(&int_f),
            sp(),
        )?;
    }
    for lvl in 0..depth {
        let (_, stop) = b.emit_const(cur, ConstVal::Bool(false), bool_f.clone(), sp())?;
        b.set_region_results(cur, &[stop])?;
        let host = if lvl + 1 == depth {
            mr
        } else {
            b.create_region(RegionKind::ThetaBody, &[])?.0
        };
        b.emit_theta(host, cur, &[], &[], sp())?;
        cur = host;
    }
    let mz = int(&mut b, mr, 0)?;
    b.set_region_results(mr, &[mz])?;
    let mut m = b.finish();
    validate_module(&m)?;
    for tok in mp {
        m.edge_facts[tok.0 as usize] = EdgeFact::typed(ZirType::State(tag));
    }
    let spec = MustConsumeSpec {
        resource_tag: tag,
        consumers: vec![commit_sym],
        else_msg: "commit StoreTxn before exit".to_string(),
        on_abort: None,
    };
    Ok((m, vec![spec]))
}

#[test]
fn validate_ports_r12_must_consume_theta_leak_64_to_512() -> BenchRes {
    let leak = ConsumeViolationKind::LeakedInLoop;
    let (ms, ss) = build_nested_theta_leak(MISMATCH_SMALL, MISMATCH_SMALL)?;
    let (ml, sl) = build_nested_theta_leak(MISMATCH_LARGE, MISMATCH_LARGE)?;
    check_violation_family(
        "pmu12_1_theta_d_eq_t",
        leak,
        (ms, ss, MISMATCH_SMALL),
        (ml, sl, MISMATCH_LARGE),
    )?;
    let (ms, ss) = build_nested_theta_leak(1, MISMATCH_SMALL)?;
    let (ml, sl) = build_nested_theta_leak(1, MISMATCH_LARGE)?;
    check_violation_family(
        "pmu12_1_ctrl_d1_tn",
        leak,
        (ms, ss, MISMATCH_SMALL),
        (ml, sl, MISMATCH_LARGE),
    )?;
    let (ms, ss) = build_nested_theta_leak(MISMATCH_SMALL, 1)?;
    let (ml, sl) = build_nested_theta_leak(MISMATCH_LARGE, 1)?;
    check_violation_family("pmu12_1_ctrl_dn_t1", leak, (ms, ss, 1), (ml, sl, 1))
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
