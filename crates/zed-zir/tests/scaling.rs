//! Strict `O(n log n)` 1x-vs-8x scaling tests for `zed-zir` using `zed-benchkit`.
//!
//! Asserts `!rep.above_preferred` (`<= 9.0x` CPU work AND allocated heap bytes)
//! across:
//! 1. RVSDG construction + structural validation (`validate_module`)
//! 2. α-invariant BLAKE3 hashing on deep shared diamond DAGs (`alpha_hash_module`)
//! 3. Lossless S-expression text encode + decode (`encode_text` + `decode_text`)
//! 4. Lossless versioned binary encode + decode (`encode_binary` + `decode_binary`)

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, ScalingReport, check_scaling};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ConstVal, CostHint, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, Purity, RegionKind, ZirError, ZirModule, ZirType, alpha_hash_module, decode_binary,
    decode_text, encode_binary, encode_text, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn build_staged_rvsdg_res(n: usize) -> Result<(ZirModule, Interner), ZirError> {
    let mut interner = Interner::new();
    let f_main = interner.intern("bench_main");
    let p_x = interner.intern("x");
    let p_cond = interner.intern("cond");
    let span = Span::synthetic();

    let mut b = ModuleBuilder::new();
    let (fid, r0, params) = b.begin_function(
        f_main,
        &[
            ParamSpec::named(
                p_x,
                EdgeFact::typed(ZirType::Int)
                    .with_domain(DomainSummary::from_interval(IntInterval::at_least(
                        Int::from(0),
                    )))
                    .with_alias(AliasClass::Unique)
                    .with_cost(CostHint::Constant(1)),
            ),
            ParamSpec::named(p_cond, EdgeFact::typed(ZirType::Bool)),
        ],
        true,
        span,
    )?;
    b.set_entry(fid);

    let int_fact = EdgeFact::typed(ZirType::Int)
        .with_purity(Purity::Pure)
        .with_cost(CostHint::Constant(1));
    let mut acc = params[0];
    for step in 0..n {
        let (_, c) = b.emit_const(
            r0,
            ConstVal::Int(Int::from(step as i64 + 1)),
            int_fact.clone(),
            span,
        )?;
        let (_, sum) = b.emit_prim(r0, PrimOp::Add, &[acc, c], int_fact.clone(), span)?;
        if step % 8 == 0 {
            let (br0, bp0) =
                b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact.clone())])?;
            let (_, n0) = b.emit_prim(br0, PrimOp::Neg, &[bp0[0]], int_fact.clone(), span)?;
            b.set_region_results(br0, &[n0])?;

            let (br1, bp1) =
                b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact.clone())])?;
            b.set_region_results(br1, &[bp1[0]])?;

            let (_, gam) = b.emit_gamma(
                r0,
                params[1],
                &[sum],
                &[br0, br1],
                std::slice::from_ref(&int_fact),
                span,
            )?;
            acc = gam[0];
        } else {
            acc = sum;
        }
    }
    b.set_region_results(r0, &[acc])?;
    Ok((b.finish(), interner))
}

fn build_staged_rvsdg(n: usize) -> (ZirModule, Interner) {
    let res = build_staged_rvsdg_res(n);
    assert!(res.is_ok());
    res.unwrap_or_else(|_| (ZirModule::new(), Interner::new()))
}

fn build_deep_diamond_res(n: usize) -> Result<(ZirModule, Interner), ZirError> {
    let mut interner = Interner::new();
    let f_main = interner.intern("diamond");
    let span = Span::synthetic();
    let int_fact = EdgeFact::typed(ZirType::Int);

    let mut b = ModuleBuilder::new();
    let (fid, r0, params) =
        b.begin_function(f_main, &[ParamSpec::new(int_fact.clone())], true, span)?;
    b.set_entry(fid);

    let mut cur = params[0];
    for _ in 0..n {
        let (_, doubled) = b.emit_prim(r0, PrimOp::Add, &[cur, cur], int_fact.clone(), span)?;
        let (_, mixed) =
            b.emit_prim(r0, PrimOp::BitXor, &[doubled, cur], int_fact.clone(), span)?;
        cur = mixed;
    }
    b.set_region_results(r0, &[cur])?;
    Ok((b.finish(), interner))
}

fn build_deep_diamond_dag(n: usize) -> (ZirModule, Interner) {
    let res = build_deep_diamond_res(n);
    assert!(res.is_ok());
    res.unwrap_or_else(|_| (ZirModule::new(), Interner::new()))
}

fn assert_preferred(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: n={}..{} metric={:?} work_ratio={:.2}x ({}->{}) bytes_ratio={:.2}x ({}->{})",
        rep.name,
        rep.small_n,
        rep.large_n,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio.unwrap_or(0.0),
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        !rep.above_preferred,
        "{} exceeded 9.0x preferred ceiling: work={:.2}x, bytes={:?}",
        rep.name, rep.work_ratio, rep.bytes_ratio
    );
}

/// Runs all four 1x-vs-8x scaling checks sequentially inside one test so
/// process-global `CountingAllocator` byte counts never suffer cross-thread noise
/// when `cargo test --workspace` runs test binaries in parallel.
#[test]
fn zir_scaling_suite() -> TestRes {
    let rep_validate = check_scaling(
        "zir_construct_and_validate",
        500,
        3,
        |n| n,
        |&n| {
            let (module, _) = build_staged_rvsdg(n);
            let res = validate_module(&module);
            assert!(res.is_ok());
            black_box(module.nodes.len());
        },
    )?;
    assert_preferred(&rep_validate);

    let rep_hash = check_scaling(
        "zir_alpha_hash_deep_shared_dag",
        500,
        3,
        build_deep_diamond_dag,
        |(module, interner)| {
            let res = alpha_hash_module(module, interner);
            assert!(res.is_ok());
            if let Ok(digest) = res {
                black_box(digest);
            }
        },
    )?;
    assert_preferred(&rep_hash);

    let rep_text = check_scaling(
        "zir_text_encode_decode",
        400,
        3,
        build_staged_rvsdg,
        |(module, interner)| {
            let enc = encode_text(module, interner);
            assert!(enc.is_ok());
            if let Ok(text) = enc {
                let mut out_int = Interner::new();
                let dec = decode_text(&text, &mut out_int);
                assert!(dec.is_ok());
                if let Ok(decoded) = dec {
                    black_box(decoded.nodes.len());
                }
            }
        },
    )?;
    assert_preferred(&rep_text);

    let rep_bin = check_scaling(
        "zir_binary_encode_decode",
        500,
        3,
        build_staged_rvsdg,
        |(module, interner)| {
            let enc = encode_binary(module, interner);
            assert!(enc.is_ok());
            if let Ok(bytes) = enc {
                let mut out_int = Interner::new();
                let dec = decode_binary(&bytes, &mut out_int);
                assert!(dec.is_ok());
                if let Ok(decoded) = dec {
                    black_box(decoded.nodes.len());
                }
            }
        },
    )?;
    assert_preferred(&rep_bin);
    Ok(())
}
