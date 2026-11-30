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
    AliasClass, ApplyTarget, ConstVal, CostHint, DomainSummary, EdgeFact, IntInterval,
    ModuleBuilder, ParamSpec, PrimOp, Purity, RegionKind, ZirError, ZirModule, ZirType,
    alpha_hash_module, decode_binary, decode_text, encode_binary, encode_text, plan_module_rc,
    validate_module, verify_rc_balance,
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

    let rep_rc_chain = check_scaling(
        "zir_rc_plan_straight_line_chain",
        500,
        3,
        build_rc_reuse_chain,
        |module| {
            let res = plan_module_rc(module);
            assert!(res.is_ok());
            if let Ok(plan) = res {
                assert!(verify_rc_balance(module, &plan).is_ok());
                black_box(plan.op_counts());
            }
        },
    )?;
    assert_preferred(&rep_rc_chain);

    let rep_rc_gamma = check_scaling(
        "zir_rc_plan_wide_gamma_dag",
        400,
        3,
        build_rc_wide_gamma_dag,
        |module| {
            let res = plan_module_rc(module);
            assert!(res.is_ok());
            if let Ok(plan) = res {
                assert!(verify_rc_balance(module, &plan).is_ok());
                black_box(plan.op_counts());
            }
        },
    )?;
    assert_preferred(&rep_rc_gamma);

    let rep_rc_calls = check_scaling(
        "zir_rc_plan_apply_call_graph",
        400,
        3,
        build_rc_apply_call_graph,
        |module| {
            let res = plan_module_rc(module);
            assert!(res.is_ok());
            if let Ok(plan) = res {
                assert!(verify_rc_balance(module, &plan).is_ok());
                black_box(plan.op_counts());
            }
        },
    )?;
    assert_preferred(&rep_rc_calls);

    let rep_coll = check_scaling(
        "zir_collections_rc_hash_and_codecs",
        250,
        3,
        build_collections_pipeline,
        |(module, interner)| {
            assert!(validate_module(module).is_ok());
            let plan_res = plan_module_rc(module);
            assert!(plan_res.is_ok());
            if let Ok(plan) = plan_res {
                assert!(verify_rc_balance(module, &plan).is_ok());
                black_box(plan.op_counts());
            }
            let hash_res = alpha_hash_module(module, interner);
            assert!(hash_res.is_ok());
            if let Ok(h) = hash_res {
                black_box(h);
            }
            let bin_res = encode_binary(module, interner);
            assert!(bin_res.is_ok());
            if let Ok(bin) = bin_res {
                let mut i2 = Interner::new();
                assert!(decode_binary(&bin, &mut i2).is_ok());
            }
            let txt_res = encode_text(module, interner);
            assert!(txt_res.is_ok());
            if let Ok(txt) = txt_res {
                let mut i3 = Interner::new();
                assert!(decode_text(&txt, &mut i3).is_ok());
            }
        },
    )?;
    assert_preferred(&rep_coll);
    Ok(())
}

fn build_rc_reuse_chain_res(n: usize) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let f_main = interner.intern("rc_chain");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let pair_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Str]));

    let mut b = ModuleBuilder::new();
    let (fid, r0, params) =
        b.begin_function(f_main, &[ParamSpec::new(pair_f.clone())], true, syn)?;
    b.set_entry(fid);

    let mut cur = params[0];
    for _ in 0..n {
        let (_, a) = b.emit_prim(r0, PrimOp::TupleGet(0), &[cur], str_f.clone(), syn)?;
        let (_, c) = b.emit_prim(r0, PrimOp::TupleGet(1), &[cur], str_f.clone(), syn)?;
        let (_, next) = b.emit_prim(r0, PrimOp::TupleMake, &[c, a], pair_f.clone(), syn)?;
        cur = next;
    }
    b.set_region_results(r0, &[cur])?;
    Ok(b.finish())
}

fn build_rc_reuse_chain(n: usize) -> ZirModule {
    let res = build_rc_reuse_chain_res(n);
    assert!(res.is_ok());
    res.unwrap_or_else(|_| ZirModule::new())
}

fn build_rc_wide_gamma_dag_res(n: usize) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let f_main = interner.intern("rc_gamma");
    let syn = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);

    let mut b = ModuleBuilder::new();
    let (fid, r0, params) = b.begin_function(
        f_main,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(str_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let mut acc = params[1];
    for step in 0..n {
        let (br0, bp0) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f.clone())])?;
        b.set_region_results(br0, &[bp0[0]])?;

        let (br1, _bp1) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f.clone())])?;
        let (_, alt) = b.emit_const(br1, ConstVal::Str(format!("s{step}")), str_f.clone(), syn)?;
        b.set_region_results(br1, &[alt])?;

        let (_, gam) = b.emit_gamma(
            r0,
            params[0],
            &[acc],
            &[br0, br1],
            std::slice::from_ref(&str_f),
            syn,
        )?;
        acc = gam[0];
    }
    b.set_region_results(r0, &[acc])?;
    Ok(b.finish())
}

fn build_rc_wide_gamma_dag(n: usize) -> ZirModule {
    let res = build_rc_wide_gamma_dag_res(n);
    assert!(res.is_ok());
    res.unwrap_or_else(|_| ZirModule::new())
}

fn build_rc_apply_call_graph_res(n: usize) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let mut b = ModuleBuilder::new();
    let leaf_name = interner.intern("leaf");
    let (mut prev_fid, r_leaf, p_leaf) = b.begin_function(
        leaf_name,
        &[ParamSpec::new(str_f.clone()), ParamSpec::new(str_f.clone())],
        false,
        syn,
    )?;
    let (_, _cmp) = b.emit_prim(
        r_leaf,
        PrimOp::Eq,
        &[p_leaf[1], p_leaf[1]],
        bool_f.clone(),
        syn,
    )?;
    b.set_region_results(r_leaf, &[p_leaf[0]])?;

    for idx in 1..n {
        let fname = interner.intern(&format!("fn_{idx}"));
        let (fid, rid, ps) = b.begin_function(
            fname,
            &[ParamSpec::new(str_f.clone()), ParamSpec::new(str_f.clone())],
            idx + 1 == n,
            syn,
        )?;
        let (_, call_out) = b.emit_apply(
            rid,
            ApplyTarget::Direct(prev_fid),
            &[ps[0], ps[1]],
            std::slice::from_ref(&str_f),
            syn,
        )?;
        b.set_region_results(rid, &[call_out[0]])?;
        prev_fid = fid;
    }
    b.set_entry(prev_fid);
    Ok(b.finish())
}

fn build_rc_apply_call_graph(n: usize) -> ZirModule {
    let res = build_rc_apply_call_graph_res(n);
    assert!(res.is_ok());
    res.unwrap_or_else(|_| ZirModule::new())
}

fn build_collections_pipeline_res(n: usize) -> Result<(ZirModule, Interner), ZirError> {
    let mut interner = Interner::new();
    let f_main = interner.intern("coll_pipe");
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_map = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let f_set = EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)));
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let f_rng = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(f_main, &[], true, sp)?;
    b.set_entry(fid);
    let (_, mut m) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map.clone(), sp)?;
    let (_, mut s) = b.emit_prim(rid, PrimOp::SetMake, &[], f_set.clone(), sp)?;
    let (_, mut a) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr.clone(), sp)?;
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), f_int.clone(), sp)?;
    let (_, mut r) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: true },
        &[c0, c0],
        f_rng.clone(),
        sp,
    )?;
    for step in 0..n {
        let (_, k) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(step as i64)),
            f_int.clone(),
            sp,
        )?;
        let (_, m_next) = b.emit_prim(rid, PrimOp::MapSet, &[m, k, k], f_map.clone(), sp)?;
        let (_, s_next) = b.emit_prim(rid, PrimOp::SetInsert, &[s, k], f_set.clone(), sp)?;
        let (_, a_next) = b.emit_prim(rid, PrimOp::ArrayPush, &[a, k], f_arr.clone(), sp)?;
        let (_, r_next) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: true },
            &[c0, k],
            f_rng.clone(),
            sp,
        )?;
        let (_, _) = b.emit_prim(rid, PrimOp::RangeLen, &[r], f_int.clone(), sp)?;
        m = m_next;
        s = s_next;
        a = a_next;
        r = r_next;
    }
    let (_, ml) = b.emit_prim(rid, PrimOp::MapLen, &[m], f_int.clone(), sp)?;
    let (_, sl) = b.emit_prim(rid, PrimOp::SetLen, &[s], f_int.clone(), sp)?;
    let (_, al) = b.emit_prim(rid, PrimOp::ArrayLen, &[a], f_int.clone(), sp)?;
    let (_, rl) = b.emit_prim(rid, PrimOp::RangeLen, &[r], f_int.clone(), sp)?;
    let (_, t1) = b.emit_prim(rid, PrimOp::Add, &[ml, sl], f_int.clone(), sp)?;
    let (_, t2) = b.emit_prim(rid, PrimOp::Add, &[al, rl], f_int.clone(), sp)?;
    let (_, out) = b.emit_prim(rid, PrimOp::Add, &[t1, t2], f_int, sp)?;
    b.set_region_results(rid, &[out])?;
    Ok((b.finish(), interner))
}

fn build_collections_pipeline(n: usize) -> (ZirModule, Interner) {
    let res = build_collections_pipeline_res(n);
    assert!(res.is_ok());
    res.unwrap_or_else(|_| (ZirModule::new(), Interner::new()))
}
