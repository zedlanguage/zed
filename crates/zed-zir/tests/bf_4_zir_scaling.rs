#![forbid(unsafe_code)]
//! Strict `O(n log n)` hardware-PMU `1x -> 8x` scaling benchmarks for `S4-22`
//! (`keypath_lineage` batch `FactAddr` resolution and `contify` wide-union
//! deduplication, with quadratic negative controls).

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::contify::join_zir_types;
use zed_zir::keypath_lineage::value_fact_addrs;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, KeyPath, KeyStep, LineageTransform, ModuleBuilder,
    OriginDescriptor, ParamSpec, PrimOp, RegionKind, ValueId, ValueKeyPath, ZirModule, ZirType,
    contify_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct LineageBatchFixture {
    module: ZirModule,
    interner: Interner,
    query_values: Vec<ValueId>,
}

fn build_lineage_batch_fixture(n: usize) -> LineageBatchFixture {
    let mut interner = Interner::new();
    let f_name = interner.intern("lineage_chain");
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let mut query_values = Vec::with_capacity(n);
    if let Ok((_, rid, ps)) = b.begin_function(f_name, &[ParamSpec::new(int_f.clone())], true, syn)
        && let Ok((_, c1)) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), syn)
    {
        let mut cur = ps[0];
        for _ in 0..n {
            if let Ok((_, next)) = b.emit_prim(rid, PrimOp::Add, &[cur, c1], int_f.clone(), syn) {
                query_values.push(next);
                cur = next;
            }
        }
        let _ = b.set_region_results(rid, &[cur]);
    }
    let mut module = b.finish();
    for (idx, &vid) in query_values.iter().enumerate() {
        let src = if idx == 0 {
            ValueId(0)
        } else {
            query_values[idx - 1]
        };
        module.keypaths.push(ValueKeyPath::derived(
            vid,
            src,
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::Rank(u64::try_from(idx).unwrap_or(0))]),
            OriginDescriptor::with_span(syn),
        ));
    }
    // Reverse query order to stress worst-case linear keypath scans.
    query_values.reverse();
    LineageBatchFixture {
        module,
        interner,
        query_values,
    }
}

struct WideUnionFixture {
    lhs: ZirType,
    rhs: ZirType,
    expected_len: usize,
}

fn build_wide_union_fixture(k: usize) -> WideUnionFixture {
    let mut interner = Interner::new();
    let half = k / 2;
    let total = k + half;
    let mut syms = Vec::with_capacity(total);
    for i in 0..total {
        syms.push(interner.intern(&format!("t_{i}")));
    }
    let lhs_items: Vec<ZirType> = syms[..k]
        .iter()
        .map(|&s| ZirType::Tuple(vec![ZirType::Atom(Some(s)), ZirType::Int]))
        .collect();
    let rhs_items: Vec<ZirType> = syms[half..]
        .iter()
        .map(|&s| ZirType::Tuple(vec![ZirType::Atom(Some(s)), ZirType::Int]))
        .collect();
    WideUnionFixture {
        lhs: ZirType::Union(lhs_items),
        rhs: ZirType::Union(rhs_items),
        expected_len: total,
    }
}

struct ContifyWideUnionModuleFixture {
    module: ZirModule,
    expected_union_len: usize,
}

fn build_contify_join_wide_union_module(k: usize) -> ContifyWideUnionModuleFixture {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut members = Vec::with_capacity(k);
    for i in 0..k {
        let s = interner.intern(&format!("u_{i}"));
        members.push(ZirType::Tuple(vec![ZirType::Atom(Some(s)), ZirType::Int]));
    }
    let wide_f = EdgeFact::typed(ZirType::Union(members));
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![wide_f.ty.clone()],
        results: vec![wide_f.ty.clone()],
    });

    let mut b = ModuleBuilder::new();
    if let Ok((_, r0, p0)) = b.begin_function(
        interner.intern("wide_union_contify"),
        &[ParamSpec::new(int_f), ParamSpec::new(wide_f.clone())],
        true,
        syn,
    ) && let Ok((r_lam, p_lam)) =
        b.create_region(RegionKind::Lambda, &[ParamSpec::new(wide_f.clone())])
    {
        let _ = b.set_region_results(r_lam, &[p_lam[0]]);
        if let Ok((_, lam)) = b.emit_lambda(r0, r_lam, 1, 1, &[], fn_f, syn)
            && let Ok((r_g0, _)) = b.create_region(RegionKind::GammaBranch, &[])
            && let Ok((r_g1, _)) = b.create_region(RegionKind::GammaBranch, &[])
            && let Ok((r_g2, _)) = b.create_region(RegionKind::GammaBranch, &[])
        {
            if let Ok((_, c0)) = b.emit_apply(
                r_g0,
                ApplyTarget::Indirect,
                &[lam, p0[1]],
                std::slice::from_ref(&wide_f),
                syn,
            ) {
                let _ = b.set_region_results(r_g0, &[c0[0]]);
            }
            if let Ok((_, c1)) = b.emit_apply(
                r_g1,
                ApplyTarget::Indirect,
                &[lam, p0[1]],
                std::slice::from_ref(&wide_f),
                syn,
            ) {
                let _ = b.set_region_results(r_g1, &[c1[0]]);
            }
            // Direct exit branch ensures `has_direct_exit == true` -> `need_sentinels == true`
            // -> `widen_with_sentinel` -> `join_zir_types(&ZirType::Unit, &wide_f.ty)`!
            let _ = b.set_region_results(r_g2, &[p0[1]]);
            if let Ok((_, g_out)) = b.emit_gamma(
                r0,
                p0[0],
                &[],
                &[r_g0, r_g1, r_g2],
                std::slice::from_ref(&wide_f),
                syn,
            ) {
                let _ = b.set_region_results(r0, &[g_out[0]]);
            }
        }
    }
    ContifyWideUnionModuleFixture {
        module: b.finish(),
        expected_union_len: k + 1,
    }
}

fn assert_linear_scaling(rep: &ScalingReport) -> TestRes {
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
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

#[test]
fn s4_22_value_fact_index_batch_lookup_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "s4_22_value_fact_addrs_256_to_2048",
        256,
        3,
        build_lineage_batch_fixture,
        |fx| {
            let res = value_fact_addrs(&fx.module, &fx.query_values, &fx.interner);
            assert!(res.as_ref().is_ok_and(|v| v.len() == fx.query_values.len()));
            black_box(res)
        },
    )?;
    assert_linear_scaling(&rep)
}

#[test]
fn s4_22_contify_wide_union_join_scales_linearly_1x_to_8x() -> TestRes {
    let rep_join = check_scaling(
        "s4_22_join_zir_types_wide_union_512_to_4096",
        512,
        3,
        build_wide_union_fixture,
        |fx| {
            let joined = join_zir_types(&fx.lhs, &fx.rhs);
            assert!(matches!(
                &joined,
                ZirType::Union(items) if items.len() == fx.expected_len
            ));
            black_box(joined)
        },
    )?;
    assert_linear_scaling(&rep_join)?;

    let rep_mod = check_scaling(
        "s4_22_contify_module_wide_union_256_to_2048",
        256,
        3,
        build_contify_join_wide_union_module,
        |fx| {
            let res = contify_module(&fx.module);
            assert!(res.as_ref().is_ok_and(|(m, st)| {
                st.lambdas_contified == 1
                    && m.edge_facts.iter().any(|ef| {
                        matches!(&ef.ty, ZirType::Union(items) if items.len() == fx.expected_union_len)
                    })
            }));
            black_box(res)
        },
    )?;
    assert_linear_scaling(&rep_mod)
}

#[test]
fn s4_22_scaling_negative_control_rejects_quadratic_dedup() -> TestRes {
    let res = check_scaling(
        "s4_22_negative_control_quadratic_vec_contains",
        256,
        2,
        |k| (0..k).collect::<Vec<usize>>(),
        |items| {
            let mut out = Vec::with_capacity(items.len());
            for &x in items {
                if !out.contains(&x) {
                    out.push(x);
                }
            }
            black_box(out)
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic dedup negative control must fail WorkLimitExceeded, got {res:?}"
    );
    Ok(())
}
