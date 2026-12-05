//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `where` refinements and compile-time introspection (`design/04-02 §1.2`,
//! `design/04-06 §8`):
//! 1. Transparent + opaque `where` refinement normalization & subtyping (`<= 9.0x`, `MustAllocate`).
//! 2. `T::shape` + iterative `ZirView::reachable` + lazy `ZirView::uses` (`<= 9.0x`, `MustAllocate`).
//! 3. Steady-state `ZirView::{kind, operands, address, value_type}` & `OpaqueAtomId` equality (`<= 9.0x`, `ExpectZero` `0 -> 0 B`).
//! 4. Quadratic work negative control AND `ExpectZero` allocation negative control.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::{
    EvalStage, ImplicationStore, InterfaceContract, InterfaceFieldContract, IntrospectMeta,
    IntrospectShape, OpaqueAtomId, RefinedType, WhereBinOp, WhereExpr, ZirView,
    check_refined_subtype, normalize_where_refinement, read_type_shape,
    validate_interface_defaults,
};
use zed_hash::{Digest, Hasher};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_types::TypeArena;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, Region, RegionId, RegionKind,
    ValueDef, ValueId, ValueOrigin, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn digest_u64(domain: &str, v: u64) -> Digest {
    let mut h = Hasher::with_domain(domain);
    h.write_u64(v);
    h.finish()
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

fn build_diamond_zir_module(n: usize) -> (ZirModule, RegionId, Vec<NodeId>, Vec<ValueId>) {
    let mut m = ZirModule::new();
    let reg = RegionId(0);
    let _ = m.regions.try_push(Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let _ = m.consts.try_push(ConstVal::Int(Int::from(1i64)));
    let mut nodes = Vec::with_capacity(n + 1);
    let mut vals = Vec::with_capacity(n + 1);

    let seed_nid = NodeId(0);
    let seed_vid = ValueId(0);
    let _ = m.values.try_push(ValueDef {
        region: reg,
        origin: ValueOrigin::NodeOutput {
            node: seed_nid,
            index: 0,
        },
        name: None,
    });
    m.edge_facts.push(EdgeFact::typed(ZirType::Int));
    m.value_pool.push(seed_vid);
    let _ = m.nodes.try_push(Node {
        region: reg,
        kind: NodeKind::Const(zed_zir::ConstId(0)),
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::new(0, 1),
    });
    m.node_spans.push(Span::synthetic());
    if let Some(r) = m.regions.get_mut(reg) {
        r.nodes.push(seed_nid);
    }
    nodes.push(seed_nid);
    vals.push(seed_vid);

    for i in 0..n {
        let prev = vals[i];
        let in_start = m.value_pool.len() as u32;
        m.value_pool.push(prev);
        m.value_pool.push(seed_vid);
        let nid = NodeId(m.nodes.len() as u32);
        let vid = ValueId(m.values.len() as u32);
        let _ = m.values.try_push(ValueDef {
            region: reg,
            origin: ValueOrigin::NodeOutput {
                node: nid,
                index: 0,
            },
            name: None,
        });
        m.edge_facts.push(EdgeFact::typed(ZirType::Int));
        let out_start = m.value_pool.len() as u32;
        m.value_pool.push(vid);
        let _ = m.nodes.try_push(Node {
            region: reg,
            kind: NodeKind::Prim(PrimOp::Add),
            inputs: IdSpan::new(in_start, 2),
            outputs: IdSpan::new(out_start, 1),
        });
        m.node_spans.push(Span::synthetic());
        if let Some(r) = m.regions.get_mut(reg) {
            r.nodes.push(nid);
        }
        nodes.push(nid);
        vals.push(vid);
    }
    if let Some(&last) = vals.last()
        && let Some(r) = m.regions.get_mut(reg)
    {
        r.results.push(last);
    }
    (m, reg, nodes, vals)
}

#[test]
fn r6_where_refine_and_introspect_pmu_scaling() -> TestRes {
    // 1. Transparent + opaque `where` refinement normalization & subtyping (256 -> 2,048).
    let where_rep = check_scaling(
        "r6_where_refine_normalize_and_subtype_256_to_2048",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let x = interner.intern("x");
            let fn_sym = interner.intern("check_fn");
            let mut preds = Vec::with_capacity(n);
            for i in 0..n {
                let lo = i as i64;
                let hi = lo + 10;
                let trans = WhereExpr::Binary(
                    WhereBinOp::And,
                    Box::new(WhereExpr::Binary(
                        WhereBinOp::Ge,
                        Box::new(WhereExpr::Var(x)),
                        Box::new(WhereExpr::IntLit(Int::from(lo))),
                    )),
                    Box::new(WhereExpr::Binary(
                        WhereBinOp::Lt,
                        Box::new(WhereExpr::Var(x)),
                        Box::new(WhereExpr::IntLit(Int::from(hi))),
                    )),
                );
                let opq = WhereExpr::Call {
                    callee_name: fn_sym,
                    callee_digest: digest_u64("bench.opaque", i as u64),
                    args: vec![WhereExpr::Var(x)],
                };
                preds.push((trans, opq));
            }
            (interner, x, preds)
        },
        |(interner, x, preds)| {
            let mut arena = TypeArena::new();
            let int_ty = arena.int_ty;
            let store = ImplicationStore::new();
            let span = Span::synthetic();
            let mut ok_count = 0usize;
            for (trans, opq) in preds {
                if let Ok(r_t) =
                    normalize_where_refinement(&mut arena, interner, int_ty, *x, trans, span)
                    && let Ok(r_o) =
                        normalize_where_refinement(&mut arena, interner, r_t.base, *x, opq, span)
                    && check_refined_subtype(&arena, interner, &store, &r_o, &r_t, span).is_ok()
                {
                    ok_count += 1;
                }
            }
            black_box((arena, ok_count))
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        where_rep.name,
        where_rep.metric,
        where_rep.work_ratio,
        where_rep.work_small,
        where_rep.work_large,
        where_rep.bytes_ratio,
        where_rep.bytes_small,
        where_rep.bytes_large
    );
    assert_linear(&where_rep, BytesExpectation::MustAllocate)?;

    // 2. `T::shape` + `ZirView::reachable` + lazy `ZirView::uses` (256 -> 2,048), zero clone noise via `check_scaling_fresh`.
    let zir_rep = check_scaling_fresh(
        "r6_introspect_shape_and_zir_view_reachable_uses_256_to_2048",
        256,
        3,
        |n| {
            let mut arena = TypeArena::new();
            let interner = Interner::new();
            let mut tys = Vec::with_capacity(n);
            for i in 0..n {
                let lo = i as i64;
                tys.push(arena.int_interval(zed_domains::Interval::from_i64(lo, lo + 5)));
            }
            let (module, reg, _nodes, vals) = build_diamond_zir_module(n);
            let seed_val = vals[0];
            (arena, interner, tys, module, reg, seed_val)
        },
        |(mut arena, interner, tys, module, reg, seed_val)| {
            let meta = IntrospectMeta::default();
            let mut acc = 0usize;
            for &ty in &tys {
                let sh = read_type_shape(&mut arena, &interner, ty, &meta, None);
                if matches!(sh, IntrospectShape::Scalar { .. }) {
                    acc += 1;
                }
            }
            let mut view = ZirView::build(&module, &interner, Vec::new());
            let order = view.reachable(reg);
            let u_len = view.uses(reg, seed_val).len();
            black_box((acc, order.len(), u_len))
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        zir_rep.name,
        zir_rep.metric,
        zir_rep.work_ratio,
        zir_rep.work_small,
        zir_rep.work_large,
        zir_rep.bytes_ratio,
        zir_rep.bytes_small,
        zir_rep.bytes_large
    );
    assert_linear(&zir_rep, BytesExpectation::MustAllocate)?;

    // 3. Steady-state `ZirView::{kind, operands, address, value_type}` & `OpaqueAtomId` eq (`ExpectZero` `0 -> 0 B`, 1,024 -> 8,192).
    let span = Span::synthetic();
    let interner_steady = Interner::new();
    let (m_small, _r_s, nodes_s, vals_s) = build_diamond_zir_module(1_024);
    let (m_large, _r_l, nodes_l, vals_l) = build_diamond_zir_module(8_192);
    let view_s = ZirView::build(&m_small, &interner_steady, Vec::new());
    let view_l = ZirView::build(&m_large, &interner_steady, Vec::new());
    let atoms_s_a: Vec<OpaqueAtomId> = (0..1_024)
        .map(|i| OpaqueAtomId(digest_u64("steady.a", i as u64)))
        .collect();
    let atoms_s_b = atoms_s_a.clone();
    let atoms_l_a: Vec<OpaqueAtomId> = (0..8_192)
        .map(|i| OpaqueAtomId(digest_u64("steady.a", i as u64)))
        .collect();
    let atoms_l_b = atoms_l_a.clone();
    let zero_rep = check_scaling(
        "r6_introspect_steady_state_zero_alloc_1024_to_8192",
        1_024,
        3,
        |n| n == 1_024,
        |&is_small| {
            let (view, nodes, vals, aa, ab) = if is_small {
                (&view_s, &nodes_s, &vals_s, &atoms_s_a, &atoms_s_b)
            } else {
                (&view_l, &nodes_l, &vals_l, &atoms_l_a, &atoms_l_b)
            };
            let mut acc = 0usize;
            for idx in 0..aa.len() {
                let nid = nodes[idx];
                let vid = vals[idx];
                if view.kind(nid).is_some() {
                    acc = acc.wrapping_add(1);
                }
                if let Some(ops) = view.operands(nid) {
                    acc = acc.wrapping_add(ops.len());
                }
                if let Ok(hex) = view.address(nid, EvalStage::CompileTime, span) {
                    acc = acc.wrapping_add(hex.len());
                }
                if view.value_type(vid).is_some() {
                    acc = acc.wrapping_add(1);
                }
                if aa[idx] == ab[idx] {
                    acc = acc.wrapping_add(1);
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        zero_rep.name,
        zero_rep.metric,
        zero_rep.work_ratio,
        zero_rep.work_small,
        zero_rep.work_large,
        zero_rep.bytes_ratio,
        zero_rep.bytes_small,
        zero_rep.bytes_large
    );
    assert_linear(&zero_rep, BytesExpectation::ExpectZero)?;

    // 3b. `validate_interface_defaults` O(F) scaling over 256 -> 2,048 predicated interface fields.
    let iface_rep = check_scaling(
        "r6_interface_validate_defaults_256_to_2048",
        256,
        3,
        |n| {
            let arena = TypeArena::new();
            let int_ty = arena.int_ty;
            let mut interner = Interner::new();
            let span = Span::synthetic();
            let syms: Vec<_> = (0..n)
                .map(|k| interner.intern(&format!("fld_{k}")))
                .collect();
            let fields: Vec<InterfaceFieldContract> = syms
                .iter()
                .enumerate()
                .map(|(k, &sym)| InterfaceFieldContract {
                    name: sym,
                    ty: RefinedType::unrefined(int_ty),
                    required_facets: Vec::new(),
                    default_ty: None,
                    default_facets: Vec::new(),
                    field_pred: Some(if k == 0 {
                        WhereExpr::Binary(
                            WhereBinOp::Ge,
                            Box::new(WhereExpr::Var(sym)),
                            Box::new(WhereExpr::IntLit(Int::zero())),
                        )
                    } else {
                        WhereExpr::Binary(
                            WhereBinOp::Ge,
                            Box::new(WhereExpr::Var(sym)),
                            Box::new(WhereExpr::Var(syms[k - 1])),
                        )
                    }),
                    is_erased: false,
                    span,
                })
                .collect();
            let contract = InterfaceContract {
                name: interner.intern("ScaledIface"),
                fields,
                invariants: Vec::new(),
                span,
            };
            (arena, interner, ImplicationStore::new(), contract)
        },
        |(arena, interner, store, contract)| {
            black_box(validate_interface_defaults(arena, interner, store, contract).is_ok())
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        iface_rep.name,
        iface_rep.metric,
        iface_rep.work_ratio,
        iface_rep.work_small,
        iface_rep.work_large,
        iface_rep.bytes_ratio,
        iface_rep.bytes_small,
        iface_rep.bytes_large
    );
    assert_linear(&iface_rep, BytesExpectation::MustAllocate)?;

    // 4a. Negative control: quadratic O(N^2) loop MUST be rejected by `check_scaling`.
    let quad_res = check_scaling(
        "r6_where_refine_neg_control_quadratic",
        128,
        2,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    sum = sum.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(sum)
        },
    );
    match quad_res {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[scaling] quadratic negative control rejected at {ratio:.2}x");
        }
        Ok(rep) => {
            return Err(format!(
                "quadratic negative control unexpectedly passed at {:.2}x",
                rep.work_ratio
            )
            .into());
        }
        Err(other) => return Err(other.into()),
    }

    // 4b. Negative control: allocating inside an `ExpectZero` check MUST be rejected.
    let alloc_rep = check_scaling(
        "r6_where_refine_neg_control_expect_zero_alloc",
        128,
        2,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v)
        },
    )?;
    if alloc_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok() {
        return Err("ExpectZero negative control unexpectedly passed with allocations".into());
    }
    Ok(())
}
