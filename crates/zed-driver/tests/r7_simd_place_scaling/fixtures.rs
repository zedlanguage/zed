//! Shared ZIR, RPC-graph, and DAG-execution fixture builders for
//! `r7_simd_place_scaling`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::rpc_cut::{AuthorityPin, RpcEdge, RpcGraph, RpcNodeId};
use zed_rt::dag_exec::DagExecPlan;
use zed_span::Span;
use zed_zir::{
    ConstVal, CostHint, DdgEdgeRank, EdgeFact, ModuleBuilder, ParBoolOp, ParamSpec, PrimOp,
    RegionKind, ValueDdgRank, VersionRank, ZirError, ZirModule, ZirType,
};

pub(super) fn build_ddg_placement_module(n: usize) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("place_scale"),
        &[ParamSpec {
            name: None,
            fact: EdgeFact::typed(ZirType::Int).with_cost(CostHint::Constant(5)),
        }],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let mut vals = Vec::with_capacity(n + 1);
    vals.push(ps[0]);
    for i in 0..n {
        let (_, v) = b.emit_const(
            body,
            ConstVal::Int(Int::from(i as i64)),
            EdgeFact::typed(ZirType::Int).with_cost(CostHint::Bounded {
                work: 60,
                alloc_bytes: 256,
            }),
            sp,
        )?;
        vals.push(v);
    }
    b.set_region_results(body, &[vals[n]])?;
    let mut m = b.finish();
    m.ddg_ranks.push(ValueDdgRank::new(
        vals[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    for i in 1..=n {
        let layer = ((i - 1) / 4 + 1) as u64;
        let lane = ((i - 1) % 4) as u64;
        let pred = i.saturating_sub(4);
        m.ddg_ranks.push(ValueDdgRank::new(
            vals[i],
            Some(vals[pred]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(layer, lane),
        ));
    }
    Ok(m)
}

pub(super) fn build_rpc_chain_graph(n: usize) -> RpcGraph {
    let mut g = RpcGraph::new();
    for i in 0..n {
        let pin = if i == 0 {
            AuthorityPin::ClientOnly
        } else if i + 1 == n {
            AuthorityPin::ServerOnly
        } else {
            AuthorityPin::Flexible
        };
        let _ = g.add_node(format!("n{i}"), pin, false, false);
    }
    for i in 0..n.saturating_sub(1) {
        g.add_edge(RpcEdge {
            src: RpcNodeId(i as u32),
            dst: RpcNodeId((i + 1) as u32),
            keypath: format!("k{i}"),
            schema_tag: format!("s{i}"),
            wire_cost: if i == n / 2 { 8 } else { 64 },
            grammar_serializable: true,
            secret_payload: false,
        });
    }
    g
}

pub(super) fn build_par_fork_sites_module(sites: usize) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("pf_scale"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let mut last = ps[0];
    for i in 0..sites {
        let (b0, p0) = b.create_region(
            RegionKind::ParBoolBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        let k0 = b
            .emit_const(
                b0,
                ConstVal::Int(Int::from(i as i64)),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1;
        let g0 = b
            .emit_prim(
                b0,
                PrimOp::Gt,
                &[p0[0], k0],
                EdgeFact::typed(ZirType::Bool).with_cost(CostHint::LinearLog),
                sp,
            )?
            .1;
        b.set_region_results(b0, &[g0])?;
        let (b1, p1) = b.create_region(
            RegionKind::ParBoolBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        let k1 = b
            .emit_const(
                b1,
                ConstVal::Int(Int::from((i as i64) + 10)),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1;
        let g1 = b
            .emit_prim(
                b1,
                PrimOp::Lt,
                &[p1[0], k1],
                EdgeFact::typed(ZirType::Bool).with_cost(CostHint::LinearLog),
                sp,
            )?
            .1;
        b.set_region_results(b1, &[g1])?;
        let (_, out) = b.emit_par_bool(
            body,
            ParBoolOp::And,
            false,
            &[ps[0]],
            &[b0, b1],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        last = out;
    }
    b.set_region_results(body, &[last])?;
    Ok(b.finish())
}

pub(super) fn build_dag_exec_plan(n: usize) -> Result<DagExecPlan, Box<dyn Error>> {
    let ranks: Vec<u64> = (0..n).map(|i| ((n - i) as u64) * 10).collect();
    let mut edges = Vec::with_capacity(n * 2);
    for i in 4..n {
        edges.push(((i - 4) as u32, i as u32));
        if (i % 4) > 0 {
            edges.push(((i - 5) as u32, i as u32));
        }
    }
    Ok(DagExecPlan::from_slices(n, &ranks, &edges, &[n - 1])?)
}
