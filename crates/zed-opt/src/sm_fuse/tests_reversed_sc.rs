//! Coverage tests for Form 2b reversed short-circuit consumers
//! (`Gamma(alive, [false, Lt(idx_next, len)])`), reversed init-alive guards,
//! forwarded Gamma params, and const-only `br0` unwrapping in `sm_fuse`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, NodeKind, ParamSpec, PrimOp, RegionKind, ValueId,
    ZirError, ZirModule, ZirType,
};

use super::extract::extract_consumer;
use super::{SmFuseConfig, fuse_state_machines};

type TestRes = Result<(), ZirError>;

fn sp() -> Span {
    Span::synthetic()
}
fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn fa() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

struct ReversedScBuilt {
    module: ZirModule,
    interner: Interner,
    xs: ValueId,
    cons_gamma: NodeId,
}

/// Builds a 2-push producer feeding a reversed short-circuit consumer:
/// `while !found && j < xs.len` (lowered as `Gamma(alive, [false, Lt(j+1, len)])`).
fn build_reversed_sc_module(
    init_reversed: bool,
    use_gt_init: bool,
    use_const_br0: bool,
    forward_len_in_gamma: bool,
) -> Result<ReversedScBuilt, ZirError> {
    let mut b = ModuleBuilder::new();
    let mut int = Interner::new();
    let sym = int.intern("rle_rev_sc");
    let (fid, root, ps) = b.begin_function(sym, &[ParamSpec::new(fi())], true, sp())?;
    b.set_entry(fid);
    let n = ps[0];
    let c0 = b
        .emit_const(root, ConstVal::Int(Int::from(0)), fi(), sp())?
        .1;
    let c1 = b
        .emit_const(root, ConstVal::Int(Int::from(1)), fi(), sp())?
        .1;
    let c10 = b
        .emit_const(root, ConstVal::Int(Int::from(10)), fi(), sp())?
        .1;
    let cfalse = b.emit_const(root, ConstVal::Bool(false), fb(), sp())?.1;
    let earr = b.emit_prim(root, PrimOp::ArrayMake, &[], fa(), sp())?.1;
    let init_alive = b.emit_prim(root, PrimOp::Not, &[cfalse], fb(), sp())?.1;

    // Producer: 2 pushes per iter guarded by `0 < n`
    let p_cond = b.emit_prim(root, PrimOp::Lt, &[c0, n], fb(), sp())?.1;
    let (p_br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(p_br0, &[c0, earr])?;
    let (p_br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (p_tb, p_tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fa())],
    )?;
    let a1 = b
        .emit_prim(p_tb, PrimOp::ArrayPush, &[p_tp[1], p_tp[0]], fa(), sp())?
        .1;
    let v2 = b
        .emit_prim(p_tb, PrimOp::Add, &[p_tp[0], c1], fi(), sp())?
        .1;
    let a2 = b
        .emit_prim(p_tb, PrimOp::ArrayPush, &[a1, v2], fa(), sp())?
        .1;
    let ni = b
        .emit_prim(p_tb, PrimOp::Add, &[p_tp[0], c1], fi(), sp())?
        .1;
    let p_cont = b.emit_prim(p_tb, PrimOp::Lt, &[ni, n], fb(), sp())?.1;
    b.set_region_results(p_tb, &[p_cont, ni, a2])?;
    let p_touts = b
        .emit_node(
            p_br1,
            NodeKind::Theta { body: p_tb },
            &[c0, earr],
            &[fi(), fa()],
            sp(),
        )?
        .1;
    b.set_region_results(p_br1, &p_touts)?;
    let p_gouts = b
        .emit_gamma(root, p_cond, &[], &[p_br0, p_br1], &[fi(), fa()], sp())?
        .1;
    let xs = p_gouts[1];

    // Consumer guard: `0 < xs.len && init_alive` (or reversed `init_alive && len > 0`)
    let len = b.emit_prim(root, PrimOp::ArrayLen, &[xs], fi(), sp())?.1;
    let init_lt = if use_gt_init {
        b.emit_prim(root, PrimOp::Gt, &[len, c0], fb(), sp())?.1
    } else {
        b.emit_prim(root, PrimOp::Lt, &[c0, len], fb(), sp())?.1
    };
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let gf = b.emit_const(g0, ConstVal::Bool(false), fb(), sp())?.1;
    b.set_region_results(g0, &[gf])?;
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (guard_pred, g1_res) = if init_reversed {
        (init_alive, init_lt)
    } else {
        (init_lt, init_alive)
    };
    b.set_region_results(g1, &[g1_res])?;
    let c_cond = b
        .emit_gamma(root, guard_pred, &[], &[g0, g1], &[fb()], sp())?
        .1[0];

    // Consumer outer Gamma + Theta with reversed short-circuit `Gamma(alive, [false, Lt(j+1, len)])`
    let (c_br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    if use_const_br0 {
        let z0 = b
            .emit_const(c_br0, ConstVal::Int(Int::from(0)), fi(), sp())?
            .1;
        let z1 = b
            .emit_const(c_br0, ConstVal::Int(Int::from(0)), fi(), sp())?
            .1;
        b.set_region_results(c_br0, &[z0, z1])?;
    } else {
        b.set_region_results(c_br0, &[c0, c0])?;
    }
    let (c_br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (c_tb, c_tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let elem = b
        .emit_prim(c_tb, PrimOp::ArrayGet, &[xs, c_tp[0]], fi(), sp())?
        .1;
    let acc_next = b
        .emit_prim(c_tb, PrimOp::Add, &[c_tp[1], elem], fi(), sp())?
        .1;
    let stop = b.emit_prim(c_tb, PrimOp::Gt, &[elem, c10], fb(), sp())?.1;
    let alive_next = b.emit_prim(c_tb, PrimOp::Not, &[stop], fb(), sp())?.1;
    let j_next = b
        .emit_prim(c_tb, PrimOp::Add, &[c_tp[0], c1], fi(), sp())?
        .1;

    let (sc0, _) = if forward_len_in_gamma {
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?
    } else {
        b.create_region(RegionKind::GammaBranch, &[])?
    };
    let sc_f = b.emit_const(sc0, ConstVal::Bool(false), fb(), sp())?.1;
    b.set_region_results(sc0, &[sc_f])?;
    let (sc1, sc1_ps) = if forward_len_in_gamma {
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?
    } else {
        b.create_region(RegionKind::GammaBranch, &[])?
    };
    let cmp_len = if forward_len_in_gamma { sc1_ps[0] } else { len };
    let sc_lt = b
        .emit_prim(sc1, PrimOp::Lt, &[j_next, cmp_len], fb(), sp())?
        .1;
    b.set_region_results(sc1, &[sc_lt])?;
    let sc_fwd: &[ValueId] = if forward_len_in_gamma { &[len] } else { &[] };
    let c_cont = b
        .emit_gamma(c_tb, alive_next, sc_fwd, &[sc0, sc1], &[fb()], sp())?
        .1[0];
    b.set_region_results(c_tb, &[c_cont, j_next, acc_next])?;
    let c_touts = b
        .emit_node(
            c_br1,
            NodeKind::Theta { body: c_tb },
            &[c0, c0],
            &[fi(), fi()],
            sp(),
        )?
        .1;
    b.set_region_results(c_br1, &c_touts)?;
    let (cons_gamma, c_gouts) =
        b.emit_gamma(root, c_cond, &[], &[c_br0, c_br1], &[fi(), fi()], sp())?;
    b.set_region_results(root, &[c_gouts[1]])?;
    Ok(ReversedScBuilt {
        module: b.finish(),
        interner: int,
        xs,
        cons_gamma,
    })
}

#[test]
fn sm_fuse_form2b_reversed_sc_and_const_br0_variants() -> TestRes {
    for (use_gt, const_br0, fwd_len) in [
        (false, false, false),
        (false, true, true),
        (true, true, false),
    ] {
        let mut built = build_reversed_sc_module(false, use_gt, const_br0, fwd_len)?;
        let res = fuse_state_machines(&mut built.module, &built.interner, &SmFuseConfig::release());
        assert_eq!(
            res.stats.intra_proc_fusions, 1,
            "expected fusion for ({use_gt}, {const_br0}, {fwd_len}), stats={:?}",
            res.stats
        );
        assert_eq!(res.stats.early_exit_short_circuits, 1);
    }

    // Reversed init guard `Gamma(init_alive, [false, Lt(0, len) | Gt(len, 0)])`
    for use_gt in [false, true] {
        let built = build_reversed_sc_module(true, use_gt, true, true)?;
        let cons = extract_consumer(&built.module, built.cons_gamma, built.xs)
            .ok_or(ZirError::EmptyGraph)?;
        assert!(
            cons.early_exit
                .as_ref()
                .is_some_and(|e| e.init_alive.is_some())
        );
    }
    Ok(())
}
