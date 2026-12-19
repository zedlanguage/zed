//! Unit tests (part C) for `const_map_lower`: duplicate-key `MapSet` overwrite,
//! tuple-key dynamic lowering bailout (`MapContains` / `MapGet`), arity guards,
//! missing `notFound` interning on dynamic `MapGet`, and invalid-module error propagation.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeKind, NodeRemapInfo,
    ParamSpec, PrimOp, RegionId, ValueId, ZirRemapOp, ZirType,
};

use crate::const_map_lower::{lower_const_maps, lower_const_maps_validated};

type Res = Result<(), Box<dyn Error>>;
type VRes = Result<ValueId, Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unk() -> EdgeFact {
    EdgeFact::unknown()
}
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}
fn ci(b: &mut ModuleBuilder, reg: RegionId, n: i64) -> VRes {
    Ok(
        b.emit_const(reg, ConstVal::Int(Int::from(n)), f_int(), sp())?
            .1,
    )
}
fn ep(b: &mut ModuleBuilder, reg: RegionId, op: PrimOp, args: &[ValueId], fact: EdgeFact) -> VRes {
    Ok(b.emit_prim(reg, op, args, fact, sp())?.1)
}

#[test]
fn map_set_overwrite_and_tuple_key_dynamic_bailout() -> Res {
    let mut interner = Interner::new();
    let _ = interner.intern("notFound");
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b.begin_function(interner.intern("main"), &[p(f_unk())], true, sp())?;
    let p_k = params[0];
    let (c1, c2, c3, c4) = (
        ci(&mut b, body, 1)?,
        ci(&mut b, body, 2)?,
        ci(&mut b, body, 3)?,
        ci(&mut b, body, 4)?,
    );
    let (v10, v20) = (ci(&mut b, body, 10)?, ci(&mut b, body, 20)?);

    // Duplicate-key overwrite in MapSet: {1 => 10}.set(1, 20) -> get(1) == 20, len == 1.
    let m0 = ep(&mut b, body, PrimOp::MapMake, &[c1, v10], f_unk())?;
    let m1 = ep(&mut b, body, PrimOp::MapSet, &[m0, c1, v20], f_unk())?;
    let g1 = ep(&mut b, body, PrimOp::MapGet, &[m1, c1], f_int())?;
    let l1 = ep(&mut b, body, PrimOp::MapLen, &[m1], f_int())?;

    // Dead MapInverse with a NodeRemapInfo entry gets eliminated and pruned from `m.remaps`.
    let m_bi = ep(&mut b, body, PrimOp::MapMake, &[c1, v10, c2, v20], f_unk())?;
    let (inv_nid, m_inv) = b.emit_prim(body, PrimOp::MapInverse, &[m_bi], f_unk(), sp())?;
    let g_inv = ep(&mut b, body, PrimOp::MapGet, &[m_inv, v10], f_int())?;

    // Tuple-key MapMake queried with dynamic key: both MapContains and MapGet bail out.
    let tk1 = ep(&mut b, body, PrimOp::TupleMake, &[c1, c2], f_unk())?;
    let tk2 = ep(&mut b, body, PrimOp::TupleMake, &[c3, c4], f_unk())?;
    let m_tup = ep(
        &mut b,
        body,
        PrimOp::MapMake,
        &[tk1, v10, tk2, v20],
        f_unk(),
    )?;
    let tc = ep(&mut b, body, PrimOp::MapContains, &[m_tup, p_k], f_bool())?;
    let tg = ep(&mut b, body, PrimOp::MapGet, &[m_tup, p_k], f_unk())?;

    let ret = ep(
        &mut b,
        body,
        PrimOp::TupleMake,
        &[g1, l1, g_inv, tc, tg],
        f_unk(),
    )?;
    b.emit_return(body, &[ret], sp())?;
    b.set_region_results(body, &[ret])?;
    let mut m = b.finish();
    m.remaps.push(NodeRemapInfo {
        node: inv_nid,
        op: ZirRemapOp::Inverse,
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    let rep = lower_const_maps(&mut m, &interner)?;
    assert_eq!(rep.const_ops_folded, 3);
    assert_eq!(rep.dynamic_ops_lowered, 0);
    assert!(m.remaps.is_empty());
    // Tuple-key MapContains and MapGet remain unlowered PrimOps.
    let remaining_prims: Vec<PrimOp> = m
        .regions
        .get(body)
        .ok_or("missing body")?
        .nodes
        .iter()
        .filter_map(|&nid| match m.nodes.get(nid)?.kind {
            NodeKind::Prim(op @ (PrimOp::MapContains | PrimOp::MapGet)) => Some(op),
            _ => None,
        })
        .collect();
    assert_eq!(remaining_prims, vec![PrimOp::MapContains, PrimOp::MapGet]);
    Ok(())
}

#[test]
fn wrong_arity_map_ops_missing_not_found_and_invalid_module_err() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b.begin_function(interner.intern("main"), &[p(f_int())], true, sp())?;
    let p_k = params[0];
    let (c1, c2, v10, v20) = (
        ci(&mut b, body, 1)?,
        ci(&mut b, body, 2)?,
        ci(&mut b, body, 10)?,
        ci(&mut b, body, 20)?,
    );
    let m0 = ep(&mut b, body, PrimOp::MapMake, &[c1, v10, c2, v20], f_unk())?;
    // Wrong-arity MapInverse (0 args) and MapSet (2 args) return None from resolver.
    let bad_inv = ep(&mut b, body, PrimOp::MapInverse, &[], f_unk())?;
    let bad_set = ep(&mut b, body, PrimOp::MapSet, &[m0, c1], f_unk())?;
    let l_inv = ep(&mut b, body, PrimOp::MapLen, &[bad_inv], f_int())?;
    let l_set = ep(&mut b, body, PrimOp::MapLen, &[bad_set], f_int())?;
    // Dynamic MapGet with can_miss=true but "notFound" NOT interned bails out cleanly.
    let g_nf = ep(&mut b, body, PrimOp::MapGet, &[m0, p_k], f_unk())?;
    let ret = ep(
        &mut b,
        body,
        PrimOp::TupleMake,
        &[l_inv, l_set, g_nf],
        f_unk(),
    )?;
    b.emit_return(body, &[ret], sp())?;
    b.set_region_results(body, &[ret])?;
    let mut m = b.finish();

    let rep = lower_const_maps_validated(&mut m, &interner);
    assert!(!rep.changed());

    // Invalid module triggers Err from lower_const_maps validation.
    m.regions
        .get_mut(body)
        .ok_or("missing body")?
        .results
        .push(ValueId(99_999));
    assert!(lower_const_maps(&mut m, &interner).is_err());
    Ok(())
}
