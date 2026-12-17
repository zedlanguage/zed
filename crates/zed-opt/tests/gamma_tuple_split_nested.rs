//! Unit, soundness, and adversarial tests for nested `Gamma` tree and high-arity
//! tuple scalarization (`Wave P1`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{
    GammaTupleSplitReport, MAX_GAMMA_TUPLE_SPLIT_ARITY, split_gamma_tuples,
    split_gamma_tuples_validated,
};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, NodeKind, ParamSpec, PrimOp,
    Purity, RegionId, RegionKind, ValueId, ValueRepr, ZirModule, ZirType,
};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn iv(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn count_tuple_ops(m: &ZirModule) -> (usize, usize) {
    let mut makes = 0usize;
    let mut gets = 0usize;
    for (_, n) in m.nodes.iter_enumerated() {
        match n.kind {
            NodeKind::Prim(PrimOp::TupleMake) => makes += 1,
            NodeKind::Prim(PrimOp::TupleGet(_)) => gets += 1,
            _ => {}
        }
    }
    (makes, gets)
}

/// Builds a right-leaning `depth`-level nested `if / else if / else` `Gamma`
/// chain returning an `arity`-tuple of `Int`s, consumed exclusively by `arity`
/// `TupleGet(0..arity)` projections and summed.
#[expect(
    clippy::too_many_arguments,
    reason = "recursive test builder threads immutable chain parameters"
)]
fn build_level(
    b: &mut ModuleBuilder,
    parent: RegionId,
    cond: ValueId,
    vars: &[ValueId],
    tup_f: &EdgeFact,
    level: usize,
    depth: usize,
    unbounded_leaf: bool,
) -> Result<ValueId, Box<dyn Error>> {
    let arity = vars.len();
    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let mut t_elems = vars.to_vec();
    let slot = level % arity;
    if !(unbounded_leaf && level == depth - 1) {
        let k_fact = iv(level as i64, (level as i64) + 5);
        let (_, k_val) =
            b.emit_const(br_t, ConstVal::Int(Int::from(level as i64)), k_fact, sp())?;
        t_elems[slot] = k_val;
    }
    let (_, mk_t) = b.emit_prim(br_t, PrimOp::TupleMake, &t_elems, tup_f.clone(), sp())?;
    b.set_region_results(br_t, &[mk_t])?;

    let (br_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    if level + 1 < depth {
        let child = build_level(b, br_f, cond, vars, tup_f, level + 1, depth, unbounded_leaf)?;
        b.set_region_results(br_f, &[child])?;
    } else {
        let mut f_elems = vars.to_vec();
        let (_, k_end) = b.emit_const(br_f, ConstVal::Int(Int::from(99)), iv(99, 99), sp())?;
        f_elems[0] = k_end;
        let (_, mk_f) = b.emit_prim(br_f, PrimOp::TupleMake, &f_elems, tup_f.clone(), sp())?;
        b.set_region_results(br_f, &[mk_f])?;
    }
    let (_, gouts) = b.emit_gamma(
        parent,
        cond,
        &[],
        &[br_f, br_t],
        std::slice::from_ref(tup_f),
        sp(),
    )?;
    Ok(gouts[0])
}

fn build_nested_chain(
    depth: usize,
    arity: usize,
    unbounded_leaf: bool,
) -> Result<(ZirModule, ValueId), Box<dyn Error>> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let mut params = Vec::with_capacity(arity + 1);
    params.push(p(EdgeFact::typed(ZirType::Bool)));
    for i in 0..arity {
        if unbounded_leaf && i == arity - 1 {
            params.push(p(EdgeFact::typed(ZirType::Int)));
        } else {
            params.push(p(iv(0, 10)));
        }
    }
    let (fid, root, pv) = b.begin_function(it.intern("nested_chain"), &params, true, sp())?;
    b.set_entry(fid);
    let cond = pv[0];
    let vars = &pv[1..];
    let tup_ty = ZirType::Tuple(vec![ZirType::Int; arity]);
    let tup_f = EdgeFact::typed(tup_ty);

    let tup = build_level(&mut b, root, cond, vars, &tup_f, 0, depth, unbounded_leaf)?;
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut acc = b
        .emit_prim(root, PrimOp::TupleGet(0), &[tup], int_f.clone(), sp())?
        .1;
    for slot in 1..arity {
        let (_, g) = b.emit_prim(
            root,
            PrimOp::TupleGet(u32::try_from(slot)?),
            &[tup],
            int_f.clone(),
            sp(),
        )?;
        acc = b
            .emit_prim(root, PrimOp::Add, &[acc, g], int_f.clone(), sp())?
            .1;
    }
    b.set_region_results(root, &[acc])?;
    Ok((b.finish(), tup))
}

#[test]
fn splits_17_branch_23_var_nested_chain_zero_tuples() -> Res {
    assert_eq!(MAX_GAMMA_TUPLE_SPLIT_ARITY, 64);
    let (mut m, root_tup) = build_nested_chain(17, 23, false)?;
    assert_eq!(count_tuple_ops(&m), (18, 23));

    let rep = split_gamma_tuples(&mut m)?;
    assert_eq!(
        rep,
        GammaTupleSplitReport {
            gammas_split: 17,
            tuple_makes_eliminated: 18,
            tuple_gets_folded: 23,
        }
    );
    assert_eq!(count_tuple_ops(&m), (0, 0));

    // Slot 0 received leaf value 99 on deepest else branch and 0..10 elsewhere -> hull [0, 99].
    let f0 = m.edge_fact(root_tup).ok_or("f0")?;
    assert_eq!(f0.ty, ZirType::Int);
    assert_eq!(f0.value_repr(), ValueRepr::UnboxedScalar);
    let dom = f0.domain.as_ref().ok_or("dom")?;
    let interval = dom.interval.as_ref().ok_or("iv")?;
    assert_eq!(interval.lo.as_ref().and_then(Int::to_i128), Some(0));
    assert_eq!(interval.hi.as_ref().and_then(Int::to_i128), Some(99));

    // Idempotent on second pass.
    assert_eq!(
        split_gamma_tuples(&mut m)?,
        GammaTupleSplitReport::default()
    );
    Ok(())
}

#[test]
fn splits_arity_64_and_rejects_arity_65() -> Res {
    let (mut m64, _) = build_nested_chain(3, 64, false)?;
    let rep = split_gamma_tuples(&mut m64)?;
    assert_eq!(rep.gammas_split, 3);
    assert_eq!(rep.tuple_makes_eliminated, 4);
    assert_eq!(rep.tuple_gets_folded, 64);
    assert_eq!(count_tuple_ops(&m64), (0, 0));

    let (mut m65, _) = build_nested_chain(2, 65, false)?;
    let rep65 = split_gamma_tuples(&mut m65)?;
    assert_eq!(rep65, GammaTupleSplitReport::default());
    assert_eq!(count_tuple_ops(&m65), (3, 65));
    Ok(())
}

#[test]
fn nested_unbounded_leaf_propagates_plain_int_bottom_up() -> Res {
    let (mut m, root_tup) = build_nested_chain(4, 4, true)?;
    let rep = split_gamma_tuples(&mut m)?;
    assert_eq!(rep.gammas_split, 4);
    assert_eq!(count_tuple_ops(&m), (0, 0));
    // Slot 3 (level 3 % 4 == 3) had an unbounded Int leaf; verify root slot 3 is Mixed.
    let g_nid = match m.values.get(root_tup).ok_or("v")?.origin {
        zed_zir::ValueOrigin::NodeOutput { node, .. } => node,
        _ => return Err("origin".into()),
    };
    let outs = m.node_outputs(g_nid).ok_or("outs")?;
    assert_eq!(outs.len(), 4);
    assert_eq!(
        m.edge_fact(outs[3]).ok_or("f3")?.value_repr(),
        ValueRepr::Mixed
    );
    assert_eq!(
        m.edge_fact(outs[0]).ok_or("f0")?.value_repr(),
        ValueRepr::UnboxedScalar
    );
    Ok(())
}

#[test]
fn splits_balanced_binary_gamma_tree_and_chained_inner_split() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [
        p(EdgeFact::typed(ZirType::Bool)),
        p(EdgeFact::typed(ZirType::Bool)),
        p(iv(1, 5)),
        p(iv(10, 20)),
    ];
    let (fid, root, pv) = b.begin_function(it.intern("bal_tree"), &params, true, sp())?;
    b.set_entry(fid);
    let (c1, c2, x, y) = (pv[0], pv[1], pv[2], pv[3]);
    let tt = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let tf = EdgeFact::typed(tt);

    // Build two nested child Gammas, one in `else` and one in `then`.
    let make_child =
        |b: &mut ModuleBuilder, parent: RegionId, k: i64| -> Result<ValueId, Box<dyn Error>> {
            let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, ck) = b.emit_const(b0, ConstVal::Int(Int::from(k)), iv(k, k), sp())?;
            let (_, m0) = b.emit_prim(b0, PrimOp::TupleMake, &[x, ck], tf.clone(), sp())?;
            b.set_region_results(b0, &[m0])?;
            let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, m1) = b.emit_prim(b1, PrimOp::TupleMake, &[y, x], tf.clone(), sp())?;
            b.set_region_results(b1, &[m1])?;
            let (_, go) =
                b.emit_gamma(parent, c2, &[], &[b0, b1], std::slice::from_ref(&tf), sp())?;
            Ok(go[0])
        };

    let (br_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let cf = make_child(&mut b, br_f, 30)?;
    b.set_region_results(br_f, &[cf])?;

    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let ct = make_child(&mut b, br_t, 40)?;
    // Also test an inner split whose TupleGet feeds a TupleMake inside a sibling!
    b.set_region_results(br_t, &[ct])?;

    let (_, go) = b.emit_gamma(
        root,
        c1,
        &[],
        &[br_f, br_t],
        std::slice::from_ref(&tf),
        sp(),
    )?;
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, g0) = b.emit_prim(root, PrimOp::TupleGet(0), &[go[0]], int_f.clone(), sp())?;
    let (_, g1) = b.emit_prim(root, PrimOp::TupleGet(1), &[go[0]], int_f.clone(), sp())?;

    // Second outer Gamma consuming `g0` and `g1` in its TupleMake (tests `resolve_subst`).
    let (s0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, sm0) = b.emit_prim(s0, PrimOp::TupleMake, &[g0, g1], tf.clone(), sp())?;
    b.set_region_results(s0, &[sm0])?;
    let (s1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, sm1) = b.emit_prim(s1, PrimOp::TupleMake, &[g1, g0], tf.clone(), sp())?;
    b.set_region_results(s1, &[sm1])?;
    let (_, go2) = b.emit_gamma(root, c2, &[], &[s0, s1], std::slice::from_ref(&tf), sp())?;
    let (_, h0) = b.emit_prim(root, PrimOp::TupleGet(0), &[go2[0]], int_f.clone(), sp())?;
    let (_, h1) = b.emit_prim(root, PrimOp::TupleGet(1), &[go2[0]], int_f.clone(), sp())?;
    let (_, sum) = b.emit_prim(root, PrimOp::Add, &[h0, h1], int_f, sp())?;
    b.set_region_results(root, &[sum])?;

    let mut m = b.finish();
    let rep = split_gamma_tuples(&mut m)?;
    assert_eq!(rep.gammas_split, 4);
    assert_eq!(rep.tuple_makes_eliminated, 6);
    assert_eq!(rep.tuple_gets_folded, 4);
    assert_eq!(count_tuple_ops(&m), (0, 0));
    Ok(())
}

#[derive(Clone, Copy)]
enum BadChild {
    Impure,
    TwoOuts,
    NonTupleTy,
    MismatchedTys,
    SharedUse,
    ReprConflict,
    CryptoChild,
}

fn build_bad_nested(kind: BadChild) -> Result<ZirModule, Box<dyn Error>> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [
        p(EdgeFact::typed(ZirType::Bool)),
        p(iv(0, 10)),
        p(EdgeFact::typed(ZirType::Str)),
    ];
    let (fid, root, pv) = b.begin_function(it.intern("bad_nested"), &params, true, sp())?;
    b.set_entry(fid);
    if matches!(kind, BadChild::CryptoChild) {
        b.record_cryptosafe(fid);
    }
    let (c, x, s) = (pv[0], pv[1], pv[2]);
    let is_rc = matches!(kind, BadChild::ReprConflict);
    let outer_ty = if is_rc {
        ZirType::Tuple(vec![ZirType::Int, ZirType::Str])
    } else {
        ZirType::Tuple(vec![ZirType::Int, ZirType::Int])
    };
    let outer_f = EdgeFact::typed(outer_ty.clone());

    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let t_elems: [ValueId; 2] = if is_rc { [x, s] } else { [x, x] };
    let (_, mk_t) = b.emit_prim(br_t, PrimOp::TupleMake, &t_elems, outer_f.clone(), sp())?;
    b.set_region_results(br_t, &[mk_t])?;

    let (br_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let child_ty = match kind {
        BadChild::NonTupleTy => ZirType::Int,
        BadChild::MismatchedTys => ZirType::Tuple(vec![ZirType::Int, ZirType::Str]),
        _ => outer_ty,
    };
    let mut child_f = EdgeFact::typed(child_ty);
    if matches!(kind, BadChild::Impure) {
        child_f = child_f.with_purity(Purity::Impure);
    }
    let (cb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cm0) = b.emit_prim(cb0, PrimOp::TupleMake, &[x, x], child_f.clone(), sp())?;
    let (cb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let cb1_elems: [ValueId; 2] = if is_rc { [x, s] } else { [x, x] };
    let (_, cm1) = b.emit_prim(cb1, PrimOp::TupleMake, &cb1_elems, child_f.clone(), sp())?;
    if matches!(kind, BadChild::TwoOuts) {
        b.set_region_results(cb0, &[cm0, cm0])?;
        b.set_region_results(cb1, &[cm1, cm1])?;
        let (_, cgo) =
            b.emit_gamma(br_f, c, &[], &[cb0, cb1], &[child_f.clone(), child_f], sp())?;
        b.set_region_results(br_f, &[cgo[0]])?;
    } else {
        b.set_region_results(cb0, &[cm0])?;
        b.set_region_results(cb1, &[cm1])?;
        let (_, cgo) = b.emit_gamma(br_f, c, &[], &[cb0, cb1], &[child_f], sp())?;
        if matches!(kind, BadChild::SharedUse) {
            let _ = b.emit_prim(
                br_f,
                PrimOp::TupleGet(0),
                &[cgo[0]],
                EdgeFact::typed(ZirType::Int),
                sp(),
            )?;
        }
        b.set_region_results(br_f, &[cgo[0]])?;
    }
    let (_, go) = b.emit_gamma(root, c, &[], &[br_f, br_t], &[outer_f], sp())?;
    let (_, g0) = b.emit_prim(
        root,
        PrimOp::TupleGet(0),
        &[go[0]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(root, &[g0])?;
    Ok(b.finish())
}

#[test]
fn rejects_all_unsafe_nested_child_shapes() -> Res {
    for kind in [
        BadChild::Impure,
        BadChild::TwoOuts,
        BadChild::NonTupleTy,
        BadChild::MismatchedTys,
        BadChild::SharedUse,
        BadChild::ReprConflict,
        BadChild::CryptoChild,
    ] {
        let mut m = build_bad_nested(kind)?;
        let rep = split_gamma_tuples_validated(&mut m);
        assert_eq!(rep, GammaTupleSplitReport::default());
    }
    Ok(())
}

#[test]
fn rejects_excessive_nesting_depth_without_overflow() -> Res {
    let (mut m, _) = build_nested_chain(260, 2, false)?;
    let rep = split_gamma_tuples(&mut m)?;
    assert_eq!(rep, GammaTupleSplitReport::default());
    Ok(())
}
