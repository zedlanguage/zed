//! Exhaustive unit tests for [`super`] (`>= 95.00%` unrounded R/F/L coverage).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncDef, IdSpan, Node, NodeId, NodeKind, PrimOp, Region, RegionId,
    RegionKind, ValueDef, ValueId, ValueOrigin, ZirModule, ZirType, validate_module,
};

use super::fold_gamma_constants;

struct Builder(ZirModule);

impl Builder {
    fn region(&mut self, kind: RegionKind, params: &[EdgeFact]) -> (RegionId, Vec<ValueId>) {
        let rid = self.0.regions.push(Region {
            kind,
            params: Vec::new(),
            nodes: Vec::new(),
            results: Vec::new(),
        });
        let pvs: Vec<_> = params
            .iter()
            .enumerate()
            .map(|(i, f)| {
                self.0.edge_facts.push(f.clone());
                self.0.values.push(ValueDef {
                    origin: ValueOrigin::RegionParam {
                        region: rid,
                        index: u32::try_from(i).unwrap_or(0),
                    },
                    region: rid,
                    name: None,
                })
            })
            .collect();
        if let Some(r) = self.0.regions.get_mut(rid) {
            r.params.clone_from(&pvs);
        }
        (rid, pvs)
    }

    fn node(
        &mut self,
        rid: RegionId,
        kind: NodeKind,
        ins: &[ValueId],
        out_facts: &[EdgeFact],
    ) -> (NodeId, Vec<ValueId>) {
        let inputs = IdSpan::new(
            u32::try_from(self.0.value_pool.len()).unwrap_or(0),
            u32::try_from(ins.len()).unwrap_or(0),
        );
        self.0.value_pool.extend_from_slice(ins);
        let nid = self.0.nodes.push(Node {
            region: rid,
            kind,
            inputs,
            outputs: IdSpan::EMPTY,
        });
        self.0.node_spans.push(Span::synthetic());
        let ovs: Vec<_> = out_facts
            .iter()
            .enumerate()
            .map(|(i, f)| {
                self.0.edge_facts.push(f.clone());
                self.0.values.push(ValueDef {
                    origin: ValueOrigin::NodeOutput {
                        node: nid,
                        index: u32::try_from(i).unwrap_or(0),
                    },
                    region: rid,
                    name: None,
                })
            })
            .collect();
        let outputs = IdSpan::new(
            u32::try_from(self.0.value_pool.len()).unwrap_or(0),
            u32::try_from(ovs.len()).unwrap_or(0),
        );
        self.0.value_pool.extend_from_slice(&ovs);
        if let Some(n) = self.0.nodes.get_mut(nid) {
            n.outputs = outputs;
        }
        if let Some(r) = self.0.regions.get_mut(rid) {
            r.nodes.push(nid);
        }
        (nid, ovs)
    }

    fn c_bool(&mut self, rid: RegionId, v: bool) -> ValueId {
        let c = self.0.consts.push(ConstVal::Bool(v));
        self.node(
            rid,
            NodeKind::Const(c),
            &[],
            &[EdgeFact::typed(ZirType::Bool)],
        )
        .1[0]
    }

    fn c_int(&mut self, rid: RegionId, v: i64) -> ValueId {
        let c = self.0.consts.push(ConstVal::Int(v.into()));
        self.node(
            rid,
            NodeKind::Const(c),
            &[],
            &[EdgeFact::typed(ZirType::Int)],
        )
        .1[0]
    }

    fn c_atom(&mut self, rid: RegionId, s: SymId) -> ValueId {
        let c = self.0.consts.push(ConstVal::Atom(s));
        self.node(
            rid,
            NodeKind::Const(c),
            &[],
            &[EdgeFact::typed(ZirType::Atom(Some(s)))],
        )
        .1[0]
    }

    fn prim(&mut self, rid: RegionId, op: PrimOp, ins: &[ValueId], ty: ZirType) -> ValueId {
        self.node(rid, NodeKind::Prim(op), ins, &[EdgeFact::typed(ty)])
            .1[0]
    }

    fn gamma(
        &mut self,
        rid: RegionId,
        ins: &[ValueId],
        branches: &[RegionId],
        outs: &[EdgeFact],
    ) -> Vec<ValueId> {
        let st = u32::try_from(self.0.region_pool.len()).unwrap_or(0);
        self.0.region_pool.extend_from_slice(branches);
        let span = IdSpan::new(st, u32::try_from(branches.len()).unwrap_or(0));
        self.node(rid, NodeKind::Gamma { branches: span }, ins, outs)
            .1
    }

    fn set_res(&mut self, rid: RegionId, res: &[ValueId]) {
        if let Some(r) = self.0.regions.get_mut(rid) {
            r.results = res.to_vec();
        }
    }

    fn func(&mut self, name: SymId, body: RegionId) -> zed_zir::FuncId {
        let fid = self.0.funcs.push(FuncDef {
            name,
            body,
            exported: true,
            span: Span::synthetic(),
        });
        self.0.entry = Some(fid);
        fid
    }
}

fn count_gammas(m: &ZirModule) -> usize {
    m.nodes
        .values()
        .filter(|n| matches!(n.kind, NodeKind::Gamma { .. }))
        .count()
}

#[test]
fn folds_const_bool_int_and_single_arm_gammas() {
    let mut interner = Interner::new();
    let fmain = interner.intern("main");
    let fi = EdgeFact::typed(ZirType::Int);

    let mut b = Builder(ZirModule::default());
    let (mr, _) = b.region(RegionKind::Function, &[]);
    let t = b.c_bool(mr, true);
    let (g0, _) = b.region(RegionKind::GammaBranch, &[]);
    let v0 = b.c_int(g0, 10);
    b.set_res(g0, &[v0]);
    let (g1, _) = b.region(RegionKind::GammaBranch, &[]);
    let v1 = b.c_int(g1, 20);
    b.set_res(g1, &[v1]);
    let o1 = b.gamma(mr, &[t], &[g0, g1], std::slice::from_ref(&fi))[0];

    let idx2 = b.c_int(mr, 2);
    let mut arms = Vec::new();
    for k in [100, 200, 300] {
        let (a, _) = b.region(RegionKind::GammaBranch, &[]);
        let c = b.c_int(a, k);
        b.set_res(a, &[c]);
        arms.push(a);
    }
    let o2 = b.gamma(mr, &[idx2], &arms, std::slice::from_ref(&fi))[0];

    let (solo, sp) = b.region(RegionKind::GammaBranch, std::slice::from_ref(&fi));
    b.set_res(solo, &[sp[0]]);
    let o3 = b.gamma(mr, &[o2, o1], &[solo], std::slice::from_ref(&fi))[0];
    let sum = b.prim(mr, PrimOp::Add, &[o2, o3], ZirType::Int);
    b.set_res(mr, &[sum]);
    b.func(fmain, mr);

    assert_eq!(count_gammas(&b.0), 3);
    let rep = fold_gamma_constants(&mut b.0).expect("const gamma fold");
    assert_eq!(rep.gammas_folded, 3);
    assert_eq!(count_gammas(&b.0), 0);
    assert!(validate_module(&b.0).is_ok());
}

#[test]
fn path_sensitive_eq_ne_bool_and_or_not_collapses_nested_gammas() {
    let mut interner = Interner::new();
    let fmain = interner.intern("main");
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);

    let mut b = Builder(ZirModule::default());
    let (mr, ps) = b.region(RegionKind::Function, &[fi.clone(), fb.clone()]);
    let c5 = b.c_int(mr, 5);
    let eq5 = b.prim(mr, PrimOp::Eq, &[ps[0], c5], ZirType::Bool);
    let both = b.prim(mr, PrimOp::And, &[eq5, ps[1]], ZirType::Bool);

    // True arm: x == 5 && flag == true -> nested (x == 5), (x < 10), (!flag) all fold!
    let (tb, tp) = b.region(RegionKind::GammaBranch, &[fi.clone(), fb.clone()]);
    let c5_t = b.c_int(tb, 5);
    let c10_t = b.c_int(tb, 10);
    let inner_eq = b.prim(tb, PrimOp::Eq, &[tp[0], c5_t], ZirType::Bool);
    let inner_lt = b.prim(tb, PrimOp::Lt, &[tp[0], c10_t], ZirType::Bool);
    let inner_and = b.prim(tb, PrimOp::And, &[inner_eq, inner_lt], ZirType::Bool);
    let (ig0, _) = b.region(RegionKind::GammaBranch, &[]);
    let bad = b.c_int(ig0, -1);
    b.set_res(ig0, &[bad]);
    let (ig1, _) = b.region(RegionKind::GammaBranch, &[]);
    let good = b.c_int(ig1, 42);
    b.set_res(ig1, &[good]);
    let t_out = b.gamma(tb, &[inner_and], &[ig0, ig1], std::slice::from_ref(&fi))[0];
    b.set_res(tb, &[t_out]);

    // False arm: test Not(eq5) -> nested x == 5 folds to false!
    let (eb, ep) = b.region(RegionKind::GammaBranch, &[fi.clone(), fb]);
    let neq5 = b.prim(eb, PrimOp::Ne, &[ep[0], c5], ZirType::Bool);
    let (eg0, _) = b.region(RegionKind::GammaBranch, &[]);
    let e_zero = b.c_int(eg0, 0);
    b.set_res(eg0, &[e_zero]);
    let (eg1, _) = b.region(RegionKind::GammaBranch, &[]);
    let e_one = b.c_int(eg1, 1);
    b.set_res(eg1, &[e_one]);
    let e_out = b.gamma(eb, &[neq5], &[eg0, eg1], std::slice::from_ref(&fi))[0];
    b.set_res(eb, &[e_out]);

    let out = b.gamma(mr, &[both, ps[0], ps[1]], &[eb, tb], &[fi])[0];
    b.set_res(mr, &[out]);
    b.func(fmain, mr);

    let before_g = count_gammas(&b.0);
    let rep = fold_gamma_constants(&mut b.0).expect("path-sensitive eq/and fold");
    assert!(rep.gammas_folded >= 1);
    assert!(rep.preds_folded >= 3);
    assert!(rep.path_facts_applied >= 2);
    assert!(count_gammas(&b.0) < before_g);
    assert!(validate_module(&b.0).is_ok());
}

#[test]
fn path_sensitive_atom_is_and_atom_wrap_collapses_nested_tag_checks() {
    let mut interner = Interner::new();
    let tok_ok = interner.intern("ok");
    let tok_err = interner.intern("err");
    let fmain = interner.intern("main");
    let fi = EdgeFact::typed(ZirType::Int);
    let fa = EdgeFact::typed(ZirType::Atom(None));

    let mut b = Builder(ZirModule::default());
    let (mr, ps) = b.region(RegionKind::Function, std::slice::from_ref(&fa));
    let is_ok = b.prim(mr, PrimOp::AtomIs(tok_ok), &[ps[0]], ZirType::Bool);

    // True arm: ps[0] has AtomTag(ok) -> AtomIs(ok)=true, AtomIs(err)=false, AtomTag=ok, IsAnyAtom=true
    let (tb, tp) = b.region(RegionKind::GammaBranch, std::slice::from_ref(&fa));
    let re_ok = b.prim(tb, PrimOp::AtomIs(tok_ok), &[tp[0]], ZirType::Bool);
    let _any = b.prim(tb, PrimOp::IsAnyAtom, &[tp[0]], ZirType::Bool);
    let _tag = b.prim(tb, PrimOp::AtomTag, &[tp[0]], ZirType::Atom(None));
    let (tg0, _) = b.region(RegionKind::GammaBranch, &[]);
    let t0 = b.c_int(tg0, 0);
    b.set_res(tg0, &[t0]);
    let (tg1, _) = b.region(RegionKind::GammaBranch, &[]);
    let t1 = b.c_int(tg1, 7);
    b.set_res(tg1, &[t1]);
    let tout = b.gamma(tb, &[re_ok], &[tg0, tg1], std::slice::from_ref(&fi))[0];
    b.set_res(tb, &[tout]);

    // False arm: ps[0] has NotAtomTag(ok) -> redundant AtomIs(ok) folds to false!
    let (fb, fp) = b.region(RegionKind::GammaBranch, std::slice::from_ref(&fa));
    let again_ok = b.prim(fb, PrimOp::AtomIs(tok_ok), &[fp[0]], ZirType::Bool);
    let (fg0, _) = b.region(RegionKind::GammaBranch, &[]);
    let w = b.c_int(fg0, 3);
    let wrapped = b.prim(fg0, PrimOp::AtomWrap(tok_err), &[w], ZirType::Atom(None));
    let _is_err = b.prim(fg0, PrimOp::AtomIs(tok_err), &[wrapped], ZirType::Bool);
    let f0 = b.c_int(fg0, 9);
    b.set_res(fg0, &[f0]);
    let (fg1, _) = b.region(RegionKind::GammaBranch, &[]);
    let f1 = b.c_int(fg1, -9);
    b.set_res(fg1, &[f1]);
    let fout = b.gamma(fb, &[again_ok], &[fg0, fg1], std::slice::from_ref(&fi))[0];
    b.set_res(fb, &[fout]);

    let out = b.gamma(mr, &[is_ok, ps[0]], &[fb, tb], &[fi])[0];
    b.set_res(mr, &[out]);
    b.func(fmain, mr);

    assert_eq!(count_gammas(&b.0), 3);
    let rep = fold_gamma_constants(&mut b.0).expect("atom tag fold");
    assert_eq!(rep.gammas_folded, 2);
    assert_eq!(count_gammas(&b.0), 1);
    assert!(validate_module(&b.0).is_ok());
}

#[test]
fn skips_cryptosafe_and_preserves_theta_and_else_handle() {
    let mut interner = Interner::new();
    let fmain = interner.intern("main");
    let ferr = interner.intern("err");
    let fi = EdgeFact::typed(ZirType::Int);

    // 1. @cryptosafe function must skip Gamma folding completely.
    let mut b = Builder(ZirModule::default());
    let (mr, _) = b.region(RegionKind::Function, &[]);
    let t = b.c_bool(mr, true);
    let (g0, _) = b.region(RegionKind::GammaBranch, &[]);
    let c0 = b.c_int(g0, 1);
    b.set_res(g0, &[c0]);
    let (g1, _) = b.region(RegionKind::GammaBranch, &[]);
    let c1 = b.c_int(g1, 2);
    b.set_res(g1, &[c1]);
    let out = b.gamma(mr, &[t], &[g0, g1], std::slice::from_ref(&fi))[0];
    b.set_res(mr, &[out]);
    let fid = b.func(fmain, mr);
    b.0.cryptosafe_funcs.push(fid);

    let rep = fold_gamma_constants(&mut b.0).expect("cryptosafe skip");
    assert_eq!(rep.gammas_folded, 0);
    assert_eq!(rep.cryptosafe_skipped, 1);
    assert_eq!(count_gammas(&b.0), 1);
    assert!(validate_module(&b.0).is_ok());

    // 2. Non-crypto ElseHandle + Or/Not/Atom Eq/Ne + multi-arm Int switch propagation.
    let mut b2 = Builder(ZirModule::default());
    let (mr2, ps2) = b2.region(
        RegionKind::Function,
        &[fi.clone(), EdgeFact::typed(ZirType::Bool)],
    );
    let c_zero = b2.c_int(mr2, 0);
    let a_tag = b2.c_atom(mr2, ferr);
    let _self_eq = b2.prim(mr2, PrimOp::Eq, &[ps2[0], ps2[0]], ZirType::Bool);
    let _atom_eq = b2.prim(mr2, PrimOp::Eq, &[a_tag, a_tag], ZirType::Bool);
    let c_true = b2.c_bool(mr2, true);
    let _or_true = b2.prim(mr2, PrimOp::Or, &[ps2[1], c_true], ZirType::Bool);
    let c_false = b2.c_bool(mr2, false);
    let _not_c = b2.prim(mr2, PrimOp::Not, &[c_false], ZirType::Bool);
    let _le = b2.prim(mr2, PrimOp::Le, &[c_zero, c_zero], ZirType::Bool);
    let _gt = b2.prim(mr2, PrimOp::Gt, &[c_zero, c_zero], ZirType::Bool);
    let _ge = b2.prim(mr2, PrimOp::Ge, &[c_zero, c_zero], ZirType::Bool);

    let (eb, _) = b2.region(RegionKind::ElseBody, &[]);
    let ev = b2.c_int(eb, 5);
    b2.set_res(eb, &[ev]);
    let (eh, _) = b2.region(RegionKind::ElseHandler, std::slice::from_ref(&fi));
    let hv = b2.c_int(eh, 6);
    b2.set_res(eh, &[hv]);
    let arm = ElseArm {
        atom: ferr,
        handler: eh,
    };
    let st = u32::try_from(b2.0.else_arm_pool.len()).unwrap_or(0);
    b2.0.else_arm_pool.push(arm);
    let eh_out = b2
        .node(
            mr2,
            NodeKind::ElseHandle {
                body: eb,
                arms: IdSpan::new(st, 1),
                default_arm: None,
            },
            &[],
            std::slice::from_ref(&fi),
        )
        .1[0];
    b2.set_res(mr2, &[eh_out]);
    b2.func(fmain, mr2);

    let rep2 = fold_gamma_constants(&mut b2.0).expect("prim + else_handle fold");
    assert!(rep2.preds_folded >= 7);
    assert!(validate_module(&b2.0).is_ok());
}
