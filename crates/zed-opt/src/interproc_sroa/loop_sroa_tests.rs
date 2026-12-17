//! Unit & branch-coverage tests for UMP-3A loop-carried `Theta`/`Gamma`
//! Record SROA (`loop_sroa`, `gamma_sroa`, `theta_inline`, `record_util`,
//! `record_emit`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_verify::Grade;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncDef, IdSpan, Node, NodeId, NodeKind, PrimOp,
    Region, RegionId, RegionKind, ValueDef, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::{InterprocSroaConfig, sroa_interproc_aggregates};

pub(super) fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

pub(super) fn f_rec(fields: &[(SymId, ZirType)]) -> EdgeFact {
    EdgeFact::typed(ZirType::Record(fields.to_vec()))
}

pub(super) struct Zb(pub(super) ZirModule);

impl Zb {
    pub(super) fn region(
        &mut self,
        kind: RegionKind,
        params: &[EdgeFact],
    ) -> (RegionId, Vec<ValueId>) {
        let rid = self.0.regions.push(Region {
            kind,
            params: Vec::new(),
            nodes: Vec::new(),
            results: Vec::new(),
        });
        let pvs: Vec<_> = params
            .iter()
            .enumerate()
            .map(|(i, fact)| {
                let origin = ValueOrigin::RegionParam {
                    region: rid,
                    index: u32::try_from(i).unwrap_or(0),
                };
                self.0.edge_facts.push(fact.clone());
                self.0.values.push(ValueDef {
                    origin,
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

    pub(super) fn node(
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
                let origin = ValueOrigin::NodeOutput {
                    node: nid,
                    index: u32::try_from(i).unwrap_or(0),
                };
                self.0.edge_facts.push(f.clone());
                self.0.values.push(ValueDef {
                    origin,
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

    pub(super) fn c_int(&mut self, rid: RegionId, v: i64) -> ValueId {
        let c = self.0.consts.push(ConstVal::Int(v.into()));
        self.node(rid, NodeKind::Const(c), &[], &[f_int()]).1[0]
    }

    pub(super) fn c_bool(&mut self, rid: RegionId, v: bool) -> ValueId {
        let c = self.0.consts.push(ConstVal::Bool(v));
        self.node(
            rid,
            NodeKind::Const(c),
            &[],
            &[EdgeFact::typed(ZirType::Bool)],
        )
        .1[0]
    }

    pub(super) fn c_atom(&mut self, rid: RegionId, s: SymId) -> ValueId {
        let c = self.0.consts.push(ConstVal::Atom(s));
        self.node(
            rid,
            NodeKind::Const(c),
            &[],
            &[EdgeFact::typed(ZirType::Atom(Some(s)))],
        )
        .1[0]
    }

    pub(super) fn rec_make(
        &mut self,
        rid: RegionId,
        pairs: &[(SymId, ValueId, ZirType)],
    ) -> ValueId {
        let mut ins = Vec::with_capacity(pairs.len() * 2);
        let mut fs = Vec::with_capacity(pairs.len());
        for &(s, v, ref ty) in pairs {
            ins.push(self.c_atom(rid, s));
            ins.push(v);
            fs.push((s, ty.clone()));
        }
        self.node(rid, NodeKind::Prim(PrimOp::RecordMake), &ins, &[f_rec(&fs)])
            .1[0]
    }

    pub(super) fn rec_get(
        &mut self,
        rid: RegionId,
        rec: ValueId,
        sym: SymId,
        fact: EdgeFact,
    ) -> ValueId {
        self.node(rid, NodeKind::Prim(PrimOp::RecordGet(sym)), &[rec], &[fact])
            .1[0]
    }

    pub(super) fn rec_with(
        &mut self,
        rid: RegionId,
        r: ValueId,
        s: SymId,
        v: ValueId,
        f: EdgeFact,
    ) -> ValueId {
        self.node(rid, NodeKind::Prim(PrimOp::RecordWith(s)), &[r, v], &[f])
            .1[0]
    }

    pub(super) fn gamma(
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

    pub(super) fn else_handle(
        &mut self,
        rid: RegionId,
        ins: &[ValueId],
        body: RegionId,
        arms: &[ElseArm],
        default_arm: Option<RegionId>,
        outs: &[EdgeFact],
    ) -> Vec<ValueId> {
        let st = u32::try_from(self.0.else_arm_pool.len()).unwrap_or(0);
        self.0.else_arm_pool.extend_from_slice(arms);
        let span = IdSpan::new(st, u32::try_from(arms.len()).unwrap_or(0));
        self.node(
            rid,
            NodeKind::ElseHandle {
                body,
                arms: span,
                default_arm,
            },
            ins,
            outs,
        )
        .1
    }

    pub(super) fn set_res(&mut self, rid: RegionId, res: &[ValueId]) {
        if let Some(r) = self.0.regions.get_mut(rid) {
            r.results = res.to_vec();
        }
    }

    pub(super) fn func(&mut self, name: SymId, body: RegionId, exported: bool) -> zed_zir::FuncId {
        self.0.funcs.push(FuncDef {
            name,
            body,
            exported,
            span: Span::synthetic(),
        })
    }
}

#[test]
fn theta_record_with_multibranch_else_and_escaping_out() {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let ferr = interner.intern("err");
    let fmain = interner.intern("main");
    let rec_f = f_rec(&[(fx, ZirType::Int), (fy, ZirType::Int)]);

    let mut b = Zb(ZirModule::default());
    let (mr, mps) = b.region(RegionKind::Function, &[EdgeFact::typed(ZirType::Bool)]);
    let c1 = b.c_int(mr, 1);
    let c2 = b.c_int(mr, 2);
    let r0 = b.rec_make(mr, &[(fx, c1, ZirType::Int), (fy, c2, ZirType::Int)]);
    let (tb, tps) = b.region(
        RegionKind::ThetaBody,
        &[rec_f.clone(), EdgeFact::typed(ZirType::Bool)],
    );
    let cond = b.c_bool(tb, false);
    let gx = b.rec_get(tb, tps[0], fx, f_int());
    let gy = b.rec_get(tb, tps[0], fy, f_int());
    let (eb, _) = b.region(RegionKind::ElseBody, &[]);
    let m0 = b.rec_make(eb, &[(fx, gx, ZirType::Int), (fy, gy, ZirType::Int)]);
    let rw = b.rec_with(eb, m0, fx, gy, rec_f.clone());
    b.set_res(eb, &[rw]);
    let (ea, _) = b.region(RegionKind::ElseHandler, &[f_int()]);
    let c9 = b.c_int(ea, 9);
    let ma = b.rec_make(ea, &[(fx, c9, ZirType::Int), (fy, c9, ZirType::Int)]);
    b.set_res(ea, &[ma]);
    let (ed, _) = b.region(RegionKind::ElseHandler, &[f_int()]);
    let md = b.rec_make(ed, &[(fx, gx, ZirType::Int), (fy, gy, ZirType::Int)]);
    b.set_res(ed, &[md]);
    let eo = b.else_handle(
        tb,
        &[],
        eb,
        &[ElseArm {
            atom: ferr,
            handler: ea,
        }],
        Some(ed),
        std::slice::from_ref(&rec_f),
    )[0];
    b.set_res(tb, &[cond, eo, tps[1]]);
    let to = b
        .node(
            mr,
            NodeKind::Theta { body: tb },
            &[r0, mps[0]],
            &[rec_f.clone(), EdgeFact::typed(ZirType::Bool)],
        )
        .1;
    b.set_res(mr, &[to[0]]);
    let fid = b.func(fmain, mr, true);
    b.0.entry = Some(fid);

    let out = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
        .expect("theta sroa");
    assert!(out.stats.changed());
    assert_eq!(out.audit.expect("audit").grade, Grade::Proved);
}

#[test]
fn gamma_capture_output_with_and_negative_filters() {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let fmain = interner.intern("main");
    let rec_f = f_rec(&[(fx, ZirType::Int), (fy, ZirType::Int)]);

    let mut b = Zb(ZirModule::default());
    let (mr, mps) = b.region(RegionKind::Function, &[EdgeFact::typed(ZirType::Bool)]);
    let c1 = b.c_int(mr, 1);
    let c2 = b.c_int(mr, 2);
    let r0 = b.rec_make(mr, &[(fx, c1, ZirType::Int), (fy, c2, ZirType::Int)]);
    let (gb0, gp0) = b.region(RegionKind::GammaBranch, std::slice::from_ref(&rec_f));
    let gx0 = b.rec_get(gb0, gp0[0], fx, f_int());
    let rw0 = b.rec_with(gb0, gp0[0], fy, gx0, rec_f.clone());
    b.set_res(gb0, &[rw0]);
    let (gb1, gp1) = b.region(RegionKind::GammaBranch, std::slice::from_ref(&rec_f));
    b.set_res(gb1, &[gp1[0]]);
    let go = b.gamma(mr, &[mps[0], r0], &[gb0, gb1], std::slice::from_ref(&rec_f))[0];
    let fin = b.rec_get(mr, go, fy, f_int());
    b.set_res(mr, &[fin]);
    let fid = b.func(fmain, mr, true);
    b.0.entry = Some(fid);

    let out = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
        .expect("gamma sroa");
    assert!(out.stats.changed());
    assert_eq!(out.audit.expect("audit").grade, Grade::Proved);
}

#[test]
fn theta_inline_else_gamma_loadparam_and_rollback() {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let ferr = interner.intern("err");
    let fhlp = interner.intern("hlp");
    let fmain = interner.intern("main");
    let rec_f = f_rec(&[(fx, ZirType::Int)]);

    let mut b = Zb(ZirModule::default());
    let (hr, _) = b.region(
        RegionKind::Function,
        &[rec_f.clone(), EdgeFact::typed(ZirType::Bool)],
    );
    let lp0 = b
        .node(
            hr,
            NodeKind::LoadParam { index: 0 },
            &[],
            std::slice::from_ref(&rec_f),
        )
        .1[0];
    let lp1 = b
        .node(
            hr,
            NodeKind::LoadParam { index: 1 },
            &[],
            &[EdgeFact::typed(ZirType::Bool)],
        )
        .1[0];
    let g0_in = b.rec_get(hr, lp0, fx, f_int());
    let (gb0, gb0p) = b.region(RegionKind::GammaBranch, &[f_int()]);
    b.set_res(gb0, &[gb0p[0]]);
    let (gb1, _) = b.region(RegionKind::GammaBranch, &[f_int()]);
    let g1v = b.c_int(gb1, 9);
    b.set_res(gb1, &[g1v]);
    let go = b.gamma(hr, &[lp1, g0_in], &[gb0, gb1], &[f_int()])[0];
    let (eb, _) = b.region(RegionKind::ElseBody, &[]);
    b.set_res(eb, &[go]);
    let (ea, _) = b.region(RegionKind::ElseHandler, &[f_int()]);
    let eav = b.c_int(ea, 1);
    b.set_res(ea, &[eav]);
    let (ed, _) = b.region(RegionKind::ElseHandler, &[f_int()]);
    let edv = b.c_int(ed, 2);
    b.set_res(ed, &[edv]);
    let eo = b.else_handle(
        hr,
        &[],
        eb,
        &[ElseArm {
            atom: ferr,
            handler: ea,
        }],
        Some(ed),
        &[f_int()],
    )[0];
    let out_r = b.rec_with(hr, lp0, fx, eo, rec_f.clone());
    b.node(hr, NodeKind::Return, &[out_r], &[]);
    b.set_res(hr, &[out_r]);
    let hfid = b.func(fhlp, hr, false);

    let (mr, mps) = b.region(RegionKind::Function, &[EdgeFact::typed(ZirType::Bool)]);
    let c0 = b.c_int(mr, 0);
    let rinit = b.rec_make(mr, &[(fx, c0, ZirType::Int)]);
    let (tb, tps) = b.region(
        RegionKind::ThetaBody,
        &[rec_f.clone(), EdgeFact::typed(ZirType::Bool)],
    );
    let cond = b.c_bool(tb, false);
    let call_o = b
        .node(
            tb,
            NodeKind::Apply {
                target: ApplyTarget::Direct(hfid),
            },
            &[tps[0], tps[1]],
            std::slice::from_ref(&rec_f),
        )
        .1[0];
    b.set_res(tb, &[cond, call_o, tps[1]]);
    let to = b
        .node(
            mr,
            NodeKind::Theta { body: tb },
            &[rinit, mps[0]],
            &[rec_f.clone(), EdgeFact::typed(ZirType::Bool)],
        )
        .1;
    let fin = b.rec_get(mr, to[0], fx, f_int());
    b.set_res(mr, &[fin]);
    let mfid = b.func(fmain, mr, true);
    b.0.entry = Some(mfid);

    let out = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
        .expect("theta inline + sroa");
    assert!(out.stats.changed());
    assert_eq!(out.audit.expect("audit").grade, Grade::Proved);

    let mut b2 = Zb(ZirModule::default());
    let (hr2, hps2) = b2.region(RegionKind::Function, std::slice::from_ref(&rec_f));
    b2.set_res(hr2, &[hps2[0]]);
    let hfid2 = b2.func(fhlp, hr2, false);
    let (mr2, _) = b2.region(RegionKind::Function, &[]);
    let c2 = b2.c_int(mr2, 0);
    let r2 = b2.rec_make(mr2, &[(fx, c2, ZirType::Int)]);
    let (tb2, tps2) = b2.region(RegionKind::ThetaBody, std::slice::from_ref(&rec_f));
    let cond2 = b2.c_bool(tb2, false);
    let co2 = b2
        .node(
            tb2,
            NodeKind::Apply {
                target: ApplyTarget::Direct(hfid2),
            },
            &[tps2[0]],
            std::slice::from_ref(&rec_f),
        )
        .1[0];
    let _ = b2.node(
        tb2,
        NodeKind::Prim(PrimOp::TupleMake),
        &[co2],
        &[EdgeFact::typed(ZirType::Unknown)],
    );
    b2.set_res(tb2, &[cond2, co2]);
    let to2 = b2
        .node(
            mr2,
            NodeKind::Theta { body: tb2 },
            &[r2],
            std::slice::from_ref(&rec_f),
        )
        .1;
    b2.set_res(mr2, &[to2[0]]);
    let mfid2 = b2.func(fmain, mr2, true);
    b2.0.entry = Some(mfid2);

    let out2 = sroa_interproc_aggregates(&mut b2.0, &interner, &InterprocSroaConfig::release())
        .expect("rollback");
    assert!(!out2.stats.changed());
}
