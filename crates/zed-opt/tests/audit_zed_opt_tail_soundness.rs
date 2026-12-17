//! Final-closure soundness & coverage tests for `laws/**`, `fuse/**`, and `purity_cache.rs`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_opt::{FuseConfig, LawConfig, PortCommutativity, apply_law, fuse_module};
use zed_span::Span;
use zed_verify::AlgebraLawId as Law;
use zed_zir::{
    AliasClass, ConstVal as C, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, EdgeFact as Ef,
    ElseArm, EmptyLevelPolicy as Elp, ForkMode, FuncId, JoinMode, KeyPath, KeyStep,
    LineageTransform as Lt, ModuleBuilder, NodeId, NodeRemapInfo, OriginDescriptor, ParBoolOp,
    ParForkEmitSpec, ParamSpec, PortOp, PrimOp as P, Purity, RegionId as RId, RegionKind as R,
    ValueId as VId, ValueKeyPath, WorkQuantum, ZirModule, ZirRemapOp, ZirType as T, plan_module_rc,
    validate_module, verify_rc_balance,
};

type Res<X = ()> = Result<X, Box<dyn Error>>;
type FnR = Res<(FuncId, RId, Vec<VId>)>;
const SP: Span = Span::synthetic();

fn ok(m: &ZirModule) -> Res {
    validate_module(m)?;
    verify_rc_balance(m, &plan_module_rc(m)?)?;
    Ok(())
}
fn run_law(m: &ZirModule, i: &Interner, id: Law, c: &LawConfig) -> Res<ZirModule> {
    let out = apply_law(m, i, id, c)?.module;
    ok(&out)?;
    Ok(out)
}
fn fi() -> Ef {
    Ef::typed(T::Int)
}
fn fb() -> Ef {
    Ef::typed(T::Bool)
}
fn fa(e: T) -> Ef {
    Ef::typed(T::Array(Box::new(e)))
}
fn rmp(m: &mut ZirModule, node: NodeId, grp: bool) {
    let (op, l, e) = if grp {
        (ZirRemapOp::Group, Lt::Widen, Elp::DropExplicit)
    } else {
        (
            ZirRemapOp::Discard { top_down: false },
            Lt::Preserve,
            Elp::PreserveEmpty,
        )
    };
    m.remaps.push(NodeRemapInfo {
        node,
        op,
        cert: None,
        lineage: l,
        empty_level_policy: e,
        may_collide: false,
    });
}

struct B(ModuleBuilder);
impl B {
    fn bf(&mut self, i: &mut Interner, n: &str, fs: &[Ef]) -> FnR {
        let ps: Vec<_> = fs.iter().cloned().map(ParamSpec::new).collect();
        let (f, r, p) = self.0.begin_function(i.intern(n), &ps, true, SP)?;
        self.0.set_entry(f);
        Ok((f, r, p))
    }
    fn p(&mut self, r: RId, op: P, ins: &[VId], f: Ef) -> Res<VId> {
        Ok(self.0.emit_prim(r, op, ins, f, SP)?.1)
    }
    fn cv(&mut self, r: RId, c: C, f: Ef) -> Res<VId> {
        Ok(self.0.emit_const(r, c, f, SP)?.1)
    }
    fn ci(&mut self, r: RId, n: i64) -> Res<VId> {
        self.cv(r, C::Int(Int::from(n)), fi())
    }
    fn cis(&mut self, r: RId, ns: &[i64]) -> Res<Vec<VId>> {
        ns.iter().map(|&n| self.ci(r, n)).collect()
    }
    fn reg(&mut self, k: R, fs: &[Ef]) -> Res<(RId, Vec<VId>)> {
        let ps: Vec<_> = fs.iter().cloned().map(ParamSpec::new).collect();
        Ok(self.0.create_region(k, &ps)?)
    }
    fn id_r(&mut self, k: R, fs: &[Ef]) -> Res<RId> {
        let (r, p) = self.reg(k, fs)?;
        self.0.set_region_results(r, &[p[0]])?;
        Ok(r)
    }
    fn c_r(&mut self, k: R, fs: &[Ef], c: C, f: Ef) -> Res<RId> {
        let (r, _) = self.reg(k, fs)?;
        let v = self.cv(r, c, f)?;
        self.0.set_region_results(r, &[v])?;
        Ok(r)
    }
    fn gb(&mut self, v: VId) -> Res<RId> {
        let (r, _) = self.reg(R::GammaBranch, &[])?;
        self.0.set_region_results(r, &[v])?;
        Ok(r)
    }
    fn id_l(&mut self, r: RId, t: T) -> Res<VId> {
        let lb = self.id_r(R::Lambda, &[Ef::typed(t.clone())])?;
        let f = Ef::typed(T::Function {
            params: vec![t.clone()],
            results: vec![t],
        });
        Ok(self.0.emit_lambda(r, lb, 1, 1, &[], f, SP)?.1)
    }
    fn true_l(&mut self, r: RId) -> Res<VId> {
        let lb = self.c_r(R::Lambda, &[fi()], C::Bool(true), fb())?;
        let f = Ef::typed(T::Function {
            params: vec![T::Int],
            results: vec![T::Bool],
        });
        Ok(self.0.emit_lambda(r, lb, 1, 1, &[], f, SP)?.1)
    }
    fn gt_l(&mut self, r: RId, fs: &[Ef], lhs: usize, cap: Option<VId>, pt: Vec<T>) -> Res<VId> {
        let (lb, lp) = self.reg(R::Lambda, fs)?;
        let rhs = if cap.is_some() {
            lp[2]
        } else {
            self.ci(lb, 0)?
        };
        let gt = self.p(lb, P::Gt, &[lp[lhs], rhs], fb())?;
        self.0.set_region_results(lb, &[gt])?;
        let cs: Vec<_> = cap.into_iter().collect();
        let f = Ef::typed(T::Function {
            params: pt,
            results: vec![T::Bool],
        });
        Ok(self.0.emit_lambda(r, lb, 2, 1, &cs, f, SP)?.1)
    }
    fn wg(&mut self, r: RId, c: VId, e: VId, tb: RId, ins: &[VId], rf: Ef) -> Res<VId> {
        let eb = self.gb(e)?;
        let (lb, _) = self.reg(R::GammaBranch, &[])?;
        let t = self.0.emit_theta(lb, tb, ins, &[fi(), rf.clone()], SP)?.1[1];
        self.0.set_region_results(lb, &[t])?;
        Ok(self.0.emit_gamma(r, c, &[], &[eb, lb], &[rf], SP)?.1[0])
    }
    fn sum_body(&mut self, src: VId, lim: VId, load_p: bool, esc: bool) -> Res<RId> {
        let (tb, tp) = self.reg(R::ThetaBody, &[fi(), fi()])?;
        let x = self.p(tb, P::ArrayGet, &[src, tp[0]], fi())?;
        let lhs = if load_p {
            self.0.emit_load_param(tb, 1, fi(), SP)?.1
        } else {
            tp[1]
        };
        let acc = self.p(tb, P::Add, &[lhs, x], fi())?;
        let one = self.ci(tb, 1)?;
        let ni = self.p(tb, P::Add, &[tp[0], one], fi())?;
        let c = self.p(tb, P::Lt, &[ni, lim], fb())?;
        let fin = if esc {
            let (ga, gb) = (self.gb(tp[1])?, self.gb(acc)?);
            self.0.emit_gamma(tb, c, &[], &[ga, gb], &[fi()], SP)?.1[0]
        } else {
            acc
        };
        self.0.set_region_results(tb, &[c, ni, fin])?;
        Ok(tb)
    }
}

#[test]
fn laws_algebra_group_b_c_d_clone_and_linear_keypath_closure() -> Res {
    let mut interner = Interner::new();
    let cfg = LawConfig::release();
    let tr = T::Range(Box::new(T::Int));
    let ts = T::Set(Box::new(T::Int));
    let ta = T::Array(Box::new(T::Int));
    let pairs = [
        (tr.clone(), ts.clone()),
        (ts, tr),
        (ta.clone(), T::Unknown),
        (T::Unknown, ta),
    ];
    for (i, (lt, rt)) in pairs.into_iter().enumerate() {
        let mut b = B(ModuleBuilder::new());
        let mut uf = fi();
        if i % 2 == 0 {
            uf.alias = AliasClass::Unique;
        }
        let ps = [Ef::typed(lt), Ef::typed(rt), uf.clone()];
        let (_, r, p) = b.bf(&mut interner, "pp", &ps)?;
        let lfs = [if i == 1 { Ef::default() } else { fi() }, Ef::default(), uf];
        let pfn = b.gt_l(r, &lfs, 0, Some(p[2]), vec![T::Int, T::Unknown])?;
        let jf = b.ci(r, 4)?;
        let j = b.p(r, P::Join3, &[p[0], p[1], jf], Ef::default())?;
        let (dn, o1) = b.0.emit_prim(r, P::Discard, &[j, pfn], Ef::default(), SP)?;
        let (dn2, o2) =
            b.0.emit_prim(r, P::Discard, &[p[0], pfn], Ef::default(), SP)?;
        let rv: Vec<_> = if i == 0 {
            vec![o1, o2, j]
        } else {
            vec![o1, o2]
        };
        b.0.set_region_results(r, &rv)?;
        let mut m = b.0.finish();
        for n in [dn, dn2] {
            rmp(&mut m, n, false);
        }
        ok(&m)?;
        let mut c2 = cfg.clone();
        if i == 1 {
            c2.max_rewrites = 1;
        }
        run_law(&m, &interner, Law::PredicatePushdown, &c2)?;
    }
    let mut b = B(ModuleBuilder::new());
    let port = interner.intern("kp_port");
    let miss = interner.intern("missing");
    let na = interner.intern("na");
    let st_f = Ef::typed(T::State(port));
    let ffn = Ef::typed(T::Function {
        params: vec![T::Int, T::Int],
        results: vec![T::Int],
    });
    let (_, r, p) = b.bf(
        &mut interner,
        "all",
        &[fi(), st_f.clone(), fb(), Ef::typed(T::F64), ffn],
    )?;
    let cs = b.cis(r, &[0, 1, 2, 5, 10, -1, 16, i64::MAX])?;
    let u = b.cv(r, C::Unit, Ef::typed(T::Unit))?;
    let bt = b.cv(r, C::Bool(true), fb())?;
    let bf = b.cv(r, C::Bool(false), fb())?;
    let f1 = b.cv(r, C::F64(CanonF64::new(1.0)), Ef::typed(T::F64))?;
    let cbig = b.cv(r, C::Int(Int::from(i128::MAX)), fi())?;
    let cstr = b.cv(r, C::Str("x".into()), Ef::typed(T::Str))?;
    let cat = b.cv(r, C::Atom(na), Ef::typed(T::Atom(Some(na))))?;
    let ai = b.p(r, P::ArrayMake, &[p[0]], fa(T::Int))?;
    let ab = b.p(r, P::ArrayMake, &[p[2]], fa(T::Bool))?;
    let af = b.p(r, P::ArrayMake, &[p[3]], fa(T::F64))?;
    let mut outs = vec![b.p(r, P::PrefixScan, &[ai, cs[6], p[4], cs[0]], fa(T::Int))?];
    let scans = [
        (ai, 80, Some(cs[1]), T::Int),
        (ai, 176, Some(cs[5]), T::Int),
        (ai, 208, Some(cs[0]), T::Int),
        (ai, 240, Some(cs[0]), T::Int),
        (ab, 272, Some(bt), T::Bool),
        (ab, 304, Some(bf), T::Bool),
        (ab, 336, Some(bf), T::Bool),
        (ai, 49, Some(cs[0]), T::Unknown),
        (ai, 32, None, T::Int),
        (af, 400, Some(f1), T::F64),
    ];
    for (arr, flag, iv, ot) in scans {
        let fl = b.ci(r, flag)?;
        let mut args = vec![arr, fl, u];
        if let Some(v) = iv {
            args.push(v);
        }
        outs.push(b.p(r, P::PrefixScan, &args, fa(ot))?);
    }
    let ks = [
        (C::Unit, T::Unit),
        (C::Bool(true), T::Bool),
        (C::Rat(Rat::from_int(Int::from(3))), T::Rat),
        (C::F64(CanonF64::new(1.5)), T::F64),
        (C::F32(CanonF32::new(2.5)), T::F32),
        (C::Str("a".into()), T::Str),
        (C::Bytes(vec![1, 2]), T::Bytes),
    ];
    let mut ins = Vec::new();
    for (c, ty) in ks {
        ins.extend([b.cv(r, c, Ef::typed(ty))?, cs[1]]);
    }
    let mfu = Ef::typed(T::Map(Box::new(T::Unknown), Box::new(T::Int)));
    let mii = Ef::typed(T::Map(Box::new(T::Int), Box::new(T::Int)));
    let m1 = b.p(r, P::MapMake, &ins, mfu.clone())?;
    let a1 = b.p(r, P::ArrayMake, &[cs[1], cs[2]], fa(T::Int))?;
    let pfn = b.gt_l(r, &[Ef::default(), fi()], 1, None, vec![T::Unknown, T::Int])?;
    let (d1, o1) = b.0.emit_prim(r, P::Discard, &[m1, pfn], mfu, SP)?;
    let kfn = b.gt_l(r, &[fi(), fi()], 0, None, vec![T::Int, T::Int])?;
    let (d2, o2) = b.0.emit_prim(r, P::Discard, &[a1, kfn], mii.clone(), SP)?;
    let cfn = b.true_l(r)?;
    let (d3, o3) = b.0.emit_prim(r, P::Discard, &[a1, cfn], mii.clone(), SP)?;
    let gfn = b.id_l(r, T::Int)?;
    let (gn, grp) = b.0.emit_prim(r, P::Group, &[ai, gfn], Ef::default(), SP)?;
    let mt = T::Map(Box::new(T::Int), Box::new(T::Int));
    let mut guf = Ef::typed(T::Union(vec![mt, T::Atom(Some(miss))]));
    guf.alias = AliasClass::Unique;
    outs.extend([o1, o2, o3, b.p(r, P::MapGet, &[grp, p[0]], guf)?]);

    let rf = Ef::typed(T::Range(Box::new(T::Int)));
    let rspec = [
        (cs[3], cs[3], false),
        (cs[0], cs[3], false),
        (cstr, cstr, false),
        (cs[7], cs[7], true),
        (cbig, cs[3], false),
        (cs[0], p[0], false),
    ];
    let mut rgs = Vec::new();
    for (a, z, inc) in rspec {
        rgs.push(b.p(r, P::RangeMake { inclusive: inc }, &[a, z], rf.clone())?);
    }
    let lk1 = b.p(r, P::RangeGet, &[rgs[0], cs[0]], Ef::default())?;
    let lk2 = b.p(r, P::RangeGet, &[rgs[1], cs[4]], Ef::default())?;
    for (s, k) in [
        (rgs[2], cs[0]),
        (rgs[4], cs[0]),
        (rgs[5], cs[0]),
        (rgs[1], p[0]),
    ] {
        outs.push(b.p(r, P::RangeGet, &[s, k], Ef::default())?);
    }
    let aoob = b.p(r, P::ArrayMake, &[cs[0], cs[3]], fa(T::Int))?;
    outs.push(b.p(r, P::ArrayGet, &[aoob, cs[4]], Ef::default())?);
    let mmu = Ef::typed(T::Map(Box::new(T::Int), Box::new(T::Unknown)));
    let mms = [
        b.p(r, P::MapMake, &[cs[0], cs[3]], mmu.clone())?,
        b.p(r, P::MapMake, &[cs[0], cs[3], cs[0], cs[4]], mmu.clone())?,
        b.p(r, P::MapMake, &[cs[0], cs[3], cs[3], cat], mmu)?,
        b.p(r, P::MapMake, &[p[0], cs[3], cs[3], cs[4]], mii)?,
    ];
    for (mm, k) in [
        (mms[0], cs[0]),
        (mms[1], cs[0]),
        (mms[2], cs[0]),
        (mms[3], cs[0]),
        (mms[1], p[0]),
    ] {
        outs.push(b.p(r, P::MapGet, &[mm, k], Ef::default())?);
    }
    let (sb, spp) = b.reg(R::Lambda, &[fi(), fi()])?;
    let ssum = b.p(sb, P::Add, &[spp[0], spp[1]], fi())?;
    b.0.set_region_results(sb, &[ssum])?;
    let sty = Ef::typed(T::Function {
        params: vec![T::Int, T::Int],
        results: vec![T::Int],
    });
    let sfn = b.0.emit_lambda(r, sb, 2, 1, &[], sty, SP)?.1;
    for s in [rgs[3], rgs[2], rgs[0]] {
        outs.push(b.p(r, P::PrefixScan, &[s, cs[6], sfn, cs[0]], fa(T::Int))?);
    }

    let (tb, tp) = b.reg(R::ThetaBody, &[fi(), fi()])?;
    let _ = b.id_l(tb, T::Int)?;
    let (g0, g1) = (b.gb(tp[0])?, b.gb(tp[0])?);
    let gv = b.0.emit_gamma(tb, p[2], &[], &[g0, g1], &[fi()], SP)?.1[0];
    let eb = b.id_r(R::ElseBody, &[fi()])?;
    let eh = b.id_r(R::ElseHandler, &[fi(), Ef::default()])?;
    let arms = [ElseArm {
        atom: interner.intern("e"),
        handler: eh,
    }];
    let ev =
        b.0.emit_else_handle(tb, eb, &arms, None, &[gv], &[fi()], SP)?
            .1[0];
    let pb0 = b.c_r(R::ParBoolBranch, &[], C::Bool(false), fb())?;
    let pb1 = b.c_r(R::ParBoolBranch, &[], C::Bool(false), fb())?;
    let pbool =
        b.0.emit_par_bool(tb, ParBoolOp::And, false, &[], &[pb0, pb1], fb(), SP)?
            .1;
    let pf0 = b.id_r(R::ParForkBranch, &[fi()])?;
    let pf1 = b.id_r(R::ParForkBranch, &[fi()])?;
    let q1 = WorkQuantum::new(1, 1, 0, 1, false);
    let pfs = ParForkEmitSpec {
        join_mode: JoinMode::All,
        fork_mode: ForkMode::Inline,
        spec_arm_mask: 0,
        cryptosafe: false,
        spec_mem_headroom_pct: 0,
        guard: None,
        forwarded_inputs: &[ev],
        branches: &[pf0, pf1],
        branch_quanta: vec![q1, q1],
        out_facts: &[fi(), fi()],
    };
    let pf = b.0.emit_par_fork(tb, pfs, SP)?.1[0];
    let dc0 = b.id_r(R::DagChunk, &[fi()])?;
    let dc1 = b.id_r(R::DagChunk, &[fi()])?;
    let mc = |region, heft_lane| DagChunkMeta {
        region,
        quantum: q1,
        heft_rank: 1,
        lpt_rank: 1,
        heft_lane,
        input_sources: vec![DagInputSource::OuterInput(0)],
        result_count: 1,
    };
    let ds = DagScheduleEmitSpec {
        fork_mode: ForkMode::Inline,
        guard: None,
        outer_inputs: &[pf],
        chunks: vec![mc(dc0, 0), mc(dc1, 1)],
        edges: Vec::new(),
        output_sources: vec![(0, 0), (1, 0)],
        out_facts: &[fi(), fi()],
    };
    let dag = b.0.emit_dag_schedule(tb, ds, SP)?.1[0];
    b.0.set_region_results(tb, &[pbool, dag, cs[0]])?;
    outs.push(b.0.emit_theta(r, tb, &[cs[0], cs[0]], &[fi(), fi()], SP)?.1[0]);

    let mut st_imp = st_f;
    st_imp.purity = Purity::Impure;
    let sr = std::slice::from_ref(&st_imp);
    let p1 =
        b.0.emit_port_call(r, port, PortOp::Push, &[p[1], lk1], sr, SP)?
            .1[0];
    let p2 =
        b.0.emit_port_call(r, port, PortOp::Push, &[p1, lk2], sr, SP)?
            .1[0];
    let tup = b.p(r, P::TupleMake, &outs, Ef::default())?;
    b.0.set_region_results(r, &[tup, p2])?;
    let mut m = b.0.finish();
    for dn in [d1, d2, d3] {
        rmp(&mut m, dn, false);
    }
    rmp(&mut m, gn, true);
    for (v, last) in [(lk1, 1), (lk2, 2)] {
        let ks = vec![
            KeyStep::ConstKey(C::Int(Int::from(0))),
            KeyStep::Rank(1),
            KeyStep::DynamicKey(p[0]),
            KeyStep::ConstKey(C::Int(Int::from(last))),
        ];
        m.keypaths.push(ValueKeyPath::root(
            v,
            KeyPath::from_steps(ks),
            OriginDescriptor::synthetic(),
        ));
    }
    ok(&m)?;
    let mut cnf = LawConfig::release();
    cnf.not_found_atom = Some(miss);
    cnf.port_commutativity
        .insert(port, PortCommutativity::Keypath);
    for id in [
        Law::SingletonFold,
        Law::DiscardFamFusion,
        Law::LookupThroughGroup,
        Law::LookupThroughFam,
        Law::GenUnfoldingPeel,
        Law::FixUnfolding,
        Law::PortCommutationBarrier,
    ] {
        run_law(&m, &interner, id, &cnf)?;
    }
    Ok(())
}

#[test]
fn fuse_guards_analyze_prune_soundness() -> Res {
    let mut interner = Interner::new();
    let mut b = B(ModuleBuilder::new());
    let (_, r, p) = b.bf(&mut interner, "fg", &[fa(T::Int), fi()])?;
    let len = b.p(r, P::ArrayLen, &[p[0]], fi())?;
    let cs = b.cis(r, &[0, 2])?;
    let has = b.p(r, P::Gt, &[len, cs[0]], fb())?;
    let init = b.p(r, P::ArrayMake, &[], fa(T::Int))?;
    let (tb, tp) = b.reg(R::ThetaBody, &[fi(), fa(T::Int)])?;
    let tcs = b.cis(tb, &[0, 1, 3])?;
    let x = b.p(tb, P::ArrayGet, &[p[0], tp[0]], fi())?;
    let xm = b.p(tb, P::Mod, &[x, tcs[2]], fi())?;
    let xd = b.p(tb, P::Div, &[xm, tcs[2]], fi())?;
    let (kfns, dfns) = (b.id_l(tb, T::Int)?, b.true_l(tb)?);
    let sarr = b.p(tb, P::ArrayMake, &[xd], fa(T::Int))?;
    let (dn_tb, _) =
        b.0.emit_prim(tb, P::Discard, &[sarr, dfns], fa(T::Int), SP)?;
    let _ = b.p(tb, P::SeqSort, &[sarr, tcs[0], kfns], fa(T::Int))?;
    let pushed = b.p(tb, P::ArrayPush, &[tp[1], xd], fa(T::Int))?;
    let ni = b.p(tb, P::Add, &[tcs[1], tp[0]], fi())?;
    let cont = b.p(tb, P::Lt, &[ni, len], fb())?;
    b.0.set_region_results(tb, &[cont, ni, pushed])?;
    let mapped = b.wg(r, has, init, tb, &[cs[0], init], fa(T::Int))?;
    let len2 = b.p(r, P::ArrayLen, &[mapped], fi())?;
    let has2 = b.p(r, P::Lt, &[cs[0], len2], fb())?;
    let tb2 = b.sum_body(mapped, len2, true, false)?;
    let sum = b.wg(r, has2, cs[0], tb2, &[cs[0], cs[0]], fi())?;
    let nearr = b.p(r, P::ArrayMake, &[p[1]], fa(T::Int))?;
    let tb3 = b.sum_body(nearr, cs[1], false, false)?;
    let t3 =
        b.0.emit_theta(r, tb3, &[cs[0], cs[0]], &[fi(), fi()], SP)?
            .1[1];
    let tb4 = b.sum_body(p[0], len, false, true)?;
    let g4o = b.wg(r, has, cs[0], tb4, &[cs[0], cs[0]], fi())?;
    let eb5 = b.gb(cs[0])?;
    let (lb5, _) = b.reg(R::GammaBranch, &[])?;
    let eadd = b.p(lb5, P::Add, &[cs[0], cs[0]], fi())?;
    b.0.set_region_results(lb5, &[eadd])?;
    let g5o = b.0.emit_gamma(r, has, &[], &[eb5, lb5], &[fi()], SP)?.1[0];
    let out = b.p(r, P::TupleMake, &[sum, t3, g4o, g5o], Ef::default())?;
    b.0.set_region_results(r, &[out])?;
    let mut m = b.0.finish();
    rmp(&mut m, dn_tb, false);
    let kp = KeyPath::from_steps(vec![KeyStep::DynamicKey(p[1])]);
    let mut vkp = ValueKeyPath::root(sum, kp, OriginDescriptor::synthetic());
    vkp.source = Some(p[0]);
    vkp.transform = Lt::Preserve;
    m.keypaths.push(vkp);
    ok(&m)?;
    ok(&fuse_module(&m, &interner, &FuseConfig::release())?.module)?;
    Ok(())
}
