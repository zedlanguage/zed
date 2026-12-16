//! ZIR-level soundness and lowering tests for the pure short-circuit `ParBool`
//! inlining and exhaustive typed-atom `ElseHandle` unboxing refinements of the
//! forward `BoxedWord` taint analysis (`proof_taint` / `proof_taint_refine`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    AtomTable, JitConfig, JitModule, OptLevel, ValRepr, analyze_module_opts, dump_module_clif,
};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DagChunkMeta, DagScheduleEmitSpec, DomainSummary, EdgeFact, ElseArm,
    ForkMode, FuncId, IntInterval, JoinMode, ModuleBuilder, ModuleRcPlan, ParBoolOp,
    ParForkEmitSpec, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, WorkQuantum, ZirModule,
    ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;
type Built = (ZirModule, ModuleRcPlan, ValueId);

fn bi(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn bf() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn atom_union(atoms: &[ZirType]) -> EdgeFact {
    let mut arms = atoms.to_vec();
    arms.push(ZirType::Int);
    EdgeFact::typed(ZirType::Union(arms))
}

fn named(s: SymId) -> ZirType {
    ZirType::Atom(Some(s))
}

fn eval(m: &ZirModule, rc: &ModuleRcPlan, x: i64) -> Result<OwnedWord, Box<dyn Error>> {
    let mut rt = RtContext::default();
    let jit = JitModule::compile(
        m,
        rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let fid = m.entry.ok_or("missing entry")?;
    let out = jit.call_func_owned(fid, &mut rt, &[&OwnedWord::int(x)])?;
    assert_eq!(rt.heap.live_objects(), 0, "JIT run leaked heap objects");
    Ok(out)
}

fn repr_of(m: &ZirModule, rc: &ModuleRcPlan, v: ValueId) -> ValRepr {
    analyze_module_opts(m, rc, true).repr(v)
}

// ---------------------------------------------------------------------------
// Exhaustive typed-atom `ElseHandle`
// ---------------------------------------------------------------------------

/// Shape of the `get(i) -> int | atoms...` callee and the `else` site in `main`.
struct ElseSpec {
    /// Atom arms of `get`'s atom-union result (the typed taint seeds).
    seed_atoms: Vec<ZirType>,
    /// Atom arms of the `ElseHandle` body result fact (the `Apply` output).
    body_atoms: Vec<ZirType>,
    /// Arms caught by the `else`.
    arms: Vec<SymId>,
    /// `ElseHandle` output fact.
    out_fact: EdgeFact,
    /// When `true`, `get` performs a non-tail self call (stack-guarded callee).
    guarded: bool,
}

impl ElseSpec {
    fn exhaustive(oob: SymId) -> Self {
        Self {
            seed_atoms: vec![named(oob)],
            body_atoms: vec![named(oob)],
            arms: vec![oob],
            out_fact: bi(0, 255),
            guarded: false,
        }
    }
}

/// `get(i)` returns `#oob` for `i == 0` and `5` otherwise (optionally after a
/// non-tail self call when `guarded`).
fn emit_get(
    b: &mut ModuleBuilder,
    names: &mut Interner,
    spec: &ElseSpec,
    oob: SymId,
) -> Result<FuncId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let seed = atom_union(&spec.seed_atoms);
    let (fid, root, ps) =
        b.begin_function(names.intern("get"), &[ParamSpec::new(bi(0, 9))], false, sp)?;
    let (_, zero) = b.emit_const(root, ConstVal::Int(Int::from(0)), bi(0, 0), sp)?;
    let (_, is0) = b.emit_prim(root, PrimOp::Eq, &[ps[0], zero], bf(), sp)?;
    let (r_else, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, five) = b.emit_const(r_else, ConstVal::Int(Int::from(5)), bi(5, 5), sp)?;
    let five = if spec.guarded {
        let (_, rec) = b.emit_apply(
            r_else,
            ApplyTarget::Direct(fid),
            &[ps[0]],
            std::slice::from_ref(&seed),
            sp,
        )?;
        let (_, sum) = b.emit_prim(r_else, PrimOp::Add, &[rec[0], five], seed.clone(), sp)?;
        sum
    } else {
        five
    };
    b.set_region_results(r_else, &[five])?;
    let (r_then, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, at) = b.emit_const(r_then, ConstVal::Atom(oob), EdgeFact::typed(named(oob)), sp)?;
    b.set_region_results(r_then, &[at])?;
    let (_, g) = b.emit_gamma(root, is0, &[], &[r_else, r_then], &[seed], sp)?;
    b.set_region_results(root, &g)?;
    Ok(fid)
}

fn build_else(spec: &ElseSpec) -> Result<Built, Box<dyn Error>> {
    let (mut names, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let oob = names.intern("outOfBounds");
    let get = emit_get(&mut b, &mut names, spec, oob)?;
    let (fid, root, ps) =
        b.begin_function(names.intern("main"), &[ParamSpec::new(bi(0, 9))], true, sp)?;
    b.set_entry(fid);
    let (body, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, got) = b.emit_apply(
        body,
        ApplyTarget::Direct(get),
        &[ps[0]],
        &[atom_union(&spec.body_atoms)],
        sp,
    )?;
    b.set_region_results(body, &got)?;
    let mut arms = Vec::with_capacity(spec.arms.len());
    for &atom in &spec.arms {
        let (h, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::unknown())],
        )?;
        let (_, z) = b.emit_const(h, ConstVal::Int(Int::from(0)), bi(0, 0), sp)?;
        b.set_region_results(h, &[z])?;
        arms.push(ElseArm { atom, handler: h });
    }
    let (_, out) = b.emit_else_handle(
        root,
        body,
        &arms,
        None,
        &[],
        std::slice::from_ref(&spec.out_fact),
        sp,
    )?;
    // `main` performs a non-tail call, so its own results are stack-guard
    // boxed; route the `else` output through a `Prim` so only the exemption
    // decides the `ElseHandle` output representation.
    let (_, zero) = b.emit_const(root, ConstVal::Int(Int::from(0)), bi(0, 0), sp)?;
    let (_, ret) = b.emit_prim(
        root,
        PrimOp::Add,
        &[out[0], zero],
        spec.out_fact.clone(),
        sp,
    )?;
    b.set_region_results(root, &[ret])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc, out[0]))
}

#[test]
fn exhaustive_typed_else_unboxes_output_and_dispatches_both_paths() -> TestRes {
    let mut names = Interner::new();
    let oob = names.intern("outOfBounds");
    let (m, rc, out) = build_else(&ElseSpec::exhaustive(oob))?;
    assert_eq!(repr_of(&m, &rc, out), ValRepr::UnboxedI64);
    // Without proof-opts every value stays boxed.
    assert_eq!(
        analyze_module_opts(&m, &rc, false).repr(out),
        ValRepr::BoxedWord
    );
    assert_eq!(
        eval(&m, &rc, 0)?.as_int(),
        Some(0),
        "caught #outOfBounds arm"
    );
    assert_eq!(eval(&m, &rc, 3)?.as_int(), Some(5), "non-atom body path");
    // Nested unions of caught atoms in both the seed and body facts still qualify.
    let nested = ElseSpec {
        seed_atoms: vec![named(oob), ZirType::Union(vec![named(oob)])],
        body_atoms: vec![ZirType::Union(vec![named(oob)])],
        ..ElseSpec::exhaustive(oob)
    };
    let (m, rc, out) = build_else(&nested)?;
    assert_eq!(repr_of(&m, &rc, out), ValRepr::UnboxedI64);
    assert_eq!(eval(&m, &rc, 0)?.as_int(), Some(0));
    Ok(())
}

#[test]
fn typed_else_stays_boxed_when_any_typed_atom_can_escape() -> TestRes {
    let mut names = Interner::new();
    let (oob, bad, other) = (
        names.intern("outOfBounds"),
        names.intern("bad"),
        names.intern("other"),
    );
    let cases = [
        // More typed seed atoms than arms (`#bad` uncaught).
        ElseSpec {
            seed_atoms: vec![named(oob), named(bad)],
            ..ElseSpec::exhaustive(oob)
        },
        // Same arm count, but `#bad` seed is not among `{#outOfBounds, #other}`.
        ElseSpec {
            seed_atoms: vec![named(oob), named(bad)],
            arms: vec![oob, other],
            ..ElseSpec::exhaustive(oob)
        },
        // Body fact admits an uncaught `#bad` even though seeds are covered.
        ElseSpec {
            body_atoms: vec![named(oob), named(bad)],
            ..ElseSpec::exhaustive(oob)
        },
        // Body fact admits an anonymous atom.
        ElseSpec {
            body_atoms: vec![ZirType::Atom(None)],
            ..ElseSpec::exhaustive(oob)
        },
        // Nested body union hides an uncaught `#bad`.
        ElseSpec {
            body_atoms: vec![ZirType::Union(vec![named(oob), named(bad)])],
            ..ElseSpec::exhaustive(oob)
        },
        // Typed seed admits an anonymous atom -> no exemptions at all.
        ElseSpec {
            seed_atoms: vec![ZirType::Atom(None)],
            ..ElseSpec::exhaustive(oob)
        },
        // Typed seed admits `Unknown` beside a named atom -> no exemptions.
        ElseSpec {
            seed_atoms: vec![named(oob), ZirType::Unknown],
            ..ElseSpec::exhaustive(oob)
        },
    ];
    for (idx, spec) in cases.iter().enumerate() {
        let (m, rc, out) = build_else(spec)?;
        assert_eq!(repr_of(&m, &rc, out), ValRepr::BoxedWord, "case {idx}");
        assert_eq!(eval(&m, &rc, 0)?.as_int(), Some(0), "case {idx} arm");
        assert_eq!(eval(&m, &rc, 4)?.as_int(), Some(5), "case {idx} body");
    }
    Ok(())
}

#[test]
fn untracked_guarded_callee_atom_keeps_else_boxed_and_bubbles() -> TestRes {
    let mut names = Interner::new();
    let oob = names.intern("outOfBounds");
    let spec = ElseSpec {
        guarded: true,
        ..ElseSpec::exhaustive(oob)
    };
    let (m, rc, out) = build_else(&spec)?;
    // `get` performs a non-tail call, so it may return an untracked
    // `#stackOverflow` that the `#outOfBounds` arm cannot catch.
    assert_eq!(repr_of(&m, &rc, out), ValRepr::BoxedWord);
    assert_eq!(
        eval(&m, &rc, 0)?.as_int(),
        Some(0),
        "direct #outOfBounds caught"
    );
    let deep = eval(&m, &rc, 7)?;
    assert!(
        deep.is_atom(),
        "unbounded recursion must bubble an uncaught atom: {deep:?}"
    );
    Ok(())
}

#[test]
fn else_exemption_requires_unboxable_scalar_output() -> TestRes {
    let mut names = Interner::new();
    let oob = names.intern("outOfBounds");
    let boxed_outs = [
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Atom(None)),
    ];
    for fact in boxed_outs {
        let spec = ElseSpec {
            out_fact: fact.clone(),
            ..ElseSpec::exhaustive(oob)
        };
        let (m, rc, out) = build_else(&spec)?;
        assert_eq!(repr_of(&m, &rc, out), ValRepr::BoxedWord, "{fact:?}");
    }
    for (fact, want) in [
        (EdgeFact::typed(ZirType::F64), ValRepr::UnboxedF64),
        (EdgeFact::typed(ZirType::F32), ValRepr::UnboxedF32),
        (EdgeFact::typed(ZirType::Bool), ValRepr::UnboxedBool),
        (EdgeFact::typed(named(oob)), ValRepr::UnboxedAtom),
        (EdgeFact::typed(ZirType::Unit), ValRepr::UnboxedUnit),
    ] {
        let spec = ElseSpec {
            out_fact: fact,
            ..ElseSpec::exhaustive(oob)
        };
        let (m, rc, out) = build_else(&spec)?;
        assert_eq!(repr_of(&m, &rc, out), want);
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Pure short-circuit `ParBool`
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Lane {
    /// `x < k`.
    Lt(i64),
    /// `k < x` read through an explicit `LoadParam` of the forwarded input.
    LoadParamGt(i64),
    /// Nested pure `(x < a) ||| (x == b)`.
    NestedOr(i64, i64),
    /// Pure `Gamma`: `if x == k { true } else { false }`.
    GammaEq(i64),
    /// `Gamma` whose branch performs a direct call (impure).
    GammaCall,
    /// Branch containing a `Theta` loop (may diverge).
    Theta,
    /// Branch result typed `bool | #oob` (may fail).
    AtomResult,
    /// Branch with an untyped (`Unknown`) intermediate value.
    UnknownInner,
}

fn emit_lane(
    b: &mut ModuleBuilder,
    lane: Lane,
    x: ValueId,
    callee: FuncId,
) -> Result<RegionId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let (r, _) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(bi(0, 9))])?;
    let k = |b: &mut ModuleBuilder, r, v: i64| {
        b.emit_const(r, ConstVal::Int(Int::from(v)), bi(v, v), sp)
    };
    let res = match lane {
        Lane::Lt(v) => {
            let (_, c) = k(b, r, v)?;
            b.emit_prim(r, PrimOp::Lt, &[x, c], bf(), sp)?.1
        }
        Lane::LoadParamGt(v) => {
            let (_, p) = b.emit_load_param(r, 0, bi(0, 9), sp)?;
            let (_, c) = k(b, r, v)?;
            b.emit_prim(r, PrimOp::Lt, &[c, p], bf(), sp)?.1
        }
        Lane::NestedOr(a, e) => {
            let l = emit_lane(b, Lane::Lt(a), x, callee)?;
            let (r2, _) =
                b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(bi(0, 9))])?;
            let (_, c) = k(b, r2, e)?;
            let (_, eq) = b.emit_prim(r2, PrimOp::Eq, &[x, c], bf(), sp)?;
            b.set_region_results(r2, &[eq])?;
            b.emit_par_bool(r, ParBoolOp::Or, false, &[x], &[l, r2], bf(), sp)?
                .1
        }
        Lane::GammaEq(_) | Lane::GammaCall => {
            let (_, c) = k(b, r, v_of(lane))?;
            let (_, eq) = b.emit_prim(r, PrimOp::Eq, &[x, c], bf(), sp)?;
            let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, f) = b.emit_const(g0, ConstVal::Bool(false), bf(), sp)?;
            let t = if lane == Lane::GammaCall {
                b.emit_apply(g1, ApplyTarget::Direct(callee), &[x], &[bf()], sp)?
                    .1[0]
            } else {
                b.emit_const(g1, ConstVal::Bool(true), bf(), sp)?.1
            };
            b.set_region_results(g0, &[f])?;
            b.set_region_results(g1, &[t])?;
            b.emit_gamma(r, eq, &[], &[g0, g1], &[bf()], sp)?.1[0]
        }
        Lane::Theta => {
            let (tb, tps) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(bf())])?;
            let (_, done) = b.emit_const(tb, ConstVal::Bool(false), bf(), sp)?;
            b.set_region_results(tb, &[done, tps[0]])?;
            let (_, t) = b.emit_const(r, ConstVal::Bool(true), bf(), sp)?;
            b.emit_theta(r, tb, &[t], &[bf()], sp)?.1[0]
        }
        Lane::AtomResult => {
            let (_, c) = k(b, r, 4)?;
            let fact = EdgeFact::typed(ZirType::Union(vec![ZirType::Bool, ZirType::Atom(None)]));
            b.emit_prim(r, PrimOp::Lt, &[x, c], fact, sp)?.1
        }
        Lane::UnknownInner => {
            let (_, c) = b.emit_const(r, ConstVal::Int(Int::from(4)), EdgeFact::unknown(), sp)?;
            b.emit_prim(r, PrimOp::Lt, &[x, c], bf(), sp)?.1
        }
    };
    b.set_region_results(r, &[res])?;
    Ok(r)
}

const fn v_of(lane: Lane) -> i64 {
    match lane {
        Lane::GammaEq(v) => v,
        _ => 2,
    }
}

/// `main(x: int[0..=9]) -> bool = lane_a <op> lane_b` plus an `id(x) -> bool` callee.
fn build_par(op: ParBoolOp, a: Lane, c: Lane, out_fact: EdgeFact) -> Result<Built, Box<dyn Error>> {
    let (mut names, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let (callee, croot, cps) =
        b.begin_function(names.intern("pos"), &[ParamSpec::new(bi(0, 9))], false, sp)?;
    let (_, z) = b.emit_const(croot, ConstVal::Int(Int::from(0)), bi(0, 0), sp)?;
    let (_, gt) = b.emit_prim(croot, PrimOp::Lt, &[z, cps[0]], bf(), sp)?;
    b.set_region_results(croot, &[gt])?;
    let (fid, root, ps) =
        b.begin_function(names.intern("main"), &[ParamSpec::new(bi(0, 9))], true, sp)?;
    b.set_entry(fid);
    let la = emit_lane(&mut b, a, ps[0], callee)?;
    let lc = emit_lane(&mut b, c, ps[0], callee)?;
    let (_, out) = b.emit_par_bool(root, op, false, &[ps[0]], &[la, lc], out_fact, sp)?;
    b.set_region_results(root, &[out])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc, out))
}

fn clif_of(m: &ZirModule, rc: &ModuleRcPlan) -> Result<String, Box<dyn Error>> {
    Ok(dump_module_clif(
        m,
        rc,
        AtomTable::default(),
        OptLevel::Speed,
        true,
    )?)
}

#[test]
fn pure_par_bool_inlines_in_registers_with_exact_truth_tables() -> TestRes {
    let pure_pairs = [
        (Lane::Lt(5), Lane::LoadParamGt(2)),
        (Lane::Lt(8), Lane::NestedOr(2, 7)),
        (Lane::GammaEq(3), Lane::Lt(9)),
    ];
    for (a, c) in pure_pairs {
        for op in [ParBoolOp::And, ParBoolOp::Or] {
            let (m, rc, out) = build_par(op, a, c, bf())?;
            assert_eq!(
                repr_of(&m, &rc, out),
                ValRepr::UnboxedBool,
                "{a:?} {op:?} {c:?}"
            );
            let clif = clif_of(&m, &rc)?;
            assert!(
                !clif.contains("func_addr"),
                "pure ParBool must not spawn lane thunks:\n{clif}"
            );
            for x in 0..=9 {
                let want_a = lane_truth(a, x);
                let want_c = lane_truth(c, x);
                let want = match op {
                    ParBoolOp::And => want_a && want_c,
                    ParBoolOp::Or => want_a || want_c,
                };
                assert_eq!(
                    eval(&m, &rc, x)?.as_bool(),
                    Some(want),
                    "{a:?} {op:?} {c:?} x={x}"
                );
            }
        }
    }
    Ok(())
}

fn lane_truth(lane: Lane, x: i64) -> bool {
    match lane {
        Lane::Lt(k) => x < k,
        Lane::LoadParamGt(k) => k < x,
        Lane::NestedOr(a, e) => x < a || x == e,
        Lane::GammaEq(k) => x == k,
        Lane::GammaCall => x == 2 && x > 0,
        Lane::Theta => true,
        Lane::AtomResult | Lane::UnknownInner => x < 4,
    }
}

#[test]
fn impure_or_fallible_par_bool_keeps_concurrent_boxed_lanes() -> TestRes {
    for c in [
        Lane::GammaCall,
        Lane::Theta,
        Lane::AtomResult,
        Lane::UnknownInner,
    ] {
        let (m, rc, out) = build_par(ParBoolOp::And, Lane::Lt(6), c, bf())?;
        assert_eq!(repr_of(&m, &rc, out), ValRepr::BoxedWord, "{c:?}");
        let clif = clif_of(&m, &rc)?;
        assert!(
            clif.contains("func_addr"),
            "{c:?} must keep zed_rt_par_bool_run lanes"
        );
        if matches!(c, Lane::GammaCall | Lane::Theta) {
            for x in [0, 2, 5, 7] {
                let want = x < 6 && lane_truth(c, x);
                assert_eq!(eval(&m, &rc, x)?.as_bool(), Some(want), "{c:?} x={x}");
            }
        }
    }
    // Non-`Bool` output fact keeps the runtime lane path even with pure branches.
    let (m, rc, out) = build_par(ParBoolOp::Or, Lane::Lt(3), Lane::Lt(7), EdgeFact::unknown())?;
    assert_eq!(repr_of(&m, &rc, out), ValRepr::BoxedWord);
    assert!(clif_of(&m, &rc)?.contains("func_addr"));
    assert_eq!(eval(&m, &rc, 5)?.as_bool(), Some(true));
    Ok(())
}

// ---------------------------------------------------------------------------
// Fail-closed analysis of malformed-arity ZIR
// ---------------------------------------------------------------------------

fn emit_par_fork_and_dag_taint_probes(
    b: &mut ModuleBuilder,
    root: RegionId,
    p0: ValueId,
    t: ValueId,
    sp: Span,
) -> Result<ValueId, Box<dyn Error>> {
    let unk = || ParamSpec::new(EdgeFact::unknown());
    let (pf0, pfp0) = b.create_region(RegionKind::ParForkBranch, &[unk()])?;
    b.set_region_results(pf0, &[t])?;
    let (pf1, _) = b.create_region(RegionKind::ParForkBranch, &[unk()])?;
    b.set_region_results(pf1, &[t])?;
    let _ = b.emit_par_fork(
        root,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Guarded,
            spec_arm_mask: 0,
            guard: Some(p0),
            forwarded_inputs: &[p0],
            branches: &[pf0, pf1],
            branch_quanta: vec![WorkQuantum::ZERO, WorkQuantum::ZERO],
            out_facts: &[bf(), bf()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    let (dc0, _) = b.create_region(RegionKind::DagChunk, &[])?;
    b.set_region_results(dc0, &[p0])?;
    let (dc1, _) = b.create_region(RegionKind::DagChunk, &[])?;
    b.set_region_results(dc1, &[t])?;
    let chunk = |region, lane| DagChunkMeta {
        region,
        quantum: WorkQuantum::ZERO,
        heft_rank: 1,
        lpt_rank: 1,
        heft_lane: lane,
        input_sources: Vec::new(),
        result_count: 1,
    };
    let _ = b.emit_dag_schedule(
        root,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[],
            chunks: vec![chunk(dc0, 0), chunk(dc1, 1)],
            edges: Vec::new(),
            output_sources: vec![(0, 0), (1, 0)],
            out_facts: &[EdgeFact::unknown(), bf()],
        },
        sp,
    )?;
    Ok(pfp0[0])
}

/// Builds analysis-only ZIR whose node/region arities and ids are deliberately
/// inconsistent around an untyped (`Unknown`) taint source, then checks the
/// taint analysis neither panics nor unboxes any tainted value.
#[test]
fn taint_analysis_fails_closed_on_malformed_arity_zir() -> TestRes {
    let (mut names, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let unk = || ParamSpec::new(EdgeFact::unknown());
    let (f2, r2, q) = b.begin_function(names.intern("two"), &[unk()], false, sp)?;
    b.set_region_results(r2, &[q[0], q[0]])?;
    let (fid, root, p) = b.begin_function(names.intern("main"), &[unk()], true, sp)?;
    b.set_entry(fid);
    let (_, t) = b.emit_const(root, ConstVal::Bool(true), bf(), sp)?;
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g0, &[p[0]])?;
    let _ = b.emit_gamma(root, t, &[], &[g0, RegionId(9_999)], &[], sp)?;
    let (_, one) = b.emit_apply(
        root,
        ApplyTarget::Direct(f2),
        &[p[0]],
        &[EdgeFact::unknown()],
        sp,
    )?;
    let _ = b.emit_apply(root, ApplyTarget::Direct(FuncId(99)), &[p[0]], &[bf()], sp)?;
    let (tb, _) = b.create_region(RegionKind::ThetaBody, &[unk()])?;
    let (_, done) = b.emit_const(tb, ConstVal::Bool(false), bf(), sp)?;
    b.set_region_results(tb, &[done, p[0]])?;
    let _ = b.emit_theta(root, tb, &[p[0]], &[], sp)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[unk()])?;
    b.set_region_results(eb, &[t])?;
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[unk(), unk()])?;
    b.set_region_results(eh, &[t])?;
    let arm = ElseArm {
        atom: names.intern("oops"),
        handler: eh,
    };
    let (_, eo) = b.emit_else_handle(root, eb, &[arm], None, &[p[0]], &[bf()], sp)?;
    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb2, &[t, p[0]])?;
    let (_, eo2) =
        b.emit_else_handle(root, eb2, &[], None, &[], &[bf(), EdgeFact::unknown()], sp)?;
    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    b.set_region_results(pb0, &[t])?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    b.set_region_results(pb1, &[t])?;
    let (_, po) = b.emit_par_bool(root, ParBoolOp::And, false, &[p[0]], &[pb0, pb1], bf(), sp)?;
    let pfp = emit_par_fork_and_dag_taint_probes(&mut b, root, p[0], t, sp)?;
    let (_, lp) = b.emit_load_param(root, 7, EdgeFact::unknown(), sp)?;
    let (_, dangling) = b.emit_prim(root, PrimOp::Eq, &[ValueId(99_999), t], bf(), sp)?;
    b.set_region_results(root, &[one[0]])?;
    let m = b.finish();
    let plan = analyze_module_opts(&m, &ModuleRcPlan::default(), true);
    for v in [p[0], one[0], lp, eo2[1], pfp] {
        assert_eq!(plan.repr(v), ValRepr::BoxedWord, "{v:?}");
    }
    assert_eq!(plan.repr(po), ValRepr::UnboxedBool);
    assert_eq!(plan.repr(eo[0]), ValRepr::UnboxedBool);
    assert_eq!(plan.repr(dangling), ValRepr::UnboxedBool);
    Ok(())
}

fn emit_get_two(
    b: &mut ModuleBuilder,
    names: &mut Interner,
    oob: SymId,
    bad: SymId,
) -> Result<FuncId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let two_fact = atom_union(&[named(oob), named(bad)]);
    let (g2, gr, gp) = b.begin_function(
        names.intern("get_two"),
        &[ParamSpec::new(bi(0, 9))],
        false,
        sp,
    )?;
    let (_, c0) = b.emit_const(gr, ConstVal::Int(Int::from(0)), bi(0, 0), sp)?;
    let (_, c1) = b.emit_const(gr, ConstVal::Int(Int::from(1)), bi(1, 1), sp)?;
    let (_, is0) = b.emit_prim(gr, PrimOp::Eq, &[gp[0], c0], bf(), sp)?;
    let (r_t0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, a0) = b.emit_const(r_t0, ConstVal::Atom(oob), EdgeFact::typed(named(oob)), sp)?;
    b.set_region_results(r_t0, &[a0])?;
    let (r_e0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, is1) = b.emit_prim(r_e0, PrimOp::Eq, &[gp[0], c1], bf(), sp)?;
    let (r_t1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, a1) = b.emit_const(r_t1, ConstVal::Atom(bad), EdgeFact::typed(named(bad)), sp)?;
    b.set_region_results(r_t1, &[a1])?;
    let (r_e1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, five) = b.emit_const(r_e1, ConstVal::Int(Int::from(5)), bi(5, 5), sp)?;
    b.set_region_results(r_e1, &[five])?;
    let (_, inner_g) = b.emit_gamma(
        r_e0,
        is1,
        &[],
        &[r_e1, r_t1],
        &[atom_union(&[named(bad)])],
        sp,
    )?;
    b.set_region_results(r_e0, &inner_g)?;
    let (_, outer_g) = b.emit_gamma(gr, is0, &[], &[r_e0, r_t0], &[two_fact], sp)?;
    b.set_region_results(gr, &outer_g)?;
    Ok(g2)
}

#[test]
fn unrelated_sibling_atom_does_not_pollute_and_nested_else_unboxes() -> TestRes {
    let (mut names, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let (oob, bad, other) = (
        names.intern("outOfBounds"),
        names.intern("bad"),
        names.intern("parseErr"),
    );
    let (_, sroot, _) = b.begin_function(names.intern("unrelated"), &[], false, sp)?;
    let (_, sa) = b.emit_const(
        sroot,
        ConstVal::Atom(other),
        atom_union(&[named(other), ZirType::Atom(None)]),
        sp,
    )?;
    b.set_region_results(sroot, &[sa])?;
    let two_fact = atom_union(&[named(oob), named(bad)]);
    let g2 = emit_get_two(&mut b, &mut names, oob, bad)?;
    let (fid, root, ps) =
        b.begin_function(names.intern("main"), &[ParamSpec::new(bi(0, 9))], true, sp)?;
    b.set_entry(fid);
    let (outer_b, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (inner_b, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, call) = b.emit_apply(inner_b, ApplyTarget::Direct(g2), &[ps[0]], &[two_fact], sp)?;
    b.set_region_results(inner_b, &call)?;
    let (h0, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, z0) = b.emit_const(h0, ConstVal::Int(Int::from(0)), bi(0, 0), sp)?;
    b.set_region_results(h0, &[z0])?;
    let (_, mid) = b.emit_else_handle(
        outer_b,
        inner_b,
        &[ElseArm {
            atom: oob,
            handler: h0,
        }],
        None,
        &[],
        &[atom_union(&[named(bad)])],
        sp,
    )?;
    b.set_region_results(outer_b, &mid)?;
    let (h1, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, z1) = b.emit_const(h1, ConstVal::Int(Int::from(1)), bi(1, 1), sp)?;
    b.set_region_results(h1, &[z1])?;
    let (_, out) = b.emit_else_handle(
        root,
        outer_b,
        &[ElseArm {
            atom: bad,
            handler: h1,
        }],
        None,
        &[],
        &[bi(0, 10)],
        sp,
    )?;
    let (_, zero) = b.emit_const(root, ConstVal::Int(Int::from(0)), bi(0, 0), sp)?;
    let (_, ret) = b.emit_prim(root, PrimOp::Add, &[out[0], zero], bi(0, 10), sp)?;
    b.set_region_results(root, &[ret])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    assert_eq!(repr_of(&m, &rc, mid[0]), ValRepr::BoxedWord);
    assert_eq!(repr_of(&m, &rc, out[0]), ValRepr::UnboxedI64);
    assert_eq!(eval(&m, &rc, 0)?.as_int(), Some(0));
    assert_eq!(eval(&m, &rc, 1)?.as_int(), Some(1));
    assert_eq!(eval(&m, &rc, 3)?.as_int(), Some(5));
    Ok(())
}

#[test]
fn forged_else_fact_and_atom_budget_overflow_fail_closed() -> TestRes {
    let (mut names, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let (oob, wrong) = (names.intern("outOfBounds"), names.intern("wrong"));
    // 1. Forged ZIR: prim returns `#outOfBounds | int`, arm catches `#wrong`,
    //    forged output fact claims `int[0..=255]`. Must fail closed to BoxedWord.
    let (fid, root, ps) =
        b.begin_function(names.intern("main"), &[ParamSpec::new(bi(0, 9))], true, sp)?;
    b.set_entry(fid);
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, c1) = b.emit_const(eb, ConstVal::Int(Int::from(1)), bi(1, 1), sp)?;
    let (_, raw) = b.emit_prim(eb, PrimOp::Add, &[ps[0], c1], atom_union(&[named(oob)]), sp)?;
    b.set_region_results(eb, &[raw])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, z) = b.emit_const(eh, ConstVal::Int(Int::from(0)), bi(0, 0), sp)?;
    b.set_region_results(eh, &[z])?;
    let (_, forged_out) = b.emit_else_handle(
        root,
        eb,
        &[ElseArm {
            atom: wrong,
            handler: eh,
        }],
        None,
        &[],
        &[bi(0, 255)],
        sp,
    )?;
    b.set_region_results(root, &forged_out)?;
    let m1 = b.finish();
    let rc1 = plan_module_rc(&m1)?;
    assert_eq!(repr_of(&m1, &rc1, forged_out[0]), ValRepr::BoxedWord);

    // 2. Overflowing the 63-atom bitmask budget fails closed to UNTRACKED_BIT.
    let mut all_atoms = Vec::with_capacity(65);
    for i in 0..65 {
        all_atoms.push(names.intern(&format!("err_{i}")));
    }
    let last_atom = all_atoms[64];
    let spec = ElseSpec {
        seed_atoms: all_atoms.iter().map(|&s| named(s)).collect(),
        body_atoms: vec![named(last_atom)],
        arms: vec![last_atom],
        ..ElseSpec::exhaustive(last_atom)
    };
    let (m2, rc2, out2) = build_else(&spec)?;
    assert_eq!(repr_of(&m2, &rc2, out2), ValRepr::BoxedWord);
    Ok(())
}
