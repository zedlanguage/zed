//! Comprehensive Layer-3 staging integration suite for `R7-01/stage-suite`:
//!
//! 1. **Corpus `#10` Regex Matcher Specialization (`10-regex-matcher`):**
//!    Parses the real corpus files, specializes an RVSDG regex opcode interpreter
//!    on HH:MM `([01][0-9]|2[0-3]):[0-5][0-9]` and wildcard/repetition `a.{1,2}z`
//!    via `bta -> mix -> rt_compile`, proves `Theta` loop & opcode-tag dispatch
//!    elimination + strict node reduction, verifies exact match/reject parity on
//!    all 9 Corpus `#10` lines, and checks fail-closed `#untrusted`/`#secret`
//!    refusal + sanitization & budget fallback.
//! 2. **Self-Interpreter Jones Optimality (1st, 2nd & 3rd Futamura Projections):**
//!    Runs `project_rt_compile`, `rt_compile_second_projection`, and
//!    `rt_compile_third_projection` across 3 static programs, verifying loop/tag
//!    elimination, strict node reduction, `verify_equivalence: true`,
//!    `verify_source_rewrite_equivalence`, and `O(1)` cache hits.
//! 3. **Zero-Duplication Interleaved `Check <-> mix <-> Spec <-> FactWave`:**
//!    Verifies `max_check_executions <= 1`, Wait-SCC `CycleWitness` refusal,
//!    purely-`Iterable` WTO solving, `f::residual` compile-time introspection &
//!    `#hint` ceiling checks, and `FactWaveCache` incremental early cutoff.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_check::effects::FactSummary;
use zed_check::introspect::{
    CallableOperand, E_INTROSPECT_DECL_REQUIRED, E_INTROSPECT_STAGE_VIOLATION, EvalStage,
};
use zed_ds::WtoElem;
use zed_hash::{Digest, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_syntax::ast::{DeclId, ExprId};
use zed_syntax::parse_module;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType,
};

use zed_stage::bta::{BtaConfig, BtaSeeds, analyze_bta};
use zed_stage::fact_wave::{
    FactWaveCache, FactWaveInput, SpecFactSeed, hash_settled_facts, run_fact_waves,
};
use zed_stage::interleave::{
    DagSettleHooks, DynamicDemandReq, InterleaveConfig, InterleaveDagScheduler, InterleaveOutcome,
    ParallelDagExecutor, ReadyConeItem, ResidualQueryContext, SerialConeRunner, UnitSource,
    inspect_ast_residual_reads, interleave_unit_source, interleave_workspace_units,
    query_staged_callable_residual,
};
use zed_stage::mix::{
    EquivConfig, EquivalenceMismatch, MixConfig, apply_structural_rewrite, mix_function,
    verify_source_rewrite_equivalence,
};
use zed_stage::rt_compile::{
    CompileCapabilityGrant, EvictionPolicy, FallbackPolicy, FallbackReason, InputTaint,
    RtCompileCache, RtCompileConfig, RtCompileError, RtCompileOutcome, RtCompileRefusal,
    RtCompileRequest, SanitizedInput, SecondProjectionRequest, StaticInput, project_rt_compile,
    rt_compile_second_projection, rt_compile_third_projection,
};
use zed_stage::{
    CanonicalSpecHash, CanonicalSpecId, CompileDag, CompileNodeId, CompileNodeKind, EdgeKind,
    MixResidualCache, NodeStatus, SpecArg, SpecMask, StageLimits,
};

type TestRes = Result<(), Box<dyn Error>>;
type ValRes = Result<ValueId, Box<dyn Error>>;

struct ReqCtx<'a> {
    m: &'a ZirModule,
    seeds: &'a BtaSeeds,
    cap: &'a CompileCapabilityGrant,
}

impl<'a> ReqCtx<'a> {
    fn req<'b>(
        &'b self,
        target: Option<FuncId>,
        ins: &'b [StaticInput],
        config: RtCompileConfig,
    ) -> RtCompileRequest<'b> {
        RtCompileRequest {
            pre_spec: self.m,
            target,
            static_inputs: ins,
            source_taint: InputTaint::Clean,
            seeds: self.seeds,
            capability: Some(self.cap),
            config,
        }
    }
}

fn fold_const(
    m: &ZirModule,
    fid: FuncId,
    args: &[SpecArg],
    seeds: &BtaSeeds,
    interner: &mut Interner,
    cache: &mut MixResidualCache,
) -> Result<Option<ConstVal>, Box<dyn Error>> {
    let out = mix_function(m, fid, args, seeds, interner, MixConfig::default(), cache)?;
    Ok(extract_returned_const(&out.residual.residual_module, fid))
}

fn corpus_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("zed/corpus")
}

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn ci(b: &mut ModuleBuilder, r: RegionId, v: i64) -> ValRes {
    Ok(
        b.emit_const(r, ConstVal::Int(Int::from(v)), int_f(), Span::synthetic())?
            .1,
    )
}

fn cb(b: &mut ModuleBuilder, r: RegionId, v: bool) -> ValRes {
    Ok(
        b.emit_const(r, ConstVal::Bool(v), bool_f(), Span::synthetic())?
            .1,
    )
}

fn lp(b: &mut ModuleBuilder, r: RegionId, idx: u32, f: EdgeFact) -> ValRes {
    Ok(b.emit_load_param(r, idx, f, Span::synthetic())?.1)
}

fn lpi<const N: usize>(
    b: &mut ModuleBuilder,
    r: RegionId,
    start: u32,
) -> Result<[ValueId; N], Box<dyn Error>> {
    let mut out = [ValueId(0); N];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = lp(b, r, start + i as u32, int_f())?;
    }
    Ok(out)
}

fn cis<const N: usize>(
    b: &mut ModuleBuilder,
    r: RegionId,
    vals: [i64; N],
) -> Result<[ValueId; N], Box<dyn Error>> {
    let mut out = [ValueId(0); N];
    for (dst, v) in out.iter_mut().zip(vals) {
        *dst = ci(b, r, v)?;
    }
    Ok(out)
}

fn op(b: &mut ModuleBuilder, r: RegionId, k: PrimOp, ins: &[ValueId], f: EdgeFact) -> ValRes {
    Ok(b.emit_prim(r, k, ins, f, Span::synthetic())?.1)
}

fn in_range(b: &mut ModuleBuilder, r: RegionId, ch: ValueId, lo: u8, hi: u8) -> ValRes {
    let lv = ci(b, r, i64::from(lo))?;
    let hv = ci(b, r, i64::from(hi))?;
    let ge = op(b, r, PrimOp::Ge, &[ch, lv], bool_f())?;
    let le = op(b, r, PrimOp::Le, &[ch, hv], bool_f())?;
    op(b, r, PrimOp::And, &[ge, le], bool_f())
}

fn eq_byte(b: &mut ModuleBuilder, r: RegionId, ch: ValueId, lit: u8) -> ValRes {
    let lv = ci(b, r, i64::from(lit))?;
    op(b, r, PrimOp::Eq, &[ch, lv], bool_f())
}

fn select_val(
    b: &mut ModuleBuilder,
    r: RegionId,
    pred: ValueId,
    wf: ValueId,
    wt: ValueId,
    f: EdgeFact,
) -> ValRes {
    let sp = Span::synthetic();
    let ps = [ParamSpec::new(f.clone()), ParamSpec::new(f.clone())];
    let (bf, _) = b.create_region(RegionKind::GammaBranch, &ps)?;
    let vf = lp(b, bf, 0, f.clone())?;
    b.set_region_results(bf, &[vf])?;
    let (bt, _) = b.create_region(RegionKind::GammaBranch, &ps)?;
    let vt = lp(b, bt, 1, f.clone())?;
    b.set_region_results(bt, &[vt])?;
    let (_, outs) = b.emit_gamma(r, pred, &[wf, wt], &[bf, bt], &[f], sp)?;
    Ok(outs[0])
}

fn count_thetas(m: &ZirModule) -> usize {
    m.nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, NodeKind::Theta { .. }))
        .count()
}

fn extract_returned_const(m: &ZirModule, fid: FuncId) -> Option<ConstVal> {
    let reg = m.regions.get(m.funcs.get(fid)?.body)?;
    let &ret_vid = reg.results.first()?;
    for &nid in &reg.nodes {
        if let NodeKind::Const(cid) = m.nodes.get(nid)?.kind
            && m.node_outputs(nid)
                .is_some_and(|outs| outs.contains(&ret_vid))
        {
            return m.consts.get(cid).cloned();
        }
    }
    None
}

fn encode_line_args(line: &str) -> [SpecArg; 6] {
    let bs = line.as_bytes();
    let at = |i: usize| {
        SpecArg::Const(ConstVal::Int(Int::from(i64::from(
            bs.get(i).copied().unwrap_or(0),
        ))))
    };
    [
        SpecArg::Const(ConstVal::Int(Int::from(bs.len() as i64))),
        at(0),
        at(1),
        at(2),
        at(3),
        at(4),
    ]
}

fn build_corpus_10_regex_interpreter(
    interner: &mut Interner,
) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let name = interner.intern("match_regex");
    let (fid, rid, _) = b.begin_function(name, &vec![ParamSpec::new(int_f()); 7], true, sp)?;
    let [pat_id, len, c0, c1, c2, c3, c4] = lpi::<7>(&mut b, rid, 0)?;
    let k0 = ci(&mut b, rid, 0)?;
    let is_hhmm = op(&mut b, rid, PrimOp::Eq, &[pat_id, k0], bool_f())?;

    // Branch 1 (`pat_id == 0`): 5-step Theta opcode loop for HH:MM `([01][0-9]|2[0-3]):[0-5][0-9]`.
    let br_ps = vec![ParamSpec::new(int_f()); 6];
    let (br_h, _) = b.create_region(RegionKind::GammaBranch, &br_ps)?;
    let [hlen, hc0, hc1, hc2, hc3, hc4] = lpi::<6>(&mut b, br_h, 0)?;
    let [init_pc, k5] = cis(&mut b, br_h, [0, 5])?;
    let len_ok = op(&mut b, br_h, PrimOp::Eq, &[hlen, k5], bool_f())?;

    let th_facts = [
        int_f(),
        bool_f(),
        int_f(),
        int_f(),
        int_f(),
        int_f(),
        int_f(),
    ];
    let th_ps: Vec<ParamSpec> = th_facts.iter().cloned().map(ParamSpec::new).collect();
    let (th, _) = b.create_region(RegionKind::ThetaBody, &th_ps)?;
    let (pc, acc) = (lp(&mut b, th, 0, int_f())?, lp(&mut b, th, 1, bool_f())?);
    let [tc0, tc1, tc2, tc3, tc4] = lpi::<5>(&mut b, th, 2)?;
    let [p0, p1, p2, p3, lim] = cis(&mut b, th, [0, 1, 2, 3, 5])?;
    let is0 = op(&mut b, th, PrimOp::Eq, &[pc, p0], bool_f())?;
    let is1 = op(&mut b, th, PrimOp::Eq, &[pc, p1], bool_f())?;
    let is2 = op(&mut b, th, PrimOp::Eq, &[pc, p2], bool_f())?;
    let is3 = op(&mut b, th, PrimOp::Eq, &[pc, p3], bool_f())?;

    let a0 = in_range(&mut b, th, tc0, b'0', b'1')?;
    let a1 = in_range(&mut b, th, tc1, b'0', b'9')?;
    let alt_a = op(&mut b, th, PrimOp::And, &[a0, a1], bool_f())?;
    let b0 = eq_byte(&mut b, th, tc0, b'2')?;
    let b1 = in_range(&mut b, th, tc1, b'0', b'3')?;
    let alt_b = op(&mut b, th, PrimOp::And, &[b0, b1], bool_f())?;
    let s0 = op(&mut b, th, PrimOp::Or, &[alt_a, alt_b], bool_f())?;
    let s1 = cb(&mut b, th, true)?;
    let s2 = eq_byte(&mut b, th, tc2, b':')?;
    let s3 = in_range(&mut b, th, tc3, b'0', b'5')?;
    let s4 = in_range(&mut b, th, tc4, b'0', b'9')?;

    let d34 = select_val(&mut b, th, is3, s4, s3, bool_f())?;
    let d234 = select_val(&mut b, th, is2, d34, s2, bool_f())?;
    let d1234 = select_val(&mut b, th, is1, d234, s1, bool_f())?;
    let step = select_val(&mut b, th, is0, d1234, s0, bool_f())?;
    let next_ok = op(&mut b, th, PrimOp::And, &[acc, step], bool_f())?;
    let next_pc = op(&mut b, th, PrimOp::Add, &[pc, p1], int_f())?;
    let cont = op(&mut b, th, PrimOp::Lt, &[next_pc, lim], bool_f())?;
    b.set_region_results(th, &[cont, next_pc, next_ok, tc0, tc1, tc2, tc3, tc4])?;
    let (_, to) = b.emit_theta(
        br_h,
        th,
        &[init_pc, len_ok, hc0, hc1, hc2, hc3, hc4],
        &th_facts,
        sp,
    )?;
    b.set_region_results(br_h, &[to[1]])?;

    // Branch 0 (`pat_id != 0`): literal + wildcard + bounded repetition `a.{1,2}z`.
    let (br_w, _) = b.create_region(RegionKind::GammaBranch, &br_ps)?;
    let [wl, wc0, _, wc2, wc3] = lpi::<5>(&mut b, br_w, 0)?;
    let [k3, k4] = cis(&mut b, br_w, [3, 4])?;
    let is3l = op(&mut b, br_w, PrimOp::Eq, &[wl, k3], bool_f())?;
    let is4l = op(&mut b, br_w, PrimOp::Eq, &[wl, k4], bool_f())?;
    let isa = eq_byte(&mut b, br_w, wc0, b'a')?;
    let z2 = eq_byte(&mut b, br_w, wc2, b'z')?;
    let z3 = eq_byte(&mut b, br_w, wc3, b'z')?;
    let m3 = op(&mut b, br_w, PrimOp::And, &[is3l, z2], bool_f())?;
    let m4 = op(&mut b, br_w, PrimOp::And, &[is4l, z3], bool_f())?;
    let tail = op(&mut b, br_w, PrimOp::Or, &[m3, m4], bool_f())?;
    let wok = op(&mut b, br_w, PrimOp::And, &[isa, tail], bool_f())?;
    b.set_region_results(br_w, &[wok])?;

    let (_, res) = b.emit_gamma(
        rid,
        is_hhmm,
        &[len, c0, c1, c2, c3, c4],
        &[br_w, br_h],
        &[bool_f()],
        sp,
    )?;
    b.set_region_results(rid, &res)?;
    b.emit_return(rid, &res, sp)?;
    Ok((b.finish(), fid))
}

fn build_self_interpreter(
    interner: &mut Interner,
    with_main: bool,
) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let ps = vec![ParamSpec::new(int_f()); 3];
    let (fid, rid, _) = b.begin_function(interner.intern("self_interp"), &ps, true, sp)?;
    let [p_id, p_pc, p_x] = lpi::<3>(&mut b, rid, 0)?;
    let (th, _) = b.create_region(RegionKind::ThetaBody, &ps)?;
    let [pid, pc, acc] = lpi::<3>(&mut b, th, 0)?;
    let [k0, k1, k2, k3, k4, k5, k7, k10] = cis(&mut b, th, [0, 1, 2, 3, 4, 5, 7, 10])?;
    let is_p0 = op(&mut b, th, PrimOp::Eq, &[pid, k0], bool_f())?;
    let is_p1 = op(&mut b, th, PrimOp::Eq, &[pid, k1], bool_f())?;
    let is_pc0 = op(&mut b, th, PrimOp::Eq, &[pc, k0], bool_f())?;
    let is_pc1 = op(&mut b, th, PrimOp::Eq, &[pc, k1], bool_f())?;

    let a0 = op(&mut b, th, PrimOp::Mul, &[acc, k2], int_f())?;
    let a1 = op(&mut b, th, PrimOp::Add, &[acc, k5], int_f())?;
    let a2 = op(&mut b, th, PrimOp::Sub, &[acc, k1], int_f())?;
    let p0_12 = select_val(&mut b, th, is_pc1, a2, a1, int_f())?;
    let p0_s = select_val(&mut b, th, is_pc0, p0_12, a0, int_f())?;

    let b0 = op(&mut b, th, PrimOp::Add, &[acc, k10], int_f())?;
    let b1 = op(&mut b, th, PrimOp::Mul, &[acc, k3], int_f())?;
    let p1_12 = select_val(&mut b, th, is_pc1, acc, b1, int_f())?;
    let p1_s = select_val(&mut b, th, is_pc0, p1_12, b0, int_f())?;

    let c0 = op(&mut b, th, PrimOp::Mul, &[acc, k4], int_f())?;
    let c1 = op(&mut b, th, PrimOp::Sub, &[acc, k7], int_f())?;
    let p2_12 = select_val(&mut b, th, is_pc1, acc, c1, int_f())?;
    let p2_s = select_val(&mut b, th, is_pc0, p2_12, c0, int_f())?;

    let p12 = select_val(&mut b, th, is_p1, p2_s, p1_s, int_f())?;
    let next_acc = select_val(&mut b, th, is_p0, p12, p0_s, int_f())?;
    let next_pc = op(&mut b, th, PrimOp::Add, &[pc, k1], int_f())?;
    let cont = op(&mut b, th, PrimOp::Lt, &[next_pc, k3], bool_f())?;
    b.set_region_results(th, &[cont, pid, next_pc, next_acc])?;
    let (_, to) = b.emit_theta(
        rid,
        th,
        &[p_id, p_pc, p_x],
        &[int_f(), int_f(), int_f()],
        sp,
    )?;
    b.set_region_results(rid, &[to[2]])?;
    b.emit_return(rid, &[to[2]], sp)?;

    if with_main {
        let mname = interner.intern("main");
        let (mfid, mrid, _) = b.begin_function(mname, &[ParamSpec::new(int_f())], true, sp)?;
        let (x, z0) = (lp(&mut b, mrid, 0, int_f())?, ci(&mut b, mrid, 0)?);
        let (_, mres) =
            b.emit_apply(mrid, ApplyTarget::Direct(fid), &[z0, z0, x], &[int_f()], sp)?;
        b.set_region_results(mrid, &mres)?;
        b.emit_return(mrid, &mres, sp)?;
        b.set_entry(mfid);
    }
    Ok((b.finish(), fid))
}

#[test]
fn corpus_10_regex_hhmm_specialization_and_security() -> TestRes {
    let croot = corpus_root();
    let regex_src = fs::read_to_string(croot.join("10-regex-matcher/regex.zed"))?;
    let main_src = fs::read_to_string(croot.join("10-regex-matcher/main.zed"))?;
    let corpus_in = fs::read_to_string(croot.join("10-regex-matcher.in"))?;
    let corpus_out = fs::read_to_string(croot.join("10-regex-matcher.out"))?;
    let mut interner = Interner::new();
    assert!(
        parse_module(FileId(10), &regex_src, &mut interner)
            .errors
            .is_empty()
    );
    assert!(
        parse_module(FileId(11), &main_src, &mut interner)
            .errors
            .is_empty()
    );

    let (regex_mod, regex_fid) = build_corpus_10_regex_interpreter(&mut interner)?;
    let unspec_nodes = regex_mod.nodes.len();
    assert_eq!(count_thetas(&regex_mod), 1);
    let seeds = BtaSeeds::default();
    assert_eq!(
        analyze_bta(&regex_mod, &seeds, &interner, BtaConfig::default())?
            .values
            .len(),
        regex_mod.values.len()
    );
    let cap = CompileCapabilityGrant::new(10, "stage-suite", StageLimits::default());
    let mut rt_cache = RtCompileCache::new(16, 1 << 20, EvictionPolicy::Lru)?;
    let mut mix_cache = MixResidualCache::default();
    let mk_pat = |id: i64| {
        [
            StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(id)))),
            StaticInput::dynamic(),
            StaticInput::dynamic(),
            StaticInput::dynamic(),
            StaticInput::dynamic(),
            StaticInput::dynamic(),
            StaticInput::dynamic(),
        ]
    };

    let ctx = ReqCtx {
        m: &regex_mod,
        seeds: &seeds,
        cap: &cap,
    };
    let hhmm_in = mk_pat(0);
    let out = project_rt_compile(
        &ctx.req(Some(regex_fid), &hhmm_in, RtCompileConfig::default()),
        &mut rt_cache,
        &mut mix_cache,
        &mut interner,
    )?;
    let RtCompileOutcome::Compiled {
        residual: hhmm_res,
        stats: hhmm_stats,
        surviving_params,
        ..
    } = out
    else {
        return Err("expected specialized HH:MM residual".into());
    };
    assert_eq!(surviving_params, vec![1, 2, 3, 4, 5, 6]);
    assert!(hhmm_stats.loops_unrolled >= 1 && hhmm_stats.pruned_branches >= 1);
    assert_eq!(count_thetas(&hhmm_res.residual_module), 0);
    assert!(hhmm_res.residual_module.nodes.len() < unspec_nodes);

    // Exact accept/reject parity on all 9 Corpus #10 inputs.
    let in_lines: Vec<&str> = corpus_in.lines().collect();
    let out_lines: Vec<&str> = corpus_out.lines().collect();
    assert_eq!((in_lines.len(), out_lines.len()), (9, 9));
    let mut eval_cache = MixResidualCache::default();
    for (line, exp) in in_lines.iter().zip(out_lines.iter()) {
        let want = Some(ConstVal::Bool(exp.starts_with("yes ")));
        let c_args = encode_line_args(line);
        let mut full = vec![SpecArg::Const(ConstVal::Int(Int::from(0)))];
        full.extend(c_args.iter().cloned());
        assert_eq!(
            fold_const(
                &regex_mod,
                regex_fid,
                &full,
                &seeds,
                &mut interner,
                &mut eval_cache
            )?,
            want
        );
        assert_eq!(
            fold_const(
                &hhmm_res.residual_module,
                regex_fid,
                &c_args,
                &seeds,
                &mut interner,
                &mut eval_cache
            )?,
            want
        );
    }

    // Wildcard/bounded-repetition pattern (`pat_id = 1`: `a.{1,2}z`).
    let wild_in = mk_pat(1);
    let RtCompileOutcome::Compiled {
        residual: wild_res, ..
    } = project_rt_compile(
        &ctx.req(Some(regex_fid), &wild_in, RtCompileConfig::default()),
        &mut rt_cache,
        &mut mix_cache,
        &mut interner,
    )?
    else {
        return Err("expected wildcard residual".into());
    };
    assert_eq!(count_thetas(&wild_res.residual_module), 0);
    for (sample, want) in [
        ("axz", true),
        ("axyz", true),
        ("az", false),
        ("bxyz", false),
    ] {
        let got = fold_const(
            &wild_res.residual_module,
            regex_fid,
            &encode_line_args(sample),
            &seeds,
            &mut interner,
            &mut eval_cache,
        )?;
        assert_eq!(got, Some(ConstVal::Bool(want)));
    }

    // Fail-closed `#untrusted` and `#secret` patterns + explicit sanitization & budget fallback.
    let untrusted = [StaticInput::untrusted(SpecArg::Const(ConstVal::Int(
        Int::from(0),
    )))];
    let secret = [StaticInput::secret(SpecArg::Const(ConstVal::Int(
        Int::from(0),
    )))];
    assert!(matches!(
        project_rt_compile(
            &ctx.req(Some(regex_fid), &untrusted, RtCompileConfig::default()),
            &mut rt_cache,
            &mut mix_cache,
            &mut interner,
        ),
        Err(RtCompileError::Refused(
            RtCompileRefusal::TaintedStaticInput { index: Some(0) }
        ))
    ));
    assert!(matches!(
        project_rt_compile(
            &ctx.req(Some(regex_fid), &secret, RtCompileConfig::default()),
            &mut rt_cache,
            &mut mix_cache,
            &mut interner,
        ),
        Err(RtCompileError::Refused(
            RtCompileRefusal::SecretInputForbidden { index: Some(0) }
        ))
    ));
    let clean = SanitizedInput::sanitize(untrusted[0].clone(), "regex-allowlist")?;
    let tight = RtCompileConfig {
        fallback_policy: FallbackPolicy::AllowInterpreterFallback,
        ..RtCompileConfig::default()
    }
    .with_limits(StageLimits {
        work_limit: 2,
        mem_limit_bytes: 1 << 20,
    });
    let clean_arr = [clean.into_static_input()];
    let fb = project_rt_compile(
        &ctx.req(Some(regex_fid), &clean_arr, tight),
        &mut rt_cache,
        &mut mix_cache,
        &mut interner,
    )?;
    assert!(matches!(
        fb,
        RtCompileOutcome::Fallback {
            reason: FallbackReason::WorkLimitExceeded { limit: 2 },
            ..
        }
    ));
    Ok(())
}

#[test]
fn self_interpreter_jones_optimality_futamura_and_equivalence() -> TestRes {
    let mut interner = Interner::new();
    let (interp, interp_fid) = build_self_interpreter(&mut interner, false)?;
    let unspec_nodes = interp.nodes.len();
    assert_eq!(count_thetas(&interp), 1);

    let cap = CompileCapabilityGrant::new(2, "jones-suite", StageLimits::default())
        .with_self_application(true);
    let seeds = BtaSeeds::default();
    let mut cache = RtCompileCache::new(16, 1 << 20, EvictionPolicy::Lru)?;
    let mut mix_cache = MixResidualCache::default();

    let coge = rt_compile_third_projection(Some(&cap), RtCompileConfig::default())?;
    let sec_req = SecondProjectionRequest {
        interp_zir: &interp,
        interp_func: interp_fid,
        program_mask: SpecMask::from_indices(3, vec![0, 1]),
        source_taint: InputTaint::Clean,
        seeds: &seeds,
        capability: Some(&cap),
        config: RtCompileConfig::default(),
    };
    let c_direct = rt_compile_second_projection(&sec_req, &interner)?;
    let c_coge = coge.generate_compiler(&sec_req, &interner)?;
    assert_eq!(c_direct.compiler_digest(), c_coge.compiler_digest());

    let mut keys = Vec::new();
    let mut eval_cache = MixResidualCache::default();
    for (prog_id, expected) in [(0i64, 42i64), (1, 87), (2, 69)] {
        let inputs = [
            StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(prog_id)))),
            StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(0)))),
            StaticInput::dynamic(),
        ];
        let RtCompileOutcome::Compiled {
            key,
            residual,
            stats,
            surviving_params,
            cache_hit,
            ..
        } = c_coge.compile_program(
            &inputs,
            Some(&cap),
            &mut cache,
            &mut mix_cache,
            &mut interner,
        )?
        else {
            return Err("expected compiled residual".into());
        };
        assert!(!cache_hit && surviving_params == vec![2]);
        assert!(stats.loops_unrolled >= 1 && stats.pruned_branches >= 1);
        assert_eq!(count_thetas(&residual.residual_module), 0);
        assert!(residual.residual_module.nodes.len() < unspec_nodes);
        keys.push(key);

        let hit = c_direct.compile_program(
            &inputs,
            Some(&cap),
            &mut cache,
            &mut mix_cache,
            &mut interner,
        )?;
        assert_eq!(hit.key(), key);
        assert!(matches!(
            hit,
            RtCompileOutcome::Compiled {
                cache_hit: true,
                ..
            }
        ));

        let folded = mix_function(
            &residual.residual_module,
            interp_fid,
            &[SpecArg::Const(ConstVal::Int(Int::from(19)))],
            &seeds,
            &mut interner,
            MixConfig::default(),
            &mut eval_cache,
        )?;
        assert_eq!(
            extract_returned_const(&folded.residual.residual_module, interp_fid),
            Some(ConstVal::Int(Int::from(expected)))
        );
    }
    assert!(keys[0] != keys[1] && keys[1] != keys[2] && keys[0] != keys[2]);

    let (wrapped, _) = build_self_interpreter(&mut interner, true)?;
    let cert_out = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &wrapped,
            target: None,
            static_inputs: &[],
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig {
                verify_equivalence: true,
                equiv_config: EquivConfig::default(),
                ..RtCompileConfig::default()
            },
        },
        &mut cache,
        &mut mix_cache,
        &mut interner,
    )?;
    assert!(matches!(
        cert_out,
        RtCompileOutcome::Compiled {
            equiv_cert: Some(_),
            ..
        }
    ));

    let before = "f(x: int) -> int = (x * 2 + 0) * 1 + ((5 - 1) + 0);\n";
    let plan = apply_structural_rewrite(before, "$A + 0", "$A", Some("f"), &mut interner)?;
    assert!(plan.match_count == 2 && plan.clone() == plan && !format!("{plan:?}").is_empty());
    let cert = verify_source_rewrite_equivalence(
        before,
        &plan.rewritten_source,
        Some("f"),
        &mut interner,
        EquivConfig::default(),
    )?;
    assert_eq!(cert.proofs.len(), 1);
    let bad = verify_source_rewrite_equivalence(
        before,
        "f(x: int) -> int = x * 2 + 5;\n",
        Some("f"),
        &mut interner,
        EquivConfig::default(),
    );
    assert!(matches!(
        bad,
        Err(EquivalenceMismatch::ValueDivergence { .. })
    ));
    Ok(())
}

struct SuiteDagExec {
    guard: CompileNodeId,
    dead: CompileNodeId,
    cyc_a: CompileNodeId,
    cyc_b: CompileNodeId,
    wto_solved: usize,
}

impl DagSettleHooks for SuiteDagExec {
    fn solve_iterable_scc(&mut self, _: &CompileDag, _: &[CompileNodeId], _: &[WtoElem]) -> bool {
        self.wto_solved += 1;
        true
    }
}

impl ParallelDagExecutor for SuiteDagExec {
    fn eval_once(&self, _: &CompileDag, item: ReadyConeItem) -> InterleaveOutcome {
        let id = item.node_id();
        if id == self.guard {
            InterleaveOutcome::PruneArms {
                guard_const: Some(ConstVal::Bool(true)),
                pruned: vec![self.dead],
            }
        } else if id == self.cyc_a {
            InterleaveOutcome::YieldDynamicDemand {
                demands: vec![DynamicDemandReq::demand(self.cyc_b)],
            }
        } else if id == self.cyc_b {
            InterleaveOutcome::YieldDynamicDemand {
                demands: vec![DynamicDemandReq::demand(self.cyc_a)],
            }
        } else if item.is_pe {
            InterleaveOutcome::SettledStatic(ConstVal::Int(Int::from(i64::from(id.0) + 1)))
        } else {
            InterleaveOutcome::SettledDynamic
        }
    }
}

#[test]
fn interleaved_zero_dup_cycle_witness_introspect_and_early_cutoff() -> TestRes {
    let (mut dag, sp) = (CompileDag::new(), Span::synthetic());
    let pe = dag.add_node(
        CompileNodeKind::EvalPe {
            expr: ExprId(1),
            def: Some(DefId(1)),
            key_hash: Digest::ZERO,
        },
        "pe_root",
        sp,
    );
    let guard = dag.add_node(
        CompileNodeKind::GuardSelect {
            decl: DeclId(0),
            if_expr: ExprId(2),
            then_node: None,
            else_node: None,
        },
        "guard",
        sp,
    );
    let chk = |d: u32, def: u32| CompileNodeKind::CheckDecl {
        decl: DeclId(d),
        def: Some(DefId(def)),
    };
    let live_chk = dag.add_node(chk(1, 2), "live_chk", sp);
    let dead_arm = dag.add_node(
        CompileNodeKind::CheckExpr {
            decl: DeclId(1),
            expr: ExprId(3),
        },
        "dead_arm",
        sp,
    );
    let cyc_a = dag.add_node(chk(2, 3), "wait_cyc_a", sp);
    let cyc_b = dag.add_node(chk(3, 4), "wait_cyc_b", sp);
    let it0 = dag.add_node(CompileNodeKind::Effects(0), "iter_scc_0", sp);
    let it1 = dag.add_node(CompileNodeKind::Effects(1), "iter_scc_1", sp);
    for (u, v, k) in [
        (pe, guard, EdgeKind::PeOutcome),
        (guard, live_chk, EdgeKind::PeOutcome),
        (guard, dead_arm, EdgeKind::PeOutcome),
        (live_chk, it0, EdgeKind::HardDep),
        (it0, it1, EdgeKind::HardDep),
        (it1, it0, EdgeKind::HardDep),
    ] {
        dag.add_edge(u, v, k);
    }

    let mut sched = InterleaveDagScheduler::new(&dag, None, StageLimits::default());
    let mut exec = SuiteDagExec {
        guard,
        dead: dead_arm,
        cyc_a,
        cyc_b,
        wto_solved: 0,
    };
    let metrics = sched.run(&mut dag, &mut exec, &SerialConeRunner)?;
    assert!(metrics.base.max_check_executions <= 1);
    assert_eq!(sched.status(dead_arm), Some(&NodeStatus::Pruned));
    assert_eq!(metrics.base.refused_cycles.len(), 1);
    assert!(metrics.base.refused_cycles[0].cycle_nodes.len() >= 2);
    assert_eq!(exec.wto_solved, 1);

    // Interleaved unit + `f::residual` compile-time introspection + `#hint` ceiling!
    let mut interner = Interner::new();
    let unit = UnitSource {
        unit_id: 0,
        file_id: FileId(0),
        name: "stage_unit.zed".to_owned(),
        source: "K = 6;\nscale(m: int, x: int) -> int = (x * m + 0) * 1;\nmain() -> int = scale(K, 7);\n".to_owned(),
    };
    let mut mix_cache = MixResidualCache::default();
    let empty_ct = FastHashSet::default();
    let res = interleave_unit_source(
        &unit,
        InterleaveConfig::default(),
        &[],
        &empty_ct,
        &mut mix_cache,
        &mut interner,
    )?;
    assert!(res.staged.metrics.max_check_executions <= 1);
    let mix_out = res.mix.as_ref().ok_or("missing mix output")?;
    let res_mod = &mix_out.residual.residual_module;
    let (scale_fid, scale_fdef) = res_mod
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some("scale"))
        .ok_or("missing scale func")?;
    let scale_op = CallableOperand::DeclaredFn {
        func_id: scale_fid,
        body: scale_fdef.body,
        name: "scale".to_owned(),
    };
    let q_res = |st: EvalStage| {
        query_staged_callable_residual(
            &res.staged,
            &scale_op,
            None,
            st,
            sp,
            Some(&mix_cache),
            &interner,
        )
    };
    assert_eq!(q_res(EvalStage::CompileTime)?.body, scale_fdef.body);
    assert!(q_res(EvalStage::Runtime).is_err());

    let hint_src = "scale(m: int, x: int) -> int = x * m;\nct_reader() -> int = { local _r = scale::residual; 1 };\nrt_reader(p: int) -> int = { local _r1 = scale::residual; local _r2 = scale(1, p)::residual; p };\nmain() -> int = ct_reader() + rt_reader(5);\n";
    let parsed_h = parse_module(FileId(12), hint_src, &mut interner);
    let prelude = zed_check::standard_prelude_with_collections(&mut interner);
    let resolved_h =
        zed_resolve::resolve_unit(&parsed_h.arena, &parsed_h.top_decls, &interner, &prelude);
    let ct_def = resolved_h
        .defs
        .iter_enumerated()
        .find_map(|(did, info)| (interner.resolve(info.name) == Some("ct_reader")).then_some(did))
        .ok_or("missing ct_reader")?;
    let mut ct_defs = FastHashSet::default();
    ct_defs.insert(ct_def);
    let res_bta = analyze_bta(
        res_mod,
        &BtaSeeds::default(),
        &interner,
        BtaConfig::default(),
    )?;
    let rctx = ResidualQueryContext {
        residual: &mix_out.residual,
        spec_dedup: Some(&res.staged.spec_dedup.table),
        mix_cache: Some(&mix_cache),
        bta: Some(&res_bta),
        interner: &interner,
    };
    let (h_views, h_diags) = inspect_ast_residual_reads(&parsed_h, &resolved_h, &rctx, &ct_defs);
    assert_eq!(h_views.len(), 1);
    assert!(
        h_diags
            .iter()
            .any(|d| d.code.0 == E_INTROSPECT_STAGE_VIOLATION)
    );
    assert!(
        h_diags
            .iter()
            .any(|d| d.code.0 == E_INTROSPECT_DECL_REQUIRED)
    );

    // Multi-unit workspace frontier + FactWaveCache incremental early cutoff (`0` downstream re-specs).
    let ws_units = vec![
        UnitSource {
            unit_id: 0,
            file_id: FileId(20),
            name: "base.zed".to_owned(),
            source: "K = 3;\ndouble(x: int) -> int = x * 2;\n".to_owned(),
        },
        UnitSource {
            unit_id: 1,
            file_id: FileId(21),
            name: "app.zed".to_owned(),
            source: "main() -> int = 10 + 32;\n".to_owned(),
        },
    ];
    let ws_rep = interleave_workspace_units(
        &ws_units,
        &[(0, 1)],
        InterleaveConfig::default(),
        &SerialConeRunner,
    )?;
    assert_eq!(ws_rep.units.len(), 2);
    assert!(ws_rep.schedule.base.max_check_executions <= 1);

    let mk_seed = |id: CanonicalSpecId, def: DefId, tag: u8, write: bool, interner: &Interner| {
        let mut f = FactSummary::empty();
        f.effects.writes_external = write;
        let ch = CanonicalSpecHash(Digest::from_bytes([tag; 32]));
        let ld = hash_settled_facts(id, ch, &f, false, false, interner);
        SpecFactSeed {
            id,
            source_def: def,
            canonical_hash: ch,
            local_fact_digest: ld,
            local_facts: f,
            merged_keys: Vec::new(),
            is_cryptosafe: false,
            clears_taints: false,
            has_pe_barrier: true,
            span: sp,
        }
    };
    let (leaf, top) = (
        CanonicalSpecId::Base(DefId(0)),
        CanonicalSpecId::Base(DefId(1)),
    );
    let leaf_seed0 = mk_seed(leaf, DefId(0), 1, false, &interner);
    let wave_in = FactWaveInput {
        seeds: vec![
            leaf_seed0.clone(),
            mk_seed(top, DefId(1), 2, false, &interner),
        ],
        live_edges: vec![(top, leaf)],
        upstream_pruned_edges: 0,
        guards: Vec::new(),
    };
    let w1 = run_fact_waves(&wave_in, &interner, StageLimits::default())?;
    let mut fw_cache = FactWaveCache::from_wave(&wave_in, &w1);
    let noop = fw_cache.apply_incremental_wave(
        std::slice::from_ref(&leaf_seed0),
        None,
        &interner,
        StageLimits::default(),
    )?;
    assert_eq!(
        (noop.seed_early_cutoffs, noop.dirty_cone_recomputed),
        (1, 0)
    );
    assert!(noop.changed_settled.is_empty());
    let inc_cut = fw_cache.apply_incremental_wave(
        &[mk_seed(leaf, DefId(0), 99, false, &interner)],
        None,
        &interner,
        StageLimits::default(),
    )?;
    assert!(inc_cut.caller_early_cutoffs >= 1 && !inc_cut.changed_settled.contains(&top));
    let inc_prop = fw_cache.apply_incremental_wave(
        &[mk_seed(leaf, DefId(0), 100, true, &interner)],
        None,
        &interner,
        StageLimits::default(),
    )?;
    assert!(inc_prop.changed_settled.contains(&top));
    Ok(())
}
