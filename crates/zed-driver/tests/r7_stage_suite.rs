//! End-to-end Layer-4 `R7-01/stage-suite` integration tests verifying:
//!
//! 1. **Corpus `#10` Regex Matcher (`10-regex-matcher`) 4-Way Parity & `RtJitEngine`:**
//!    Executes all 9 inputs of `zed/corpus/10-regex-matcher.in` against
//!    `10-regex-matcher.out` on cached `RtJitEngine` (`jit_compiles == 1`,
//!    `jit_cache_hits == 8`, `live_objects() == 0`), unspecialized fallback JIT,
//!    stripped standalone AOT ELF (`< 1 MB`, `0` compiler symbols), full 4-way
//!    differential parity (`zed-kernel == Pre-PE JIT == Post-PE Residual JIT ==
//!    stripped AOT ELF`), and fail-closed `#untrusted`/`#secret` refusal.
//! 2. **Self-Interpreter Jones Optimality 4-Way Parity (`RtJitEngine` + AOT ELF):**
//!    Specializes a 4-opcode RVSDG self-interpreter via 1st & 2nd Futamura
//!    projections, proving `RtJitEngine` specialized JIT == unspecialized
//!    fallback (`live_objects() == 0`), stripped AOT ELF (`< 1 MB`, `0` syms),
//!    and full 4-way differential parity on staged Zed source.
//! 3. **`1`-vs-`2`-vs-`4`-vs-`8` Heartbeat Cone Parity & Early Cutoff:**
//!    Runs `HeartbeatConeRunner` across `1`, `2`, `4`, and `8` `zed-rt` heartbeat
//!    workers over diamond `CompileDag`s and a 12-unit diamond workspace DAG,
//!    asserting bit-exact identical BLAKE3 digests, `FactWave` summaries,
//!    `max_check_executions <= 1`, and `live_objects() == 0`, plus
//!    `InterleavedDirtyBridge` incremental early cutoff.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use zed_check::effects::FactSummary;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, LinkConfig, OptLevel, emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, HeartbeatConeRunner, InterleavedDirtyBridge, MAX_STANDALONE_AOT_BYTES,
    RtJitCompileOutcome, RtJitEngine, RtJitError, RunConfig, compile_units_interleaved_parallel,
    format_word_canonical, inspect_elf64, kernel_to_word, run_zir_jit,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, MemoryPorts, Value as KernelValue, eval_with_ports_and_interner,
};
use zed_num::Int;
use zed_resolve::DefId;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext, RtHeap};
use zed_span::{FileId, Span};
use zed_stage::bta::BtaSeeds;
use zed_stage::fact_wave::{
    FactWaveCache, FactWaveInput, SpecFactSeed, hash_settled_facts, run_fact_waves,
};
use zed_stage::interleave::{
    DagSettleHooks, DynamicDemandReq, InterleaveConfig, InterleaveDagScheduler, InterleaveOutcome,
    ParallelDagExecutor, ReadyConeItem, SerialConeRunner, UnitSource,
};
use zed_stage::rt_compile::{
    CompileCapabilityGrant, EvictionPolicy, FallbackPolicy, InputTaint, RtCompileCache,
    RtCompileConfig, RtCompileError, RtCompileOutcome, RtCompileRefusal, RtCompileRequest,
    SecondProjectionRequest, StaticInput, project_rt_compile, rt_compile_second_projection,
};
use zed_stage::{
    CanonicalSpecHash, CanonicalSpecId, CompileDag, CompileNodeId, CompileNodeKind, EdgeKind,
    MixResidualCache, NodeStatus, SpecArg, SpecMask, StageLimits, compile_unit_interleaved,
};
use zed_syntax::ast::{DeclId, ExprId};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;
type ValRes = Result<ValueId, Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zed-r7-stage-suite-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&path)?;
        Ok(Self { path })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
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
    let (lv, hv) = (ci(b, r, i64::from(lo))?, ci(b, r, i64::from(hi))?);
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
    let (_, o) = b.emit_gamma(r, pred, &[wf, wt], &[bf, bt], &[f], sp)?;
    Ok(o[0])
}

fn verify_stripped_aot_elf(
    tag: &str,
    module: &ZirModule,
    rc_plan: &zed_zir::ModuleRcPlan,
    atoms: AtomTable,
    interner: &Interner,
    expected_stdout: &str,
) -> TestRes {
    let tmp = TempDir::new(tag)?;
    let exe_path = tmp.path.join(tag);
    let obj = emit_module_object(
        module,
        rc_plan,
        None,
        Some(interner),
        &AotConfig {
            atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let info = inspect_elf64(&fs::read(&linked.path)?)?;
    for name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for forbidden in [
            "zed_stage",
            "zed_check",
            "zed_codegen",
            "zed_syntax",
            "cranelift",
        ] {
            assert!(
                !name.contains(forbidden),
                "compiler symbol leaked into stripped AOT ELF: {name}"
            );
        }
    }
    let run = Command::new(&exe_path).output()?;
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), expected_stdout);
    Ok(())
}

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

fn verify_four_way_staged_source(
    tag: &str,
    src: &str,
    expected_canon: &str,
    expected_stdout: &str,
) -> TestRes {
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(
        staged.parsed.errors.is_empty()
            && staged.resolved.errors.is_empty()
            && !staged.typed.has_errors()
    );
    let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;

    // Tier 1: zed-kernel reference evaluator.
    let entry = elab.kernel.entry.ok_or("missing kernel entry")?;
    let (mut env, mut ports) = (BTreeMap::new(), MemoryPorts::default());
    let k_atoms = BuiltinAtoms::from_interner(&mut interner);
    let k_val = eval_with_ports_and_interner(
        &elab.kernel.arena,
        entry,
        &mut env,
        &mut ports,
        k_atoms,
        EvalConfig::default(),
        &interner,
    )?;
    let mut k_rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let kw = kernel_to_word(&mut k_rt, &k_val)?;
    let k_canon = format_word_canonical(&k_rt, kw.as_ref(&k_rt.heap)?);
    k_rt.heap.release(kw)?;
    assert_eq!(
        (k_rt.heap.live_objects(), k_canon.as_str()),
        (0, expected_canon)
    );

    // Tier 2: Pre-PE JIT.
    let atoms = AtomTable::from_interner(&mut interner);
    let run_cfg = RunConfig {
        opt_level: OptLevel::Speed,
        ..RunConfig::default()
    };
    let pre = run_zir_jit(
        &elab.module,
        &elab.rc_plan,
        atoms,
        &interner,
        &run_cfg,
        None,
    )?;
    assert_eq!(
        (pre.live_objects, pre.canonical.as_str()),
        (0, expected_canon)
    );

    // Tier 3: Post-PE RtJitEngine.
    let cap = CompileCapabilityGrant::new(1, "suite", StageLimits::default());
    let seeds = BtaSeeds::default();
    let mut engine = RtJitEngine::new(
        RtCompileCache::new(8, 1 << 20, EvictionPolicy::Lru)?,
        MixResidualCache::default(),
        atoms,
    );
    let ctx = ReqCtx {
        m: &elab.module,
        seeds: &seeds,
        cap: &cap,
    };
    let req = ctx.req(None, &[], RtCompileConfig::default());
    let (_, post) = engine.compile_and_run(&req, &[], &mut interner, &run_cfg)?;
    assert_eq!(
        (post.live_objects, post.canonical.as_str()),
        (0, expected_canon)
    );

    // Tier 4: Stripped standalone AOT ELF (< 1 MB, 0 compiler syms).
    let (mut rc, mut mc) = (RtCompileCache::default(), MixResidualCache::default());
    let RtCompileOutcome::Compiled { residual, .. } =
        project_rt_compile(&req, &mut rc, &mut mc, &mut interner)?
    else {
        return Err("expected compiled residual".into());
    };
    verify_stripped_aot_elf(
        tag,
        &residual.residual_module,
        &residual.residual_rc_plan,
        atoms,
        &interner,
        expected_stdout,
    )
}

fn build_hhmm_regex_zir(interner: &mut Interner) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(
        interner.intern("match_hhmm"),
        &vec![ParamSpec::new(int_f()); 7],
        true,
        sp,
    )?;
    let [pat_pc, len, c0, c1, c2, c3, c4] = lpi::<7>(&mut b, rid, 0)?;
    let k5 = ci(&mut b, rid, 5)?;
    let len_ok = op(&mut b, rid, PrimOp::Eq, &[len, k5], bool_f())?;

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
    let [k0, k1, k2, k3, lim] = cis(&mut b, th, [0, 1, 2, 3, 5])?;
    let is0 = op(&mut b, th, PrimOp::Eq, &[pc, k0], bool_f())?;
    let is1 = op(&mut b, th, PrimOp::Eq, &[pc, k1], bool_f())?;
    let is2 = op(&mut b, th, PrimOp::Eq, &[pc, k2], bool_f())?;
    let is3 = op(&mut b, th, PrimOp::Eq, &[pc, k3], bool_f())?;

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
    let next_pc = op(&mut b, th, PrimOp::Add, &[pc, k1], int_f())?;
    let cont = op(&mut b, th, PrimOp::Lt, &[next_pc, lim], bool_f())?;
    b.set_region_results(th, &[cont, next_pc, next_ok, tc0, tc1, tc2, tc3, tc4])?;
    let (_, to) = b.emit_theta(
        rid,
        th,
        &[pat_pc, len_ok, c0, c1, c2, c3, c4],
        &th_facts,
        sp,
    )?;
    b.set_region_results(rid, &[to[1]])?;
    b.emit_return(rid, &[to[1]], sp)?;

    let (mfid, mrid, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    let args = cis(
        &mut b,
        mrid,
        [
            0,
            5,
            i64::from(b'2'),
            i64::from(b'3'),
            i64::from(b':'),
            i64::from(b'5'),
            i64::from(b'9'),
        ],
    )?;
    let (_, mres) = b.emit_apply(mrid, ApplyTarget::Direct(fid), &args, &[bool_f()], sp)?;
    b.set_region_results(mrid, &mres)?;
    b.emit_return(mrid, &mres, sp)?;
    b.set_entry(mfid);
    Ok((b.finish(), fid))
}

fn line_to_kernel_args(line: &str) -> [KernelValue; 6] {
    let bs = line.as_bytes();
    let at = |i: usize| KernelValue::Int(Int::from(i64::from(bs.get(i).copied().unwrap_or(0))));
    [
        KernelValue::Int(Int::from(bs.len() as i64)),
        at(0),
        at(1),
        at(2),
        at(3),
        at(4),
    ]
}

fn build_self_interp_zir(
    interner: &mut Interner,
    with_main: bool,
) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let ps = vec![ParamSpec::new(int_f()); 3];
    let (fid, rid, _) = b.begin_function(interner.intern("self_interp"), &ps, true, sp)?;
    let [p_prog, p_pc, p_acc] = lpi::<3>(&mut b, rid, 0)?;
    let (th, _) = b.create_region(RegionKind::ThetaBody, &ps)?;
    let [pid, pc, acc] = lpi::<3>(&mut b, th, 0)?;
    let [k0, k1, k2, k3, k5, k10] = cis(&mut b, th, [0, 1, 2, 3, 5, 10])?;
    let is_p0 = op(&mut b, th, PrimOp::Eq, &[pid, k0], bool_f())?;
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

    let next_acc = select_val(&mut b, th, is_p0, p1_s, p0_s, int_f())?;
    let next_pc = op(&mut b, th, PrimOp::Add, &[pc, k1], int_f())?;
    let cont = op(&mut b, th, PrimOp::Lt, &[next_pc, k3], bool_f())?;
    b.set_region_results(th, &[cont, pid, next_pc, next_acc])?;
    let (_, to) = b.emit_theta(
        rid,
        th,
        &[p_prog, p_pc, p_acc],
        &[int_f(), int_f(), int_f()],
        sp,
    )?;
    b.set_region_results(rid, &[to[2]])?;
    b.emit_return(rid, &[to[2]], sp)?;

    if with_main {
        let (mfid, mrid, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
        let (z0, x19) = (ci(&mut b, mrid, 0)?, ci(&mut b, mrid, 19)?);
        let (_, mres) = b.emit_apply(
            mrid,
            ApplyTarget::Direct(fid),
            &[z0, z0, x19],
            &[int_f()],
            sp,
        )?;
        b.set_region_results(mrid, &mres)?;
        b.emit_return(mrid, &mres, sp)?;
        b.set_entry(mfid);
    }
    Ok((b.finish(), fid))
}

#[test]
fn corpus_10_regex_rt_jit_and_four_way_parity() -> TestRes {
    let croot = corpus_root();
    let corpus_in = fs::read_to_string(croot.join("10-regex-matcher.in"))?;
    let corpus_out = fs::read_to_string(croot.join("10-regex-matcher.out"))?;
    let in_lines: Vec<&str> = corpus_in.lines().collect();
    let out_lines: Vec<&str> = corpus_out.lines().collect();
    assert_eq!(in_lines.len(), 9);
    assert_eq!(out_lines.len(), 9);

    let mut interner = Interner::new();
    let (regex_mod, regex_fid) = build_hhmm_regex_zir(&mut interner)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let cap = CompileCapabilityGrant::new(10, "driver-suite", StageLimits::default());
    let seeds = BtaSeeds::default();
    let run_cfg = RunConfig {
        opt_level: OptLevel::Speed,
        ..RunConfig::default()
    };
    let hhmm_static = mk_static_pat(0, 6);
    let mut engine = RtJitEngine::new(
        RtCompileCache::new(8, 1 << 20, EvictionPolicy::Lru)?,
        MixResidualCache::default(),
        atoms,
    );
    let mut fb_engine = RtJitEngine::new(
        RtCompileCache::new(4, 1 << 20, EvictionPolicy::Fifo)?,
        MixResidualCache::default(),
        atoms,
    );
    let tight = tight_fallback_cfg();

    let ctx = ReqCtx {
        m: &regex_mod,
        seeds: &seeds,
        cap: &cap,
    };
    for (idx, (line, exp)) in in_lines.iter().zip(out_lines.iter()).enumerate() {
        let want = if exp.starts_with("yes ") {
            "bool:true"
        } else {
            "bool:false"
        };
        let dyn_args = line_to_kernel_args(line);
        let r_ok = ctx.req(Some(regex_fid), &hhmm_static, RtCompileConfig::default());
        let (so, sr) = engine.compile_and_run(&r_ok, &dyn_args, &mut interner, &run_cfg)?;
        assert_eq!((sr.live_objects, sr.canonical.as_str()), (0, want));
        assert!(
            matches!(so, RtJitCompileOutcome::Compiled { jit_cache_hit, .. } if jit_cache_hit == (idx > 0))
        );
        let r_fb = ctx.req(Some(regex_fid), &hhmm_static, tight.clone());
        let (fo, fr) = fb_engine.compile_and_run(&r_fb, &dyn_args, &mut interner, &run_cfg)?;
        assert!(matches!(fo, RtJitCompileOutcome::Fallback { .. }));
        assert_eq!((fr.live_objects, fr.canonical.as_str()), (0, want));
    }
    assert_eq!(
        (
            engine.telemetry().jit_compiles,
            engine.telemetry().jit_cache_hits
        ),
        (1, 8)
    );

    // Stripped AOT ELF (< 1 MB, 0 compiler symbols) of whole specialized regex module.
    let (mut rc, mut mc) = (RtCompileCache::default(), MixResidualCache::default());
    let whole_req = ctx.req(None, &[], RtCompileConfig::default());
    let RtCompileOutcome::Compiled { residual, .. } =
        project_rt_compile(&whole_req, &mut rc, &mut mc, &mut interner)?
    else {
        return Err("expected compiled regex residual".into());
    };
    verify_stripped_aot_elf(
        "corpus10-hhmm-aot",
        &residual.residual_module,
        &residual.residual_rc_plan,
        atoms,
        &interner,
        "bool:true",
    )?;

    // Fail-closed #untrusted & #secret regex pattern refusal (0 extra compiles).
    let untrusted = [StaticInput::untrusted(SpecArg::Const(ConstVal::Int(
        Int::from(0),
    )))];
    let secret = [StaticInput::secret(SpecArg::Const(ConstVal::Int(
        Int::from(0),
    )))];
    let u_req = ctx.req(Some(regex_fid), &untrusted, RtCompileConfig::default());
    let s_req = ctx.req(Some(regex_fid), &secret, RtCompileConfig::default());
    assert!(matches!(
        engine.compile_or_fetch(&u_req, &mut interner),
        Err(RtJitError::RtCompile(RtCompileError::Refused(
            RtCompileRefusal::TaintedStaticInput { index: Some(0) }
        )))
    ));
    assert!(matches!(
        engine.compile_or_fetch(&s_req, &mut interner),
        Err(RtJitError::RtCompile(RtCompileError::Refused(
            RtCompileRefusal::SecretInputForbidden { index: Some(0) }
        )))
    ));
    assert_eq!(engine.telemetry().jit_compiles, 1);

    let hhmm_src = "in_range(c: int, lo: int, hi: int) -> bool = (c >= lo) &&& (c <= hi);\n\
                    match_hhmm(len: int, c0: int, c1: int, c2: int, c3: int, c4: int) -> bool =\n\
                      if len == 5 {\n\
                        ((in_range(c0, 48, 49) &&& in_range(c1, 48, 57)) ||| ((c0 == 50) &&& in_range(c1, 48, 51)))\n\
                        &&& (c2 == 58) &&& in_range(c3, 48, 53) &&& in_range(c4, 48, 57)\n\
                      } else { false };\n\
                    score(ok: bool) -> int = if ok { 1 } else { 0 };\n\
                    main() -> int =\n\
                      score(match_hhmm(5, 48, 48, 58, 48, 48)) + score(match_hhmm(5, 50, 51, 58, 53, 57))\n\
                      + score(match_hhmm(5, 50, 52, 58, 48, 48)) + score(match_hhmm(5, 49, 57, 58, 54, 48))\n\
                      + score(match_hhmm(4, 57, 58, 51, 48, 0)) + score(match_hhmm(5, 48, 57, 58, 51, 48));\n";
    verify_four_way_staged_source("corpus10-4way", hhmm_src, "int:3", "int:3")
}

#[test]
fn self_interpreter_jones_optimality_rt_jit_and_four_way_parity() -> TestRes {
    let mut interner = Interner::new();
    let (interp_mod, interp_fid) = build_self_interp_zir(&mut interner, false)?;
    let (interp_aot_mod, _) = build_self_interp_zir(&mut interner, true)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let cap = CompileCapabilityGrant::new(2, "jones-driver", StageLimits::default())
        .with_self_application(true);
    let seeds = BtaSeeds::default();
    let run_cfg = RunConfig {
        opt_level: OptLevel::Speed,
        ..RunConfig::default()
    };

    let compiler = rt_compile_second_projection(
        &SecondProjectionRequest {
            interp_zir: &interp_mod,
            interp_func: interp_fid,
            program_mask: SpecMask::from_indices(3, vec![0, 1]),
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &interner,
    )?;
    let (mut rc, mut mc) = (RtCompileCache::default(), MixResidualCache::default());
    let p0_in = [
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(0)))),
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(0)))),
        StaticInput::dynamic(),
    ];
    let RtCompileOutcome::Compiled {
        residual: p0_res, ..
    } = compiler.compile_program(&p0_in, Some(&cap), &mut rc, &mut mc, &mut interner)?
    else {
        return Err("expected compiled prog 0".into());
    };
    assert_eq!(
        p0_res
            .residual_module
            .nodes
            .iter_enumerated()
            .filter(|(_, n)| matches!(n.kind, NodeKind::Theta { .. }))
            .count(),
        0
    );
    assert!(p0_res.residual_module.nodes.len() < interp_mod.nodes.len());

    let mut engine = RtJitEngine::new(
        RtCompileCache::new(8, 1 << 20, EvictionPolicy::Lru)?,
        MixResidualCache::default(),
        atoms,
    );
    let tight = tight_fallback_cfg();
    let ctx = ReqCtx {
        m: &interp_mod,
        seeds: &seeds,
        cap: &cap,
    };
    for (prog_id, x, expected) in [(0i64, 19i64, "int:42"), (1, 19, "int:87")] {
        let inputs = [
            StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(prog_id)))),
            StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(0)))),
            StaticInput::dynamic(),
        ];
        let r_ok = ctx.req(Some(interp_fid), &inputs, RtCompileConfig::default());
        let r_fb = ctx.req(Some(interp_fid), &inputs, tight.clone());
        let arg = [KernelValue::Int(Int::from(x))];
        let (_, sr) = engine.compile_and_run(&r_ok, &arg, &mut interner, &run_cfg)?;
        let (_, fr) = engine.compile_and_run(&r_fb, &arg, &mut interner, &run_cfg)?;
        assert_eq!((sr.live_objects, sr.canonical.as_str()), (0, expected));
        assert_eq!((fr.live_objects, fr.canonical.as_str()), (0, expected));
    }

    let aot_ctx = ReqCtx {
        m: &interp_aot_mod,
        seeds: &seeds,
        cap: &cap,
    };
    let w_req = aot_ctx.req(None, &[], RtCompileConfig::default());
    let RtCompileOutcome::Compiled {
        residual: w_res, ..
    } = project_rt_compile(&w_req, &mut rc, &mut mc, &mut interner)?
    else {
        return Err("expected whole self-interp residual".into());
    };
    verify_stripped_aot_elf(
        "self-interp-aot",
        &w_res.residual_module,
        &w_res.residual_rc_plan,
        atoms,
        &interner,
        "int:42",
    )?;

    let interp_src = "step(op: int, acc: int) -> int = if op == 0 { acc * 2 } else if op == 1 { acc + 5 } else { acc - 1 };\n\
                      run3(x: int) -> int = step(2, step(1, step(0, x)));\n\
                      main() -> int = run3(19);\n";
    verify_four_way_staged_source("self-interp-4way", interp_src, "int:42", "int:42")
}

struct DiamondExec {
    demand_node: CompileNodeId,
    demand_target: CompileNodeId,
    guard: CompileNodeId,
    dead: CompileNodeId,
    yielded: AtomicUsize,
}

impl DagSettleHooks for DiamondExec {}

impl ParallelDagExecutor for DiamondExec {
    fn eval_once(&self, _: &CompileDag, item: ReadyConeItem) -> InterleaveOutcome {
        let id = item.node_id();
        if id == self.guard {
            InterleaveOutcome::PruneArms {
                guard_const: Some(ConstVal::Bool(true)),
                pruned: vec![self.dead],
            }
        } else if id == self.demand_node && self.yielded.fetch_add(1, Ordering::Relaxed) == 0 {
            InterleaveOutcome::YieldDynamicDemand {
                demands: vec![DynamicDemandReq::demand_pe(self.demand_target)],
            }
        } else if item.is_pe {
            InterleaveOutcome::SettledStatic(ConstVal::Int(Int::from(i64::from(id.0) + 1)))
        } else {
            InterleaveOutcome::SettledDynamic
        }
    }
}

fn mk_static_pat(prog: i64, trailing_dyn: usize) -> Vec<StaticInput> {
    let mut v = vec![StaticInput::clean(SpecArg::Const(ConstVal::Int(
        Int::from(prog),
    )))];
    v.resize_with(1 + trailing_dyn, StaticInput::dynamic);
    v
}

fn tight_fallback_cfg() -> RtCompileConfig {
    RtCompileConfig {
        fallback_policy: FallbackPolicy::AllowInterpreterFallback,
        ..RtCompileConfig::default()
    }
    .with_limits(StageLimits {
        work_limit: 2,
        mem_limit_bytes: 1 << 20,
    })
}

fn build_diamond_cone_dag() -> (
    CompileDag,
    Vec<u32>,
    CompileNodeId,
    CompileNodeId,
    CompileNodeId,
    CompileNodeId,
) {
    let sp = Span::synthetic();
    let (mut dag, mut uids, mut edges) = (CompileDag::new(), Vec::new(), Vec::new());
    let mut add = |kind: CompileNodeKind, name: String, uid: u32| {
        uids.push(uid);
        dag.add_node(kind, name, sp)
    };
    let pe_k = |k: u32| CompileNodeKind::EvalPe {
        expr: ExprId(k),
        def: Some(DefId(k)),
        key_hash: Digest::ZERO,
    };
    let chk_k = |d: u32, def: u32| CompileNodeKind::CheckDecl {
        decl: DeclId(d),
        def: Some(DefId(def)),
    };
    let root = add(pe_k(0), "root_pe".into(), 0);
    let mut mids = Vec::new();
    for k in 1u32..=24 {
        let pe = add(pe_k(k * 2), format!("b_pe_{k}"), k % 8);
        let chk = add(chk_k(k, 100 + k), format!("b_chk_{k}"), k % 8);
        edges.push((root, pe, EdgeKind::PeOutcome));
        edges.push((pe, chk, EdgeKind::PeOutcome));
        mids.push(chk);
    }
    let join = add(chk_k(99, 200), "diamond_join".into(), 0);
    for m in mids {
        edges.push((m, join, EdgeKind::HardDep));
    }
    let dt = add(chk_k(101, 201), "demand_target".into(), 1);
    let dn = add(chk_k(102, 202), "demand_node".into(), 2);
    let g = add(
        CompileNodeKind::GuardSelect {
            decl: DeclId(103),
            if_expr: ExprId(300),
            then_node: None,
            else_node: None,
        },
        "guard".into(),
        3,
    );
    let dead = add(
        CompileNodeKind::CheckExpr {
            decl: DeclId(103),
            expr: ExprId(301),
        },
        "dead_arm".into(),
        3,
    );
    edges.push((g, dead, EdgeKind::PeOutcome));
    drop(add);
    for (u, v, k) in edges {
        dag.add_edge(u, v, k);
    }
    (dag, uids, dn, dt, g, dead)
}

#[test]
fn parallel_heartbeat_cone_parity_1_2_4_8_workers_and_early_cutoff() -> TestRes {
    let (mut dag_s, uids_s, dn, dt, g, dead) = build_diamond_cone_dag();
    let mut sched_s = InterleaveDagScheduler::new(&dag_s, Some(&uids_s), StageLimits::default());
    let mut exec_s = DiamondExec {
        demand_node: dn,
        demand_target: dt,
        guard: g,
        dead,
        yielded: AtomicUsize::new(0),
    };
    let ref_m = sched_s.run(&mut dag_s, &mut exec_s, &SerialConeRunner)?;
    assert!(
        ref_m.base.max_check_executions <= 1 && sched_s.status(dead) == Some(&NodeStatus::Pruned)
    );

    for workers in [1usize, 2, 4, 8] {
        let runner = HeartbeatConeRunner::new(workers)?;
        let (mut dp, up, dn, dt, g, dead) = build_diamond_cone_dag();
        let mut sp_sched = InterleaveDagScheduler::new(&dp, Some(&up), StageLimits::default());
        let mut ep = DiamondExec {
            demand_node: dn,
            demand_target: dt,
            guard: g,
            dead,
            yielded: AtomicUsize::new(0),
        };
        let m = sp_sched.run(&mut dp, &mut ep, &runner)?;
        assert_eq!(m.canonical_digest, ref_m.canonical_digest);
        assert_eq!(sp_sched.statuses(), sched_s.statuses());
        assert!(m.base.max_check_executions <= 1);
    }

    // 12-unit diamond workspace compilation across 1, 2, 4, and 8 heartbeat workers!
    let units: Vec<UnitSource> = (0u32..12)
        .map(|i| UnitSource {
            unit_id: i,
            file_id: FileId(i),
            name: format!("suite_u{i}.zed"),
            source: format!(
                "K = {};\nf(a: int, b: int) -> int = (a * b + K) * 1;\nmain() -> int = f(3, {}) + (if K > 0 {{ 1 }} else {{ 0 }});\n",
                i + 1,
                i + 4
            ),
        })
        .collect();
    let mut deps = Vec::new();
    for mid in 1u32..=8 {
        deps.push((0, mid));
        deps.push((mid, if mid <= 4 { 9 } else { 10 }));
    }
    deps.push((9, 11));
    deps.push((10, 11));

    let icfg = InterleaveConfig::default();
    let ccfg = CompileConfig {
        use_prelude: false,
        ..CompileConfig::default()
    };
    let rep1 = compile_units_interleaved_parallel(
        &units,
        &deps,
        icfg,
        ccfg,
        &HeartbeatConeRunner::new(1)?,
    )?;
    assert_eq!(rep1.units.len(), 12);
    assert!(!rep1.diagnostics.has_errors() && rep1.schedule.base.max_check_executions <= 1);

    for workers in [2usize, 4, 8] {
        let mut perm = units.clone();
        perm.reverse();
        let rep = compile_units_interleaved_parallel(
            &perm,
            &deps,
            icfg,
            ccfg,
            &HeartbeatConeRunner::new(workers)?,
        )?;
        assert_eq!(rep.workspace_digest, rep1.workspace_digest);
        assert_eq!(
            rep.schedule.canonical_digest,
            rep1.schedule.canonical_digest
        );
        assert!(rep.schedule.base.max_check_executions <= 1);
        for (u1, un) in rep1.units.iter().zip(rep.units.iter()) {
            assert_eq!(u1.unit_id, un.unit_id);
            assert_eq!(u1.pre_spec_digest, un.pre_spec_digest);
            assert_eq!(u1.residual_digest, un.residual_digest);
            assert_eq!(u1.fact_wave.wave_digest, un.fact_wave.wave_digest);
            assert_eq!(u1.canonical_digest, un.canonical_digest);
        }
    }

    // InterleavedDirtyBridge Adapton early cutoff + `live_objects() == 0` teardown!
    let (interner, sp) = (Interner::new(), Span::synthetic());
    let mk_seed = |id: CanonicalSpecId, def: DefId, tag: u8, write: bool| {
        let mut f = FactSummary::empty();
        f.effects.writes_external = write;
        let ch = CanonicalSpecHash(Digest::from_bytes([tag; 32]));
        let ld = hash_settled_facts(id, ch, &f, false, false, &interner);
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
    let (leaf, mid, top) = (
        CanonicalSpecId::Base(DefId(0)),
        CanonicalSpecId::Shared(0),
        CanonicalSpecId::Base(DefId(1)),
    );
    let fw_in = FactWaveInput {
        seeds: vec![
            mk_seed(leaf, DefId(0), 1, false),
            mk_seed(mid, DefId(1), 2, false),
            mk_seed(top, DefId(2), 3, false),
        ],
        live_edges: vec![(top, mid), (mid, leaf)],
        upstream_pruned_edges: 0,
        guards: Vec::new(),
    };
    let fw_rep = run_fact_waves(&fw_in, &interner, StageLimits::default())?;
    let cache = FactWaveCache::from_wave(&fw_in, &fw_rep);
    let mut bridge = InterleavedDirtyBridge::from_fact_cache(&cache)?;
    let mut heap = RtHeap::new();
    let topo = cache.export_dirty_cone_topology();
    assert_eq!(
        bridge
            .commit_topology_wave(&mut heap, 1, &topo)?
            .evaluated_nodes
            .len(),
        2
    );
    let w2 = bridge.commit_topology_wave(&mut heap, 2, &topo)?;
    assert!(w2.evaluated_nodes.is_empty() && w2.cutoff_nodes.len() == topo.nodes.len());
    let _ = bridge.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
