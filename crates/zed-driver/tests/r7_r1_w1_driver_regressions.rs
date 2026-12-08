//! End-to-end Layer-4 Cranelift JIT, stripped AOT ELF, and 4-way differential
//! parity regressions for `zed-stage` and `zed-driver`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::effects::FactSummary;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    InterleavedDirtyBridge, MAX_STANDALONE_AOT_BYTES, OracleConfig, RtJitEngine, RunConfig,
    format_word_canonical, format_word_surface, inspect_elf64, run_zir_jit, verify_differential,
};
use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_kernel::{Closure, TermId, Value as KernelValue};
use zed_num::Int;
use zed_resolve::DefId;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext, RtHeap};
use zed_span::Span;
use zed_stage::bta::BtaSeeds;
use zed_stage::fact_wave::{
    FactWaveCache, FactWaveInput, SpecFactSeed, hash_settled_facts, run_fact_waves,
};
use zed_stage::grammar_mix::stage_user_grammar_source;
use zed_stage::mix::{MixConfig, mix_module};
use zed_stage::rt_compile::{
    CompileCapabilityGrant, EvictionPolicy, FallbackPolicy, InputTaint, RtCompileCache,
    RtCompileConfig, RtCompileOutcome, RtCompileRequest, StaticInput, project_rt_compile,
};
use zed_stage::{CanonicalSpecHash, CanonicalSpecId, MixResidualCache, SpecArg, StageLimits};
use zed_syntax::user_grammar::{CORPUS_JSON_GRAMMAR_SOURCE, CORPUS_RPC_GRAMMAR_SOURCE};
use zed_zir::{
    ApplyTarget, ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec,
    EdgeFact, ForkMode, FuncId, JoinMode, ModuleBuilder, ParForkEmitSpec, ParamSpec, PrimOp,
    RegionKind, WorkQuantum, ZirModule, ZirType, plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: std::path::PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zed-r7-r1-w1-drv-{tag}-{}-{seq}",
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

fn verify_stripped_aot_module(
    tag: &str,
    module: &ZirModule,
    interner: &mut Interner,
    expected_stdout: &str,
) -> TestRes {
    let rc_plan = plan_module_rc(module)?;
    let atoms = AtomTable::from_interner(interner);
    let tmp = TempDir::new(tag)?;
    let exe_path = tmp.path.join(tag);
    let obj = emit_module_object(
        module,
        &rc_plan,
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
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for f in ["zed_check", "zed_stage", "zed_syntax", "cranelift"] {
            assert!(!sym.contains(f), "[{tag}] leaked symbol `{sym}`");
        }
    }
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT ELF failed: {out:?}");
    assert_eq!(
        String::from_utf8(out.stdout)?.trim_end_matches('\n'),
        expected_stdout
    );
    Ok(())
}

fn add_flag_id_fn(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    val_f: &EdgeFact,
    sp: Span,
) -> Result<FuncId, Box<dyn Error>> {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (fid, reg, ps) = b.begin_function(
        interner.intern(name),
        &[ParamSpec::new(bool_f), ParamSpec::new(val_f.clone())],
        false,
        sp,
    )?;
    b.set_region_results(reg, &[ps[1]])?;
    b.emit_return(reg, &[ps[1]], sp)?;
    Ok(fid)
}

#[test]
fn mix_type_distinct_spec_runs_identically_in_pre_and_post_pe_jit() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let (bool_f, int_f, str_f) = (
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Str),
    );
    let mut b = ModuleBuilder::new();
    let id_int = add_flag_id_fn(&mut b, &mut interner, "id_int", &int_f, sp)?;
    let id_str = add_flag_id_fn(&mut b, &mut interner, "id_str", &str_f, sp)?;
    let (main_f, rm, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    let (_, kt) = b.emit_const(rm, ConstVal::Bool(true), bool_f, sp)?;
    let (_, k42) = b.emit_const(rm, ConstVal::Int(Int::from(42)), int_f.clone(), sp)?;
    let (_, ks) = b.emit_const(rm, ConstVal::Str("hello".into()), str_f.clone(), sp)?;
    let (_, oi) = b.emit_apply(rm, ApplyTarget::Direct(id_int), &[kt, k42], &[int_f], sp)?;
    let (_, os) = b.emit_apply(rm, ApplyTarget::Direct(id_str), &[kt, ks], &[str_f], sp)?;
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Str]));
    let (_, tup) = b.emit_prim(rm, PrimOp::TupleMake, &[oi[0], os[0]], tup_f, sp)?;
    b.set_region_results(rm, &[tup])?;
    b.emit_return(rm, &[tup], sp)?;
    b.set_entry(main_f);
    let pre = b.finish();
    validate_module(&pre)?;
    let post = mix_module(
        &pre,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?
    .residual
    .residual_module;
    validate_module(&post)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let run_cfg = RunConfig::default();
    let pre_out = run_zir_jit(
        &pre,
        &plan_module_rc(&pre)?,
        atoms,
        &interner,
        &run_cfg,
        None,
    )?;
    let post_out = run_zir_jit(
        &post,
        &plan_module_rc(&post)?,
        atoms,
        &interner,
        &run_cfg,
        None,
    )?;
    assert_eq!(pre_out.canonical, "tuple:(int:42,str:\"hello\")");
    assert_eq!(post_out.canonical, pre_out.canonical);
    assert_eq!((pre_out.live_objects, post_out.live_objects), (0, 0));
    Ok(())
}

#[test]
fn absorbing_traps_four_way_differential_parity() -> TestRes {
    let cases = [
        (
            "mul_zero_lhs",
            "f(d: int) -> int | #divByZero = 0 * (1 div d);\nmain() -> int | #divByZero = f(0);\n",
        ),
        (
            "mul_zero_rhs",
            "f(d: int) -> int | #divByZero = (1 div d) * 0;\nmain() -> int | #divByZero = f(0);\n",
        ),
        (
            "sub_self_trap",
            "f(d: int) -> int | #divByZero = { local q = 1 div d; q - q };\nmain() -> int | #divByZero = f(0);\n",
        ),
    ];
    let cfg = OracleConfig::default();
    for (tag, src) in cases {
        let rep = verify_differential(tag, src, &cfg)?;
        assert!(
            rep.kernel_canonical.starts_with("atom:"),
            "[{tag}] {}",
            rep.kernel_canonical
        );
        assert_eq!(
            rep.jit_pre_pe_canonical, rep.kernel_canonical,
            "[{tag}] pre-pe"
        );
        assert_eq!(
            rep.jit_post_pe_canonical, rep.kernel_canonical,
            "[{tag}] post-pe"
        );
        assert_eq!(rep.aot_canonical, rep.kernel_canonical, "[{tag}] aot");
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    }
    Ok(())
}

fn add_guarded_par_fork(
    b: &mut ModuleBuilder,
    body: zed_zir::RegionId,
    guard: zed_zir::ValueId,
    x10: zed_zir::ValueId,
    sp: Span,
) -> Result<Vec<zed_zir::ValueId>, Box<dyn Error>> {
    let int_f = EdgeFact::typed(ZirType::Int);
    let (b0, p0) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, k5) = b.emit_const(b0, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
    let (_, r0) = b.emit_prim(b0, PrimOp::Add, &[p0[0], k5], int_f.clone(), sp)?;
    b.set_region_results(b0, &[r0])?;
    let (b1, p1) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, k3) = b.emit_const(b1, ConstVal::Int(Int::from(3)), int_f.clone(), sp)?;
    let (_, r1) = b.emit_prim(b1, PrimOp::Mul, &[p1[0], k3], int_f.clone(), sp)?;
    b.set_region_results(b1, &[r1])?;
    Ok(b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Guarded,
            spec_arm_mask: 0,
            guard: Some(guard),
            forwarded_inputs: &[x10],
            branches: &[b0, b1],
            branch_quanta: vec![WorkQuantum::constant(40, 60, 0); 2],
            out_facts: &[int_f.clone(), int_f],
            spec_mem_headroom_pct: 10,
            cryptosafe: false,
        },
        sp,
    )?
    .1)
}

fn build_par_dag_entry_module(interner: &mut Interner) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (main_f, body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    let (_, g_true) = b.emit_const(
        body,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, x10) = b.emit_const(body, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (_, y7) = b.emit_const(body, ConstVal::Int(Int::from(7)), int_f.clone(), sp)?;
    let pf = add_guarded_par_fork(&mut b, body, g_true, x10, sp)?;
    let (c0, c0p) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(int_f.clone())])?;
    let (_, k2) = b.emit_const(c0, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, c0r) = b.emit_prim(c0, PrimOp::Add, &[c0p[0], k2], int_f.clone(), sp)?;
    b.set_region_results(c0, &[c0r])?;
    let (c1, c1p) = b.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, c1r) = b.emit_prim(c1, PrimOp::Add, &[c1p[0], c1p[1]], int_f.clone(), sp)?;
    b.set_region_results(c1, &[c1r])?;
    let q = WorkQuantum::constant(40, 60, 0);
    let (_, dag) = b.emit_dag_schedule(
        body,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Guarded,
            guard: Some(g_true),
            outer_inputs: &[pf[0], y7],
            chunks: vec![
                DagChunkMeta {
                    region: c0,
                    quantum: q,
                    heft_rank: 20,
                    lpt_rank: 20,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: c1,
                    quantum: q,
                    heft_rank: 10,
                    lpt_rank: 10,
                    heft_lane: 1,
                    input_sources: vec![
                        DagInputSource::ChunkOutput {
                            chunk: 0,
                            result_idx: 0,
                        },
                        DagInputSource::OuterInput(1),
                    ],
                    result_count: 1,
                },
            ],
            edges: vec![DagChunkEdge {
                from_chunk: 0,
                to_chunk: 1,
            }],
            output_sources: vec![(1, 0)],
            out_facts: std::slice::from_ref(&int_f),
        },
        sp,
    )?;
    let (_, sum) = b.emit_prim(body, PrimOp::Add, &[dag[0], pf[1]], int_f, sp)?;
    b.set_region_results(body, &[sum])?;
    b.emit_return(body, &[sum], sp)?;
    b.set_entry(main_f);
    Ok(b.finish())
}

#[test]
fn par_fork_and_dag_schedule_match_between_pre_and_post_mix_jit() -> TestRes {
    let mut interner = Interner::new();
    let pre = build_par_dag_entry_module(&mut interner)?;
    let post = mix_module(
        &pre,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?
    .residual
    .residual_module;

    let atoms = AtomTable::from_interner(&mut interner);
    let cfg = RunConfig::default();
    let r_pre = run_zir_jit(&pre, &plan_module_rc(&pre)?, atoms, &interner, &cfg, None)?;
    let r_post = run_zir_jit(&post, &plan_module_rc(&post)?, atoms, &interner, &cfg, None)?;
    assert_eq!(r_pre.canonical, "int:54");
    assert_eq!(r_post.canonical, "int:54");
    assert_eq!(r_pre.live_objects, 0);
    assert_eq!(r_post.live_objects, 0);
    Ok(())
}

fn mk_fact_seed(
    id: CanonicalSpecId,
    def: DefId,
    tag: u8,
    write: bool,
    int: &Interner,
) -> SpecFactSeed {
    let mut lf = FactSummary::empty();
    lf.effects.writes_external = write;
    let ch = CanonicalSpecHash(Digest::from_bytes([tag; 32]));
    let ld = hash_settled_facts(id, ch, &lf, false, false, int);
    SpecFactSeed {
        id,
        source_def: def,
        canonical_hash: ch,
        local_fact_digest: ld,
        local_facts: lf,
        merged_keys: Vec::new(),
        is_cryptosafe: false,
        clears_taints: false,
        has_pe_barrier: true,
        span: Span::synthetic(),
    }
}

#[test]
fn dirty_bridge_propagates_interior_and_sink_scc_edits() -> TestRes {
    let interner = Interner::new();
    let (leaf, mid, top) = (
        CanonicalSpecId::Base(DefId(0)),
        CanonicalSpecId::Shared(0),
        CanonicalSpecId::Base(DefId(1)),
    );
    let input = FactWaveInput {
        seeds: vec![
            mk_fact_seed(leaf, DefId(0), 1, false, &interner),
            mk_fact_seed(mid, DefId(1), 2, false, &interner),
            mk_fact_seed(top, DefId(2), 3, false, &interner),
        ],
        live_edges: vec![(top, mid), (mid, leaf)],
        upstream_pruned_edges: 0,
        guards: Vec::new(),
    };
    let rep = run_fact_waves(&input, &interner, StageLimits::default())?;
    let mut cache = FactWaveCache::from_wave(&input, &rep);
    let mut bridge = InterleavedDirtyBridge::from_fact_cache(&cache)?;
    let mut heap = RtHeap::new();
    let t1 = cache.export_dirty_cone_topology();
    assert_eq!(
        bridge
            .commit_topology_wave(&mut heap, 1, &t1)?
            .evaluated_nodes
            .len(),
        2
    );
    let w2 = bridge.commit_topology_wave(&mut heap, 2, &t1)?;
    assert!(w2.evaluated_nodes.is_empty() && w2.cutoff_nodes.len() == 3);

    let _ = cache.apply_incremental_wave(
        &[mk_fact_seed(mid, DefId(1), 22, true, &interner)],
        None,
        &interner,
        StageLimits::default(),
    )?;
    let t3 = cache.export_dirty_cone_topology();
    assert_eq!(
        bridge
            .commit_topology_wave(&mut heap, 3, &t3)?
            .evaluated_nodes
            .len(),
        2
    );

    let _ = cache.apply_incremental_wave(
        &[mk_fact_seed(top, DefId(2), 33, true, &interner)],
        None,
        &interner,
        StageLimits::default(),
    )?;
    let t4 = cache.export_dirty_cone_topology();
    assert_eq!(
        bridge
            .commit_topology_wave(&mut heap, 4, &t4)?
            .evaluated_nodes
            .len(),
        1
    );
    let w5 = bridge.commit_topology_wave(&mut heap, 5, &t4)?;
    assert!(w5.evaluated_nodes.is_empty() && w5.cutoff_nodes.len() == 3);
    bridge.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

struct CollMod {
    module: ZirModule,
    f_arr: FuncId,
    f_set: FuncId,
    f_nest: FuncId,
    sym_arr: SymId,
    sym_set: SymId,
}

fn emit_nested_coll_func(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    f_arr: SymId,
    f_set: SymId,
    sp: Span,
) -> Result<FuncId, Box<dyn Error>> {
    let int_f = EdgeFact::typed(ZirType::Int);
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let set_ty = ZirType::Set(Box::new(ZirType::Int));
    let map_ty = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let rec_ty = ZirType::Record(vec![(f_arr, arr_ty.clone()), (f_set, set_ty.clone())]);
    let (fid, r, p) = b.begin_function(
        interner.intern("f_nested"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(EdgeFact::typed(map_ty)),
            ParamSpec::new(EdgeFact::typed(ZirType::Tuple(vec![
                arr_ty.clone(),
                set_ty.clone(),
            ]))),
            ParamSpec::new(EdgeFact::typed(rec_ty)),
            ParamSpec::new(EdgeFact::typed(ZirType::Union(vec![
                arr_ty.clone(),
                ZirType::Int,
            ]))),
            ParamSpec::new(EdgeFact::typed(ZirType::Union(vec![
                set_ty.clone(),
                ZirType::Bool,
            ]))),
        ],
        true,
        sp,
    )?;
    let (_, mv) = b.emit_prim(r, PrimOp::MapGet, &[p[1], p[0]], int_f.clone(), sp)?;
    let (_, ta) = b.emit_prim(
        r,
        PrimOp::TupleGet(0),
        &[p[2]],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, tal) = b.emit_prim(r, PrimOp::ArrayLen, &[ta], int_f.clone(), sp)?;
    let (_, ts) = b.emit_prim(
        r,
        PrimOp::TupleGet(1),
        &[p[2]],
        EdgeFact::typed(set_ty.clone()),
        sp,
    )?;
    let (_, tsl) = b.emit_prim(r, PrimOp::SetLen, &[ts], int_f.clone(), sp)?;
    let (_, ra) = b.emit_prim(
        r,
        PrimOp::RecordGet(f_arr),
        &[p[3]],
        EdgeFact::typed(arr_ty),
        sp,
    )?;
    let (_, ral) = b.emit_prim(r, PrimOp::ArrayLen, &[ra], int_f.clone(), sp)?;
    let (_, rsv) = b.emit_prim(
        r,
        PrimOp::RecordGet(f_set),
        &[p[3]],
        EdgeFact::typed(set_ty),
        sp,
    )?;
    let (_, rsl) = b.emit_prim(r, PrimOp::SetLen, &[rsv], int_f.clone(), sp)?;
    let (_, ual) = b.emit_prim(r, PrimOp::ArrayLen, &[p[4]], int_f.clone(), sp)?;
    let (_, usl) = b.emit_prim(r, PrimOp::SetLen, &[p[5]], int_f.clone(), sp)?;
    let mut acc = mv;
    for v in [tal, tsl, ral, rsl, ual, usl] {
        acc = b.emit_prim(r, PrimOp::Add, &[acc, v], int_f.clone(), sp)?.1;
    }
    b.set_region_results(r, &[acc])?;
    b.emit_return(r, &[acc], sp)?;
    Ok(fid)
}

fn build_typed_collection_jit_module(interner: &mut Interner) -> Result<CollMod, Box<dyn Error>> {
    let sp = Span::synthetic();
    let (int_f, bool_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let set_ty = ZirType::Set(Box::new(ZirType::Int));
    let (f_arr, f_set) = (interner.intern("arr"), interner.intern("set"));
    let mut b = ModuleBuilder::new();
    let (f_arr_id, r_a, p_a) = b.begin_function(
        interner.intern("f_arr_ops"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(EdgeFact::typed(arr_ty.clone())),
        ],
        true,
        sp,
    )?;
    let (_, pushed) = b.emit_prim(
        r_a,
        PrimOp::ArrayPush,
        &[p_a[1], p_a[0]],
        EdgeFact::typed(arr_ty),
        sp,
    )?;
    let (_, alen) = b.emit_prim(r_a, PrimOp::ArrayLen, &[pushed], int_f.clone(), sp)?;
    b.set_region_results(r_a, &[alen])?;
    b.emit_return(r_a, &[alen], sp)?;
    let (f_set_id, r_s, p_s) = b.begin_function(
        interner.intern("f_set_ops"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(EdgeFact::typed(set_ty.clone())),
        ],
        true,
        sp,
    )?;
    let (_, has_k) = b.emit_prim(r_s, PrimOp::SetContains, &[p_s[1], p_s[0]], bool_f, sp)?;
    let (_, ins) = b.emit_prim(
        r_s,
        PrimOp::SetInsert,
        &[p_s[1], p_s[0]],
        EdgeFact::typed(set_ty),
        sp,
    )?;
    let (_, slen) = b.emit_prim(r_s, PrimOp::SetLen, &[ins], int_f, sp)?;
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Bool, ZirType::Int]));
    let (_, out_s) = b.emit_prim(r_s, PrimOp::TupleMake, &[has_k, slen], tup_f, sp)?;
    b.set_region_results(r_s, &[out_s])?;
    b.emit_return(r_s, &[out_s], sp)?;
    let f_nest_id = emit_nested_coll_func(&mut b, interner, f_arr, f_set, sp)?;
    b.set_entry(f_arr_id);
    Ok(CollMod {
        module: b.finish(),
        f_arr: f_arr_id,
        f_set: f_set_id,
        f_nest: f_nest_id,
        sym_arr: f_arr,
        sym_set: f_set,
    })
}

fn check_arr_and_set_both_modes(
    engine: &mut RtJitEngine,
    cm: &CollMod,
    kv_arr: &KernelValue,
    kv_set: &KernelValue,
    cap: &CompileCapabilityGrant,
    interner: &mut Interner,
) -> TestRes {
    let (seeds, run_cfg) = (BtaSeeds::default(), RunConfig::default());
    for allow_direct in [false, true] {
        let cfg = RtCompileConfig {
            limits: if allow_direct {
                StageLimits {
                    work_limit: 1,
                    ..StageLimits::default()
                }
            } else {
                StageLimits::default()
            },
            fallback_policy: if allow_direct {
                FallbackPolicy::AllowInterpreterFallback
            } else {
                FallbackPolicy::FailClosed
            },
            ..RtCompileConfig::default()
        };
        let req_a = RtCompileRequest {
            pre_spec: &cm.module,
            target: Some(cm.f_arr),
            static_inputs: &[
                StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(40)))),
                StaticInput::clean(SpecArg::Dynamic),
            ],
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(cap),
            config: cfg.clone(),
        };
        let (_, out_a) =
            engine.compile_and_run(&req_a, std::slice::from_ref(kv_arr), interner, &run_cfg)?;
        assert_eq!((out_a.canonical.as_str(), out_a.live_objects), ("int:4", 0));
        let req_s = RtCompileRequest {
            pre_spec: &cm.module,
            target: Some(cm.f_set),
            static_inputs: &[
                StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(7)))),
                StaticInput::clean(SpecArg::Dynamic),
            ],
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(cap),
            config: cfg,
        };
        let (_, out_s) =
            engine.compile_and_run(&req_s, std::slice::from_ref(kv_set), interner, &run_cfg)?;
        assert_eq!(
            (out_s.canonical.as_str(), out_s.live_objects),
            ("tuple:(bool:true,int:2)", 0)
        );
    }
    Ok(())
}

#[test]
fn rt_compile_jit_marshals_typed_arrays_sets_maps_records_and_rolls_back_errors() -> TestRes {
    let mut interner = Interner::new();
    let cm = build_typed_collection_jit_module(&mut interner)?;
    validate_module(&cm.module)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let cap = CompileCapabilityGrant::new(1, "host", StageLimits::default());
    let mut engine = RtJitEngine::new(
        RtCompileCache::new(8, 1 << 20, EvictionPolicy::Lru)?,
        MixResidualCache::default(),
        atoms,
    );
    let kv_arr = KernelValue::Tuple(vec![
        KernelValue::Int(Int::from(10)),
        KernelValue::Int(Int::from(20)),
        KernelValue::Int(Int::from(30)),
    ]);
    let kv_set = KernelValue::Family(BTreeMap::from([
        (KernelValue::Int(Int::from(7)), KernelValue::Unit),
        (KernelValue::Int(Int::from(9)), KernelValue::Unit),
    ]));
    check_arr_and_set_both_modes(&mut engine, &cm, &kv_arr, &kv_set, &cap, &mut interner)?;

    let kv_map = KernelValue::Family(BTreeMap::from([(
        KernelValue::Int(Int::from(1)),
        KernelValue::Int(Int::from(100)),
    )]));
    let kv_tup = KernelValue::Tuple(vec![kv_arr.clone(), kv_set.clone()]);
    let kv_rec = KernelValue::Record(BTreeMap::from([
        (cm.sym_arr, kv_arr.clone()),
        (cm.sym_set, kv_set.clone()),
    ]));
    let mut si6 = vec![StaticInput::clean(SpecArg::Dynamic); 6];
    si6[0] = StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(1))));
    let req_n = RtCompileRequest {
        pre_spec: &cm.module,
        target: Some(cm.f_nest),
        static_inputs: &si6,
        source_taint: InputTaint::Clean,
        seeds: &BtaSeeds::default(),
        capability: Some(&cap),
        config: RtCompileConfig::default(),
    };
    let (_, out_n) = engine.compile_and_run(
        &req_n,
        &[kv_map, kv_tup, kv_rec, kv_arr, kv_set],
        &mut interner,
        &RunConfig::default(),
    )?;
    assert_eq!(
        (out_n.canonical.as_str(), out_n.live_objects),
        ("int:115", 0)
    );
    verify_collection_error_rollbacks(&mut engine, &cm, &cap, &mut interner)
}

fn verify_collection_error_rollbacks(
    engine: &mut RtJitEngine,
    cm: &CollMod,
    cap: &CompileCapabilityGrant,
    interner: &mut Interner,
) -> TestRes {
    let (seeds, run_cfg) = (BtaSeeds::default(), RunConfig::default());
    let bad_val = KernelValue::Closure(Closure {
        params: vec![interner.intern("x")],
        body: TermId(0),
        captures: BTreeMap::new(),
    });
    let si2 = [
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(1)))),
        StaticInput::clean(SpecArg::Dynamic),
    ];
    let mut expect_err = |fid: FuncId, si: &[StaticInput], args: &[KernelValue]| {
        let req = RtCompileRequest {
            pre_spec: &cm.module,
            target: Some(fid),
            static_inputs: si,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(cap),
            config: RtCompileConfig::default(),
        };
        assert!(
            engine
                .compile_and_run(&req, args, interner, &run_cfg)
                .is_err()
        );
    };
    let k1 = KernelValue::Int(Int::from(1));
    expect_err(
        cm.f_arr,
        &si2,
        &[KernelValue::Tuple(vec![k1.clone(), bad_val.clone()])],
    );
    expect_err(
        cm.f_set,
        &si2,
        &[KernelValue::Family(BTreeMap::from([
            (k1.clone(), KernelValue::Unit),
            (bad_val.clone(), KernelValue::Unit),
        ]))],
    );
    let mut si6 = vec![StaticInput::clean(SpecArg::Dynamic); 6];
    si6[0] = StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(1))));
    let empty_t = KernelValue::Tuple(vec![
        KernelValue::Tuple(Vec::new()),
        KernelValue::Family(BTreeMap::new()),
    ]);
    let bad_map_v = BTreeMap::from([(k1.clone(), bad_val.clone())]);
    let bad_rec = BTreeMap::from([
        (cm.sym_arr, KernelValue::Tuple(vec![k1])),
        (cm.sym_set, bad_val),
    ]);
    for mv in [bad_map_v, BTreeMap::new()] {
        let args = [
            KernelValue::Family(mv),
            empty_t.clone(),
            KernelValue::Record(bad_rec.clone()),
            KernelValue::Tuple(Vec::new()),
            KernelValue::Family(BTreeMap::new()),
        ];
        expect_err(cm.f_nest, &si6, &args);
    }
    Ok(())
}

fn find_func(
    module: &ZirModule,
    interner: &Interner,
    name: &str,
) -> Result<FuncId, Box<dyn Error>> {
    module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, fdef)| (interner.resolve(fdef.name) == Some(name)).then_some(fid))
        .ok_or_else(|| format!("function `{name}` not found").into())
}

fn eval_parser_bytes_jit(
    jit: &JitModule,
    fid: FuncId,
    input: &[u8],
    interner: &Interner,
) -> Result<(String, String), Box<dyn Error>> {
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let bw = rt.heap.alloc_bytes_owned(input)?;
    let out = jit.call_func_owned(fid, &mut rt, &[&bw]);
    rt.heap.release(bw)?;
    let word = out?;
    let wref = word.as_ref(&rt.heap)?;
    let canon = format_word_canonical(&rt, wref);
    let surf = format_word_surface(&rt, wref, interner);
    rt.heap.release(word)?;
    assert_eq!(rt.heap.live_objects(), 0, "leaked on {input:?} ({surf})");
    Ok((canon, surf))
}

fn compile_jit_speed(
    module: &ZirModule,
    interner: &mut Interner,
) -> Result<JitModule, Box<dyn Error>> {
    let rc = plan_module_rc(module)?;
    let cfg = JitConfig {
        atoms: AtomTable::from_interner(interner),
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    Ok(JitModule::compile(module, &rc, cfg)?)
}

fn run_grammar_accept_reject_both_pre_and_post_pe(
    src: &str,
    fn_name: &str,
    accepts: &[&[u8]],
    rejects: &[&[u8]],
) -> TestRes {
    let mut plan = stage_user_grammar_source(src, StageLimits::default())?;
    validate_module(&plan.parser_zir)?;
    let pre_jit = compile_jit_speed(&plan.parser_zir, &mut plan.zir_interner)?;
    let pre_fid = find_func(&plan.parser_zir, &plan.zir_interner, fn_name)?;
    let mut mix_int = plan.zir_interner.clone();
    let post = mix_module(
        &plan.parser_zir,
        &BtaSeeds::default(),
        &mut mix_int,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?
    .residual
    .residual_module;
    validate_module(&post)?;
    let post_jit = compile_jit_speed(&post, &mut mix_int)?;
    let post_fid = find_func(&post, &mix_int, fn_name)?;
    for (expect_err, list) in [(false, accepts), (true, rejects)] {
        for &inp in list {
            let (c_pre, s_pre) = eval_parser_bytes_jit(&pre_jit, pre_fid, inp, &plan.zir_interner)?;
            let (c_post, s_post) = eval_parser_bytes_jit(&post_jit, post_fid, inp, &mix_int)?;
            assert_eq!((&c_pre, &s_pre), (&c_post, &s_post));
            assert_eq!(
                s_pre.starts_with("#syntaxError("),
                expect_err,
                "{fn_name} on {inp:?}: {s_pre}"
            );
        }
    }
    Ok(())
}

#[test]
fn staged_grammar_parser_zir_accepts_valid_and_rejects_invalid_inputs_in_jit_and_aot() -> TestRes {
    run_grammar_accept_reject_both_pre_and_post_pe(
        CORPUS_JSON_GRAMMAR_SOURCE,
        "Json__parse_text",
        &[
            br#"{"a": 1, "b": [true, false, null], "c": {"d": "x y"}}"#,
            br#"[1, -2.5, "three", [], {}]"#,
            br#"null"#,
        ],
        &[br#"{"a": 1"#, br#"true trailing"#, br#"{"bad": nope}"#, b""],
    )?;
    run_grammar_accept_reject_both_pre_and_post_pe(
        CORPUS_RPC_GRAMMAR_SOURCE,
        "Response__parse_text",
        &[b"AAPL=182", b"MSFT = 415", b"missing:FOO"],
        &[b"AAPL=", b"=182", b"missing:", b"AAPL=182x"],
    )?;
    let lr_src = "type Num = Utf8String matching grammar { digit+ };\n\
        struct AddExpr grammar { lhs: Expr \"+\" rhs: Atom }\n\
        struct Atom grammar { n: Num }\n\
        type Expr = AddExpr | Atom;";
    run_grammar_accept_reject_both_pre_and_post_pe(
        lr_src,
        "Expr__parse_text",
        &[b"1", b"1+2", b"1 + 2 + 34"],
        &[b"+1", b"1+", b"1++2", b"abc"],
    )?;
    let bin_src = "struct WireFrame grammar { bytes(0xCA, 0xFE) \
        hi: u8 with bits(4) with bitorder(#msb) lo: u8 with bits(4) with bitorder(#msb) \
        tag: u8 val: u16 with endian(#big) mark: u8 with at(6) tail: u8* with terminated(0) }";
    let valid_wire: &[u8] = &[0xCA, 0xFE, 0x3A, 0x01, 0x12, 0x34, 0x99, b'o', b'k', 0x00];
    let bad_magic: &[u8] = &[0xCA, 0xFF, 0x3A, 0x01, 0x12, 0x34, 0x99, b'o', b'k', 0x00];
    let missing_nul: &[u8] = &[0xCA, 0xFE, 0x3A, 0x01, 0x12, 0x34, 0x99, b'o', b'k'];
    let extra_tail: &[u8] = &[0xCA, 0xFE, 0x3A, 0x01, 0x12, 0x34, 0x99, 0x00, 0x01];
    run_grammar_accept_reject_both_pre_and_post_pe(
        bin_src,
        "WireFrame__parse_bytes",
        &[valid_wire],
        &[bad_magic, missing_nul, extra_tail, &[0xCA, 0xFE]],
    )?;
    let rich_src = "type W = Utf8String matching grammar { alnum+ };\n\
        type Sp = Utf8String matching grammar { \"[\" space+ \"]\" };\n\
        type Ch = Utf8String matching grammar { \"'\" any \"'\" };\n\
        struct AllText grammar { (\"a\" x: int b: bool d: f64 f: f32) | (\"ab\" y: W s: Sp? \":\" c: Ch with alt(w)) }";
    run_grammar_accept_reject_both_pre_and_post_pe(
        rich_src,
        "AllText__parse_text",
        &[
            b"a -42 true 3.14 1.5",
            b"a 0 false 7 8.25",
            b"ab x [ ] : 'X'",
        ],
        &[b"a 42 maybe 3.14 1.5", b"zz"],
    )?;
    verify_staged_json_parser_aot_parity()
}

fn verify_staged_json_parser_aot_parity() -> TestRes {
    let mut plan = stage_user_grammar_source(CORPUS_JSON_GRAMMAR_SOURCE, StageLimits::default())?;
    let json_fid = find_func(&plan.parser_zir, &plan.zir_interner, "Json__parse_text")?;
    let pre_jit = compile_jit_speed(&plan.parser_zir, &mut plan.zir_interner)?;
    let cap = CompileCapabilityGrant::new(1, "aot-host", StageLimits::default());
    let seeds = BtaSeeds::default();
    for (tag, sample, expect_err) in [
        ("json_ok", br#"{"k":[1,true,"a b"]}"#.as_slice(), false),
        ("json_bad", br#"{"k":[1,"#.as_slice(), true),
    ] {
        let (pre_canon, pre_surf) =
            eval_parser_bytes_jit(&pre_jit, json_fid, sample, &plan.zir_interner)?;
        assert_eq!(pre_surf.starts_with("#syntaxError("), expect_err);
        let mut mix_int = plan.zir_interner.clone();
        let si = [StaticInput::clean(SpecArg::Const(ConstVal::Bytes(
            sample.to_vec(),
        )))];
        let req = RtCompileRequest {
            pre_spec: &plan.parser_zir,
            target: Some(json_fid),
            static_inputs: &si,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        };
        let RtCompileOutcome::Compiled {
            residual,
            target_func,
            surviving_params,
            ..
        } = project_rt_compile(
            &req,
            &mut RtCompileCache::default(),
            &mut MixResidualCache::default(),
            &mut mix_int,
        )?
        else {
            return Err("expected compiled artifact".into());
        };
        assert!(surviving_params.is_empty());
        let mut aot_mod = residual.residual_module;
        aot_mod.entry = target_func;
        validate_module(&aot_mod)?;
        let atoms = AtomTable::from_interner(&mut mix_int);
        let rc = plan_module_rc(&aot_mod)?;
        let post_r = run_zir_jit(&aot_mod, &rc, atoms, &mix_int, &RunConfig::default(), None)?;
        assert_eq!(
            (post_r.canonical, post_r.live_objects),
            (pre_canon.clone(), 0)
        );
        verify_stripped_aot_module(tag, &aot_mod, &mut mix_int, &pre_canon)?;
    }
    Ok(())
}
