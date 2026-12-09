//! Round-2 `#1077` regressions for `zed-stage::bta::reach_wire` / `reach_par`
//! exact `ParFork` and `DagSchedule` binding-time and secret dependency wiring
//! (`R7-02b/par-fork-plan`, P0-5).

#![forbid(unsafe_code)]

use zed_check::check_module_source;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_stage::bta::{BtaConfig, BtaSeeds, StageLevel, analyze_bta};
use zed_stage::{
    BindingTime, CompileDag, PureFnTable, StageLimits, compile_unit_interleaved,
    extract_staged_bta_seeds, specialize_unit,
};
use zed_zir::{
    ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, EdgeFact, ForkMode,
    JoinMode, ModuleBuilder, ParForkEmitSpec, ParamSpec, PrimOp, RegionKind, WorkQuantum, ZirType,
    validate_module,
};

#[test]
fn p0_5_bta_guarded_par_fork_all_and_spec_select_exact_wiring() {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();

    // params: (0: guard [Dynamic+Secret], 1: static_a [Static], 2: dyn_b [Dynamic])
    let (fid, body, ps) = b
        .begin_function(
            interner.intern("bta_pf"),
            &[
                ParamSpec::typed(None, ZirType::Bool),
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
            true,
            sp,
        )
        .expect("fn");
    b.set_entry(fid);

    // Branch 0 uses param 0 (forwarded `static_a`, MUST NOT be shifted by guard!).
    let (b0, b0p) = b
        .create_region(
            RegionKind::ParForkBranch,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("b0");
    let (_, k1) = b
        .emit_const(
            b0,
            ConstVal::Int(1.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("k1");
    let (_, b0_res) = b
        .emit_prim(
            b0,
            PrimOp::Add,
            &[b0p[0], k1],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("b0_res");
    b.set_region_results(b0, &[b0_res]).expect("b0r");

    // Branch 1 uses param 1 (forwarded `dyn_b`).
    let (b1, b1p) = b
        .create_region(
            RegionKind::ParForkBranch,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("b1");
    let (_, k2) = b
        .emit_const(
            b1,
            ConstVal::Int(2.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("k2");
    let (_, b1_res) = b
        .emit_prim(
            b1,
            PrimOp::Add,
            &[b1p[1], k2],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("b1_res");
    b.set_region_results(b1, &[b1_res]).expect("b1r");

    let (_, pf_outs) = b
        .emit_par_fork(
            body,
            ParForkEmitSpec {
                join_mode: JoinMode::All,
                fork_mode: ForkMode::Guarded,
                spec_arm_mask: 0,
                guard: Some(ps[0]),
                forwarded_inputs: &[ps[1], ps[2]],
                branches: &[b0, b1],
                branch_quanta: vec![
                    WorkQuantum::constant(40, 60, 0),
                    WorkQuantum::constant(40, 60, 0),
                ],
                out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
                spec_mem_headroom_pct: 0,
                cryptosafe: false,
            },
            sp,
        )
        .expect("pf_all");

    // SpeculativeSelect with dynamic condition `ps[2] > 0` and static arms `10` / `20`.
    let (sc, scp) = b
        .create_region(
            RegionKind::ParForkBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("sc");
    let (_, z) = b
        .emit_const(
            sc,
            ConstVal::Int(0.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("z");
    let (_, sc_res) = b
        .emit_prim(
            sc,
            PrimOp::Gt,
            &[scp[0], z],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("gt");
    b.set_region_results(sc, &[sc_res]).expect("scr");

    let (sa0, _) = b
        .create_region(
            RegionKind::ParForkBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("sa0");
    let (_, v10) = b
        .emit_const(
            sa0,
            ConstVal::Int(10.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("10");
    b.set_region_results(sa0, &[v10]).expect("sa0r");

    let (sa1, _) = b
        .create_region(
            RegionKind::ParForkBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("sa1");
    let (_, v20) = b
        .emit_const(
            sa1,
            ConstVal::Int(20.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("20");
    b.set_region_results(sa1, &[v20]).expect("sa1r");

    let (_, spec_outs) = b
        .emit_par_fork(
            body,
            ParForkEmitSpec {
                join_mode: JoinMode::SpeculativeSelect,
                fork_mode: ForkMode::Always,
                spec_arm_mask: 0b11,
                guard: None,
                forwarded_inputs: &[ps[2]],
                branches: &[sc, sa0, sa1],
                branch_quanta: vec![
                    WorkQuantum::constant(40, 60, 0),
                    WorkQuantum::constant(40, 60, 0),
                    WorkQuantum::constant(40, 60, 0),
                ],
                out_facts: &[EdgeFact::typed(ZirType::Int)],
                spec_mem_headroom_pct: 25,
                cryptosafe: false,
            },
            sp,
        )
        .expect("pf_spec");

    b.set_region_results(body, &[pf_outs[0], pf_outs[1], spec_outs[0]])
        .expect("br");
    let m = b.finish();
    validate_module(&m).expect("valid");

    // Seed param 1 (`static_a`) as Static(0), param 0 (`guard`) as Secret+Dynamic, param 2 (`dyn_b`) as Dynamic.
    let mut seeds = BtaSeeds::default();
    seeds.static_params.insert((fid, 1), StageLevel(0));
    seeds.secret_params.insert((fid, 0));

    let sum = analyze_bta(&m, &seeds, &interner, BtaConfig::default()).expect("bta");
    let vb = |v| sum.value_bta(v).expect("bta");
    // Branch 0 param 0 received `static_a` (NOT guard!), so `b0_res` stays Static & non-secret!
    assert_eq!(vb(b0p[0]).bt, BindingTime::Static);
    assert!(!vb(b0_res).is_secret);
    // Branch 1 param 1 received `dyn_b` -> Dynamic!
    assert_eq!(vb(b1p[1]).bt, BindingTime::Dynamic);
    assert_eq!(vb(b1_res).bt, BindingTime::Dynamic);
    // BOTH ParFork(All) outputs inherit secret+dynamic from the Guarded guard `ps[0]`!
    assert!(vb(pf_outs[0]).is_secret);
    assert!(vb(pf_outs[1]).is_secret);
    assert_eq!(vb(pf_outs[1]).bt, BindingTime::Dynamic);
    // SpeculativeSelect output inherits Dynamic from its condition branch `sc_res`!
    assert_eq!(vb(spec_outs[0]).bt, BindingTime::Dynamic);
}

#[test]
fn p0_5_bta_guarded_dag_schedule_outer_and_inter_chunk_wiring() {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();

    // params: (0: static_guard [Static], 1: static_x [Static], 2: dyn_secret_y [Dynamic+Secret])
    let (fid, body, ps) = b
        .begin_function(
            interner.intern("bta_dag"),
            &[
                ParamSpec::typed(None, ZirType::Bool),
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
            true,
            sp,
        )
        .expect("fn");
    b.set_entry(fid);

    // Chunk 0 takes OuterInput(1) (`dyn_secret_y`, NOT `static_x`!).
    let (c0, c0p) = b
        .create_region(
            RegionKind::DagChunk,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("c0");
    let (_, k1) = b
        .emit_const(
            c0,
            ConstVal::Int(1.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("k1");
    let (_, c0_res) = b
        .emit_prim(
            c0,
            PrimOp::Add,
            &[c0p[0], k1],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("c0_res");
    b.set_region_results(c0, &[c0_res]).expect("c0r");

    // Chunk 1 takes ChunkOutput(0, 0) and OuterInput(0) (`static_x`).
    let (c1, c1p) = b
        .create_region(
            RegionKind::DagChunk,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("c1");
    let (_, c1_res0) = b
        .emit_prim(
            c1,
            PrimOp::Add,
            &[c1p[0], c1p[1]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("c1_res0");
    let (_, c1_res1) = b
        .emit_prim(
            c1,
            PrimOp::Add,
            &[c1p[1], c1p[1]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("c1_res1");
    b.set_region_results(c1, &[c1_res0, c1_res1]).expect("c1r");

    let (_, dag_outs) = b
        .emit_dag_schedule(
            body,
            DagScheduleEmitSpec {
                fork_mode: ForkMode::Guarded,
                guard: Some(ps[0]),
                outer_inputs: &[ps[1], ps[2]],
                chunks: vec![
                    DagChunkMeta {
                        region: c0,
                        quantum: WorkQuantum::constant(40, 60, 0),
                        heft_rank: 20,
                        lpt_rank: 20,
                        heft_lane: 0,
                        input_sources: vec![DagInputSource::OuterInput(1)],
                        result_count: 1,
                    },
                    DagChunkMeta {
                        region: c1,
                        quantum: WorkQuantum::constant(40, 60, 0),
                        heft_rank: 10,
                        lpt_rank: 10,
                        heft_lane: 1,
                        input_sources: vec![
                            DagInputSource::ChunkOutput {
                                chunk: 0,
                                result_idx: 0,
                            },
                            DagInputSource::OuterInput(0),
                        ],
                        result_count: 2,
                    },
                ],
                edges: vec![DagChunkEdge {
                    from_chunk: 0,
                    to_chunk: 1,
                }],
                output_sources: vec![(1, 0), (1, 1)],
                out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
            },
            sp,
        )
        .expect("dag");
    b.set_region_results(body, &dag_outs).expect("br");
    let m = b.finish();
    validate_module(&m).expect("valid");

    let mut seeds = BtaSeeds::default();
    seeds.static_params.insert((fid, 0), StageLevel(0));
    seeds.static_params.insert((fid, 1), StageLevel(0));
    seeds.secret_params.insert((fid, 2));

    let sum = analyze_bta(&m, &seeds, &interner, BtaConfig::default()).expect("bta");
    let vb = |v| sum.value_bta(v).expect("bta");
    // Chunk 0 param 0 received `OuterInput(1)` = `dyn_secret_y` -> Dynamic + Secret!
    assert_eq!(vb(c0p[0]).bt, BindingTime::Dynamic);
    assert!(vb(c0p[0]).is_secret);
    // Chunk 1 param 0 received `ChunkOutput(0, 0)` -> Dynamic + Secret!
    assert_eq!(vb(c1p[0]).bt, BindingTime::Dynamic);
    assert!(vb(c1p[0]).is_secret);
    // Chunk 1 param 1 received `OuterInput(0)` = `static_x` -> Static & non-secret!
    assert_eq!(vb(c1p[1]).bt, BindingTime::Static);
    assert!(!vb(c1p[1]).is_secret);
    // Output 0 comes from `(1, 0)` (Secret+Dynamic); Output 1 comes from `(1, 1)` (Static+non-secret)!
    assert_eq!(vb(dag_outs[0]).bt, BindingTime::Dynamic);
    assert!(vb(dag_outs[0]).is_secret);
    assert_eq!(vb(dag_outs[1]).bt, BindingTime::Static);
    assert!(!vb(dag_outs[1]).is_secret);
}

#[test]
fn r2_cryptosafe_block_bta_seeds_and_without_facet_spec_eval() {
    let mut interner = Interner::new();
    let cs_src =
        "mix(x: int) -> int = @cryptosafe { local a = x + 1; a };\nmain() -> int = mix(7);\n";
    let staged =
        compile_unit_interleaved(FileId(91), cs_src, &mut interner, StageLimits::default())
            .expect("compile_unit_interleaved");
    let seeds = extract_staged_bta_seeds(&staged, &interner);
    assert!(
        !seeds.cryptosafe_funcs.is_empty(),
        "expression-level @cryptosafe block must populate cryptosafe_funcs in BtaSeeds"
    );

    let wo_src = "strip_f(x: int) -> int = x without bound(1);\nmain() -> int = strip_f(5);\n";
    let mut i2 = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(92), wo_src, &mut i2);
    let mut pure_fns = PureFnTable::default();
    for &did in &parsed.top_decls {
        pure_fns.register_decl(&parsed.arena, &resolved, did);
    }
    pure_fns.finalize_transitive_purity(&parsed.arena, &resolved, &i2);
    let mut dag = CompileDag::new();
    let spec = specialize_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &FastHashMap::default(),
        &pure_fns,
        &i2,
        &mut dag,
    );
    assert!(spec.specs.len() <= 8);
}
