//! Adversarial soundness regression tests for `law_replay::compact`:
//! verifies that `ParFork`, `DagSchedule`, their child regions, their attached
//! plans, and `cryptosafe_funcs` metadata are preserved through `compact_module`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec,
    EdgeFact, ElseArm, ForkMode, JoinMode, ModuleBuilder, ParForkEmitSpec, ParamSpec, RegionKind,
    WorkQuantum, ZirType, validate_module,
};
use zed_zir::{KeyPath, KeyStep, LineageTransform, OriginDescriptor, ValueKeyPath};

use super::compact::compact_module;
use super::index::ReplayBatch;

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

#[test]
fn compact_module_preserves_par_fork_regions_and_cryptosafe_funcs() -> Res {
    let mut interner = Interner::new();
    let f_s = interner.intern("par_entry");
    let x_s = interner.intern("x");

    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) = b.begin_function(
        f_s,
        &[ParamSpec {
            name: Some(x_s),
            fact: f_int(),
        }],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let p_anon = [ParamSpec {
        name: None,
        fact: f_int(),
    }];
    let (b0, b0_ps) = b.create_region(RegionKind::ParForkBranch, &p_anon)?;
    let (_, c1) = b.emit_const(b0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let _ = b0_ps[0];
    b.set_region_results(b0, &[c1])?;

    let (b1, b1_ps) = b.create_region(RegionKind::ParForkBranch, &p_anon)?;
    b.set_region_results(b1, &[b1_ps[0]])?;

    let (_, outs) = b.emit_par_fork(
        r0,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[p0[0]],
            branches: &[b0, b1],
            branch_quanta: vec![WorkQuantum::default(), WorkQuantum::default()],
            out_facts: &[f_int(), f_int()],
            spec_mem_headroom_pct: 0,
            cryptosafe: true,
        },
        sp(),
    )?;
    b.set_region_results(r0, &[outs[0]])?;
    let mut module = b.finish();
    module.cryptosafe_funcs.push(fid);
    validate_module(&module)?;

    let mut batch = ReplayBatch::new(&module, Vec::new(), Vec::new(), Vec::new());
    let compacted = compact_module(&mut module, &mut batch);
    validate_module(&compacted)?;
    assert_eq!(compacted.regions.len(), module.regions.len());
    assert_eq!(compacted.par_fork_plans.len(), 1);
    assert_eq!(compacted.cryptosafe_funcs, vec![fid]);
    Ok(())
}

#[test]
fn compact_module_preserves_dag_schedule_chunks_and_plan() -> Res {
    let mut interner = Interner::new();
    let f_s = interner.intern("dag_entry");
    let x_s = interner.intern("x");

    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) = b.begin_function(
        f_s,
        &[ParamSpec {
            name: Some(x_s),
            fact: f_int(),
        }],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let p_anon = [ParamSpec {
        name: None,
        fact: f_int(),
    }];
    let (c0, c0_ps) = b.create_region(RegionKind::DagChunk, &p_anon)?;
    b.set_region_results(c0, &[c0_ps[0]])?;
    let (c1, c1_ps) = b.create_region(RegionKind::DagChunk, &p_anon)?;
    b.set_region_results(c1, &[c1_ps[0]])?;

    let (_, outs) = b.emit_dag_schedule(
        r0,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Inline,
            guard: None,
            outer_inputs: &[p0[0]],
            chunks: vec![
                DagChunkMeta {
                    region: c0,
                    quantum: WorkQuantum::default(),
                    heft_rank: 2,
                    lpt_rank: 2,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: c1,
                    quantum: WorkQuantum::default(),
                    heft_rank: 1,
                    lpt_rank: 1,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::ChunkOutput {
                        chunk: 0,
                        result_idx: 0,
                    }],
                    result_count: 1,
                },
            ],
            edges: vec![DagChunkEdge {
                from_chunk: 0,
                to_chunk: 1,
            }],
            output_sources: vec![(1, 0)],
            out_facts: &[f_int()],
        },
        sp(),
    )?;
    b.set_region_results(r0, &outs)?;
    let mut module = b.finish();
    validate_module(&module)?;

    let mut batch = ReplayBatch::new(&module, Vec::new(), Vec::new(), Vec::new());
    let compacted = compact_module(&mut module, &mut batch);
    validate_module(&compacted)?;
    assert_eq!(compacted.regions.len(), module.regions.len());
    assert_eq!(compacted.dag_schedules.len(), 1);
    Ok(())
}

#[test]
fn compact_module_preserves_else_handle_and_region_alias_fact() -> Result<(), Box<dyn Error>> {
    let mut interner = Interner::new();
    let f_name = interner.intern("eh_fn");
    let x_name = interner.intern("x");
    let tag_sym = interner.intern("divByZero");
    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) = b.begin_function(
        f_name,
        &[ParamSpec {
            name: Some(x_name),
            fact: f_int(),
        }],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let p_anon = [ParamSpec {
        name: None,
        fact: f_int(),
    }];
    let (body, bps) = b.create_region(RegionKind::ElseBody, &p_anon)?;
    b.set_region_results(body, &[bps[0]])?;
    let (arm_r, aps) = b.create_region(
        RegionKind::ElseHandler,
        &[p_anon[0].clone(), p_anon[0].clone()],
    )?;
    b.set_region_results(arm_r, &[aps[0]])?;
    let (def_r, dps) = b.create_region(
        RegionKind::ElseHandler,
        &[p_anon[0].clone(), p_anon[0].clone()],
    )?;
    b.set_region_results(def_r, &[dps[0]])?;
    let mut out_fact = f_int();
    out_fact.alias = AliasClass::Region(r0);
    let (_, eh_outs) = b.emit_else_handle(
        r0,
        body,
        &[ElseArm {
            atom: tag_sym,
            handler: arm_r,
        }],
        Some(def_r),
        &[p0[0]],
        &[out_fact],
        sp(),
    )?;
    b.set_region_results(r0, &eh_outs)?;
    let (dead_nid, dead_v) = b.emit_const(r0, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let mut module = b.finish();
    module.keypaths.push(ValueKeyPath {
        value: dead_v,
        source: None,
        transform: LineageTransform::Root,
        keypath: KeyPath::from_steps(vec![]),
        origin: OriginDescriptor::default(),
    });
    module.keypaths.push(ValueKeyPath {
        value: bps[0],
        source: Some(dead_v),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![]),
        origin: OriginDescriptor::default(),
    });
    module.keypaths.push(ValueKeyPath {
        value: eh_outs[0],
        source: Some(p0[0]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(p0[0])]),
        origin: OriginDescriptor::default(),
    });
    module.keypaths.push(ValueKeyPath {
        value: aps[0],
        source: Some(p0[0]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(dead_v)]),
        origin: OriginDescriptor::default(),
    });
    validate_module(&module)?;

    let mut batch = ReplayBatch::new(&module, Vec::new(), Vec::new(), Vec::new());
    batch.dead_nodes.insert(dead_nid);
    let compacted = compact_module(&mut module, &mut batch);
    validate_module(&compacted)?;
    assert_eq!(compacted.regions.len(), module.regions.len());
    assert_eq!(compacted.else_arm_pool.len(), 1);
    assert_eq!(compacted.keypaths.len(), 1);
    Ok(())
}
