//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT
//! == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`),
//! `R7-00` target-policy bridge, `ZirView` introspection, CLIF atomic-promotion
//! ordering, and source-to-planner tests for `NodeKind::ParFork` and
//! `NodeKind::DagSchedule` (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::process::Command;

use zed_check::introspect::{EvalStage, ZirNodeKindView, ZirView};
use zed_codegen::lld_link::{LinkConfig, link_executable_with_cache};
use zed_codegen::par_fork::validate_module_par_fork_policy;
use zed_codegen::rt_archive::RuntimeArchiveCache;
use zed_codegen::strategy::targets::TargetKind;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel,
    check_standalone_elf, dump_module_clif, emit_module_object,
};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source, format_word_canonical,
    verify_differential,
};
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, KernelDagChunk, ParForkJoinMode, Prim as KPrim, Term, TermArena, Value as KValue,
    eval,
};
use zed_opt::{ForkPlanConfig, plan_module_par_forks};
use zed_rt::RtContext;
use zed_span::{SourceMap, Span};
use zed_verify::verify_par_fork_module;
use zed_zir::{
    ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, EdgeFact, ForkMode,
    JoinMode, ModuleBuilder, NodeId, ParForkEmitSpec, ParamSpec, PrimOp, RegionId, RegionKind,
    ShareRoots, ValueId, WorkQuantum, ZirError, ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn ci(b: &mut ModuleBuilder, r: RegionId, n: i64) -> Result<ValueId, ZirError> {
    Ok(b.emit_const(
        r,
        ConstVal::Int(n.into()),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?
    .1)
}

fn cb(b: &mut ModuleBuilder, r: RegionId, v: bool) -> Result<ValueId, ZirError> {
    Ok(b.emit_const(
        r,
        ConstVal::Bool(v),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?
    .1)
}

fn prim(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    ty: ZirType,
) -> Result<ValueId, ZirError> {
    Ok(
        b.emit_prim(r, op, ins, EdgeFact::typed(ty), Span::synthetic())?
            .1,
    )
}

fn guard_if(
    b: &mut ModuleBuilder,
    r: RegionId,
    fm: ForkMode,
    gv: bool,
) -> Result<Option<ValueId>, ZirError> {
    if matches!(fm, ForkMode::Guarded) {
        Ok(Some(cb(b, r, gv)?))
    } else {
        Ok(None)
    }
}

fn format_kernel_canonical(v: &KValue, atoms: BuiltinAtoms) -> String {
    match v {
        KValue::Unit => "unit".to_owned(),
        KValue::Bool(b) => format!("bool:{b}"),
        KValue::Int(i) => format!("int:{i}"),
        KValue::Tuple(xs) => {
            let parts: Vec<String> = xs
                .iter()
                .map(|x| format_kernel_canonical(x, atoms))
                .collect();
            format!("tuple:({})", parts.join(","))
        }
        KValue::Atom { name, payload } if payload.is_empty() => {
            if *name == atoms.div_by_zero {
                format!("atom:{}", zed_rt::builtin_atom::DIV_BY_ZERO)
            } else {
                format!("atom:{}", name.0)
            }
        }
        other => format!("{other:?}"),
    }
}

fn verify_4way_zir_module(
    tag: &str,
    zir: &ZirModule,
    interner: &Interner,
    kernel_canon: &str,
    require_verify: bool,
    cache: &mut RuntimeArchiveCache,
) -> TestRes {
    if require_verify {
        verify_par_fork_module(zir, &ShareRoots::default())?;
    }
    let rc_plan = plan_module_rc(zir)?;
    let entry = zir.entry.ok_or("missing entry func")?;
    let atoms = AtomTable::default();

    // Way 2: Pre-PE / unoptimized JIT (`enable_proof_opts: false`).
    let jit_pre = JitModule::compile(
        zir,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: false,
            atoms,
        },
    )
    .map_err(|e| format!("{tag} Pre-PE JIT compile failed: {e}"))?;
    let mut ctx_pre = RtContext::default();
    let w_pre = jit_pre.call_func_owned(entry, &mut ctx_pre, &[])?;
    let canon_pre = format_word_canonical(&ctx_pre, w_pre.as_ref(&ctx_pre.heap)?);
    ctx_pre.heap.release(w_pre)?;
    assert_eq!(ctx_pre.heap.live_objects(), 0, "{tag}: Pre-PE JIT RC leak");
    assert_eq!(canon_pre, kernel_canon, "{tag}: Pre-PE JIT != zed-kernel");

    // Way 3: Post-PE / proof-opt JIT (`enable_proof_opts: true`).
    let jit_post = JitModule::compile(
        zir,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut ctx_post = RtContext::default();
    let w_post = jit_post.call_func_owned(entry, &mut ctx_post, &[])?;
    let canon_post = format_word_canonical(&ctx_post, w_post.as_ref(&ctx_post.heap)?);
    ctx_post.heap.release(w_post)?;
    assert_eq!(
        ctx_post.heap.live_objects(),
        0,
        "{tag}: Post-PE JIT RC leak"
    );
    assert_eq!(canon_post, kernel_canon, "{tag}: Post-PE JIT != zed-kernel");

    // Way 4: Stripped standalone AOT ELF (< 1 MB, 0 compiler symbols, live_objects() == 0).
    let sources = SourceMap::new();
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: true,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj = emit_module_object(zir, &rc_plan, Some(&sources), Some(interner), &aot_cfg)?;
    let out_dir =
        std::env::temp_dir().join(format!("zed-r7-par-fork-{tag}-{}", std::process::id()));
    let _ = fs::create_dir_all(&out_dir);
    let bin_path = out_dir.join("prog");
    let link_cfg = LinkConfig::new(&bin_path);
    let linked = link_executable_with_cache(&obj, &link_cfg, cache)?;
    let elf_bytes = fs::read(&linked.path)?;
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT ELF {} >= 1 MB",
        linked.size_bytes
    );
    let output = Command::new(&linked.path).output()?;
    let _ = fs::remove_dir_all(&out_dir);
    assert!(
        output.status.success(),
        "{tag}: AOT ELF failed with {:?}, stderr={}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let canon_aot = String::from_utf8_lossy(&output.stdout).trim().to_owned();
    assert_eq!(canon_aot, kernel_canon, "{tag}: AOT ELF != zed-kernel");
    Ok(())
}

fn build_zero_arg_par_fork_all(
    fork_mode: ForkMode,
    guard_val: bool,
    fail_second: bool,
) -> Result<(ZirModule, Interner, NodeId), ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let sp = Span::synthetic();
    let (fid, body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);

    let (c10, c20) = (ci(&mut b, body, 10)?, ci(&mut b, body, 20)?);
    let cap_tup = prim(&mut b, body, PrimOp::TupleMake, &[c10, c20], tup_ty.clone())?;
    let guard = guard_if(&mut b, body, fork_mode, guard_val)?;

    let (br0, bp0) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, tup_ty.clone())],
    )?;
    let g0 = prim(&mut b, br0, PrimOp::TupleGet(0), &[bp0[0]], ZirType::Int)?;
    let k5 = ci(&mut b, br0, 5)?;
    let s0 = prim(&mut b, br0, PrimOp::Add, &[g0, k5], ZirType::Int)?;
    b.set_region_results(br0, &[s0])?;

    let (br1, bp1) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, tup_ty.clone())],
    )?;
    let g1 = prim(&mut b, br1, PrimOp::TupleGet(1), &[bp1[0]], ZirType::Int)?;
    let r1 = if fail_second {
        let z = ci(&mut b, br1, 0)?;
        prim(&mut b, br1, PrimOp::Div, &[g1, z], ZirType::Int)?
    } else {
        let k2 = ci(&mut b, br1, 2)?;
        prim(&mut b, br1, PrimOp::Mul, &[g1, k2], ZirType::Int)?
    };
    b.set_region_results(br1, &[r1])?;

    let (pf_nid, pf_outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode,
            spec_arm_mask: 0,
            guard,
            forwarded_inputs: &[cap_tup],
            branches: &[br0, br1],
            branch_quanta: vec![WorkQuantum::constant(45, 60, 16); 2],
            out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    if fail_second {
        let sum = prim(
            &mut b,
            body,
            PrimOp::Add,
            &[pf_outs[0], pf_outs[1]],
            ZirType::Int,
        )?;
        b.set_region_results(body, &[sum])?;
    } else {
        let out_tup = prim(&mut b, body, PrimOp::TupleMake, &pf_outs, tup_ty)?;
        b.set_region_results(body, &[out_tup])?;
    }
    Ok((b.finish(), interner, pf_nid))
}

fn build_zero_arg_par_fork_cancel(
    join_mode: JoinMode,
    fork_mode: ForkMode,
    guard_val: bool,
    second_bool: bool,
) -> Result<(ZirModule, Interner), ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let x = ci(&mut b, body, 7)?;
    let guard = guard_if(&mut b, body, fork_mode, guard_val)?;

    let (br0, bp0) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let k5 = ci(&mut b, br0, 5)?;
    let c0 = prim(&mut b, br0, PrimOp::Gt, &[bp0[0], k5], ZirType::Bool)?;
    b.set_region_results(br0, &[c0])?;

    let (br1, _) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let c1 = cb(&mut b, br1, second_bool)?;
    b.set_region_results(br1, &[c1])?;

    let (_, outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode,
            fork_mode,
            spec_arm_mask: 0,
            guard,
            forwarded_inputs: &[x],
            branches: &[br0, br1],
            branch_quanta: vec![WorkQuantum::constant(40, 55, 0); 2],
            out_facts: &[EdgeFact::typed(ZirType::Bool)],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    b.set_region_results(body, &outs)?;
    Ok((b.finish(), interner))
}

fn build_zero_arg_spec_select(
    fork_mode: ForkMode,
    guard_val: bool,
    cond_val: bool,
    spec_arm_mask: u32,
    nontaken_fails: bool,
) -> Result<(ZirModule, Interner), ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let sp = Span::synthetic();
    let (fid, body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let x = ci(&mut b, body, 10)?;
    let guard = guard_if(&mut b, body, fork_mode, guard_val)?;

    let (cond_br, _) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let cond_v = cb(&mut b, cond_br, cond_val)?;
    b.set_region_results(cond_br, &[cond_v])?;

    let (arm0, a0p) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (k1, k2) = (ci(&mut b, arm0, 1)?, ci(&mut b, arm0, 2)?);
    let v0 = prim(&mut b, arm0, PrimOp::Add, &[a0p[0], k1], ZirType::Int)?;
    let v1 = prim(&mut b, arm0, PrimOp::Add, &[a0p[0], k2], ZirType::Int)?;
    let t0 = prim(&mut b, arm0, PrimOp::TupleMake, &[v0, v1], tup_ty.clone())?;
    b.set_region_results(arm0, &[t0])?;

    let (arm1, a1p) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    if nontaken_fails {
        let z = ci(&mut b, arm1, 0)?;
        let div = prim(&mut b, arm1, PrimOp::Div, &[a1p[0], z], ZirType::Int)?;
        b.set_region_results(arm1, &[div])?;
    } else {
        let (k99, k100) = (ci(&mut b, arm1, 99)?, ci(&mut b, arm1, 100)?);
        let t1 = prim(
            &mut b,
            arm1,
            PrimOp::TupleMake,
            &[k99, k100],
            tup_ty.clone(),
        )?;
        b.set_region_results(arm1, &[t1])?;
    }

    let (_, outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: JoinMode::SpeculativeSelect,
            fork_mode,
            spec_arm_mask,
            guard,
            forwarded_inputs: &[x],
            branches: &[cond_br, arm0, arm1],
            branch_quanta: vec![
                WorkQuantum::constant(40, 60, 0),
                WorkQuantum::constant(40, 60, 32),
                WorkQuantum::constant(40, 60, 32),
            ],
            out_facts: &[EdgeFact::typed(tup_ty)],
            spec_mem_headroom_pct: 25,
            cryptosafe: false,
        },
        sp,
    )?;
    b.set_region_results(body, &outs)?;
    Ok((b.finish(), interner))
}

fn build_zero_arg_diamond_dag(
    fork_mode: ForkMode,
    guard_val: bool,
) -> Result<(ZirModule, Interner, NodeId), ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let sp = Span::synthetic();
    let (fid, body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let x = ci(&mut b, body, 6)?;
    let guard = guard_if(&mut b, body, fork_mode, guard_val)?;

    // Chunk 0: allocates intermediate heap tuple `(x, x + 4)` = `(6, 10)` (reclaimed post-use!)
    let (c0, c0p) = b.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let k4 = ci(&mut b, c0, 4)?;
    let y = prim(&mut b, c0, PrimOp::Add, &[c0p[0], k4], ZirType::Int)?;
    let mid_tup = prim(&mut b, c0, PrimOp::TupleMake, &[c0p[0], y], tup_ty.clone())?;
    b.set_region_results(c0, &[mid_tup])?;

    // Chunk 1: mid_tup.0 * 5 = 30
    let (c1, c1p) = b.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, tup_ty.clone())],
    )?;
    let a = prim(&mut b, c1, PrimOp::TupleGet(0), &[c1p[0]], ZirType::Int)?;
    let k5 = ci(&mut b, c1, 5)?;
    let r1 = prim(&mut b, c1, PrimOp::Mul, &[a, k5], ZirType::Int)?;
    b.set_region_results(c1, &[r1])?;

    // Chunk 2: mid_tup.1 + 7 = 17
    let (c2, c2p) = b.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, tup_ty.clone())],
    )?;
    let bv = prim(&mut b, c2, PrimOp::TupleGet(1), &[c2p[0]], ZirType::Int)?;
    let k7 = ci(&mut b, c2, 7)?;
    let r2 = prim(&mut b, c2, PrimOp::Add, &[bv, k7], ZirType::Int)?;
    b.set_region_results(c2, &[r2])?;

    // Chunk 3: output heap tuple `(c1, c2)` = `(30, 17)`
    let (c3, c3p) = b.create_region(
        RegionKind::DagChunk,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let out_tup = prim(
        &mut b,
        c3,
        PrimOp::TupleMake,
        &[c3p[0], c3p[1]],
        tup_ty.clone(),
    )?;
    b.set_region_results(c3, &[out_tup])?;

    let (dag_nid, outs) = b.emit_dag_schedule(
        body,
        DagScheduleEmitSpec {
            fork_mode,
            guard,
            outer_inputs: &[x],
            chunks: vec![
                DagChunkMeta {
                    region: c0,
                    quantum: WorkQuantum::constant(40, 50, 32),
                    heft_rank: 150,
                    lpt_rank: 50,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: c1,
                    quantum: WorkQuantum::constant(45, 55, 0),
                    heft_rank: 100,
                    lpt_rank: 55,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::ChunkOutput {
                        chunk: 0,
                        result_idx: 0,
                    }],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: c2,
                    quantum: WorkQuantum::constant(40, 50, 0),
                    heft_rank: 95,
                    lpt_rank: 50,
                    heft_lane: 1,
                    input_sources: vec![DagInputSource::ChunkOutput {
                        chunk: 0,
                        result_idx: 0,
                    }],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: c3,
                    quantum: WorkQuantum::constant(35, 45, 32),
                    heft_rank: 45,
                    lpt_rank: 45,
                    heft_lane: 0,
                    input_sources: vec![
                        DagInputSource::ChunkOutput {
                            chunk: 1,
                            result_idx: 0,
                        },
                        DagInputSource::ChunkOutput {
                            chunk: 2,
                            result_idx: 0,
                        },
                    ],
                    result_count: 1,
                },
            ],
            edges: vec![
                DagChunkEdge {
                    from_chunk: 0,
                    to_chunk: 1,
                },
                DagChunkEdge {
                    from_chunk: 0,
                    to_chunk: 2,
                },
                DagChunkEdge {
                    from_chunk: 1,
                    to_chunk: 3,
                },
                DagChunkEdge {
                    from_chunk: 2,
                    to_chunk: 3,
                },
            ],
            output_sources: vec![(3, 0)],
            out_facts: &[EdgeFact::typed(tup_ty)],
        },
        sp,
    )?;
    b.set_region_results(body, &outs)?;
    Ok((b.finish(), interner, dag_nid))
}

#[test]
fn r7_par_fork_all_cancel_spec_and_dag_4way_differential_parity() -> TestRes {
    let mut cache = RuntimeArchiveCache::default();
    let mut ki = Interner::new();
    let katoms = BuiltinAtoms::from_interner(&mut ki);

    // 1. ParFork JoinMode::All across Inline, Always, Guarded(true), Guarded(false).
    let mut ka = TermArena::new();
    let k15 = ka.alloc(Term::Lit(KValue::Int(15i64.into())));
    let k40 = ka.alloc(Term::Lit(KValue::Int(40i64.into())));
    let k_all = ka.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::All,
        branches: vec![k15, k40],
    });
    let kv_all = eval(&ka, k_all, &mut BTreeMap::new(), katoms)?;
    let canon_all = format_kernel_canonical(&kv_all, katoms);
    assert_eq!(canon_all, "tuple:(int:15,int:40)");

    for (tag, fm, gv) in [
        ("pf_all_inline", ForkMode::Inline, false),
        ("pf_all_always", ForkMode::Always, false),
        ("pf_all_guard_t", ForkMode::Guarded, true),
        ("pf_all_guard_f", ForkMode::Guarded, false),
    ] {
        let (m, int, nid) = build_zero_arg_par_fork_all(fm, gv, false)?;
        verify_4way_zir_module(tag, &m, &int, &canon_all, true, &mut cache)?;

        let view = ZirView::build(&m, &int, Vec::new());
        assert_eq!(view.kind(nid), Some(ZirNodeKindView::ParFork));
        assert_eq!(
            view.address(nid, EvalStage::CompileTime, Span::synthetic())
                .map_err(|d| format!("{d:?}"))?
                .len(),
            64
        );
        if matches!(fm, ForkMode::Inline | ForkMode::Always) {
            let rc = plan_module_rc(&m)?;
            let clif = dump_module_clif(&m, &rc, AtomTable::default(), OptLevel::Speed, true)?;
            let has_promote = clif.contains("u0:2(") || clif.contains("u0:2 ");
            if matches!(fm, ForkMode::Inline) {
                assert!(
                    !has_promote,
                    "Inline ParFork must emit zero promote_rc_atomic calls:\n{clif}"
                );
            } else {
                assert!(
                    has_promote,
                    "Always ParFork must emit promote_rc_atomic before parallel fork:\n{clif}"
                );
                assert!(
                    clif.contains("func_addr"),
                    "Always ParFork must outline lane thunks via func_addr:\n{clif}"
                );
            }
        }
    }

    // Failure-atom propagation in ParFork::All (Always + Inline).
    let k0 = ka.alloc(Term::Lit(KValue::Int(0i64.into())));
    let kdiv0 = ka.alloc(Term::Prim {
        prim: KPrim::Div,
        args: vec![k40, k0],
    });
    let k_all_fail = ka.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::All,
        branches: vec![k15, kdiv0],
    });
    let kv_fail = eval(&ka, k_all_fail, &mut BTreeMap::new(), katoms)?;
    let canon_fail = format_kernel_canonical(&kv_fail, katoms);
    for (tag, fm) in [
        ("pf_all_fail_inline", ForkMode::Inline),
        ("pf_all_fail_always", ForkMode::Always),
    ] {
        let (m, int, _) = build_zero_arg_par_fork_all(fm, false, true)?;
        verify_4way_zir_module(tag, &m, &int, &canon_fail, true, &mut cache)?;
    }

    // 2. ParFork CancelOnFalse & CancelOnTrue across Inline, Always, Guarded(true/false).
    for (tag, jm, fm, gv, b2, expect) in [
        (
            "pf_and_inl",
            JoinMode::CancelOnFalse,
            ForkMode::Inline,
            false,
            false,
            "bool:false",
        ),
        (
            "pf_and_alw",
            JoinMode::CancelOnFalse,
            ForkMode::Always,
            false,
            true,
            "bool:true",
        ),
        (
            "pf_or_gt",
            JoinMode::CancelOnTrue,
            ForkMode::Guarded,
            true,
            false,
            "bool:true",
        ),
        (
            "pf_or_gf",
            JoinMode::CancelOnTrue,
            ForkMode::Guarded,
            false,
            false,
            "bool:true",
        ),
    ] {
        let (m, int) = build_zero_arg_par_fork_cancel(jm, fm, gv, b2)?;
        verify_4way_zir_module(tag, &m, &int, expect, true, &mut cache)?;
    }

    // 3. ParFork SpeculativeSelect: Inline, Always, Guarded(true/false), asymmetric mask,
    //    AND non-taken failing arm suppressed with zero leaked failures!
    let kt = ka.alloc(Term::Lit(KValue::Bool(true)));
    let k11 = ka.alloc(Term::Lit(KValue::Int(11i64.into())));
    let k12 = ka.alloc(Term::Lit(KValue::Int(12i64.into())));
    let ktup = ka.alloc(Term::Tuple(vec![k11, k12]));
    let k_spec = ka.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::SpeculativeSelect,
        branches: vec![kt, ktup, kdiv0],
    });
    let kv_spec = eval(&ka, k_spec, &mut BTreeMap::new(), katoms)?;
    let canon_spec = format_kernel_canonical(&kv_spec, katoms);
    assert_eq!(canon_spec, "tuple:(int:11,int:12)");

    for (tag, fm, gv, mask, nt_fail, req_ver) in [
        ("spec_inline", ForkMode::Inline, false, 0b11, false, true),
        ("spec_always", ForkMode::Always, false, 0b11, false, true),
        ("spec_guard_t", ForkMode::Guarded, true, 0b01, false, true),
        ("spec_guard_f", ForkMode::Guarded, false, 0b01, false, true),
        (
            "spec_suppress_fail",
            ForkMode::Always,
            false,
            0b11,
            true,
            false,
        ),
    ] {
        let (m, int) = build_zero_arg_spec_select(fm, gv, true, mask, nt_fail)?;
        verify_4way_zir_module(tag, &m, &int, &canon_spec, req_ver, &mut cache)?;

        // Check R7-00 target-policy bridge on SpeculativeSelect module!
        let cpu = validate_module_par_fork_policy(&m, TargetKind::X86_64Avx2, false);
        assert_eq!(cpu.len(), 1);
        assert!(!cpu[0].1.downgrade_to_sequential);
        let cpu_off = validate_module_par_fork_policy(&m, TargetKind::X86_64Avx2, true);
        assert!(cpu_off[0].1.downgrade_to_sequential);
        let wasm = validate_module_par_fork_policy(&m, TargetKind::WasmSimd128, false);
        assert!(wasm[0].1.downgrade_to_sequential);
        let mcu = validate_module_par_fork_policy(&m, TargetKind::McuCortexM, false);
        assert!(mcu[0].1.downgrade_to_sequential);
    }

    // 4. DagSchedule 4-chunk diamond with intermediate heap tuple reclamation!
    let sc0 = ki.intern("c0");
    let sc1 = ki.intern("c1");
    let sc2 = ki.intern("c2");
    let sc3 = ki.intern("c3");
    let k30 = ka.alloc(Term::Lit(KValue::Int(30i64.into())));
    let k17 = ka.alloc(Term::Lit(KValue::Int(17i64.into())));
    let k_dag_tup = ka.alloc(Term::Tuple(vec![k30, k17]));
    let k_dag = ka.alloc(Term::DagSchedule {
        chunks: vec![
            KernelDagChunk {
                bind: sc0,
                body: k11,
            },
            KernelDagChunk {
                bind: sc1,
                body: k30,
            },
            KernelDagChunk {
                bind: sc2,
                body: k17,
            },
            KernelDagChunk {
                bind: sc3,
                body: k_dag_tup,
            },
        ],
        outputs: vec![sc3],
    });
    let kv_dag = eval(&ka, k_dag, &mut BTreeMap::new(), katoms)?;
    let canon_dag = format_kernel_canonical(&kv_dag, katoms);
    assert_eq!(canon_dag, "tuple:(int:30,int:17)");

    for (tag, fm, gv) in [
        ("dag_inline", ForkMode::Inline, false),
        ("dag_always", ForkMode::Always, false),
        ("dag_guard_t", ForkMode::Guarded, true),
        ("dag_guard_f", ForkMode::Guarded, false),
    ] {
        let (m, int, dnid) = build_zero_arg_diamond_dag(fm, gv)?;
        verify_4way_zir_module(tag, &m, &int, &canon_dag, true, &mut cache)?;
        let view = ZirView::build(&m, &int, Vec::new());
        assert_eq!(view.kind(dnid), Some(ZirNodeKindView::DagSchedule));
        assert_eq!(
            view.address(dnid, EvalStage::CompileTime, Span::synthetic())
                .map_err(|d| format!("{d:?}"))?
                .len(),
            64
        );
    }

    // 5. Full source-to-planner 4-way differential check on Zed `&&&`/`|||` + `if`.
    let src = r#"
heavy(n: int) -> int = {
    local sim = loop i {
        while i < n;
        initial acc = 0;
        acc' = acc + i;
    };
    sim.acc
};

main() -> (bool, int) = {
    local ok = (heavy(20) > 10) &&& (heavy(30) > 10);
    local v = if ok { heavy(25) } else { 0 };
    (ok, v)
};
"#;
    let rep = verify_differential("r7_par_fork_src", src, &OracleConfig::default())?;
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, "tuple:(bool:true,int:300)");
    assert_eq!(rep.jit_pre_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.aot_canonical, rep.kernel_canonical);

    let comp = compile_source("r7_par_fork_src.zed", src, CompileConfig::default())?;
    let elab = comp.elaborated().ok_or("elab")?;
    let plan_pre = plan_module_par_forks(&elab.module, &ForkPlanConfig::default())?;
    assert!(!plan_pre.decisions.is_empty());
    let res = comp.residual().ok_or("residual")?;
    let plan_post = plan_module_par_forks(&res.residual_module, &ForkPlanConfig::default())?;
    assert!(!plan_post.decisions.is_empty());

    // 6. Outer-captured value in Always ParFork (non-synthetic span + DWARF) & Inline DagSchedule
    //    multi-output RC dup (same heap tuple returned twice in output_sources -> live_objects() == 0).
    verify_outer_capture_and_inline_dag_dup(&mut cache)?;
    Ok(())
}

fn verify_outer_capture_and_inline_dag_dup(cache: &mut RuntimeArchiveCache) -> TestRes {
    // 6a. Always ParFork where branch directly references an outer value (not in forwarded_inputs),
    //     compiled with emit_dwarf: true and a real source Span.
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::new(
        zed_span::FileId(0),
        zed_span::BytePos(0),
        zed_span::BytePos(4),
    );
    let (fid, body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, outer_k) = b.emit_const(
        body,
        ConstVal::Int(100i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (br0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let k1 = ci(&mut b, br0, 1)?;
    let s0 = prim(&mut b, br0, PrimOp::Add, &[outer_k, k1], ZirType::Int)?;
    b.set_region_results(br0, &[s0])?;
    let (br1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let k2 = ci(&mut b, br1, 2)?;
    let s1 = prim(&mut b, br1, PrimOp::Add, &[outer_k, k2], ZirType::Int)?;
    b.set_region_results(br1, &[s1])?;
    let (_, outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[br0, br1],
            branch_quanta: vec![WorkQuantum::constant(40, 60, 0); 2],
            out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let out_t = prim(&mut b, body, PrimOp::TupleMake, &outs, tup_ty.clone())?;
    b.set_region_results(body, &[out_t])?;
    let m_cap = b.finish();
    verify_4way_zir_module(
        "pf_outer_cap",
        &m_cap,
        &interner,
        "tuple:(int:101,int:102)",
        true,
        cache,
    )?;
    let rc_cap = plan_module_rc(&m_cap)?;
    let mut sources = SourceMap::new();
    let _ = sources.add_file("cap.zed", "main".to_owned());
    let aot_dbg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: AtomTable::default(),
        emit_dwarf: true,
        emit_main: false,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let _obj_dbg = emit_module_object(&m_cap, &rc_cap, Some(&sources), Some(&interner), &aot_dbg)?;

    // 6b. Inline DagSchedule returning the same chunk's heap tuple TWICE in output_sources.
    let mut i2 = Interner::new();
    let mut b2 = ModuleBuilder::new();
    let sp0 = Span::synthetic();
    let (f2, body2, _) = b2.begin_function(i2.intern("main"), &[], true, sp0)?;
    b2.set_entry(f2);
    let x = ci(&mut b2, body2, 9)?;
    let (c0, c0p) = b2.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let t = prim(
        &mut b2,
        c0,
        PrimOp::TupleMake,
        &[c0p[0], c0p[0]],
        tup_ty.clone(),
    )?;
    b2.set_region_results(c0, &[t])?;
    let (c1, c1p) = b2.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, tup_ty.clone())],
    )?;
    let e0 = prim(&mut b2, c1, PrimOp::TupleGet(0), &[c1p[0]], ZirType::Int)?;
    let t2 = prim(&mut b2, c1, PrimOp::TupleMake, &[e0, e0], tup_ty.clone())?;
    b2.set_region_results(c1, &[t2])?;
    let (_, douts) = b2.emit_dag_schedule(
        body2,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Inline,
            guard: None,
            outer_inputs: &[x],
            chunks: vec![
                DagChunkMeta {
                    region: c0,
                    quantum: WorkQuantum::constant(5, 10, 32),
                    heft_rank: 20,
                    lpt_rank: 10,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: c1,
                    quantum: WorkQuantum::constant(5, 10, 32),
                    heft_rank: 10,
                    lpt_rank: 10,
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
            output_sources: vec![(1, 0), (1, 0)],
            out_facts: &[
                EdgeFact::typed(tup_ty.clone()),
                EdgeFact::typed(tup_ty.clone()),
            ],
        },
        sp0,
    )?;
    let pair_ty = ZirType::Tuple(vec![tup_ty.clone(), tup_ty]);
    let both = prim(&mut b2, body2, PrimOp::TupleMake, &douts, pair_ty)?;
    b2.set_region_results(body2, &[both])?;
    let m_dup = b2.finish();
    verify_4way_zir_module(
        "dag_inl_dup",
        &m_dup,
        &i2,
        "tuple:(tuple:(int:9,int:9),tuple:(int:9,int:9))",
        true,
        cache,
    )?;
    Ok(())
}
