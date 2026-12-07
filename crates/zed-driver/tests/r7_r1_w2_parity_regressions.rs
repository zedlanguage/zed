//! Dedicated `#1077` 4-way differential parity regressions for `U-09`
//! (`zed-codegen/src/par_fork/{inline,lower,dag,dag_inline}.rs`):
//! - Multi-output `ParFork::All` `[10 + 5, 20 / 0]` returning ONLY `outs[1]`
//!   (and `outs[1] + outs[0]`) across `Inline`, `Always`, `Guarded(true)`, `Guarded(false)`.
//! - Multi-output `ParFork::All` mixing an RC-managed `Str` output in branch 0 with a
//!   `#divByZero` / heap-allocated `AtomPayload` failure in branch 1 (`live_objects() == 0`).
//! - Multi-output `DagSchedule` partial failure returning `outs[1]` across all fork modes.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::process::Command;

use zed_codegen::lld_link::{LinkConfig, link_executable_with_cache};
use zed_codegen::rt_archive::RuntimeArchiveCache;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel,
    check_standalone_elf, emit_module_object,
};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, format_word_canonical, kernel_to_word};
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, KernelDagChunk, ParForkJoinMode, Prim as KPrim, Term, TermArena, Value as KValue,
    eval,
};
use zed_rt::RtContext;
use zed_span::{SourceMap, Span};
use zed_zir::{
    ConstVal, DagChunkEdge, DagChunkMeta, DagScheduleEmitSpec, EdgeFact, ForkMode, JoinMode,
    ModuleBuilder, ParForkEmitSpec, PrimOp, RegionId, RegionKind, ValueId, WorkQuantum, ZirError,
    ZirModule, ZirType, plan_module_rc,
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

fn kernel_val_to_canon(val: &KValue, atoms: BuiltinAtoms) -> Result<String, Box<dyn Error>> {
    if let KValue::Atom { name, payload } = val
        && payload.is_empty()
        && *name == atoms.div_by_zero
    {
        return Ok(format!("atom:{}", zed_rt::builtin_atom::DIV_BY_ZERO));
    }
    let mut rt = RtContext::default();
    let ow = kernel_to_word(&mut rt, val)?;
    let s = format_word_canonical(&rt, ow.as_ref(&rt.heap)?);
    rt.heap.release(ow)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(s)
}

fn verify_4way_exact(
    tag: &str,
    zir: &ZirModule,
    interner: &Interner,
    kernel_canon: &str,
    cache: &mut RuntimeArchiveCache,
) -> TestRes {
    let rc_plan = plan_module_rc(zir)?;
    let entry = zir.entry.ok_or("missing entry")?;
    let atoms = AtomTable::default();

    for (label, enable_proof_opts) in [("Pre-PE JIT", false), ("Post-PE JIT", true)] {
        let jit = JitModule::compile(
            zir,
            &rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts,
                atoms,
            },
        )?;
        let mut ctx = RtContext::default();
        let w = jit.call_func_owned(entry, &mut ctx, &[])?;
        let canon = format_word_canonical(&ctx, w.as_ref(&ctx.heap)?);
        ctx.heap.release(w)?;
        assert_eq!(ctx.heap.live_objects(), 0, "{tag} {label} RC leak");
        assert_eq!(canon, kernel_canon, "{tag} {label} != zed-kernel");
    }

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
    let out_dir = std::env::temp_dir().join(format!("zed-u09-parity-{tag}-{}", std::process::id()));
    let _ = fs::create_dir_all(&out_dir);
    let bin_path = out_dir.join("prog");
    let linked = link_executable_with_cache(&obj, &LinkConfig::new(&bin_path), cache)?;
    let elf_bytes = fs::read(&linked.path)?;
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let output = Command::new(&linked.path).output()?;
    let _ = fs::remove_dir_all(&out_dir);
    assert!(output.status.success(), "{tag} AOT ELF failed");
    let canon_aot = String::from_utf8_lossy(&output.stdout).trim().to_owned();
    assert_eq!(canon_aot, kernel_canon, "{tag} AOT ELF != zed-kernel");
    Ok(())
}

fn build_par_fork_partial_fail(
    fork_mode: ForkMode,
    guard_val: bool,
    br0_heap_str: bool,
    return_sum: bool,
) -> Result<(ZirModule, Interner), ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let guard = if matches!(fork_mode, ForkMode::Guarded) {
        Some(cb(&mut b, body, guard_val)?)
    } else {
        None
    };

    let (br0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let r0 = if br0_heap_str {
        b.emit_const(
            br0,
            ConstVal::Str("rc_owned_branch0".to_owned()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )?
        .1
    } else {
        let (a, c) = (ci(&mut b, br0, 10)?, ci(&mut b, br0, 5)?);
        b.emit_prim(br0, PrimOp::Add, &[a, c], EdgeFact::typed(ZirType::Int), sp)?
            .1
    };
    b.set_region_results(br0, &[r0])?;

    let (br1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (n20, z0) = (ci(&mut b, br1, 20)?, ci(&mut b, br1, 0)?);
    let r1 = b
        .emit_prim(
            br1,
            PrimOp::Div,
            &[n20, z0],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?
        .1;
    b.set_region_results(br1, &[r1])?;

    let out0_ty = if br0_heap_str {
        ZirType::Str
    } else {
        ZirType::Int
    };
    let (_, pf_outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode,
            spec_arm_mask: 0,
            guard,
            forwarded_inputs: &[],
            branches: &[br0, br1],
            branch_quanta: vec![WorkQuantum::constant(45, 60, 16); 2],
            out_facts: &[EdgeFact::typed(out0_ty), EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    // Explicitly return outs[1] (NOT outs[0]!) or outs[1] + outs[0] — old codegen left outs[1] uninit!
    let ret = if return_sum && !br0_heap_str {
        b.emit_prim(
            body,
            PrimOp::Add,
            &[pf_outs[1], pf_outs[0]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?
        .1
    } else {
        pf_outs[1]
    };
    b.set_region_results(body, &[ret])?;
    Ok((b.finish(), interner))
}

fn build_dag_partial_fail(
    fork_mode: ForkMode,
    guard_val: bool,
) -> Result<(ZirModule, Interner), ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let guard = if matches!(fork_mode, ForkMode::Guarded) {
        Some(cb(&mut b, body, guard_val)?)
    } else {
        None
    };

    let (c0, _) = b.create_region(RegionKind::DagChunk, &[])?;
    let (a, c) = (ci(&mut b, c0, 10)?, ci(&mut b, c0, 5)?);
    let r0 = b
        .emit_prim(c0, PrimOp::Add, &[a, c], EdgeFact::typed(ZirType::Int), sp)?
        .1;
    b.set_region_results(c0, &[r0])?;

    let (c1, _) = b.create_region(RegionKind::DagChunk, &[])?;
    let (n20, z0) = (ci(&mut b, c1, 20)?, ci(&mut b, c1, 0)?);
    let r1 = b
        .emit_prim(
            c1,
            PrimOp::Div,
            &[n20, z0],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?
        .1;
    b.set_region_results(c1, &[r1])?;

    let (_, outs) = b.emit_dag_schedule(
        body,
        DagScheduleEmitSpec {
            fork_mode,
            guard,
            outer_inputs: &[],
            chunks: vec![
                DagChunkMeta {
                    region: c0,
                    quantum: WorkQuantum::constant(45, 60, 0),
                    heft_rank: 100,
                    lpt_rank: 60,
                    heft_lane: 0,
                    input_sources: Vec::new(),
                    result_count: 1,
                },
                DagChunkMeta {
                    region: c1,
                    quantum: WorkQuantum::constant(45, 60, 0),
                    heft_rank: 50,
                    lpt_rank: 60,
                    heft_lane: 1,
                    input_sources: Vec::new(),
                    result_count: 1,
                },
            ],
            edges: Vec::<DagChunkEdge>::new(),
            output_sources: vec![(0, 0), (1, 0)],
            out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
        },
        sp,
    )?;
    // Explicitly return outs[1] (NOT outs[0]!) to catch broadcast-missing bugs in DagSchedule!
    b.set_region_results(body, &[outs[1]])?;
    Ok((b.finish(), interner))
}

#[test]
fn u09_par_fork_and_dag_multi_output_failure_broadcast_4way_parity() -> TestRes {
    let mut cache = RuntimeArchiveCache::default();
    let mut k_intern = Interner::new();
    let k_atoms = BuiltinAtoms::from_interner(&mut k_intern);
    let sc0 = k_intern.intern("c0");
    let sc1 = k_intern.intern("c1");
    let mut arena = TermArena::new();
    let k10 = arena.alloc(Term::Lit(KValue::Int(10i64.into())));
    let k5 = arena.alloc(Term::Lit(KValue::Int(5i64.into())));
    let add = arena.alloc(Term::Prim {
        prim: KPrim::Add,
        args: vec![k10, k5],
    });
    let k20 = arena.alloc(Term::Lit(KValue::Int(20i64.into())));
    let k0 = arena.alloc(Term::Lit(KValue::Int(0i64.into())));
    let div = arena.alloc(Term::Prim {
        prim: KPrim::Div,
        args: vec![k20, k0],
    });
    let pf_term = arena.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::All,
        branches: vec![add, div],
    });
    let k_pf_val = eval(&arena, pf_term, &mut BTreeMap::new(), k_atoms)?;
    let k_pf_canon = kernel_val_to_canon(&k_pf_val, k_atoms)?;

    let dag_term = arena.alloc(Term::DagSchedule {
        chunks: vec![
            KernelDagChunk {
                bind: sc0,
                body: add,
            },
            KernelDagChunk {
                bind: sc1,
                body: div,
            },
        ],
        outputs: vec![sc0, sc1],
    });
    let k_dag_val = eval(&arena, dag_term, &mut BTreeMap::new(), k_atoms)?;
    let k_dag_canon = kernel_val_to_canon(&k_dag_val, k_atoms)?;
    assert_eq!(k_dag_canon, k_pf_canon);

    for (tag, fm, gv, heap_str, ret_sum) in [
        ("pf_inline_out1", ForkMode::Inline, false, false, false),
        ("pf_always_out1", ForkMode::Always, false, false, false),
        ("pf_guard_t_out1", ForkMode::Guarded, true, false, false),
        ("pf_guard_f_out1", ForkMode::Guarded, false, false, false),
        ("pf_always_sum", ForkMode::Always, false, false, true),
        ("pf_always_rc_str", ForkMode::Always, false, true, false),
        ("pf_inline_rc_str", ForkMode::Inline, false, true, false),
    ] {
        let (zir, interner) = build_par_fork_partial_fail(fm, gv, heap_str, ret_sum)?;
        verify_4way_exact(tag, &zir, &interner, &k_pf_canon, &mut cache)?;
    }

    for (tag, fm, gv) in [
        ("dag_inline_out1", ForkMode::Inline, false),
        ("dag_always_out1", ForkMode::Always, false),
        ("dag_guard_t_out1", ForkMode::Guarded, true),
        ("dag_guard_f_out1", ForkMode::Guarded, false),
    ] {
        let (zir, interner) = build_dag_partial_fail(fm, gv)?;
        verify_4way_exact(tag, &zir, &interner, &k_dag_canon, &mut cache)?;
    }
    Ok(())
}
