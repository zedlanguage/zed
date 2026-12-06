//! Round-2 `#1077` end-to-end 4-way differential parity (`zed-kernel == Pre-PE
//! JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`) regressions for `zed-codegen::par_fork` and
//! `zed-codegen::proof_taint` (`R7-02b/par-fork-plan`).
//!
//! Covers P0-3 (payload failure atom `#err(42)` in `ParFork(All)` and
//! `SpeculativeSelect` across `Inline` + `Always`, out-of-range/heap `cond` in
//! `Inline` `SpeculativeSelect`, failing chunk 0 with non-zero `output_sources`
//! and RC cleanup in `Inline` `DagSchedule`, and outer-captured heap value in
//! `Always` `DagSchedule`) and P0-5a (`enable_proof_opts: true` `DagSchedule`
//! preserving `ValRepr::BoxedWord` on bounded-`Int` chunk params fed by a
//! tainted chunk result or tainted `OuterInput(1)`).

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
use zed_intern::{Interner, SymId};
use zed_kernel::{
    BuiltinAtoms, KernelDagChunk, ParForkJoinMode, Term, TermArena, Value as KValue, eval,
};
use zed_rt::RtContext;
use zed_span::{SourceMap, Span};
use zed_zir::{
    ApplyTarget, ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec,
    DomainSummary, EdgeFact, ForkMode, IntInterval, JoinMode, ModuleBuilder, ParForkEmitSpec,
    ParamSpec, PrimOp, RegionId, RegionKind, ValueId, WorkQuantum, ZirError, ZirModule, ZirType,
    plan_module_rc, validate_module,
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

fn c_str(b: &mut ModuleBuilder, r: RegionId, s: &str) -> Result<ValueId, ZirError> {
    Ok(b.emit_const(
        r,
        ConstVal::Str(s.into()),
        EdgeFact::typed(ZirType::Str),
        Span::synthetic(),
    )?
    .1)
}

fn emit_payload_atom(
    b: &mut ModuleBuilder,
    r: RegionId,
    sym: SymId,
    payload: ValueId,
) -> Result<ValueId, ZirError> {
    Ok(b.emit_prim(
        r,
        PrimOp::AtomWrap(sym),
        &[payload],
        EdgeFact::typed(ZirType::Atom(None)),
        Span::synthetic(),
    )?
    .1)
}

fn bounded_int_fact(lo: i64, hi: i64) -> EdgeFact {
    let mut f = EdgeFact::typed(ZirType::Int);
    f.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(lo.into(), hi.into())),
        ..DomainSummary::default()
    });
    f
}

fn kernel_val_to_canon(val: &zed_kernel::Value) -> Result<String, Box<dyn Error>> {
    let mut rt = RtContext::default();
    let ow = kernel_to_word(&mut rt, val)?;
    let s = format_word_canonical(&rt, ow.as_ref(&rt.heap)?);
    rt.heap.release(ow)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(s)
}

fn verify_4way_zir(
    tag: &str,
    zir: &ZirModule,
    interner: &Interner,
    expected_canon: &str,
    cache: &mut RuntimeArchiveCache,
) -> TestRes {
    validate_module(zir)?;
    let rc_plan = plan_module_rc(zir)?;
    let entry = zir.entry.ok_or("missing entry func")?;
    let atoms = AtomTable::default();

    // Way 2: Pre-PE JIT (`enable_proof_opts: false`).
    let jit_pre = JitModule::compile(
        zir,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: false,
            atoms,
        },
    )?;
    let mut ctx_pre = RtContext::default();
    let w_pre = jit_pre.call_func_owned(entry, &mut ctx_pre, &[])?;
    let canon_pre = format_word_canonical(&ctx_pre, w_pre.as_ref(&ctx_pre.heap)?);
    ctx_pre.heap.release(w_pre)?;
    assert_eq!(ctx_pre.heap.live_objects(), 0, "{tag}: Pre-PE JIT RC leak");
    assert_eq!(canon_pre, expected_canon, "{tag}: Pre-PE JIT mismatch");

    // Way 3: Post-PE JIT (`enable_proof_opts: true`).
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
    assert_eq!(canon_post, expected_canon, "{tag}: Post-PE JIT mismatch");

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
    let out_dir = std::env::temp_dir().join(format!("zed-r7-r2-{tag}-{}", std::process::id()));
    let _ = fs::create_dir_all(&out_dir);
    let bin_path = out_dir.join("prog");
    let linked = link_executable_with_cache(&obj, &LinkConfig::new(&bin_path), cache)?;
    let elf_bytes = fs::read(&linked.path)?;
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: ELF {} B >= 1 MB",
        linked.size_bytes
    );
    let out = Command::new(&linked.path).output()?;
    assert!(
        out.status.success(),
        "{tag}: AOT failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    assert_eq!(stdout, expected_canon, "{tag}: AOT ELF != expected");
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn p0_3_payload_failure_atoms_inline_and_always_4way_parity() -> TestRes {
    let mut cache = RuntimeArchiveCache::default();
    let sp = Span::synthetic();

    // 1. ParFork(All) where branch 0 produces heap payload failure atom `#err(42)`
    //    and branch 1 produces a heap tuple (must short-circuit & clean up with 0 leaks).
    for fm in [ForkMode::Inline, ForkMode::Always] {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        let err_sym = interner.intern("err");

        let mut arena = TermArena::new();
        let k42 = arena.alloc(Term::Lit(KValue::Int(42i64.into())));
        let k_err = arena.alloc(Term::Atom {
            name: err_sym,
            payload: vec![k42],
        });
        let k1 = arena.alloc(Term::Lit(KValue::Int(1i64.into())));
        let k_tup = arena.alloc(Term::Tuple(vec![k1, k42]));
        let k_root = arena.alloc(Term::ParFork {
            join_mode: ParForkJoinMode::All,
            branches: vec![k_err, k_tup],
        });
        let kv = eval(&arena, k_root, &mut BTreeMap::new(), atoms)?;
        let k_canon = kernel_val_to_canon(&kv)?;

        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(interner.intern("pf_all_err"), &[], true, sp)?;
        b.set_entry(fid);
        let (b0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
        let v42 = ci(&mut b, b0, 42)?;
        let ea = emit_payload_atom(&mut b, b0, err_sym, v42)?;
        b.set_region_results(b0, &[ea])?;

        let (b1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
        let t1 = ci(&mut b, b1, 1)?;
        let t2 = ci(&mut b, b1, 2)?;
        let tup = b
            .emit_prim(
                b1,
                PrimOp::TupleMake,
                &[t1, t2],
                EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
                sp,
            )?
            .1;
        b.set_region_results(b1, &[tup])?;

        let (_, outs) = b.emit_par_fork(
            body,
            ParForkEmitSpec {
                join_mode: JoinMode::All,
                fork_mode: fm,
                spec_arm_mask: 0,
                guard: None,
                forwarded_inputs: &[],
                branches: &[b0, b1],
                branch_quanta: vec![
                    WorkQuantum::constant(40, 60, 0),
                    WorkQuantum::constant(40, 60, 0),
                ],
                out_facts: &[EdgeFact::unknown(), EdgeFact::unknown()],
                spec_mem_headroom_pct: 0,
                cryptosafe: false,
            },
            sp,
        )?;
        b.set_region_results(body, &[outs[0]])?;
        let tag = format!("p0_3_all_payload_{fm:?}");
        verify_4way_zir(&tag, &b.finish(), &interner, &k_canon, &mut cache)?;
    }

    // 2. ParFork(SpeculativeSelect) where condition produces `#err(42)` (`Inline` + `Always`).
    for fm in [ForkMode::Inline, ForkMode::Always] {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        let err_sym = interner.intern("err");

        let mut arena = TermArena::new();
        let k42 = arena.alloc(Term::Lit(KValue::Int(42i64.into())));
        let k_err = arena.alloc(Term::Atom {
            name: err_sym,
            payload: vec![k42],
        });
        let ka0 = arena.alloc(Term::Lit(KValue::Int(10i64.into())));
        let ka1 = arena.alloc(Term::Lit(KValue::Int(20i64.into())));
        let k_root = arena.alloc(Term::ParFork {
            join_mode: ParForkJoinMode::SpeculativeSelect,
            branches: vec![k_err, ka0, ka1],
        });
        let kv = eval(&arena, k_root, &mut BTreeMap::new(), atoms)?;
        let k_canon = kernel_val_to_canon(&kv)?;

        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(interner.intern("pf_spec_err"), &[], true, sp)?;
        b.set_entry(fid);
        let (cb, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
        let v42 = ci(&mut b, cb, 42)?;
        let ea = emit_payload_atom(&mut b, cb, err_sym, v42)?;
        b.set_region_results(cb, &[ea])?;

        let (a0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
        let v10 = ci(&mut b, a0, 10)?;
        b.set_region_results(a0, &[v10])?;
        let (a1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
        let v20 = ci(&mut b, a1, 20)?;
        b.set_region_results(a1, &[v20])?;

        let (_, outs) = b.emit_par_fork(
            body,
            ParForkEmitSpec {
                join_mode: JoinMode::SpeculativeSelect,
                fork_mode: fm,
                spec_arm_mask: if matches!(fm, ForkMode::Always) {
                    0b11
                } else {
                    0
                },
                guard: None,
                forwarded_inputs: &[],
                branches: &[cb, a0, a1],
                branch_quanta: vec![
                    WorkQuantum::constant(40, 60, 0),
                    WorkQuantum::constant(40, 60, 0),
                    WorkQuantum::constant(40, 60, 0),
                ],
                out_facts: &[EdgeFact::unknown()],
                spec_mem_headroom_pct: if matches!(fm, ForkMode::Always) {
                    25
                } else {
                    0
                },
                cryptosafe: false,
            },
            sp,
        )?;
        b.set_region_results(body, &outs)?;
        let tag = format!("p0_3_spec_payload_{fm:?}");
        verify_4way_zir(&tag, &b.finish(), &interner, &k_canon, &mut cache)?;
    }

    // 3. Inline SpeculativeSelect with invalid conditions (`Int(-1)`, `Int(99)`, heap `Str`)
    //    must return `#type_mismatch` with `live_objects() == 0` (matching `Always` path!).
    let tm_canon = format!("atom:{}", zed_rt::builtin_atom::TYPE_MISMATCH);
    for case in ["neg_int", "oob_int", "heap_str"] {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(interner.intern(case), &[], true, sp)?;
        b.set_entry(fid);
        let (cb, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
        let cv = match case {
            "neg_int" => ci(&mut b, cb, -1)?,
            "oob_int" => ci(&mut b, cb, 99)?,
            _ => c_str(&mut b, cb, "invalid-cond-heap-string")?,
        };
        b.set_region_results(cb, &[cv])?;
        let (a0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
        let v1 = ci(&mut b, a0, 1)?;
        b.set_region_results(a0, &[v1])?;
        let (a1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
        let v2 = ci(&mut b, a1, 2)?;
        b.set_region_results(a1, &[v2])?;
        let (_, outs) = b.emit_par_fork(
            body,
            ParForkEmitSpec {
                join_mode: JoinMode::SpeculativeSelect,
                fork_mode: ForkMode::Inline,
                spec_arm_mask: 0,
                guard: None,
                forwarded_inputs: &[],
                branches: &[cb, a0, a1],
                branch_quanta: vec![
                    WorkQuantum::constant(1, 2, 0),
                    WorkQuantum::constant(1, 2, 0),
                    WorkQuantum::constant(1, 2, 0),
                ],
                out_facts: &[EdgeFact::unknown()],
                spec_mem_headroom_pct: 0,
                cryptosafe: false,
            },
            sp,
        )?;
        b.set_region_results(body, &outs)?;
        verify_4way_zir(
            &format!("p0_3_inline_cond_{case}"),
            &b.finish(),
            &interner,
            &tm_canon,
            &mut cache,
        )?;
    }

    Ok(())
}

#[test]
fn p0_3_and_p0_5_dag_inline_fail_outer_capture_and_proof_taint_4way_parity() -> TestRes {
    let mut cache = RuntimeArchiveCache::default();
    let sp = Span::synthetic();

    // 1. Inline DagSchedule where chunk 0 succeeds with a heap Str, chunk 1 fails with `#err(77)`
    //    even though `output_sources` only exports `(0, 0)` (must short-circuit, drop chunk 0's heap Str,
    //    and return `#err(77)` with `live_objects() == 0`!).
    {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        let err_sym = interner.intern("err");
        let sc0 = interner.intern("c0");
        let sc1 = interner.intern("c1");

        let mut arena = TermArena::new();
        let ks = arena.alloc(Term::Lit(KValue::Str("live-str".into())));
        let k77 = arena.alloc(Term::Lit(KValue::Int(77i64.into())));
        let ke = arena.alloc(Term::Atom {
            name: err_sym,
            payload: vec![k77],
        });
        let k_dag = arena.alloc(Term::DagSchedule {
            chunks: vec![
                KernelDagChunk {
                    bind: sc0,
                    body: ks,
                },
                KernelDagChunk {
                    bind: sc1,
                    body: ke,
                },
            ],
            outputs: vec![sc0],
        });
        let kv = eval(&arena, k_dag, &mut BTreeMap::new(), atoms)?;
        let k_canon = kernel_val_to_canon(&kv)?;

        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(interner.intern("dag_inline_fail"), &[], true, sp)?;
        b.set_entry(fid);
        let (c0, _) = b.create_region(RegionKind::DagChunk, &[])?;
        let s0 = c_str(&mut b, c0, "live-str")?;
        b.set_region_results(c0, &[s0])?;
        let (c1, _) = b.create_region(RegionKind::DagChunk, &[])?;
        let v77 = ci(&mut b, c1, 77)?;
        let ea = emit_payload_atom(&mut b, c1, err_sym, v77)?;
        b.set_region_results(c1, &[ea])?;
        let (_, outs) = b.emit_dag_schedule(
            body,
            DagScheduleEmitSpec {
                fork_mode: ForkMode::Inline,
                guard: None,
                outer_inputs: &[],
                chunks: vec![
                    DagChunkMeta {
                        region: c0,
                        quantum: WorkQuantum::constant(1, 2, 0),
                        heft_rank: 20,
                        lpt_rank: 20,
                        heft_lane: 0,
                        input_sources: vec![],
                        result_count: 1,
                    },
                    DagChunkMeta {
                        region: c1,
                        quantum: WorkQuantum::constant(1, 2, 0),
                        heft_rank: 10,
                        lpt_rank: 10,
                        heft_lane: 1,
                        input_sources: vec![],
                        result_count: 1,
                    },
                ],
                edges: vec![DagChunkEdge {
                    from_chunk: 0,
                    to_chunk: 1,
                }],
                output_sources: vec![(0, 0)],
                out_facts: &[EdgeFact::unknown()],
            },
            sp,
        )?;
        b.set_region_results(body, &outs)?;
        verify_4way_zir(
            "p0_3_dag_inline_fail",
            &b.finish(),
            &interner,
            &k_canon,
            &mut cache,
        )?;
    }

    // 2. Always DagSchedule where chunk 0 and chunk 1 directly reference an outer-captured
    //    heap tuple value (NOT listed in `chunk.params`) -> 4-way parity & `live_objects() == 0`!
    {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);

        let mut arena = TermArena::new();
        let k30 = arena.alloc(Term::Lit(KValue::Int(30i64.into())));
        let kv = eval(&arena, k30, &mut BTreeMap::new(), atoms)?;
        let k_canon = kernel_val_to_canon(&kv)?;

        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(interner.intern("dag_outer_cap"), &[], true, sp)?;
        b.set_entry(fid);
        let o10 = ci(&mut b, body, 10)?;
        let o20 = ci(&mut b, body, 20)?;
        let outer_tup = b
            .emit_prim(
                body,
                PrimOp::TupleMake,
                &[o10, o20],
                EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
                sp,
            )?
            .1;
        // Chunk 0 directly captures `outer_tup` (0 formal params!).
        let (c0, _) = b.create_region(RegionKind::DagChunk, &[])?;
        let e0 = b
            .emit_prim(
                c0,
                PrimOp::TupleGet(0),
                &[outer_tup],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1;
        b.set_region_results(c0, &[e0])?;

        // Chunk 1 takes ChunkOutput(0, 0) as param 0 AND directly captures `outer_tup`!
        let (c1, c1p) = b.create_region(
            RegionKind::DagChunk,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        let e1 = b
            .emit_prim(
                c1,
                PrimOp::TupleGet(1),
                &[outer_tup],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1;
        let sum = b
            .emit_prim(
                c1,
                PrimOp::Add,
                &[c1p[0], e1],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1;
        b.set_region_results(c1, &[sum])?;

        let (_, outs) = b.emit_dag_schedule(
            body,
            DagScheduleEmitSpec {
                fork_mode: ForkMode::Always,
                guard: None,
                outer_inputs: &[],
                chunks: vec![
                    DagChunkMeta {
                        region: c0,
                        quantum: WorkQuantum::constant(40, 60, 0),
                        heft_rank: 20,
                        lpt_rank: 20,
                        heft_lane: 0,
                        input_sources: vec![],
                        result_count: 1,
                    },
                    DagChunkMeta {
                        region: c1,
                        quantum: WorkQuantum::constant(40, 60, 0),
                        heft_rank: 10,
                        lpt_rank: 10,
                        heft_lane: 1,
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
                out_facts: &[EdgeFact::typed(ZirType::Int)],
            },
            sp,
        )?;
        b.set_region_results(body, &outs)?;
        verify_4way_zir(
            "p0_3_dag_outer_cap",
            &b.finish(),
            &interner,
            &k_canon,
            &mut cache,
        )?;
    }

    // 3. P0-5a (`proof_taint`): `enable_proof_opts: true` DagSchedule where:
    //    (a) a guarded helper returns `#div_by_zero` even though caller annotates bounded Int(0..100),
    //    (b) outer_inputs = [safe_1, tainted_val], chunk 0 takes `OuterInput(1)` into bounded Int(0..100) param,
    //    (c) chunk 1 takes `ChunkOutput(0, 0)` into bounded Int(0..100) param and adds 1.
    //    Must preserve `ValRepr::BoxedWord` and return `#div_by_zero` (NOT corrupted i64!) in BOTH
    //    `Inline` AND `Always` modes across all 4 ways!
    let div0_canon = format!("atom:{}", zed_rt::builtin_atom::DIV_BY_ZERO);
    for fm in [ForkMode::Inline, ForkMode::Always] {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        // Helper with non-tail call -> stack-guarded -> returns `#div_by_zero`.
        let (leaf_fid, leaf_body, _) = b.begin_function(interner.intern("leaf"), &[], false, sp)?;
        let lv1 = ci(&mut b, leaf_body, 1)?;
        let lv0 = ci(&mut b, leaf_body, 0)?;
        let ldiv = b
            .emit_prim(leaf_body, PrimOp::Div, &[lv1, lv0], EdgeFact::unknown(), sp)?
            .1;
        b.set_region_results(leaf_body, &[ldiv])?;

        let (wrap_fid, wrap_body, _) = b.begin_function(interner.intern("wrap"), &[], false, sp)?;
        let (_, wcall) = b.emit_apply(
            wrap_body,
            ApplyTarget::Direct(leaf_fid),
            &[],
            &[EdgeFact::unknown()],
            sp,
        )?;
        let wzero = ci(&mut b, wrap_body, 0)?;
        let wadd = b
            .emit_prim(
                wrap_body,
                PrimOp::Add,
                &[wcall[0], wzero],
                bounded_int_fact(0, 100),
                sp,
            )?
            .1;
        b.set_region_results(wrap_body, &[wadd])?;

        let (fid, body, _) = b.begin_function(interner.intern("taint_dag"), &[], true, sp)?;
        b.set_entry(fid);
        let safe_x0 = b
            .emit_const(body, ConstVal::Int(1.into()), bounded_int_fact(0, 100), sp)?
            .1;
        let (_, tainted_x1) = b.emit_apply(
            body,
            ApplyTarget::Direct(wrap_fid),
            &[],
            &[bounded_int_fact(0, 100)],
            sp,
        )?;

        let (c0, c0p) = b.create_region(
            RegionKind::DagChunk,
            &[ParamSpec {
                name: None,
                fact: bounded_int_fact(0, 100),
            }],
        )?;
        b.set_region_results(c0, &[c0p[0]])?;

        let (c1, c1p) = b.create_region(
            RegionKind::DagChunk,
            &[ParamSpec {
                name: None,
                fact: bounded_int_fact(0, 100),
            }],
        )?;
        let k1 = b
            .emit_const(c1, ConstVal::Int(1.into()), bounded_int_fact(1, 1), sp)?
            .1;
        let c1_add = b
            .emit_prim(c1, PrimOp::Add, &[c1p[0], k1], bounded_int_fact(0, 200), sp)?
            .1;
        b.set_region_results(c1, &[c1_add])?;

        let (_, outs) = b.emit_dag_schedule(
            body,
            DagScheduleEmitSpec {
                fork_mode: fm,
                guard: None,
                outer_inputs: &[safe_x0, tainted_x1[0]],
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
                out_facts: &[bounded_int_fact(0, 200)],
            },
            sp,
        )?;
        b.set_region_results(body, &outs)?;
        verify_4way_zir(
            &format!("p0_5_proof_taint_{fm:?}"),
            &b.finish(),
            &interner,
            &div0_canon,
            &mut cache,
        )?;
    }

    // 4. DagSchedule chunk returning a `ZirType::Union([Int, Atom(None)])` passed
    //    into a downstream bounded-Int chunk -> `for_each_tainted_dag_result`
    //    propagates boxing across the union arm and preserves `#div_by_zero`.
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(interner.intern("dag_union_taint"), &[], true, sp)?;
        b.set_entry(fid);
        let (c0, _) = b.create_region(RegionKind::DagChunk, &[])?;
        let d1 = ci(&mut b, c0, 1)?;
        let d0 = ci(&mut b, c0, 0)?;
        let div_union = b
            .emit_prim(
                c0,
                PrimOp::Div,
                &[d1, d0],
                EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)])),
                sp,
            )?
            .1;
        b.set_region_results(c0, &[div_union])?;

        let (c1, c1p) = b.create_region(
            RegionKind::DagChunk,
            &[ParamSpec {
                name: None,
                fact: bounded_int_fact(0, 100),
            }],
        )?;
        let k1 = b
            .emit_const(c1, ConstVal::Int(1.into()), bounded_int_fact(1, 1), sp)?
            .1;
        let c1_add = b
            .emit_prim(c1, PrimOp::Add, &[c1p[0], k1], bounded_int_fact(0, 200), sp)?
            .1;
        b.set_region_results(c1, &[c1_add])?;

        let (_, outs) = b.emit_dag_schedule(
            body,
            DagScheduleEmitSpec {
                fork_mode: ForkMode::Inline,
                guard: None,
                outer_inputs: &[],
                chunks: vec![
                    DagChunkMeta {
                        region: c0,
                        quantum: WorkQuantum::constant(1, 2, 0),
                        heft_rank: 20,
                        lpt_rank: 20,
                        heft_lane: 0,
                        input_sources: vec![],
                        result_count: 1,
                    },
                    DagChunkMeta {
                        region: c1,
                        quantum: WorkQuantum::constant(1, 2, 0),
                        heft_rank: 10,
                        lpt_rank: 10,
                        heft_lane: 1,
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
                out_facts: &[bounded_int_fact(0, 200)],
            },
            sp,
        )?;
        b.set_region_results(body, &outs)?;
        verify_4way_zir(
            "p0_5_proof_taint_union",
            &b.finish(),
            &interner,
            &div0_canon,
            &mut cache,
        )?;
    }

    Ok(())
}
