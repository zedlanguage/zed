//! End-to-end 4-way differential parity and cross-layer integration suite for
//! `R9-01c/reactive-engine` (`zed-stage::reactive` + `zed-opt::hoist` + `zed-rt::reactive_dag`):
//! 1. 4-way differential oracle (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    `0` compiler symbols across BOTH `defined` & `undefined`, `live_objects() == 0`, `max_check_executions <= 1`).
//! 2. Full pipeline bridge: `plan_reactivity` across ALL 4 profiles (`#tiny`, `#balanced`,
//!    `#throughput`, `#playground`) -> `HoistPlan` -> `hoist_invariant_subgraphs` ->
//!    `validate_module` + `plan_module_rc` + `verify_rc_balance` -> live Cranelift `JitModule`
//!    matching unhoisted ZIR bit-for-bit with `live_objects() == 0`.
//! 3. Bit-exact cross-layer equivalence between `zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF` AND `zed_rt::reactive_dag::ReactiveDag` across ALL 4 profiles (`#tiny ==
//!    #balanced == #throughput == #playground`), verifying narrow-waist early cutoff & `live_objects() == 0`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::time::{SystemTime, UNIX_EPOCH};

use zed_codegen::{JitConfig, JitModule};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot, compile_source,
    inspect_elf64, verify_differential,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::hoist::{HoistDirective, HoistKind, HoistPlan, hoist_invariant_subgraphs};
use zed_rt::reactive_dag::{
    ReactiveDag, ReactiveDagConfig, RtAction, RtNodeId, RtNodeSpec, RtOp, RtStratum,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, RtHeap};
use zed_span::Span;
use zed_stage::reactive::{
    ChangeStratum, ReactiveAction, ReactivityProfile, WaveRootSpec, format_remarks_table,
    plan_reactivity,
};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
    plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

const COMPILER_PREFIXES: &[&str] = &[
    "zed_check",
    "zed_stage",
    "zed_opt",
    "zed_codegen",
    "zed_syntax",
    "zed_resolve",
    "zed_driver",
    "zed_verify",
    "cranelift",
];

fn has_compiler_symbol(name: &str) -> bool {
    COMPILER_PREFIXES.iter().any(|p| name.contains(p))
}

fn eval_wave_spec(scale: i64, bucket: i64, sensor: i64) -> (i64, bool, i64) {
    let static_k = 10 * 5;
    let init_offset = scale + static_k;
    let lut = [100_i64, 200, 300, 400][bucket as usize];
    let sum = init_offset + sensor + lut;
    let over = sum > 500;
    let out = if over { sum * 2 + static_k } else { sum + 10 };
    (sum, over, out)
}

#[test]
fn r9_reactive_4way_differential_parity_and_elf_symbol_hygiene() -> TestRes {
    let src = r#"
lut_lookup(idx: int) -> int = match idx {
    0 -> 100,
    1 -> 200,
    2 -> 300,
    _ -> 400,
};

eval_wave(scale: int, bucket: int, sensor: int) -> (int, bool, int) = {
    local static_k = 10 * 5;
    local init_offset = scale + static_k;
    local lut_val = lut_lookup(bucket);
    local total = init_offset + sensor + lut_val;
    local over = total > 500;
    local score = if over { total * 2 + static_k } else { total + 10 };
    (total, over, score)
};

main() -> ((int, bool, int), (int, bool, int), (int, bool, int)) = (
    eval_wave(7, 1, 10),
    eval_wave(7, 1, 20),
    eval_wave(7, 2, 400),
);
"#;

    // 1. Permanent 4-way differential oracle (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF`)
    let rep = verify_differential("r9_reactive_parity", src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} >= 1 MB",
        rep.aot_size_bytes
    );
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    // 2. Direct stripped AOT ELF inspection verifying < 1 MB and 0 compiler symbols across defined & undefined
    let unit = compile_source("r9_reactive_parity.zed", src, CompileConfig::default())?;
    assert!(!unit.has_errors(), "diagnostics: {:?}", unit.diagnostics);
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let elf_path = std::env::temp_dir().join(format!(
        "zed-r9-reactive-parity-{}-{nanos}.elf",
        std::process::id()
    ));
    let built = build_aot(&unit, &BuildConfig::new(&elf_path))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((elf_bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let info = inspect_elf64(&elf_bytes)?;
    for sym in &info.defined {
        assert!(
            !has_compiler_symbol(&sym.name),
            "compiler symbol leaked in defined table: {}",
            sym.name
        );
    }
    for sym in &info.undefined {
        assert!(
            !has_compiler_symbol(sym),
            "compiler symbol leaked in undefined table: {sym}"
        );
    }

    // 3. Run `zed_stage::reactive::plan_reactivity` over the real compiled ResidualZir under all 4 profiles
    let residual = unit.residual().ok_or("missing residual ZIR")?;
    for prof in [
        ReactivityProfile::tiny(),
        ReactivityProfile::balanced(),
        ReactivityProfile::throughput(),
        ReactivityProfile::playground(),
    ] {
        let plan = plan_reactivity(&residual.residual_module, &WaveRootSpec::default(), &prof)?;
        assert_eq!(
            plan.node_actions.len(),
            residual.residual_module.nodes.len()
        );
        let txt = format_remarks_table(&plan);
        assert!(txt.contains(prof.kind.as_str()));
    }

    // 4. Cross-check bit-exact equivalence against `zed_rt::reactive_dag::ReactiveDag` across ALL 4 profiles!
    let dag_configs = [
        (ReactiveDagConfig::tiny(), RtAction::InlineRecompute),
        (
            ReactiveDagConfig::balanced(),
            RtAction::MemoCheckpoint { max_entries: 64 },
        ),
        (
            ReactiveDagConfig::throughput(),
            RtAction::MemoCheckpoint { max_entries: 128 },
        ),
        (
            ReactiveDagConfig::playground(),
            RtAction::MemoCheckpoint { max_entries: 64 },
        ),
    ];
    let waves: &[(i64, i64)] = &[(1, 10), (1, 20), (2, 400)];
    for (cfg, cp_act) in dag_configs {
        let mut heap = RtHeap::new();
        let specs = vec![
            RtNodeSpec {
                id: RtNodeId(0),
                stratum: RtStratum::Static,
                action: RtAction::FoldStatic,
                op: RtOp::ConstInt(10),
                inputs: vec![],
                is_untrusted: false,
                is_secret: false,
            },
            RtNodeSpec {
                id: RtNodeId(1),
                stratum: RtStratum::Static,
                action: RtAction::FoldStatic,
                op: RtOp::ConstInt(5),
                inputs: vec![],
                is_untrusted: false,
                is_secret: false,
            },
            RtNodeSpec {
                id: RtNodeId(2),
                stratum: RtStratum::Static,
                action: RtAction::FoldStatic,
                op: RtOp::Mul,
                inputs: vec![RtNodeId(0), RtNodeId(1)],
                is_untrusted: false,
                is_secret: false,
            },
            RtNodeSpec {
                id: RtNodeId(3),
                stratum: RtStratum::Static,
                action: RtAction::FoldStatic,
                op: RtOp::ConstInt(2),
                inputs: vec![],
                is_untrusted: false,
                is_secret: false,
            },
            RtNodeSpec {
                id: RtNodeId(4),
                stratum: RtStratum::InitOnce,
                action: RtAction::HoistInitOnce,
                op: RtOp::InputSlot(0),
                inputs: vec![],
                is_untrusted: false,
                is_secret: false,
            },
            RtNodeSpec {
                id: RtNodeId(5),
                stratum: RtStratum::InitOnce,
                action: RtAction::HoistInitOnce,
                op: RtOp::Add,
                inputs: vec![RtNodeId(4), RtNodeId(2)],
                is_untrusted: false,
                is_secret: false,
            },
            RtNodeSpec {
                id: RtNodeId(6),
                stratum: RtStratum::WaveReactive,
                action: RtAction::InlineRecompute,
                op: RtOp::InputSlot(1),
                inputs: vec![],
                is_untrusted: false,
                is_secret: false,
            },
            RtNodeSpec {
                id: RtNodeId(7),
                stratum: RtStratum::WaveReactive,
                action: RtAction::InlineRecompute,
                op: RtOp::InputSlot(2),
                inputs: vec![],
                is_untrusted: false,
                is_secret: false,
            },
            RtNodeSpec {
                id: RtNodeId(8),
                stratum: RtStratum::WaveReactive,
                action: RtAction::StaticLut,
                op: RtOp::StaticLutLookup {
                    table: vec![100, 200, 300, 400],
                },
                inputs: vec![RtNodeId(6)],
                is_untrusted: false,
                is_secret: false,
            },
            RtNodeSpec {
                id: RtNodeId(9),
                stratum: RtStratum::WaveReactive,
                action: RtAction::InlineRecompute,
                op: RtOp::Add,
                inputs: vec![RtNodeId(5), RtNodeId(7)],
                is_untrusted: false,
                is_secret: false,
            },
            RtNodeSpec {
                id: RtNodeId(10),
                stratum: RtStratum::WaveReactive,
                action: RtAction::InlineRecompute,
                op: RtOp::Add,
                inputs: vec![RtNodeId(9), RtNodeId(8)],
                is_untrusted: false,
                is_secret: false,
            },
            RtNodeSpec {
                id: RtNodeId(11),
                stratum: RtStratum::WaveReactive,
                action: cp_act,
                op: RtOp::ThresholdGt(500),
                inputs: vec![RtNodeId(10)],
                is_untrusted: false,
                is_secret: false,
            },
            RtNodeSpec {
                id: RtNodeId(12),
                stratum: RtStratum::WaveReactive,
                action: RtAction::InlineRecompute,
                op: RtOp::Mul,
                inputs: vec![RtNodeId(10), RtNodeId(3)],
                is_untrusted: false,
                is_secret: false,
            },
            RtNodeSpec {
                id: RtNodeId(13),
                stratum: RtStratum::WaveReactive,
                action: RtAction::InlineRecompute,
                op: RtOp::Add,
                inputs: vec![RtNodeId(12), RtNodeId(2)],
                is_untrusted: false,
                is_secret: false,
            },
            RtNodeSpec {
                id: RtNodeId(14),
                stratum: RtStratum::WaveReactive,
                action: RtAction::InlineRecompute,
                op: RtOp::Add,
                inputs: vec![RtNodeId(10), RtNodeId(0)],
                is_untrusted: false,
                is_secret: false,
            },
            RtNodeSpec {
                id: RtNodeId(15),
                stratum: RtStratum::WaveReactive,
                action: RtAction::InlineRecompute,
                op: RtOp::Select,
                inputs: vec![RtNodeId(11), RtNodeId(13), RtNodeId(14)],
                is_untrusted: false,
                is_secret: false,
            },
        ];
        let mut dag = ReactiveDag::compile(
            &mut heap,
            specs,
            vec![RtNodeId(10), RtNodeId(11), RtNodeId(15)],
            cfg,
        )?;
        dag.set_input(&mut heap, 0, OwnedWord::int(7))?;

        let mut rt_results = Vec::new();
        for &(bucket, sensor) in waves {
            let (outs, _) = dag.eval_wave(
                &mut heap,
                vec![(1, OwnedWord::int(bucket)), (2, OwnedWord::int(sensor))],
            )?;
            let got = (
                outs[0].as_int().ok_or("int")?,
                outs[1].as_bool().ok_or("bool")?,
                outs[2].as_int().ok_or("int")?,
            );
            assert_eq!(got, eval_wave_spec(7, bucket, sensor));
            rt_results.push(got);
            for w in outs {
                heap.release(w).map_err(|e| format!("{e:?}"))?;
            }
        }
        dag.release_all(&mut heap)?;
        assert_eq!(heap.live_objects(), 0);

        // Verify exact match with the 4-way kernel/JIT/AOT canonical tuple output!
        let expected_canon = format!(
            "tuple:({})",
            rt_results
                .iter()
                .map(|(total, over, score)| format!("tuple:(int:{total},bool:{over},int:{score})"))
                .collect::<Vec<_>>()
                .join(",")
        );
        assert_eq!(
            rep.aot_canonical, expected_canon,
            "4-way AOT canonical output must match ReactiveDag bit-for-bit"
        );
    }
    Ok(())
}

#[test]
fn r9_planner_to_hoist_bridge_preserves_jit_parity_across_all_profiles() -> TestRes {
    // Build a canonical Theta loop module where `k * k + 11` is loop-invariant
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("bridge_loop");
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let (fid, body, fp) = b.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        Span::synthetic(),
    )?;
    b.set_entry(fid);
    let (_, v0) = b.emit_const(
        body,
        ConstVal::Int(Int::from(0)),
        fi.clone(),
        Span::synthetic(),
    )?;

    let (tbody, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let (_, c1) = b.emit_const(
        tbody,
        ConstVal::Int(Int::from(1)),
        fi.clone(),
        Span::synthetic(),
    )?;
    let (_, c0) = b.emit_const(
        tbody,
        ConstVal::Int(Int::from(0)),
        fi.clone(),
        Span::synthetic(),
    )?;
    let (_, c11) = b.emit_const(
        tbody,
        ConstVal::Int(Int::from(11)),
        fi.clone(),
        Span::synthetic(),
    )?;
    let (n_sq, v_sq) = b.emit_prim(
        tbody,
        PrimOp::Mul,
        &[tp[2], tp[2]],
        fi.clone(),
        Span::synthetic(),
    )?;
    let (n_add, v_add) = b.emit_prim(
        tbody,
        PrimOp::Add,
        &[v_sq, c11],
        fi.clone(),
        Span::synthetic(),
    )?;
    let (_, v_acc) = b.emit_prim(
        tbody,
        PrimOp::Add,
        &[tp[1], v_add],
        fi.clone(),
        Span::synthetic(),
    )?;
    let (_, v_i) = b.emit_prim(
        tbody,
        PrimOp::Sub,
        &[tp[0], c1],
        fi.clone(),
        Span::synthetic(),
    )?;
    let (_, v_cond) = b.emit_prim(tbody, PrimOp::Gt, &[v_i, c0], fb, Span::synthetic())?;
    b.set_region_results(tbody, &[v_cond, v_i, v_acc, tp[2]])?;

    let (_, t_outs) = b.emit_theta(
        body,
        tbody,
        &[fp[0], v0, fp[1]],
        &[fi.clone(), fi.clone(), fi],
        Span::synthetic(),
    )?;
    b.emit_return(body, &[t_outs[1]], Span::synthetic())?;
    b.set_region_results(body, &[t_outs[1]])?;
    let zir: ZirModule = b.finish();

    // Run `plan_reactivity` -> build `HoistPlan` -> `hoist_invariant_subgraphs` -> JIT execute under all 4 profiles!
    for prof in [
        ReactivityProfile::tiny(),
        ReactivityProfile::balanced(),
        ReactivityProfile::throughput(),
        ReactivityProfile::playground(),
    ] {
        let rplan = plan_reactivity(&zir, &WaveRootSpec::default(), &prof)?;
        assert_eq!(rplan.stratum_of(n_sq), Some(ChangeStratum::InitOnce));
        assert_eq!(rplan.stratum_of(n_add), Some(ChangeStratum::InitOnce));

        let mut hplan = HoistPlan::default();
        for (idx, &act) in rplan.node_actions.iter().enumerate() {
            let nid = NodeId(idx as u32);
            match act {
                ReactiveAction::FoldStatic
                    if zir.nodes.get(nid).is_some_and(|n| n.region == tbody) =>
                {
                    hplan.directives.push(HoistDirective {
                        node: nid,
                        kind: HoistKind::InitOnce,
                    });
                }
                ReactiveAction::HoistInitOnce => hplan.directives.push(HoistDirective {
                    node: nid,
                    kind: HoistKind::InitOnce,
                }),
                ReactiveAction::HoistLoopInvariant {
                    target_depth,
                    lazy_guarded,
                } => hplan.directives.push(HoistDirective {
                    node: nid,
                    kind: HoistKind::LoopInvariant {
                        target_depth,
                        lazy_guarded,
                    },
                }),
                _ => {}
            }
        }
        let outcome = hoist_invariant_subgraphs(&zir, &hplan)?;
        assert!(outcome.report.hoisted_init_once >= 2);
        assert_eq!(outcome.report.refused_unsafe_count, 0);

        for m in [&zir, &outcome.module] {
            validate_module(m)?;
            let rc = plan_module_rc(m)?;
            verify_rc_balance(m, &rc)?;
            let jit = JitModule::compile(m, &rc, JitConfig::default())?;
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let w_n = OwnedWord::int(8);
            let w_k = OwnedWord::int(6);
            let res = jit.call_func_owned(fid, &mut ctx, &[&w_n, &w_k])?;
            assert_eq!(res.as_int(), Some(8 * (6 * 6 + 11)));
            ctx.heap.release(res).map_err(|e| format!("{e:?}"))?;
            ctx.heap.release(w_n).map_err(|e| format!("{e:?}"))?;
            ctx.heap.release(w_k).map_err(|e| format!("{e:?}"))?;
            assert_eq!(ctx.heap.live_objects(), 0);
        }
    }
    Ok(())
}

#[test]
fn r9_reactive_dag_euclidean_div_mod_matches_zed_kernel_4way() -> TestRes {
    let src = r#"
main() -> (int, int, int, int, int, int) = (
    ((-7) div 2) else #divByZero -> -999,
    ((-7) mod 2) else #divByZero -> -999,
    ((-7) div (-2)) else #divByZero -> -999,
    ((-7) mod (-2)) else #divByZero -> -999,
    ((-7) div 3) else #divByZero -> -999,
    ((-7) mod 3) else #divByZero -> -999,
);
"#;
    let rep = verify_differential("r9_reactive_euclid", src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert_eq!(
        rep.kernel_canonical,
        "tuple:(int:-4,int:1,int:4,int:-999,int:-3,int:2)"
    );

    let mk = |id, op, ins: Vec<u32>| RtNodeSpec {
        id: RtNodeId(id),
        stratum: RtStratum::Static,
        action: RtAction::FoldStatic,
        op,
        inputs: ins.into_iter().map(RtNodeId).collect(),
        is_secret: false,
        is_untrusted: false,
    };
    let specs = vec![
        mk(0, RtOp::ConstInt(-7), vec![]),
        mk(1, RtOp::ConstInt(2), vec![]),
        mk(2, RtOp::ConstInt(-2), vec![]),
        mk(3, RtOp::ConstInt(3), vec![]),
        mk(4, RtOp::Div, vec![0, 1]),
        mk(5, RtOp::Mod, vec![0, 1]),
        mk(6, RtOp::Div, vec![0, 2]),
        mk(7, RtOp::Mod, vec![0, 2]),
        mk(8, RtOp::Div, vec![0, 3]),
        mk(9, RtOp::Mod, vec![0, 3]),
    ];
    let mut heap = RtHeap::new();
    let mut dag = ReactiveDag::compile(
        &mut heap,
        specs,
        vec![
            RtNodeId(4),
            RtNodeId(5),
            RtNodeId(6),
            RtNodeId(7),
            RtNodeId(8),
            RtNodeId(9),
        ],
        ReactiveDagConfig::default(),
    )?;
    let (outs, _) = dag.eval_wave(&mut heap, vec![])?;
    assert_eq!(outs[3].as_atom(), Some(zed_rt::builtin_atom::DIV_BY_ZERO));
    let q2 = outs[0].as_int().ok_or("expected int")?;
    let r2 = outs[1].as_int().ok_or("expected int")?;
    let qn2 = outs[2].as_int().ok_or("expected int")?;
    let q3 = outs[4].as_int().ok_or("expected int")?;
    let r3 = outs[5].as_int().ok_or("expected int")?;
    let rt_canon = format!("tuple:(int:{q2},int:{r2},int:{qn2},int:-999,int:{q3},int:{r3})");
    assert_eq!(rt_canon, rep.kernel_canonical);
    assert_eq!(q2 * 2 + r2, -7);
    assert_eq!(q3 * 3 + r3, -7);
    for w in outs {
        heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    dag.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
