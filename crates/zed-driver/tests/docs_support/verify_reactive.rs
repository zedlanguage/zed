//! Cross-layer 4-profile reactive oracle parity, retained-port commutation,
//! and fail-closed adversarial tamper tests for `r9_docs_verify`.
#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{JitConfig, JitModule};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::hoist::{HoistDirective, HoistKind, HoistPlan, hoist_invariant_subgraphs};
use zed_rt::reactive_dag::{
    ReactiveDag, ReactiveDagConfig, ReactiveDagError, RtAction, RtNodeId, RtNodeSpec, RtOp,
    RtStratum,
};
use zed_rt::retained_port::{
    DomDynamicAttrs, DomHotCursor, DomPortAdapter, DomStaticNode, DomTemplate, GpuHotParticles,
    GpuPortAdapter, GpuShaderMesh, GpuUniforms, PortId, PortRetentionAction, PortRetentionProfile,
    PortSafety, RetainedHandlePool, RetainedPortAdapter, RetainedPortError, SqlFilterParams,
    SqlHotCursor, SqlPortAdapter, SqlQueryAst, WaveDispatchKind,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, RtHeap};
use zed_span::Span;
use zed_stage::reactive::{
    ChangeStratum, ReactiveAction, ReactivityProfile, WaveRootSpec, plan_reactivity,
};
use zed_syntax::SyntaxMode;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionKind, ZirType,
    plan_module_rc, validate_module, verify_rc_balance,
};

use super::json::JVal;
use super::{
    SHARED_EXPECTED, SHARED_WAVES, TestRes, parse_verify_site_json, read_repo, run_node_script,
    strip_main_decl, verify_4way_and_elf,
};

fn build_playground_rt_specs(cp: RtAction) -> Vec<RtNodeSpec> {
    use RtAction::{FoldStatic as F, HoistInitOnce as H, InlineRecompute as I};
    use RtOp::{Add, BucketMod, ConstInt, Div, InputSlot, Mul};
    use RtStratum::{HotTransient as Ht, InitOnce as Io, Static as St, WaveReactive as Wr};
    type RtRow<'a> = (u32, RtStratum, RtAction, RtOp, &'a [u32], bool);
    let rows: [RtRow<'_>; 12] = [
        (0, St, F, ConstInt(7), &[], false),
        (1, Io, H, InputSlot(0), &[], false),
        (2, Io, H, Mul, &[1, 0], false),
        (3, Wr, I, InputSlot(1), &[], false),
        (4, St, F, ConstInt(10), &[], false),
        (5, Wr, cp, Div, &[3, 4], false),
        (6, Wr, I, Mul, &[5, 5], false),
        (7, St, F, ConstInt(51), &[], false),
        (8, Wr, I, Add, &[6, 7], false),
        (9, Wr, cp, BucketMod(997), &[8], false),
        (10, Wr, I, Add, &[9, 2], false),
        (11, Ht, I, Add, &[3, 10], true),
    ];
    rows.into_iter()
        .map(|(id, stratum, action, op, ins, is_secret)| RtNodeSpec {
            id: RtNodeId(id),
            stratum,
            action,
            op,
            inputs: ins.iter().copied().map(RtNodeId).collect(),
            is_secret,
            is_untrusted: false,
        })
        .collect()
}

fn verify_hoist_pipeline_across_4_profiles() -> TestRes {
    let (mut interner, mut b, s) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let (fi, fb) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let pi = ParamSpec::typed(None, ZirType::Int);
    let (fid, body, fp) = b.begin_function(
        interner.intern("pg_hoist_bridge"),
        &[pi.clone(), pi.clone()],
        true,
        s,
    )?;
    let (_, c0_f) = b.emit_const(body, ConstVal::Int(Int::from(0)), fi.clone(), s)?;
    let (tbody, tp) = b.create_region(RegionKind::ThetaBody, &[pi.clone(), pi.clone(), pi])?;
    let (_, c7) = b.emit_const(tbody, ConstVal::Int(Int::from(7)), fi.clone(), s)?;
    let (_, c1) = b.emit_const(tbody, ConstVal::Int(Int::from(1)), fi.clone(), s)?;
    let (_, c0) = b.emit_const(tbody, ConstVal::Int(Int::from(0)), fi.clone(), s)?;
    let (n_pre, v_pre) = b.emit_prim(tbody, PrimOp::Mul, &[tp[2], c7], fi.clone(), s)?;
    let (_, v_acc) = b.emit_prim(tbody, PrimOp::Add, &[tp[1], v_pre], fi.clone(), s)?;
    let (_, v_i) = b.emit_prim(tbody, PrimOp::Sub, &[tp[0], c1], fi.clone(), s)?;
    let (_, v_cond) = b.emit_prim(tbody, PrimOp::Gt, &[v_i, c0], fb, s)?;
    b.set_region_results(tbody, &[v_cond, v_i, v_acc, tp[2]])?;
    let (_, t_outs) = b.emit_theta(
        body,
        tbody,
        &[fp[0], c0_f, fp[1]],
        &[fi.clone(), fi.clone(), fi],
        s,
    )?;
    b.emit_return(body, &[t_outs[1]], s)?;
    b.set_region_results(body, &[t_outs[1]])?;
    let zir = b.finish();

    for prof in [
        ReactivityProfile::tiny(),
        ReactivityProfile::balanced(),
        ReactivityProfile::throughput(),
        ReactivityProfile::playground(),
    ] {
        let rplan = plan_reactivity(&zir, &WaveRootSpec::default(), &prof)?;
        assert_eq!(rplan.stratum_of(n_pre), Some(ChangeStratum::InitOnce));
        let mut hplan = HoistPlan::default();
        for (idx, &act) in rplan.node_actions.iter().enumerate() {
            let nid = NodeId(idx as u32);
            if matches!(act, ReactiveAction::HoistInitOnce)
                || (matches!(act, ReactiveAction::FoldStatic)
                    && zir.nodes.get(nid).is_some_and(|n| n.region == tbody))
            {
                hplan.directives.push(HoistDirective {
                    node: nid,
                    kind: HoistKind::InitOnce,
                });
            }
        }
        let outcome = hoist_invariant_subgraphs(&zir, &hplan)?;
        assert!(outcome.report.hoisted_init_once >= 1 && outcome.report.refused_unsafe_count == 0);
        for m in [&zir, &outcome.module] {
            validate_module(m)?;
            let rc = plan_module_rc(m)?;
            verify_rc_balance(m, &rc)?;
            let jit = JitModule::compile(m, &rc, JitConfig::default())?;
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let (w_n, w_cfg) = (OwnedWord::int(5), OwnedWord::int(100));
            let res = jit.call_func_owned(fid, &mut ctx, &[&w_n, &w_cfg])?;
            assert_eq!(res.as_int(), Some(3500));
            for w in [res, w_n, w_cfg] {
                ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
            }
            assert_eq!(ctx.heap.live_objects(), 0);
        }
    }
    Ok(())
}

fn assert_port_commutes<A: RetainedPortAdapter>(
    pool: &mut RetainedHandlePool<A>,
    s: &A::StaticPayload,
    d: &A::DynamicPayload,
    h: &A::HotPayload,
    label: &str,
) -> Result<WaveDispatchKind, Box<dyn Error>> {
    let imm = pool.submit_immediate_oracle(s, d, h)?;
    let ret = pool.dispatch_wave(
        s,
        d,
        h,
        PortSafety::Clean,
        PortRetentionAction::RetainPortInitOnce,
    )?;
    assert_eq!(ret.output, imm, "{label} retained != immediate");
    Ok(ret.kind)
}

fn eval_batch_oracle(slider: i64) -> Result<i64, Box<dyn Error>> {
    let mut heap = RtHeap::new();
    let mut dag = ReactiveDag::compile(
        &mut heap,
        build_playground_rt_specs(RtAction::InlineRecompute),
        vec![RtNodeId(10)],
        ReactiveDagConfig::tiny(),
    )?;
    dag.set_input(&mut heap, 0, OwnedWord::int(100))?;
    let (outs, _) = dag.eval_wave(&mut heap, vec![(1, OwnedWord::int(slider))])?;
    let val = outs[0].as_int().ok_or("batch int")?;
    for w in outs {
        heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    dag.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(val)
}

#[test]
fn docs_verify_4profile_full_stack_oracle_and_retained_port_commutation() -> TestRes {
    let js_rep = parse_verify_site_json(&run_node_script("docs/site/tests/verify_site.mjs")?)?;
    let js_vals: Vec<i64> = js_rep
        .get("outputs")?
        .arr()?
        .iter()
        .map(JVal::i64)
        .collect::<Result<_, _>>()?;
    assert_eq!(js_vals, SHARED_EXPECTED);

    let kernel_src = "\
eval_pg(slider: int) -> int = {\n\
  pre = 100 * 7;\n\
  band = slider div 10;\n\
  mapped = (band * band + 51) mod 997;\n\
  mapped + pre\n\
};\n\
main() -> (int, int, int, int, int) = (eval_pg(42), eval_pg(45), eval_pg(73), eval_pg(79), eval_pg(12));\n";
    let exp_pg = Some("tuple:(int:767,int:767,int:800,int:800,int:752)");
    verify_4way_and_elf(
        "r9_dv_pg_kernel",
        kernel_src,
        exp_pg,
        true,
        SyntaxMode::DotAssign,
    )?;
    verify_hoist_pipeline_across_4_profiles()?;

    let dom_tpl = DomTemplate {
        template_id: 7,
        static_nodes: (0..32)
            .map(|i| DomStaticNode {
                tag_id: (i % 4) + 1,
                base_width: 20 + i as i64,
                base_height: 10,
                style_hash: 99 + i as u64,
            })
            .collect(),
    };
    let gpu_mesh = GpuShaderMesh {
        shader_id: 3,
        vertices: (0..32).map(|i| [i, i * 2, i * 3]).collect(),
    };
    let sql_ast = SqlQueryAst {
        table_id: 5,
        column_weights: (1..=32).collect(),
        base_offset: 700,
    };
    let (mc64, mc128) = (
        RtAction::MemoCheckpoint { max_entries: 64 },
        RtAction::MemoCheckpoint { max_entries: 128 },
    );
    let rt_profiles = [
        (
            ReactiveDagConfig::tiny(),
            RtAction::InlineRecompute,
            PortRetentionProfile::tiny(),
            false,
        ),
        (
            ReactiveDagConfig::balanced(),
            mc64,
            PortRetentionProfile::balanced(),
            true,
        ),
        (
            ReactiveDagConfig::throughput(),
            mc128,
            PortRetentionProfile::throughput(),
            true,
        ),
        (
            ReactiveDagConfig::playground(),
            mc64,
            PortRetentionProfile::playground(),
            true,
        ),
    ];

    for (dag_cfg, cp_act, port_prof, expect_cutoffs) in rt_profiles {
        let mut heap = RtHeap::new();
        let mut dag = ReactiveDag::compile(
            &mut heap,
            build_playground_rt_specs(cp_act),
            vec![RtNodeId(5), RtNodeId(9), RtNodeId(10)],
            dag_cfg,
        )?;
        dag.set_input(&mut heap, 0, OwnedWord::int(100))?;
        let mut dom = RetainedHandlePool::new(DomPortAdapter::new(PortId(1)), port_prof);
        let mut gpu = RetainedHandlePool::new(GpuPortAdapter::new(PortId(2)), port_prof);
        let mut sql = RetainedHandlePool::new(SqlPortAdapter::new(PortId(3)), port_prof);
        let (mut dag_cutoffs, mut dom_cutoffs) = (0usize, 0usize);

        for (step, (&slider, &want)) in SHARED_WAVES.iter().zip(SHARED_EXPECTED.iter()).enumerate()
        {
            let (outs, tel) = dag.eval_wave(&mut heap, vec![(1, OwnedWord::int(slider))])?;
            let (band, mapped, total) = (
                outs[0].as_int().ok_or("b")?,
                outs[1].as_int().ok_or("m")?,
                outs[2].as_int().ok_or("t")?,
            );
            assert_eq!((total, eval_batch_oracle(slider)?), (want, total));
            dag_cutoffs += tel.early_cutoffs;
            for w in outs {
                heap.release(w).map_err(|e| format!("{e:?}"))?;
            }
            let d_dyn = DomDynamicAttrs {
                theme_scale: 2,
                scroll_offset: band * 10,
                visible_flags: (total as u64) & 0xff,
            };
            let d_hot = DomHotCursor {
                cursor_x: slider,
                cursor_y: mapped,
                hover_slot: step as u32,
            };
            if assert_port_commutes(&mut dom, &dom_tpl, &d_dyn, &d_hot, "DOM")?
                == WaveDispatchKind::RetainedHitEarlyCutoff
            {
                dom_cutoffs += 1;
            }
            let g_dyn = GpuUniforms {
                scale_xyz: [1, 2, 3],
                translate_xyz: [band, mapped, total],
                material_id: 1,
            };
            let g_hot = GpuHotParticles {
                particle_seed: slider,
                particle_count: 16,
                frame_tick: step as u64,
            };
            assert_port_commutes(&mut gpu, &gpu_mesh, &g_dyn, &g_hot, "GPU")?;
            let s_dyn = SqlFilterParams {
                min_key: band,
                max_key: band + 50,
                multiplier: 2,
            };
            let s_hot = SqlHotCursor {
                limit: 10,
                offset: step as u32,
                page_token: slider as u64,
            };
            assert_port_commutes(&mut sql, &sql_ast, &s_dyn, &s_hot, "SQL")?;
        }
        if expect_cutoffs {
            assert_eq!(dag_cutoffs, 2, "expected narrow-waist cutoffs");
        }
        assert_eq!(dom_cutoffs, 2, "expected DOM retained cutoffs");
        dag.release_all(&mut heap)?;
        assert_eq!(heap.live_objects(), 0);
        dom.release_all()?;
        gpu.release_all()?;
        sql.release_all()?;
        assert_eq!(
            (dom.live_handles(), gpu.live_handles(), sql.live_handles()),
            (0, 0, 0)
        );
    }
    Ok(())
}

#[test]
fn docs_verify_adversarial_tamper_suite_fails_closed() -> TestRes {
    let dv_lib = strip_main_decl(&read_repo("docs/site/tests/doc_verify.zed")?);
    let tamper_src = format!(
        "{dv_lib}\n\nmain() -> int = {{\n\
         bad_bfs = dv_verify_toc_curriculum([0, 1], [2, 1], [11, 22], [0, 1], [1, 1], [-1, -1], [], []);\n\
         bad_anc = dv_verify_toc_curriculum([0, 1], [0, 1], [11, 11], [0, 1], [1, 1], [-1, -1], [], []);\n\
         bad_orp = dv_verify_toc_curriculum([0, 1], [0, 1], [11, 22], [0, 99], [1, 1], [-1, -1], [], []);\n\
         bad_lnk = dv_verify_toc_curriculum([0, 1], [0, 1], [11, 22], [0, 1], [1, 1], [-1, -1], [0], [77]);\n\
         bad_prm = dv_verify_toc_curriculum([0, 1], [0, 1], [11, 22], [0, 1], [1, 0], [-1, -1], [], []);\n\
         bad_dir = dv_verify_directives([\"a\"], [\"sigA\"], [\"srcA\"], [1], [\"int\"], [0, 1, 2, 3, 4], [\"missing\", \"BadT\", \"a\", \"a\", \"e\"], [\"\", \"\", \"stale\", \"stale\", \"1\"], [\"\", \"\", \"\", \"\", \"2\"], [1, 1, 1, 1, 1]);\n\
         bad_col = dv_verify_colspan_grid(2, 4, [0, 2, 5], [2, 1, 1, 1, 1], [1, 1, 1, 1, 1]);\n\
         bad_dig = dv_verify_profile_commutation([42, 45], [767, 767, 767, 767, 767, 767, 767, 767], 12345, [0, 1, 1, 1]);\n\
         bad_prf = dv_verify_profile_commutation([42, 45], [767, 767, 767, 768, 767, 767, 767, 767], 0, [0, 1, 1, 1]);\n\
         bad_msk = dv_lookup_anchor_o1([1, 2, 3], [1, 2, 3], 2, 1);\n\
         if bad_bfs.status == -2 && bad_anc.status == -3 && bad_orp.status == -4 && bad_lnk.status == -5\n\
            && bad_prm.status == -6 && bad_dir.failed == 5 && bad_col == -7\n\
            && bad_dig.status == -8 && bad_prf.status == -8 && bad_msk == -2 {{ 1 }} else {{ 0 }}\n\
         }};\n"
    );
    verify_4way_and_elf(
        "r9_dv_adversarial_tamper",
        &tamper_src,
        Some("int:1"),
        true,
        SyntaxMode::DotAssign,
    )?;

    let (mut heap, bal) = (RtHeap::new(), ReactiveDagConfig::balanced());
    let bad_specs = [
        (
            RtAction::MemoCheckpoint { max_entries: 4 },
            RtOp::ConstInt(1),
        ),
        (
            RtAction::InlineRecompute,
            RtOp::StaticLutLookup { table: vec![1, 2] },
        ),
    ];
    for (action, op) in bad_specs {
        let sec = RtNodeSpec {
            id: RtNodeId(0),
            stratum: RtStratum::HotTransient,
            action,
            op,
            inputs: vec![],
            is_secret: true,
            is_untrusted: false,
        };
        assert!(matches!(
            ReactiveDag::compile(&mut heap, vec![sec], vec![RtNodeId(0)], bal),
            Err(ReactiveDagError::SecurityViolation { node: 0, .. })
        ));
    }
    assert_eq!(heap.live_objects(), 0);
    let tpl = DomTemplate {
        template_id: 1,
        static_nodes: vec![DomStaticNode {
            tag_id: 1,
            base_width: 10,
            base_height: 10,
            style_hash: 1,
        }],
    };
    let attrs = DomDynamicAttrs {
        theme_scale: 1,
        scroll_offset: 0,
        visible_flags: 1,
    };
    let cur = DomHotCursor {
        cursor_x: 1,
        cursor_y: 2,
        hover_slot: 0,
    };
    let prof = PortRetentionProfile::balanced();
    let mut dom = RetainedHandlePool::new(DomPortAdapter::new(PortId(1)), prof);
    assert!(matches!(
        dom.retain_init_once(&tpl, PortSafety::SecretOrCryptosafe),
        Err(RetainedPortError::SecretRetentionForbidden)
    ));
    let mut unv = RetainedHandlePool::new(DomPortAdapter::with_verified(PortId(2), false), prof);
    assert_eq!(unv.retain_init_once(&tpl, PortSafety::Clean)?, None);
    let out = unv.dispatch_wave(
        &tpl,
        &attrs,
        &cur,
        PortSafety::Clean,
        PortRetentionAction::RetainPortInitOnce,
    )?;
    assert_eq!(
        (out.kind, dom.live_handles(), unv.live_handles()),
        (WaveDispatchKind::Immediate, 0, 0)
    );
    Ok(())
}
