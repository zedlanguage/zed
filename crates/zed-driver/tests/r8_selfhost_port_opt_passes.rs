//! Rust-to-Zed differential parity for `opt.fold_plan*`, `opt.hoist`, `opt.vectorize`,
//! `opt.intrinsic_vec*`, `opt.par_fork_plan`, `opt.placement`, `opt.rpc_cut`, and `opt.ad_opt`.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod helpers;

use corpus::{Oracle, bytes_val, hex, lower_zed_to_zir_wire, wrap_glue};
use helpers::TestRes;
use zed_opt::hoist::{HoistDirective, HoistKind, HoistPlan, hoist_invariant_subgraphs};
use zed_opt::placement::{
    PlacementConfig, PlacementProfile, plan_placement, verify_placement_plan,
};
use zed_opt::rpc_cut::{
    AuthorityPin, RpcEdge, RpcGraph, build_rpc_graph_from_zir, solve_rpc_cut, verify_rpc_cut,
};
use zed_opt::{
    AdOptConfig, DagTaskGraph, DagTaskNode, Determinism, FastDivPlan, FoldCarrier, FoldPlan,
    FoldPolicy, ForkPlanConfig, HvpConfig, MonoidOp, PolicyRequest, SimdElemKind, SimdTargetSpec,
    TapeStrategy, coarsen_and_schedule_dag, extract_fold_plans, fold_f64, hvp_module,
    module_fold_digest, optimize_ad_module, plan_module_loop_vectorization, plan_module_par_forks,
    plan_module_slp_packs, plan_multi_tier_vectorization, plan_revolve, plan_tape_strategy,
    revolve_beta, revolve_min_reps, revolve_num_forward_steps, simulate_revolve_plan,
    tile_middle_unswitch_boundaries,
};
use zed_zir::{CpuTierSpec, TargetArch, WorkQuantum};

#[test]
fn fold_plan_exec_zir_and_hoist_differential_parity() -> TestRes {
    let p_int = FoldPlan::new(
        MonoidOp::Add,
        FoldCarrier::Int,
        PolicyRequest::Auto,
        Determinism::BitIdentical,
    )?;
    let p_f64_tree = FoldPlan::new(
        MonoidOp::Add,
        FoldCarrier::F64,
        PolicyRequest::Explicit(FoldPolicy::CanonicalTree),
        Determinism::BitIdentical,
    )?;
    let p_f64_neu = FoldPlan::new(
        MonoidOp::Add,
        FoldCarrier::F64,
        PolicyRequest::Explicit(FoldPolicy::CompensatedFloat),
        Determinism::BitIdentical,
    )?;
    let p_f64_exact = FoldPlan::new(
        MonoidOp::Add,
        FoldCarrier::F64,
        PolicyRequest::Explicit(FoldPolicy::ExactAccumulator),
        Determinism::BitIdentical,
    )?;
    let vals = [1.0e16_f64, 1.0, -1.0e16_f64, 2.5];
    let r_tree = fold_f64(&p_f64_tree, &vals, None)?.unwrap_or(0.0).to_bits();
    let r_neu = fold_f64(&p_f64_neu, &vals, None)?.unwrap_or(0.0).to_bits();
    let r_exact = fold_f64(&p_f64_exact, &vals, None)?
        .unwrap_or(0.0)
        .to_bits();

    let src = "/// Sum loop for fold_plan_zir and hoist.\nsum_n(n: int) -> int = loop i {\n  initial .acc = 0;\n  while i < n;\n  acc' = acc + (i + 1);\n}.acc;\n";
    let (zir_mod, _, zir_wire) = lower_zed_to_zir_wire(src)?;
    let folds = extract_fold_plans(&zir_mod, Determinism::BitIdentical)?;
    let f_dig = module_fold_digest(&folds).to_hex();

    let h_plan = HoistPlan {
        directives: vec![HoistDirective {
            node: zed_zir::NodeId(0),
            kind: HoistKind::InitOnce,
        }],
        ..HoistPlan::default()
    };
    let h_out = hoist_invariant_subgraphs(&zir_mod, &h_plan)?;
    let h_dig = h_out.report.hoist_digest.to_hex();
    let expected = format!(
        "{}|{}|{}|{}|{}|{}|{}|{}|{}|{}",
        p_int.digest().to_hex(),
        p_f64_tree.digest().to_hex(),
        r_tree,
        r_neu,
        r_exact,
        folds.len(),
        f_dig,
        h_out.report.witnesses.len(),
        h_out.report.refusals.len(),
        h_dig,
    );

    let glue = wrap_glue(
        "import intern.interner.{interner_new};\n\
         import num.error.{int_dec_str};\n\
         import num.float.{f64_to_bits};\n\
         import opt.fold_plan.{fold_plan_digest, fold_plan_new};\n\
         import opt.fold_plan_exec.{fold_f64, opt_f64_none};\n\
         import opt.fold_plan_zir.{extract_fold_plans, module_fold_digest};\n\
         import opt.hoist.{hoist_default_plan, hoist_run};\n\
         import opt.hoist.model.{HoistDirective};\n\
         import zir.codec_bin.{decode_binary};\n",
        r#"
/// Differential probe for `fold_plan`, `fold_plan_exec`, `fold_plan_zir`, and `hoist`.
probe_fold_hoist(zir_bytes: [int]) -> Utf8String = {
  p_int = match fold_plan_new(#add, #int, #auto, #bitIdentical) {
    #unsupportedCombiner(_, _) -> "err",
    #policyRejected(_, _, _, _) -> "err",
    #carrierMismatch(_, _) -> "err",
    p -> fold_plan_digest(p).to_hex,
  };
  p_tree_res = fold_plan_new(#add, #f64, #explicit(#canonicalTree), #bitIdentical);
  p_neu_res = fold_plan_new(#add, #f64, #explicit(#compensatedFloat), #bitIdentical);
  p_ex_res = fold_plan_new(#add, #f64, #explicit(#exactAccumulator), #bitIdentical);
  vals = [10000000000000000.0, 1.0, -10000000000000000.0, 2.5];
  t_part = match p_tree_res {
    #unsupportedCombiner(_, _) -> "plan_err",
    #policyRejected(_, _, _, _) -> "plan_err",
    #carrierMismatch(_, _) -> "plan_err",
    pt -> {
      bt = match fold_f64(pt, vals, opt_f64_none()) {
        #unsupportedCombiner(_, _) -> 0,
        #policyRejected(_, _, _, _) -> 0,
        #carrierMismatch(_, _) -> 0,
        r -> f64_to_bits(r.val),
      };
      fold_plan_digest(pt).to_hex ++ "|" ++ int_dec_str(bt)
    },
  };
  n_part = match p_neu_res {
    #unsupportedCombiner(_, _) -> "0",
    #policyRejected(_, _, _, _) -> "0",
    #carrierMismatch(_, _) -> "0",
    pn -> match fold_f64(pn, vals, opt_f64_none()) {
      #unsupportedCombiner(_, _) -> "0",
      #policyRejected(_, _, _, _) -> "0",
      #carrierMismatch(_, _) -> "0",
      r -> int_dec_str(f64_to_bits(r.val)),
    },
  };
  e_part = match p_ex_res {
    #unsupportedCombiner(_, _) -> "0",
    #policyRejected(_, _, _, _) -> "0",
    #carrierMismatch(_, _) -> "0",
    pe -> match fold_f64(pe, vals, opt_f64_none()) {
      #unsupportedCombiner(_, _) -> "0",
      #policyRejected(_, _, _, _) -> "0",
      #carrierMismatch(_, _) -> "0",
      r -> int_dec_str(f64_to_bits(r.val)),
    },
  };
  f_part = t_part ++ "|" ++ n_part ++ "|" ++ e_part;
  z_part = match decode_binary(zir_bytes, interner_new()) {
    #err(_) -> "dec_err",
    (_, zm) -> {
      fp = match extract_fold_plans(zm, #bitIdentical) {
        #invalidZir(_) -> "f_err",
        #invalidCert(_) -> "f_err",
        fs -> int_dec_str(fs.len) ++ "|" ++ module_fold_digest(fs).to_hex,
      };
      hp0 = hoist_default_plan() with { directives = [HoistDirective(node: 0, kind: #initOnce)] };
      hp = match hoist_run(zm, hp0) {
        #invalidInputModule(_) -> "h_err",
        #postHoistValidationFailed(_) -> "h_err",
        #capacityOverflow(_) -> "h_err",
        out -> int_dec_str(out.report.witnesses.len) ++ "|" ++ int_dec_str(out.report.refusals.len)
          ++ "|" ++ out.report.hoist_digest.to_hex,
      };
      fp ++ "|" ++ hp
    },
  };
  p_int ++ "|" ++ f_part ++ "|" ++ z_part
};
"#,
    );

    let oracle = Oracle::compile("passes_fold_hoist", &glue, &["probe_fold_hoist"])?;
    assert_eq!(
        oracle.call_str("probe_fold_hoist", &[bytes_val(&zir_wire)])?,
        expected
    );
    Ok(())
}

#[test]
fn vectorize_intrinsic_vec_and_par_fork_plan_differential_parity() -> TestRes {
    let fdiv = FastDivPlan::compute(7)?;
    let uns = tile_middle_unswitch_boundaries(100, 2, 3, 8)?;

    let src = "/// Scalar loop for vec and par_fork_plan.\nscale_sum(n: int) -> int = loop i {\n  initial .s = 0;\n  while i < n;\n  s' = s + i * 3;\n}.s;\n";
    let (mut zir_mod, _, zir_wire) = lower_zed_to_zir_wire(src)?;
    let lp = plan_module_loop_vectorization(
        &zir_mod,
        None,
        SimdTargetSpec::avx2(),
        SimdElemKind::I64,
        false,
    )?;
    let slp = plan_module_slp_packs(&zir_mod, SimdTargetSpec::avx2(), false)?;

    // Exercise `intrinsic_vec` multi-tier planner across AVX2 and NEON tiers.
    zir_mod.cpu_tiers = vec![
        CpuTierSpec {
            name: "v3".into(),
            arch: TargetArch::X86_64,
            req_mask: 0,
            vector_width_bits: 256,
            ct_dit_active: false,
        },
        CpuTierSpec {
            name: "neon".into(),
            arch: TargetArch::Aarch64,
            req_mask: 0,
            vector_width_bits: 128,
            ct_dit_active: false,
        },
    ];
    let tiers = plan_multi_tier_vectorization(&zir_mod, None, SimdElemKind::F64, false)?;
    let tier_summary = format!(
        "{}:{}:{}:{}:{}",
        tiers.len(),
        tiers[0].tile_bytes,
        tiers[0].unroll_factor,
        tiers[1].tile_bytes,
        tiers[1].unroll_factor,
    );

    // Exercise `par_fork_plan` module planner + N4 HEFT DAG coarsening with non-zero `comm_cost_us`.
    let pf_rep = plan_module_par_forks(&zir_mod, &ForkPlanConfig::default())?;
    let dag = DagTaskGraph {
        tasks: vec![
            DagTaskNode {
                id: 0,
                quantum: WorkQuantum::constant(80, 120, 0),
                comm_cost_us: 12,
            },
            DagTaskNode {
                id: 1,
                quantum: WorkQuantum::constant(60, 90, 0),
                comm_cost_us: 8,
            },
            DagTaskNode {
                id: 2,
                quantum: WorkQuantum::constant(100, 150, 0),
                comm_cost_us: 15,
            },
            DagTaskNode {
                id: 3,
                quantum: WorkQuantum::constant(50, 70, 0),
                comm_cost_us: 5,
            },
        ],
        edges: vec![(0, 1), (0, 2), (1, 3), (2, 3)],
    };
    let sched = coarsen_and_schedule_dag(&dag, 30, 4, 16)?;
    let expected = format!(
        "{}:{}:{}:{}:{}|{}|{}|{tier_summary}|{}:{}|{}:{}:{}",
        fdiv.magic_mul,
        fdiv.post_shift,
        uns.left_boundary.1,
        uns.interior_middle.1 - uns.interior_middle.0,
        uns.len - uns.interior_middle.1,
        hex(&lp.plan_digest),
        hex(&slp.plan_digest),
        pf_rep.region_quanta.len(),
        pf_rep.decisions.len(),
        sched.chunks.len(),
        sched.total_work_us,
        sched.critical_path_us,
    );

    let glue = wrap_glue(
        "import intern.interner.{interner_new};\n\
         import num.error.{int_dec_str};\n\
         import opt.intrinsic_vec.{plan_multi_tier_vectorization};\n\
         import opt.par_fork_plan.{pf_coarsen_dag, pf_default_config, plan_module_par_forks};\n\
         import opt.par_fork_plan.dag_coarsen_types.{DagTaskEdge, DagTaskGraph, DagTaskNode};\n\
         import opt.par_fork_plan.types.{wq_constant};\n\
         import opt.proof_catalog.{pc_analyze_ddg};\n\
         import opt.vectorize.{vec_fast_div, vec_plan_loop, vec_plan_slp, vec_tile_unswitch};\n\
         import opt.vectorize.loop_plan_core.{loop_ddg_input_empty};\n\
         import opt.vectorize.types.{simd_target_avx2};\n\
         import zir.codec_bin.{decode_binary};\n\
         import zir.intrinsics_tiers.{CpuTierSpec};\n",
        r#"
/// Differential probe for `vectorize`, `intrinsic_vec`, and `par_fork_plan`.
probe_vec_par(zir_bytes: [int]) -> Utf8String = {
  fd_s = match vec_fast_div(7) {
    #nonPositiveFastDivisor(_) -> "err",
    #invalidVectorWidth(_) -> "err",
    #nonAffineSwizzleBlocked -> "err",
    #scalarTargetUnsupported(_) -> "err",
    #unsupportedF64Target(_) -> "err",
    #cryptosafeFloatForbidden(_) -> "err",
    #insufficientVectorRegisters(_) -> "err",
    #ddgUnlock(_) -> "err",
    #invalidZir(_) -> "err",
    #missingEntity(_, _) -> "err",
    fd -> int_dec_str(fd.magic_mul) ++ ":" ++ int_dec_str(fd.post_shift),
  };
  uns_s = match vec_tile_unswitch(100, 2, 3, 8) {
    #nonPositiveFastDivisor(_) -> "u_err",
    #invalidVectorWidth(_) -> "u_err",
    #nonAffineSwizzleBlocked -> "u_err",
    #scalarTargetUnsupported(_) -> "u_err",
    #unsupportedF64Target(_) -> "u_err",
    #cryptosafeFloatForbidden(_) -> "u_err",
    #insufficientVectorRegisters(_) -> "u_err",
    #ddgUnlock(_) -> "u_err",
    #invalidZir(_) -> "u_err",
    #missingEntity(_, _) -> "u_err",
    uns -> int_dec_str(uns.left_end) ++ ":" ++ int_dec_str(uns.mid_end - uns.mid_start) ++ ":"
      ++ int_dec_str(uns.len - uns.mid_end),
  };
  z_part = match decode_binary(zir_bytes, interner_new()) {
    #err(_) -> "dec_err",
    (_, zm0) -> {
      ddg0 = match pc_analyze_ddg(zm0, #none) {
        #ok(rep) -> loop_ddg_input_empty() with { report_digest = rep.report_digest },
        #err(_) -> loop_ddg_input_empty(),
      };
      lp_s = match vec_plan_loop(zm0, ddg0, simd_target_avx2(), #i64, false) {
        #nonPositiveFastDivisor(_) -> "lp_err",
        #invalidVectorWidth(_) -> "lp_err",
        #nonAffineSwizzleBlocked -> "lp_err",
        #scalarTargetUnsupported(_) -> "lp_err",
        #unsupportedF64Target(_) -> "lp_err",
        #cryptosafeFloatForbidden(_) -> "lp_err",
        #insufficientVectorRegisters(_) -> "lp_err",
        #ddgUnlock(_) -> "lp_err",
        #invalidZir(_) -> "lp_err",
        #missingEntity(_, _) -> "lp_err",
        lp -> lp.plan_digest.to_hex,
      };
      slp_s = match vec_plan_slp(zm0, simd_target_avx2(), false) {
        #nonPositiveFastDivisor(_) -> "slp_err",
        #invalidVectorWidth(_) -> "slp_err",
        #nonAffineSwizzleBlocked -> "slp_err",
        #scalarTargetUnsupported(_) -> "slp_err",
        #unsupportedF64Target(_) -> "slp_err",
        #cryptosafeFloatForbidden(_) -> "slp_err",
        #insufficientVectorRegisters(_) -> "slp_err",
        #ddgUnlock(_) -> "slp_err",
        #invalidZir(_) -> "slp_err",
        #missingEntity(_, _) -> "slp_err",
        sp -> sp.plan_digest.to_hex,
      };
      zm = zm0 with {
        cpu_tiers = [
          CpuTierSpec(name: "v3", arch: #x86_64, req_mask: 0, vector_width_bits: 256, ct_dit_active: false),
          CpuTierSpec(name: "neon", arch: #aarch64, req_mask: 0, vector_width_bits: 128, ct_dit_active: false),
        ],
      };
      tv_s = match plan_multi_tier_vectorization(zm, loop_ddg_input_empty(), #f64, false) {
        #nonPositiveFastDivisor(_) -> "tv_err",
        #invalidVectorWidth(_) -> "tv_err",
        #nonAffineSwizzleBlocked -> "tv_err",
        #scalarTargetUnsupported(_) -> "tv_err",
        #unsupportedF64Target(_) -> "tv_err",
        #cryptosafeFloatForbidden(_) -> "tv_err",
        #insufficientVectorRegisters(_) -> "tv_err",
        #ddgUnlock(_) -> "tv_err",
        #invalidZir(_) -> "tv_err",
        #missingEntity(_, _) -> "tv_err",
        ts -> loop i {
          initial .s = int_dec_str(ts.len);
          while i < ts.len;
          s' = match ts[i] {
            #outOfBounds -> s,
            t -> s ++ ":" ++ int_dec_str(t.tile_bytes) ++ ":" ++ int_dec_str(t.unroll_factor),
          };
        }.s,
      };
      pf_s = match plan_module_par_forks(zm, pf_default_config()) {
        #invalidTarget(_) -> "pf_err",
        #invalidZir(_) -> "pf_err",
        #invalidDagInput(_) -> "pf_err",
        rep -> int_dec_str(rep.region_quanta.len) ++ ":" ++ int_dec_str(rep.decisions.len),
      };
      lp_s ++ "|" ++ slp_s ++ "|" ++ tv_s ++ "|" ++ pf_s
    },
  };
  dag = DagTaskGraph(
    tasks: [
      DagTaskNode(id: 0, quantum: wq_constant(80, 120, 0), comm_cost_us: 12),
      DagTaskNode(id: 1, quantum: wq_constant(60, 90, 0), comm_cost_us: 8),
      DagTaskNode(id: 2, quantum: wq_constant(100, 150, 0), comm_cost_us: 15),
      DagTaskNode(id: 3, quantum: wq_constant(50, 70, 0), comm_cost_us: 5),
    ],
    edges: [
      DagTaskEdge(src: 0, dst: 1),
      DagTaskEdge(src: 0, dst: 2),
      DagTaskEdge(src: 1, dst: 3),
      DagTaskEdge(src: 2, dst: 3),
    ],
  );
  dg_s = match pf_coarsen_dag(dag, 30, 4, 16) {
    #invalidTarget(_) -> "dg_err",
    #invalidZir(_) -> "dg_err",
    #invalidDagInput(_) -> "dg_err",
    sc -> int_dec_str(sc.chunks.len) ++ ":" ++ int_dec_str(sc.total_work_us) ++ ":"
      ++ int_dec_str(sc.critical_path_us),
  };
  fd_s ++ ":" ++ uns_s ++ "|" ++ z_part ++ "|" ++ dg_s
};
"#,
    );

    let oracle = Oracle::compile("passes_vec_par", &glue, &["probe_vec_par"])?;
    assert_eq!(
        oracle.call_str("probe_vec_par", &[bytes_val(&zir_wire)])?,
        expected
    );
    Ok(())
}

#[test]
fn placement_rpc_cut_and_ad_opt_differential_parity() -> TestRes {
    let src = "/// Smooth f64 polynomial for placement, rpc_cut, and ad_opt.\npoly_f64(x: f64) -> f64 = (x * x) + (2.0 * x) + 1.0;\n";
    let (zir_mod, mut interner, zir_wire) = lower_zed_to_zir_wire(src)?;

    // 1. Placement on multicore(4) + wasm profiles.
    let cfg_mc = PlacementConfig::new(PlacementProfile::multicore_cpu(4));
    let pl_mc = plan_placement(&zir_mod, None, &cfg_mc)?;
    verify_placement_plan(&zir_mod, &pl_mc, &cfg_mc)?;
    let cfg_w = PlacementConfig::new(PlacementProfile::wasm_cooperative());
    let pl_w = plan_placement(&zir_mod, None, &cfg_w)?;
    verify_placement_plan(&zir_mod, &pl_w, &cfg_w)?;

    // 2. RPC min-cut solver + ZIR bridge.
    let mut g = RpcGraph::new();
    let n0 = g.add_node("ui", AuthorityPin::ClientOnly, false, false);
    let n1 = g.add_node("mid", AuthorityPin::Flexible, false, false);
    let n2 = g.add_node("db", AuthorityPin::ServerOnly, true, true);
    g.add_edge(RpcEdge {
        src: n0,
        dst: n1,
        keypath: "api.Req".into(),
        schema_tag: "v1".into(),
        wire_cost: 5,
        grammar_serializable: true,
        secret_payload: false,
    });
    g.add_edge(RpcEdge {
        src: n1,
        dst: n2,
        keypath: "api.Db".into(),
        schema_tag: "v1".into(),
        wire_cost: 2,
        grammar_serializable: true,
        secret_payload: false,
    });
    let rpc_plan = solve_rpc_cut(&g)?;
    verify_rpc_cut(&g, &rpc_plan)?;
    let empty_set = Default::default();
    let z_rpc_g =
        build_rpc_graph_from_zir(&zir_mod, &interner, &empty_set, &empty_set, &empty_set)?;

    // 3. AD opt: Revolve checkpointing + cleanup + HVP on f64 module.
    let rev_plan = plan_revolve(20, 4)?;
    let rev_sim = simulate_revolve_plan(&rev_plan)?;
    let tape = plan_tape_strategy(20, 64, 512, 4)?;
    let tape_tag = match tape {
        TapeStrategy::Linear { .. } => 0,
        TapeStrategy::Checkpointed(_) => 1,
    };
    let ad_res = optimize_ad_module(&zir_mod, &AdOptConfig::default())?;
    let nd_sym = interner.intern("not_diff");
    let hvp_res = hvp_module(&zir_mod, &HvpConfig::strict_ieee(nd_sym))?;

    let expected = format!(
        "{}|{}|{}:{}:{}|{}|{}:{}:{}:{}:{}:{}|{}|{}",
        hex(&pl_mc.plan_digest),
        hex(&pl_w.plan_digest),
        rpc_plan.total_wire_cost,
        hex(&rpc_plan.handshake_digest),
        hex(&rpc_plan.plan_digest),
        z_rpc_g.nodes.len(),
        revolve_beta(4, revolve_min_reps(20, 4)),
        revolve_min_reps(20, 4),
        revolve_num_forward_steps(20, 4),
        rev_plan.actions.len(),
        rev_sim.peak_live_slots,
        tape_tag,
        ad_res.stats.nodes_after,
        hvp_res.module.funcs.len(),
    );

    let glue = wrap_glue(
        "import intern.interner.{interner_intern, interner_new};\n\
         import num.error.{int_dec_str};\n\
         import opt.ad_opt.{ad_optimize_module, ad_plan_revolve, ad_plan_tape_strategy, \
           ad_revolve_bounds, ad_simulate_revolve, hvp_module};\n\
         import opt.ad_opt.types.{ad_opt_config_default, hvp_config_strict_ieee};\n\
         import opt.placement.{placement_default_config, placement_empty_unlocks, \
           placement_multicore_profile, placement_plan, placement_verify, \
           placement_wasm_profile};\n\
         import opt.rpc_cut.{rpc_from_zir, rpc_new_graph, rpc_solve, rpc_verify};\n\
         import opt.rpc_cut.model.{RpcEdge, rpc_graph_add_edge, rpc_graph_add_node};\n\
         import zir.codec_bin.{decode_binary};\n",
        r#"
/// Differential probe for `placement`, `rpc_cut`, and `ad_opt`.
probe_place_rpc_ad(zir_bytes: [int]) -> Utf8String = {
  g0 = rpc_new_graph();
  o0 = rpc_graph_add_node(g0, "ui", #clientOnly, false, false);
  o1 = rpc_graph_add_node(o0.graph, "mid", #flexible, false, false);
  o2 = rpc_graph_add_node(o1.graph, "db", #serverOnly, true, true);
  g1 = rpc_graph_add_edge(
    o2.graph,
    RpcEdge(
      src: o0.id,
      dst: o1.id,
      keypath: "api.Req",
      schema_tag: "v1",
      wire_cost: 5,
      grammar_serializable: true,
      secret_payload: false,
    ),
  );
  g2 = rpc_graph_add_edge(
    g1,
    RpcEdge(
      src: o1.id,
      dst: o2.id,
      keypath: "api.Db",
      schema_tag: "v1",
      wire_cost: 2,
      grammar_serializable: true,
      secret_payload: false,
    ),
  );
  rpc_s = match rpc_solve(g2) {
    #tooManyEdges(_) -> "r_err",
    #malformedNodeIndex(_, _) -> "r_err",
    #invalidEdgeEndpoint(_, _, _) -> "r_err",
    #emptyKeypath(_) -> "r_err",
    #wireCostOverflow(_, _) -> "r_err",
    #directAuthorityConflict(_) -> "r_err",
    #secretLeakAcrossBoundary(_) -> "r_err",
    #capabilityLeakAcrossBoundary(_) -> "r_err",
    #uncuttableGrammarBoundary(_) -> "r_err",
    #contractMismatch(_, _) -> "r_err",
    #planInvariantViolation(_) -> "r_err",
    pl -> match rpc_verify(g2, pl) {
      #ok -> int_dec_str(pl.total_wire_cost) ++ ":" ++ pl.handshake_digest.to_hex ++ ":"
        ++ pl.plan_digest.to_hex,
      _ -> "rv_err",
    },
  };
  rb = ad_revolve_bounds(20, 4);
  rev_s = match ad_plan_revolve(20, 4) {
    #invalidZir(_) -> "rev_err",
    #vjpError(_) -> "rev_err",
    #jvpError(_) -> "rev_err",
    #invalidRevolveBudget(_, _) -> "rev_err",
    #invalidRevolveSchedule(_) -> "rev_err",
    rp -> match ad_simulate_revolve(rp) {
      #invalidZir(_) -> "sim_err",
      #vjpError(_) -> "sim_err",
      #jvpError(_) -> "sim_err",
      #invalidRevolveBudget(_, _) -> "sim_err",
      #invalidRevolveSchedule(_) -> "sim_err",
      sim -> {
        tt = match ad_plan_tape_strategy(20, 64, 512, 4) {
          #linear(_) -> "0",
          #checkpointedPlan(_) -> "1",
          _ -> "9",
        };
        int_dec_str(rb.beta) ++ ":" ++ int_dec_str(rb.min_reps) ++ ":"
          ++ int_dec_str(rb.forward_steps) ++ ":" ++ int_dec_str(rp.actions.len) ++ ":"
          ++ int_dec_str(sim.peak_live_slots) ++ ":" ++ tt
      },
    },
  };
  match decode_binary(zir_bytes, interner_new()) {
    #err(_) -> "dec_err",
    (it0, zm) -> {
      cfg_mc = placement_default_config(placement_multicore_profile(4));
      pm_s = match placement_plan(zm, placement_empty_unlocks(), cfg_mc) {
        #invalidProfile(_) -> "pm_err",
        #ddgUnlockErr(_) -> "pm_err",
        #invalidZir(_) -> "pm_err",
        #unknownSecretValue(_) -> "pm_err",
        #planInvariantViolation(_) -> "pm_err",
        pl -> match placement_verify(zm, pl, cfg_mc) { #ok -> pl.plan_digest.to_hex, _ -> "pmv_err" },
      };
      cfg_w = placement_default_config(placement_wasm_profile());
      pw_s = match placement_plan(zm, placement_empty_unlocks(), cfg_w) {
        #invalidProfile(_) -> "pw_err",
        #ddgUnlockErr(_) -> "pw_err",
        #invalidZir(_) -> "pw_err",
        #unknownSecretValue(_) -> "pw_err",
        #planInvariantViolation(_) -> "pw_err",
        pl -> match placement_verify(zm, pl, cfg_w) { #ok -> pl.plan_digest.to_hex, _ -> "pwv_err" },
      };
      zr_s = match rpc_from_zir(zm, it0, Map(), Map(), Map()) {
        #tooManyEdges(_) -> "zr_err",
        #malformedNodeIndex(_, _) -> "zr_err",
        #invalidEdgeEndpoint(_, _, _) -> "zr_err",
        #emptyKeypath(_) -> "zr_err",
        #wireCostOverflow(_, _) -> "zr_err",
        #directAuthorityConflict(_) -> "zr_err",
        #secretLeakAcrossBoundary(_) -> "zr_err",
        #capabilityLeakAcrossBoundary(_) -> "zr_err",
        #uncuttableGrammarBoundary(_) -> "zr_err",
        #contractMismatch(_, _) -> "zr_err",
        #planInvariantViolation(_) -> "zr_err",
        zg -> int_dec_str(zg.nodes.len),
      };
      ad_s = match ad_optimize_module(zm, ad_opt_config_default()) {
        #invalidZir(_) -> "ad_err",
        #vjpError(_) -> "ad_err",
        #jvpError(_) -> "ad_err",
        #invalidRevolveBudget(_, _) -> "ad_err",
        #invalidRevolveSchedule(_) -> "ad_err",
        ar -> int_dec_str(ar.stats.nodes_after),
      };
      (_, nd_sym) = interner_intern(it0, "not_diff");
      hv_s = match hvp_module(zm, hvp_config_strict_ieee(nd_sym)) {
        #invalidZir(_) -> "hv_err",
        #vjpError(_) -> "hv_err",
        #jvpError(_) -> "hv_err",
        #invalidRevolveBudget(_, _) -> "hv_err",
        #invalidRevolveSchedule(_) -> "hv_err",
        hr -> int_dec_str(hr.module.funcs.len),
      };
      pm_s ++ "|" ++ pw_s ++ "|" ++ rpc_s ++ "|" ++ zr_s ++ "|" ++ rev_s ++ "|" ++ ad_s ++ "|"
        ++ hv_s
    },
  }
};
"#,
    );

    let oracle = Oracle::compile("passes_place_rpc_ad", &glue, &["probe_place_rpc_ad"])?;
    assert_eq!(
        oracle.call_str("probe_place_rpc_ad", &[bytes_val(&zir_wire)])?,
        expected
    );
    Ok(())
}

#[test]
fn loop_record_sroa_and_interproc_arr_domain_selfhost_parity() -> TestRes {
    let glue = r#"//! Runtime parity entry exercising `opt.loop_record_sroa` and `opt.interproc_arr_domain*`.
import opt.interproc_arr_domain.{verify_interproc_arr_domain};
import opt.interproc_arr_domain_eval.{verify_interproc_arr_domain_eval};
import opt.loop_record_sroa.{verify_loop_record_sroa};

/// Runs pure-Zed selfhost verification for `loop_record_sroa` and `interproc_arr_domain*`.
main() -> bool = verify_loop_record_sroa()
  && verify_interproc_arr_domain_eval()
  && verify_interproc_arr_domain();
"#;
    assert_eq!(
        helpers::run_staged_jit("loop_record_sroa_and_interproc_arr_domain", glue)?,
        "true"
    );
    Ok(())
}
