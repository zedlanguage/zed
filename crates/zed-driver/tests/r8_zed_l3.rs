//! End-to-end `R8-01/zed-l3` verification suite for the self-hosted Layer-3
//! Zed compiler modules:
//! - `zed/compiler/stage.zed` (interleaved `CompileDag` + `peDirty` barrier,
//!   iterative Tarjan Wait-SCC deadlock detector, BTA binding-time propagation,
//!   memoized `mix` under `StageLimits(W, M)`)
//! - `zed/compiler/opt.zed` (flat-arena union-find, congruence-closure e-graph,
//!   algebraic rewrites with `Wipe`/IEEE-float guards, certificate emission,
//!   Knuth-Dijkstra acyclic cost extraction, affine builder loop fusion)
//! - `zed/compiler/verify.zed` (tiny-TCB `TraceOrderCert` Tiers 1-3 incl. exact
//!   hyperplane `n . d_k >= 1` & scoped `Delta(C) > 0`, 3-opcode Farkas/Gomory-
//!   Chvatal replayer, `BilinearCert`, and e-graph certificate replayer)
//!
//! Proves:
//! 1. All 3 `.zed` modules parse cleanly and pass `zed-check` under default
//!    uniform four-form blocks (`CheckConfig::UNIFORM_BLOCKS`).
//! 2. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT
//!    == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`)
//!    across every subsystem of `stage.zed`, `opt.zed`, and `verify.zed`.
//! 3. 1-to-1 accept/reject parity against Rust `zed-verify` across valid and
//!    adversarial tampered `TraceOrderCert` (hyperplane + scoped `Delta(C)`),
//!    3-opcode Farkas/Gomory-Chvatal, `BilinearCert`, and `EGraphCert` suites.
//! 4. End-to-end `opt.zed -> verify.zed` self-hosted certificate emission &
//!    replay parity across all 4 execution tiers.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::CheckConfig;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig,
    SyntaxMode, compile_source_with_mode, compile_workspace_file, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, run_jit, verify_compiled_trace_order,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::{FileId, Span};
use zed_syntax::parse_module_with_mode;
use zed_verify::egraph_verify::{
    CertAcOp, CertJustification, CertLawFlags, CertNode, CertRewriteSafety, CertStep, CertTermId,
    CertUnaryOp, EGraphCert, VerifyPolicy, verify_egraph_cert,
};
use zed_verify::{
    BilinearCert, Combine, FactorEntry, FarkasCert, FarkasStep, HyperplaneWitness, LinearIneq,
    LinearProblem, TensorEntry, TraceOrderCert, VarDomain, verify_bilinear_cert, verify_farkas,
    verify_trace_order_cert,
};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, OrderTag, ParamSpec, PrimOp, RegionKind,
    StreamEffect, StreamMapOp, StreamPlan, StreamStage, StreamStageId, StreamStageKind,
    ValueDdgRank, VersionRank, WaveScopeDepth, ZirEdgeInvertibility, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn l3_module_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/compiler")
        .join(name)
}

fn read_l3_module(name: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(l3_module_path(name))?)
}

fn dot_assign_pkg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn link_l3_workspace(tag: &str, extras: &[&str], src: &str) -> Result<String, Box<dyn Error>> {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed-r8-l3-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("stage"))?;
    fs::create_dir_all(dir.join("verify"))?;
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(dir.join("stage/mix.zed"), read_l3_module("stage/mix.zed")?)?;
    fs::write(
        dir.join("verify/certs.zed"),
        read_l3_module("verify/certs.zed")?,
    )?;
    for name in extras {
        fs::write(dir.join(name), read_l3_module(name)?)?;
    }
    let entry = dir.join("entry.zed");
    fs::write(&entry, src)?;
    let ws = load_workspace_from_file(&entry, &dot_assign_pkg())?;
    let _ = fs::remove_dir_all(&dir);
    assert!(
        !ws.has_errors(),
        "[{tag}] workspace load errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    Ok(link_workspace_to_source(&ws))
}

fn link_l3_source(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    link_l3_workspace(tag, &[], src)
}

fn assert_4way_linked(tag: &str, linked: &str, want: &str) -> TestRes {
    let rep = verify_differential_with_mode(
        tag,
        linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "{tag}");
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical, "{tag}");
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical, "{tag}");
    assert_eq!(rep.aot_canonical, want, "{tag}");
    assert!(rep.max_check_executions <= 1, "{tag}");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES, "{tag}");
    Ok(())
}

fn assert_4way_parity(tag: &str, src: &str, want: &str) -> TestRes {
    assert_4way_linked(tag, &link_l3_source(tag, src)?, want)
}

fn run_zed_int(tag: &str, src: &str) -> Result<i64, Box<dyn Error>> {
    let unit = compile_source_with_mode(
        tag,
        &link_l3_source(tag, src)?,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "[{tag}] leaked objects");
    let raw = out
        .canonical
        .strip_prefix("int:")
        .ok_or_else(|| format!("[{tag}] non-int {}", out.canonical))?;
    Ok(raw.parse::<i64>()?)
}

#[test]
fn r8_zed_l3_all_three_modules_parse_and_check_cleanly_under_uniform_blocks() -> TestRes {
    assert_eq!(CheckConfig::default(), CheckConfig::DOT_ASSIGN);
    for file in ["stage.zed", "opt.zed", "verify.zed"] {
        let path = l3_module_path(file);
        let src = fs::read_to_string(&path)?;
        assert!(!src.is_empty(), "{file} unexpectedly empty");
        let parsed =
            parse_module_with_mode(FileId(0), &src, &mut Interner::new(), SyntaxMode::DotAssign);
        assert!(
            parsed.errors.is_empty(),
            "[{file}] parse errors: {:?}",
            parsed.errors
        );
        let cw = compile_workspace_file(&path, dot_assign_pkg())?;
        assert!(
            cw.diagnostics.is_empty(),
            "[{file}] diags:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
    }
    Ok(())
}

#[test]
fn r8_zed_l3_stage_4way_parity_dag_tarjan_bta_and_mix() -> TestRes {
    let stage_src = read_l3_module("stage.zed")?;
    let driver = r#"
main() -> (int, int, int, int, int, int, int, int) = {
    // 1. Acyclic 5-node diamond DAG with peDirty on node 0:
    //    0(check,dirty) -> 1(mix), 2(factWave); 1 -> 3(spec); 2 -> 3, 4(check); 3 -> 4
    dag_ok = compile_dag_schedule(
        5,
        [0, 2, 3, 5, 6, 6],
        [1, 2, 3, 3, 4, 4],
        [0, 1, 3, 2, 0],
        [1, 0, 0, 0, 0],
    );
    // 2. Cyclic 3-node wait graph (0 -> 1 -> 2 -> 0) fails closed with status -1.
    dag_cyc = compile_dag_schedule(
        3,
        [0, 1, 2, 3],
        [1, 2, 0],
        [0, 1, 2],
        [0, 0, 0],
    );
    // 3. Tarjan Wait-SCC: acyclic vs mixed (2-cycle {1,2} + self-loop {3}).
    tj_ok = tarjan_wait_scc(4, [0, 1, 2, 3, 3], [1, 2, 3]);
    tj_dl = tarjan_wait_scc(
        4,
        [0, 1, 2, 3, 4],
        [1, 2, 1, 3],
    );
    // 4. BTA propagation: 0=static -> 1(eff)->dynamic, 2=untrusted -> 3, 4=secret -> 5(cs).
    bta = bta_propagate(
        6,
        [0, 1, 1, 2, 2, 3, 3],
        [1, 3, 5],
        [0, 0, 2, 0, 3, 0],
        [0, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 1],
    );
    // 5. Memoized mix: 0=Const(0), 1=Param(x), 2=Add(1,0)->x, 3=Const(2),
    //    4=Add(2,3), 5=Add(1,3)[CSE hit!], 6=Const(3), 7=Const(4), 8=Mul(6,7)->12.
    mx_ok = mix_partial_eval(
        9,
        [0, 1, 2, 0, 2, 2, 0, 0, 4],
        [0, 0, 1, 0, 2, 1, 0, 0, 6],
        [0, 0, 0, 0, 3, 3, 0, 0, 7],
        [0, 0, 0, 2, 0, 0, 3, 4, 0],
        [0, 1, 1, 0, 1, 1, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0],
        StageLimits(max_work: 32, max_mem: 16),
    );
    // 6. Fail-closed StageLimits & #secret static-input refusal:
    mx_sec = mix_partial_eval(
        1, [1], [0], [0], [0], [3], [1], StageLimits(max_work: 8, max_mem: 8),
    );
    mx_work = mix_partial_eval(
        3, [0, 0, 2], [0, 0, 0], [0, 0, 1], [1, 2, 0], [0, 0, 0], [0, 0, 0],
        StageLimits(max_work: 2, max_mem: 8),
    );
    mx_mem = mix_partial_eval(
        2, [1, 1], [0, 0], [0, 0], [0, 0], [1, 1], [0, 0],
        StageLimits(max_work: 8, max_mem: 1),
    );
    (
        dag_ok.status * 1000 + dag_ok.settled_count * 100 + dag_ok.max_check_runs * 10 + dag_ok.dirty_propagated,
        dag_cyc.status,
        tj_ok.deadlock_scc_count * 100 + tj_dl.deadlock_scc_count * 10 + tj_dl.deadlock_nodes,
        tj_dl.first_witness,
        bta.spec_admitted * 1000 + bta.dynamic_count * 100 + bta.blocked_untrusted * 10 + bta.blocked_secret,
        mx_ok.status * 1000 + mx_ok.folded_nodes * 100 + mx_ok.cache_hits * 10 + mx_ok.residual_nodes,
        mx_ok.root_val,
        mx_sec.status * 100 + mx_work.status * 10 + mx_mem.status,
    )
};
"#;
    let combined = format!("{stage_src}\n{driver}");
    // dag_ok: status=0, settled=5, max_runs=1, dirty_prop=4 -> 514
    // dag_cyc: status=-1
    // tj: ok_dl=0, dl_sccs=2, dl_nodes=3 -> 23; first_witness=1
    // bta: spec_adm=1 (node 0), dyn=1 (node 1), unt=2 (nodes 2,3), sec=2 (nodes 4,5) -> 1122
    // mx_ok: status=0, folded=5 (0,2,3,6,7,8 -> 6!), hits=1, res=2 -> 612; root_val=12
    // mx_err: -1*100 + -2*10 + -3 = -123
    assert_4way_parity(
        "r8_l3_stage",
        &combined,
        "tuple:(int:514,int:-1,int:23,int:1,int:1122,int:612,int:12,int:-123)",
    )?;

    // Also verify Rust `zed-verify` certifies the compiled `stage.zed` ZIR module's TraceOrderCert!
    let linked_stage = link_l3_source("r8_l3_stage_cert", &combined)?;
    let cu = compile_source_with_mode(
        "r8_l3_stage_cert",
        &linked_stage,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let rep = verify_compiled_trace_order(&cu, false)?;
    assert!(rep.tier1_count > 0);
    Ok(())
}

#[test]
fn r8_zed_l3_opt_4way_parity_egraph_rewrite_extract_and_fusion() -> TestRes {
    let opt_src = read_l3_module("opt.zed")?;
    let driver = r#"
main() -> (int, int, int, int, int, int, int) = {
    // 1. Flat-arena e-graph algebraic simplification: ((x + 0) * 1) + (0 * y) -> x
    eg0 = egraph_new();
    z = egraph_add(eg0, 0, -1, -1, 0);
    o = egraph_add(z.eg, 0, -1, -1, 1);
    x = egraph_add(o.eg, 1, -1, -1, 10);
    y = egraph_add(x.eg, 1, -1, -1, 20);
    x_add_0 = egraph_add(y.eg, 2, x.id, z.id, 0);
    mul_1 = egraph_add(x_add_0.eg, 4, x_add_0.id, o.id, 0);
    mul_0 = egraph_add(mul_1.eg, 4, y.id, z.id, 0);
    root_alg = egraph_add(mul_0.eg, 2, mul_1.id, mul_0.id, 0);

    // 2. Constant folding & double negation: (3 + 4) * 5 -> 35; Neg(Neg(x)) -> x; Sub(y, y) -> 0
    c3 = egraph_add(root_alg.eg, 0, -1, -1, 3);
    c4 = egraph_add(c3.eg, 0, -1, -1, 4);
    c5 = egraph_add(c4.eg, 0, -1, -1, 5);
    add34 = egraph_add(c5.eg, 2, c3.id, c4.id, 0);
    mul35 = egraph_add(add34.eg, 4, add34.id, c5.id, 0);
    n1 = egraph_add(mul35.eg, 5, x.id, -1, 0);
    n2 = egraph_add(n1.eg, 5, n1.id, -1, 0);
    sub_yy = egraph_add(n2.eg, 3, y.id, y.id, 0);

    // 3. Safety guards: Mul(Wipe(x), 0) MUST NOT elide Wipe; Mul(FloatAdd(x, y), 0) MUST NOT collapse!
    wp = egraph_add(sub_yy.eg, 6, x.id, -1, 0);
    wp_mul0 = egraph_add(wp.eg, 4, wp.id, z.id, 0);
    fa = egraph_add(wp_mul0.eg, 7, x.id, y.id, 0);
    fa_mul0 = egraph_add(fa.eg, 4, fa.id, z.id, 0);

    // 4. Congruence closure on commutative Add(x, y) vs Add(y, x).
    axy = egraph_add(fa_mul0.eg, 2, x.id, y.id, 0);
    ayx = egraph_add(axy.eg, 2, y.id, x.id, 0);

    sat = egraph_saturate(ayx.eg, 6);
    ex_alg = egraph_extract(sat, root_alg.id);
    ex_35 = egraph_extract(sat, mul35.id);
    ex_dn = egraph_extract(sat, n2.id);
    ex_sub = egraph_extract(sat, sub_yy.id);
    ex_wp = egraph_extract(sat, wp_mul0.id);
    ex_fa = egraph_extract(sat, fa_mul0.id);
    comm_same = if uf_find_root(sat.parent, axy.id) == uf_find_root(sat.parent, ayx.id) { 1 } else { 0 };

    // 5. Builder loop fusion: MapAdd(3) -> MapMul(2) -> MapAdd(5) -> SumFold => 1 fused stage, 2*x + 11
    f1 = fuse_builder_chain([0, 1, 0, 3], [3, 2, 5, 0]);
    // With Barrier in middle: MapAdd(1) -> Barrier -> MapMul(3) -> SumFold => 3 stages, 1 elim
    f2 = fuse_builder_chain([0, 4, 1, 3], [1, 0, 3, 0]);

    (
        ex_alg.root_cost * 100 + ex_alg.best_op * 10 + ex_alg.best_aux,
        ex_35.root_cost * 100 + ex_35.best_aux,
        ex_dn.best_aux * 10 + ex_sub.best_aux,
        if ex_wp.root_cost > 1 && ex_fa.root_cost > 1 { 1 } else { 0 },
        comm_same,
        f1.stages_after * 1000 + f1.eliminated_allocs * 100 + f1.fused_a * 10 + f1.fused_b,
        f2.stages_after * 100 + f2.eliminated_allocs * 10 + f2.fused_folds,
    )
};
"#;
    let combined = format!("{opt_src}\n{driver}");
    // ex_alg: cost=1, op=1 (Var), aux=10 -> 120
    // ex_35: cost=1, aux=35 -> 135
    // ex_dn: aux=10, ex_sub: aux=0 -> 100
    // wipe & float both preserved (cost > 1) -> 1
    // comm_same -> 1
    // f1: stages_after=1, elim=3, fused_a=2, fused_b=11 -> 1331
    // f2: stages_after=3, elim=1, folds=1 -> 311
    assert_4way_parity(
        "r8_l3_opt",
        &combined,
        "tuple:(int:120,int:135,int:100,int:1,int:1,int:1331,int:311)",
    )
}

#[test]
fn r8_zed_l3_verify_4way_parity_trace_order_farkas_bilinear_and_egraph() -> TestRes {
    let ver_src = read_l3_module("verify.zed")?;
    let driver = r#"
main() -> (int, int, int, int, int, int) = {
    // 1. TraceOrderCert ranks + exact hyperplane `n . d_k >= 1` + scoped StreamPlan `Delta(C) > 0`
    tr_ok = verify_trace_order_ranks(
        3, 3, [0, 1, 2], [1, 2, 3], [0, 0, 1], [0, 1, 0], [-1, 0, 1], [0, 1, 0], [0, 0, 1],
    );
    tr_bad = verify_trace_order_ranks(
        2, 2, [0, 1], [1, 2], [1, 0], [0, 0], [-1, 0], [0, 0], [0, 0],
    );
    hp_ok = verify_hyperplane_witness([1, 1], [1, 0, 0, 1], 2, 0, 0, [0, 0]);
    hp_zero = verify_hyperplane_witness([1, -1], [1, 1], 1, 0, 0, [0]);
    sp_ok = verify_stream_plan_delta_positive(2, [1, 0], [0, 0], [1, 0], [1, 0]);
    // Nested-scope cycle where the ONLY delay is in scope 1 (inner), zero delay at scope 0:
    // 0(Delay1, scope=1, in=3) -> 1(Leave, scope=0, in=0) -> 2(Map, scope=0, in=1) -> 3(Enter, scope=1, in=2)
    // Passes back-edge check (stage 0 is a Delay) and is rejected by top-down Tarjan peeler with -22!
    sp_bad = verify_stream_plan_delta_positive(
        4, [1, 3, 0, 2], [1, 0, 0, 1], [1, 0, 0, 0], [3, 0, 1, 2],
    );

    // 2. 3-Opcode Farkas + Gomory-Chvatal cut: premise `2*x <= 1`, goal `x <= 0`.
    //    Step 0: Prem(0) -> `2x <= 1`; Step 1: Combine(0,1,0,1,div=2) -> `2x <= 0`?
    //    No: 1*Prem(0) + 1*Prem(0) = `4x <= 2`, div by 4 -> floor(2/4)=0 -> `x <= 0`.
    //    Step 2: NegatedGoal -> `-x <= -1`; Step 3: Combine(1,1,2,1) -> `0 <= -1` (EntailsGoal = 1)!
    fk_ok = verify_farkas_cert(
        1, [1], 1, [2], [1], true, [1], 0,
        [0, 2, 1, 2],
        [0, 0, 0, 1],
        [0, 1, 0, 1],
        [0, 0, 0, 2],
        [0, 1, 0, 1],
        [0, 1, 0, 0],
        [0, 4, 0, 0],
    );
    // Adversarial Farkas: non-divisible cut (2x <= 1 divided by 3 -> -39)
    fk_bad_div = verify_farkas_cert(
        1, [1], 1, [2], [1], false, [0], 0,
        [0, 2], [0, 0], [0, 1], [0, 0], [0, 1], [0, 1], [0, 3],
    );

    // 3. BilinearCert: Gauss 3-mul complex multiplication (a0+a1*i)(b0+b1*i) = (a0b0-a1b1) + (a0b1+a1b0)*i
    //    r0 = a0*b0 -> c0(+1), c1(-1)
    //    r1 = a1*b1 -> c0(-1), c1(-1)
    //    r2 = (a0+a1)*(b0+b1) -> c1(+1)
    bi_ok = verify_bilinear_cert(
        2, 2, 2, 3, 1,
        [0, 0, 1, 1], [0, 1, 0, 1], [0, 1, 1, 0], [1, 1, 1, -1],
        [0, 1, 2, 2], [0, 1, 0, 1], [1, 1, 1, 1],
        [0, 1, 2, 2], [0, 1, 0, 1], [1, 1, 1, 1],
        [0, 0, 1, 1, 2], [0, 1, 0, 1, 1], [1, -1, -1, -1, 1],
    );
    // Tampered Gauss cert (wrong target sign on (1,1,0): +1 instead of -1) -> -56
    bi_bad = verify_bilinear_cert(
        2, 2, 2, 3, 1,
        [0, 0, 1, 1], [0, 1, 0, 1], [0, 1, 1, 0], [1, 1, 1, 1],
        [0, 1, 2, 2], [0, 1, 0, 1], [1, 1, 1, 1],
        [0, 1, 2, 2], [0, 1, 0, 1], [1, 1, 1, 1],
        [0, 0, 1, 1, 2], [0, 1, 0, 1, 1], [1, -1, -1, -1, 1],
    );

    // 4. EGraphCert replay: terms 0=Const(0), 1=Const(1), 2=Var(x), 3=Add(2,0), 4=Mul(3,1)
    //    step 0: MulOne(4, 3); step 1: AddZero(3, 2); step 2: Trans(4, 2) via (0, 1) -> status 0!
    eg_ok = verify_egraph_cert(
        3, 7,
        [0, 0, 1, 2, 4], [-1, -1, -1, 2, 3], [-1, -1, -1, 0, 1], [0, 1, 7, 0, 0],
        4, 2,
        [4, 3, 4], [3, 2, 2], [2, 1, 9], [-1, -1, 0], [-1, -1, 1],
    );
    // Adversarial Wipe elision: 0=Const(0), 1=Var(s), 2=Wipe(1), 3=Mul(2,0) -> try MulZero(3, 0) => -61!
    eg_wipe = verify_egraph_cert(
        1, 7,
        [0, 1, 6, 4], [-1, -1, 1, 2], [-1, -1, -1, 0], [0, 9, 0, 0],
        3, 0,
        [3], [0], [3], [-1], [-1],
    );

    (
        tr_ok.status * 1000 + tr_ok.tier1_count * 100 + tr_ok.tier2_count * 10 + tr_ok.tier3_count,
        tr_bad.status * 100 + hp_ok * 10 + hp_zero,
        sp_ok * 100 + sp_bad,
        fk_ok.status * 100 + fk_bad_div.status,
        bi_ok.status * 1000 + bi_ok.matched_nnz * 100 + bi_bad.status,
        eg_ok.status * 1000 + eg_ok.verified_steps * 100 + eg_wipe.status,
    )
};
"#;
    let combined = format!("{ver_src}\n{driver}");
    // tr_ok: 0 + 100 + 10 + 1 = 111
    // tr_bad(-6)*100 + hp_ok(0)*10 + hp_zero(-13) = -613
    // sp_ok(0)*100 + sp_bad(-22) = -22
    // fk_ok(1)*100 + fk_bad_div(-39) = 61
    // bi_ok(0)*1000 + 4*100 + bi_bad(-56) = 344
    // eg_ok(0)*1000 + 3*100 + eg_wipe(-61) = 239
    assert_4way_parity(
        "r8_l3_verify",
        &combined,
        "tuple:(int:111,int:-613,int:-22,int:61,int:344,int:239)",
    )
}

#[test]
fn r8_zed_l3_adversarial_parity_against_rust_zed_verify() -> TestRes {
    let ver_src = read_l3_module("verify.zed")?;

    // --- A. 1-to-1 Farkas / Gomory-Chvatal adversarial parity (11 cases) ---
    struct FarkasCase {
        name: &'static str,
        rust_prob: LinearProblem,
        rust_cert: FarkasCert,
        zed_call: &'static str,
    }
    let farkas_cases = vec![
        FarkasCase {
            name: "valid_infeasible",
            rust_prob: LinearProblem {
                domains: vec![VarDomain::Int],
                premises: vec![
                    LinearIneq::from_pairs(&[(0, 1)], 0),
                    LinearIneq::from_pairs(&[(0, -1)], -1),
                ],
                goal: None,
            },
            rust_cert: FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::Premise(1),
                    FarkasStep::add_scaled(Int::from(1), 0, Int::from(1), 1),
                ],
            },
            zed_call: "verify_farkas_cert(1,[1],2,[1,-1],[0,-1],false,[0],0,[0,0,2],[0,1,0],[0,0,1],[0,0,1],[0,0,1],[0,0,0],[0,0,0]).status",
        },
        FarkasCase {
            name: "valid_gomory_entails",
            rust_prob: LinearProblem {
                domains: vec![VarDomain::Int],
                premises: vec![LinearIneq::from_pairs(&[(0, 2)], 1)],
                goal: Some(LinearIneq::from_pairs(&[(0, 1)], 0)),
            },
            rust_cert: FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::gomory_cut(0, Int::from(2)),
                    FarkasStep::NegatedGoal,
                    FarkasStep::add_scaled(Int::from(1), 1, Int::from(1), 2),
                ],
            },
            zed_call: "verify_farkas_cert(1,[1],1,[2],[1],true,[1],0,[0,2,1,2],[0,0,0,1],[0,1,0,1],[0,0,0,2],[0,1,0,1],[0,1,0,0],[0,4,0,0]).status",
        },
        FarkasCase {
            name: "adv_empty_cert",
            rust_prob: LinearProblem {
                domains: vec![VarDomain::Int],
                premises: vec![LinearIneq::from_pairs(&[(0, 1)], 0)],
                goal: None,
            },
            rust_cert: FarkasCert { steps: vec![] },
            zed_call: "verify_farkas_cert(1,[1],1,[1],[0],false,[0],0,[],[],[],[],[],[],[]).status",
        },
        FarkasCase {
            name: "adv_premise_oob",
            rust_prob: LinearProblem {
                domains: vec![VarDomain::Int],
                premises: vec![LinearIneq::from_pairs(&[(0, 1)], 0)],
                goal: None,
            },
            rust_cert: FarkasCert {
                steps: vec![FarkasStep::Premise(5)],
            },
            zed_call: "verify_farkas_cert(1,[1],1,[1],[0],false,[0],0,[0],[5],[0],[0],[0],[0],[0]).status",
        },
        FarkasCase {
            name: "adv_missing_goal",
            rust_prob: LinearProblem {
                domains: vec![VarDomain::Int],
                premises: vec![LinearIneq::from_pairs(&[(0, 1)], 0)],
                goal: None,
            },
            rust_cert: FarkasCert {
                steps: vec![FarkasStep::NegatedGoal],
            },
            zed_call: "verify_farkas_cert(1,[1],1,[1],[0],false,[0],0,[1],[0],[0],[0],[0],[0],[0]).status",
        },
        FarkasCase {
            name: "adv_non_int_goal",
            rust_prob: LinearProblem {
                domains: vec![VarDomain::Rat],
                premises: vec![LinearIneq::from_pairs(&[(0, 1)], 0)],
                goal: Some(LinearIneq::from_pairs(&[(0, 1)], 0)),
            },
            rust_cert: FarkasCert {
                steps: vec![FarkasStep::NegatedGoal],
            },
            zed_call: "verify_farkas_cert(1,[0],1,[1],[0],true,[1],0,[1],[0],[0],[0],[0],[0],[0]).status",
        },
        FarkasCase {
            name: "adv_non_positive_weight",
            rust_prob: LinearProblem {
                domains: vec![VarDomain::Int],
                premises: vec![
                    LinearIneq::from_pairs(&[(0, 1)], 0),
                    LinearIneq::from_pairs(&[(0, -1)], -1),
                ],
                goal: None,
            },
            rust_cert: FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::Premise(1),
                    FarkasStep::add_scaled(Int::from(0), 0, Int::from(1), 1),
                ],
            },
            zed_call: "verify_farkas_cert(1,[1],2,[1,-1],[0,-1],false,[0],0,[0,0,2],[0,1,0],[0,0,0],[0,0,1],[0,0,1],[0,0,0],[0,0,0]).status",
        },
        FarkasCase {
            name: "adv_forward_step_ref",
            rust_prob: LinearProblem {
                domains: vec![VarDomain::Int],
                premises: vec![LinearIneq::from_pairs(&[(0, 1)], 0)],
                goal: None,
            },
            rust_cert: FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::add_scaled(Int::from(1), 0, Int::from(1), 1),
                ],
            },
            zed_call: "verify_farkas_cert(1,[1],1,[1],[0],false,[0],0,[0,2],[0,0],[0,1],[0,1],[0,1],[0,0],[0,0]).status",
        },
        FarkasCase {
            name: "adv_cut_on_rational_var",
            rust_prob: LinearProblem {
                domains: vec![VarDomain::Rat],
                premises: vec![LinearIneq::from_pairs(&[(0, 2)], 1)],
                goal: None,
            },
            rust_cert: FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::gomory_cut(0, Int::from(2)),
                ],
            },
            zed_call: "verify_farkas_cert(1,[0],1,[2],[1],false,[0],0,[0,2],[0,0],[0,1],[0,0],[0,1],[0,1],[0,4]).status",
        },
        FarkasCase {
            name: "adv_cut_not_divisible",
            rust_prob: LinearProblem {
                domains: vec![VarDomain::Int],
                premises: vec![LinearIneq::from_pairs(&[(0, 2)], 1)],
                goal: None,
            },
            rust_cert: FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::Combine(Combine {
                        w1: Int::from(1),
                        r1: 0,
                        w2: Int::from(1),
                        r2: 0,
                        divisor: Some(Int::from(3)),
                    }),
                ],
            },
            zed_call: "verify_farkas_cert(1,[1],1,[2],[1],false,[0],0,[0,2],[0,0],[0,1],[0,0],[0,1],[0,1],[0,3]).status",
        },
        FarkasCase {
            name: "adv_not_contradiction",
            rust_prob: LinearProblem {
                domains: vec![VarDomain::Int],
                premises: vec![
                    LinearIneq::from_pairs(&[(0, 1)], 5),
                    LinearIneq::from_pairs(&[(0, -1)], 0),
                ],
                goal: None,
            },
            rust_cert: FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::Premise(1),
                    FarkasStep::add_scaled(Int::from(1), 0, Int::from(1), 1),
                ],
            },
            zed_call: "verify_farkas_cert(1,[1],2,[1,-1],[5,0],false,[0],0,[0,0,2],[0,1,0],[0,0,1],[0,0,1],[0,0,1],[0,0,0],[0,0,0]).status",
        },
    ];
    for fc in &farkas_cases {
        let rust_ok = verify_farkas(&fc.rust_prob, &fc.rust_cert).is_ok();
        let src = format!("{ver_src}\nmain() -> int = {};\n", fc.zed_call);
        let zed_st = run_zed_int(fc.name, &src)?;
        let zed_ok = zed_st >= 0;
        assert_eq!(
            rust_ok, zed_ok,
            "Farkas parity mismatch on `{}`: rust_ok={rust_ok}, zed_status={zed_st}",
            fc.name
        );
    }

    // --- B. 1-to-1 TraceOrderCert Hyperplane + Scoped StreamPlan parity against Rust `zed-verify` ---
    let mut interner = Interner::new();
    let mut build_hp_and_stream_mod = |normal: Vec<i64>,
                                       deps: Vec<Vec<i64>>,
                                       delay_depth: u32|
     -> Result<bool, Box<dyn Error>> {
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let mut b = ModuleBuilder::new();
        let (fid, body, ps) = b.begin_function(
            interner.intern("main"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(body, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
        let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        let (_, tb_add) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], int_f.clone(), sp)?;
        let (_, tcont) = b.emit_const(tb, ConstVal::Bool(false), bool_f, sp)?;
        b.set_region_results(tb, &[tcont, tb_add])?;
        let (_, tout) = b.emit_theta(body, tb, &[c0], std::slice::from_ref(&int_f), sp)?;
        let (_, out_v) = b.emit_prim(body, PrimOp::Add, &[tout[0], ps[0]], int_f, sp)?;
        b.set_region_results(body, &[out_v])?;
        let mut module = b.finish();
        let t1 =
            |v, st| ValueDdgRank::new(v, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, st));
        module.ddg_ranks = vec![
            t1(ps[0], 0),
            t1(c0, 1),
            t1(tp[0], 2),
            t1(c1, 3),
            t1(tcont, 4),
            ValueDdgRank::new(
                tb_add,
                Some(c0),
                DdgEdgeRank::Tier3Hyperplane { schedule_id: 1 },
                VersionRank::new(0, 5),
            ),
            t1(tout[0], 6),
            t1(out_v, 7),
        ];
        module.stream_plans = vec![StreamPlan {
            stages: vec![
                StreamStage {
                    id: StreamStageId(0),
                    region_id: body.0,
                    scope: WaveScopeDepth(0),
                    order: OrderTag::Lex,
                    effect: StreamEffect::Pure,
                    kind: StreamStageKind::Delay {
                        input: StreamStageId(1),
                        depth: delay_depth,
                    },
                },
                StreamStage {
                    id: StreamStageId(1),
                    region_id: body.0,
                    scope: WaveScopeDepth(0),
                    order: OrderTag::Lex,
                    effect: StreamEffect::Pure,
                    kind: StreamStageKind::Map {
                        input: StreamStageId(0),
                        op: StreamMapOp::AddConst(1),
                        invertibility: ZirEdgeInvertibility::Bijective,
                        witness: None,
                    },
                },
            ],
            outputs: vec![StreamStageId(1)],
        }];
        let alpha = alpha_hash_module(&module, &interner)?;
        let cert = TraceOrderCert::new(
            alpha,
            vec![],
            vec![HyperplaneWitness {
                schedule_id: 1,
                target_value: tb_add,
                region: tb,
                normal,
                deps,
            }],
            vec![],
        );
        Ok(verify_trace_order_cert(&module, &cert, &interner).is_ok())
    };

    let trace_cases = [
        (
            "hp_stream_valid",
            vec![1, 1],
            vec![vec![1, 0], vec![0, 1]],
            1_u32,
            "if verify_hyperplane_witness([1,1],[1,0,0,1],2,0,0,[0]) == 0 && verify_stream_plan_delta_positive(2,[1,0],[0,0],[1,0],[1,0]) == 0 { 0 } else { -1 }",
        ),
        (
            "hp_zero_dot",
            vec![1, -1],
            vec![vec![1, 1]],
            1_u32,
            "verify_hyperplane_witness([1,-1],[1,1],1,0,0,[0])",
        ),
        (
            "hp_neg_dot",
            vec![1, 0],
            vec![vec![-1, 2]],
            1_u32,
            "verify_hyperplane_witness([1,0],[-1,2],1,0,0,[0])",
        ),
        (
            "hp_empty_normal",
            vec![],
            vec![vec![1]],
            1_u32,
            "verify_hyperplane_witness([],[1],1,0,0,[0])",
        ),
        (
            "stream_zero_delay",
            vec![1, 1],
            vec![vec![1, 0]],
            0_u32,
            "verify_stream_plan_delta_positive(2,[1,0],[0,0],[0,0],[1,0])",
        ),
    ];
    for (name, normal, deps, delay_depth, zed_expr) in trace_cases {
        let rust_ok = build_hp_and_stream_mod(normal, deps, delay_depth)?;
        let src = format!("{ver_src}\nmain() -> int = {zed_expr};\n");
        let zed_st = run_zed_int(name, &src)?;
        let zed_ok = zed_st >= 0;
        assert_eq!(
            rust_ok, zed_ok,
            "TraceOrderCert parity mismatch on `{name}`: rust_ok={rust_ok}, zed_status={zed_st}"
        );
    }

    // --- C. 1-to-1 BilinearCert Gauss 3-mul parity (valid + tampered) against Rust `zed-verify` ---
    let gauss_valid = BilinearCert {
        dim_a: 2,
        dim_b: 2,
        dim_c: 2,
        rank_count: 3,
        scale: Int::from(1),
        target: vec![
            TensorEntry::new(0, 0, 0, 1),
            TensorEntry::new(0, 1, 1, 1),
            TensorEntry::new(1, 0, 1, 1),
            TensorEntry::new(1, 1, 0, -1),
        ],
        u: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(2, 1, 1),
        ],
        v: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(2, 1, 1),
        ],
        w: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(0, 1, -1),
            FactorEntry::new(1, 0, -1),
            FactorEntry::new(1, 1, -1),
            FactorEntry::new(2, 1, 1),
        ],
    };
    let mut gauss_bad = gauss_valid.clone();
    gauss_bad.target[3].value = Int::from(1);
    assert!(verify_bilinear_cert(&gauss_valid).is_ok());
    assert!(verify_bilinear_cert(&gauss_bad).is_err());

    let zed_gauss_ok = run_zed_int(
        "bilin_gauss_ok",
        &format!(
            "{ver_src}\nmain() -> int = verify_bilinear_cert(2,2,2,3,1,[0,0,1,1],[0,1,0,1],[0,1,1,0],[1,1,1,-1],[0,1,2,2],[0,1,0,1],[1,1,1,1],[0,1,2,2],[0,1,0,1],[1,1,1,1],[0,0,1,1,2],[0,1,0,1,1],[1,-1,-1,-1,1]).status;\n"
        ),
    )?;
    let zed_gauss_bad = run_zed_int(
        "bilin_gauss_bad",
        &format!(
            "{ver_src}\nmain() -> int = verify_bilinear_cert(2,2,2,3,1,[0,0,1,1],[0,1,0,1],[0,1,1,0],[1,1,1,1],[0,1,2,2],[0,1,0,1],[1,1,1,1],[0,1,2,2],[0,1,0,1],[1,1,1,1],[0,0,1,1,2],[0,1,0,1,1],[1,-1,-1,-1,1]).status;\n"
        ),
    )?;
    assert_eq!(zed_gauss_ok, 0);
    assert!(zed_gauss_bad < 0);

    // --- D. 1-to-1 EGraphCert parity (valid + unauthorized flags + Wipe elision + float taint + wrong endpoint) ---
    let policy = VerifyPolicy::strict_default();
    let eg_valid = EGraphCert::new(
        vec![
            CertNode::ConstInt(Int::from(0)),
            CertNode::Var(7),
            CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(1), CertTermId(0)]),
        ],
        CertTermId(2),
        CertTermId(1),
        vec![CertStep {
            lhs: CertTermId(2),
            rhs: CertTermId(1),
            justification: CertJustification::Rule {
                rule_id: 1,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    );
    let eg_unauth = eg_valid.clone().with_active_flags(
        CertLawFlags::EXACT_DEFAULT.with_bits(CertLawFlags::APPROX_OR_REALS_BIT),
    );
    let eg_wipe = EGraphCert::new(
        vec![
            CertNode::ConstInt(Int::from(0)),
            CertNode::Var(9),
            CertNode::Unary(CertUnaryOp::Wipe, CertTermId(1)),
            CertNode::AcMulti(CertAcOp::Mul, vec![CertTermId(2), CertTermId(0)]),
        ],
        CertTermId(3),
        CertTermId(0),
        vec![CertStep {
            lhs: CertTermId(3),
            rhs: CertTermId(0),
            justification: CertJustification::Rule {
                rule_id: 3,
                forward: true,
                safety: CertRewriteSafety::PublicOnly,
            },
        }],
    );
    let eg_float_taint = EGraphCert::new(
        vec![
            CertNode::ConstInt(Int::from(0)),
            CertNode::ConstF64(CanonF64::new(1.0)),
            CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(1), CertTermId(0)]),
        ],
        CertTermId(2),
        CertTermId(1),
        vec![CertStep {
            lhs: CertTermId(2),
            rhs: CertTermId(1),
            justification: CertJustification::Rule {
                rule_id: 1,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    );
    let eg_bad_end = EGraphCert::new(
        eg_valid.terms.clone(),
        CertTermId(2),
        CertTermId(0),
        eg_valid.steps.clone(),
    );
    let eg_cases = [
        (
            "eg_valid",
            &eg_valid,
            "verify_egraph_cert(3,3,[0,1,2],[-1,-1,1],[-1,-1,0],[0,7,0],2,1,[2],[1],[1],[-1],[-1]).status",
        ),
        (
            "eg_unauth_flags",
            &eg_unauth,
            "verify_egraph_cert(7,3,[0,1,2],[-1,-1,1],[-1,-1,0],[0,7,0],2,1,[2],[1],[1],[-1],[-1]).status",
        ),
        (
            "eg_wipe_elision",
            &eg_wipe,
            "verify_egraph_cert(3,3,[0,1,6,4],[-1,-1,1,2],[-1,-1,-1,0],[0,9,0,0],3,0,[3],[0],[3],[-1],[-1]).status",
        ),
        (
            "eg_float_taint",
            &eg_float_taint,
            "verify_egraph_cert(3,3,[0,1,7,2],[-1,-1,1,2],[-1,-1,1,0],[0,7,0,0],3,2,[3],[2],[1],[-1],[-1]).status",
        ),
        (
            "eg_bad_endpoint",
            &eg_bad_end,
            "verify_egraph_cert(3,3,[0,1,2],[-1,-1,1],[-1,-1,0],[0,7,0],2,0,[2],[1],[1],[-1],[-1]).status",
        ),
    ];
    for (name, r_cert, zed_expr) in eg_cases {
        let rust_ok = verify_egraph_cert(r_cert, &policy).is_ok();
        let src = format!("{ver_src}\nmain() -> int = {zed_expr};\n");
        let zed_st = run_zed_int(name, &src)?;
        assert_eq!(
            rust_ok,
            zed_st >= 0,
            "EGraphCert parity mismatch on `{name}`: rust_ok={rust_ok}, zed_status={zed_st}"
        );
    }
    Ok(())
}

#[test]
fn r8_zed_l3_opt_emitted_cert_replayed_by_self_hosted_verify_4way() -> TestRes {
    let linked = link_l3_workspace(
        "opt-ver",
        &["opt.zed", "verify.zed"],
        r#"import opt.{egraph_add, egraph_extract, egraph_new, egraph_saturate};
import verify.{ver_fill};
import verify.certs.{verify_egraph_cert};

main() -> (int, int, int) = {
    eg0 = egraph_new();
    z = egraph_add(eg0, 0, -1, -1, 0);
    x = egraph_add(z.eg, 1, -1, -1, 42);
    add0 = egraph_add(x.eg, 2, x.id, z.id, 0);
    sat = egraph_saturate(add0.eg, 4);
    ext = egraph_extract(sat, add0.id);
    neg_ones = ver_fill(sat.cert_rule.len, -1);
    rep = verify_egraph_cert(
        1, 7, sat.ops, sat.c1, sat.c2, sat.aux, add0.id, ext.best_node,
        sat.cert_lhs, sat.cert_rhs, sat.cert_rule, neg_ones, neg_ones,
    );
    (ext.root_cost, rep.status, rep.verified_steps)
};
"#,
    )?;
    assert_4way_linked("r8_l3_opt_to_verify", &linked, "tuple:(int:1,int:0,int:1)")
}

#[test]
fn r8_zed_l3_round2_soundness_regressions() -> TestRes {
    let (stage_src, opt_src, ver_src) = (
        read_l3_module("stage.zed")?,
        read_l3_module("opt.zed")?,
        read_l3_module("verify.zed")?,
    );
    // P0-1 (`verify.zed`): forged PureMap delay, zero-delay forward Delay, short slice, bad kind,
    // missing Delay input -> -20; invalid EGraphCert opcode `8` -> -62.
    let p01 = format!(
        "{ver_src}\nmain() -> int = {{\n\
        a = verify_stream_plan_delta_positive(2,[0,0],[0,0],[1,0],[1,0]);\n\
        b = verify_stream_plan_delta_positive(2,[0,1],[0,0],[0,0],[-1,0]);\n\
        c = verify_stream_plan_delta_positive(2,[1,0],[0,0],[1],[1,0]);\n\
        d = verify_stream_plan_delta_positive(1,[4],[0],[0],[-1]);\n\
        e = verify_stream_plan_delta_positive(1,[1],[0],[1],[-1]);\n\
        f = verify_egraph_cert(3,3,[8],[-1],[-1],[0],0,0,[],[],[],[],[]).status;\n\
        if a==-20 && b==-20 && c==-20 && d==-20 && e==-20 && f==-62 {{ 0 }} else {{ -1 }} }};\n"
    );
    assert_eq!(run_zed_int("r8_l3_p01_verify_reg", &p01)?, 0);
    // P0-2 (`opt.zed`): float-tainted AddZero / MulOne / DoubleNeg MUST NOT collapse in union-find.
    let p02 = format!(
        "{opt_src}\nmain() -> int = {{\n\
        z = egraph_add(egraph_new(),0,-1,-1,0); o = egraph_add(z.eg,0,-1,-1,1);\n\
        x = egraph_add(o.eg,1,-1,-1,10); y = egraph_add(x.eg,1,-1,-1,20);\n\
        fa = egraph_add(y.eg,7,x.id,y.id,0); a0 = egraph_add(fa.eg,2,fa.id,z.id,0);\n\
        m1 = egraph_add(a0.eg,4,fa.id,o.id,0); n1 = egraph_add(m1.eg,5,fa.id,-1,0);\n\
        n2 = egraph_add(n1.eg,5,n1.id,-1,0); sat = egraph_saturate(n2.eg,4);\n\
        rf = uf_find_root(sat.parent,fa.id);\n\
        if uf_find_root(sat.parent,a0.id)!=rf && uf_find_root(sat.parent,m1.id)!=rf && uf_find_root(sat.parent,n2.id)!=rf {{ 0 }} else {{ -1 }} }};\n"
    );
    assert_eq!(run_zed_int("r8_l3_p02_opt_reg", &p02)?, 0);
    // P0-3 (`stage.zed`): #secret Add(s,0)/Mul(s,1) not folded, CSE non-collision on old `1009`
    // (`x+1010` vs `y+1`) AND exact mod `2147483647` collision (`x+2147483648` vs `x+1`),
    // forward/OOB binary operand -> -4, and OOB edge_dst ignored safely.
    let p03 = format!(
        "{stage_src}\nmain() -> int = {{\n\
        sec = mix_partial_eval(5,[1,0,0,2,4],[0,0,0,0,0],[0,0,0,1,2],[0,0,1,0,0],[3,0,0,3,3],[0,0,0,0,0],StageLimits(max_work:16,max_mem:16));\n\
        cse = mix_partial_eval(9,[1,1,0,0,0,2,2,2,2],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,2,3,4,3],[0,0,1010,1,2147483648,0,0,0,0],[1,1,0,0,0,1,1,1,1],[0,0,0,0,0,0,0,0,0],StageLimits(max_work:32,max_mem:32));\n\
        bad = mix_partial_eval(2,[1,2],[0,0],[0,1],[0,0],[1,1],[0,0],StageLimits(max_work:8,max_mem:8));\n\
        dag = compile_dag_schedule(2,[0,2,2],[1,99],[0,0],[0,0]);\n\
        bta = bta_propagate(2,[0,2,2],[1,99],[3,0],[0,0],[0,0]);\n\
        if sec.status==0 && sec.folded_nodes==2 && sec.residual_nodes==3 && cse.status==0 && cse.cache_hits==0 && cse.residual_nodes==6 && bad.status==-4 && dag.status==0 && dag.settled_count==2 && bta.blocked_secret==2 {{ 0 }} else {{ -1 }} }};\n"
    );
    assert_eq!(run_zed_int("r8_l3_p03_stage_reg", &p03)?, 0);
    Ok(())
}
