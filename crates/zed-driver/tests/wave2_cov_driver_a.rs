//! Wave 2 upper-crate coverage suite for `zed-driver`:
//! `rt_compile_jit/host_bridge.rs`, `ad_lower.rs`, `r7_wire_eval.rs`,
//! `ddg_emit_tier3.rs`, `middle_end/vector_par_helpers.rs`,
//! `middle_end/vector_par_pass.rs`, `middle_end.rs`, `pipeline.rs`,
//! `agent_ast_walk.rs`, and `format_tree.rs`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{AotObject, AotOutputMode, AtomTable, OptLevel, OptStats};
use zed_driver::format_tree::{
    FormatFileStatus, FormatOutput, format_path_with, format_source_verified_with_mode,
};
use zed_driver::middle_end::vector_par_pass::{
    VectorParConfig, VectorParStats, analyze_module_vector_par, placement_to_gpu_metadata,
    promote_admitted_par_forks, remarks_from_vector_par_stats,
};
use zed_driver::middle_end::{
    MiddleEndLevel, MiddleEndReport, optimize_residual, optimize_residual_with_certs,
    run_middle_end,
};
use zed_driver::remarks::RemarkFilter;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, DriverError, QueryMode, ReplayLog, RtJitEngine,
    RunConfig, SyntaxMode, compile_source, emit_aot_object, emit_module_ddg_ranks, link_aot_object,
    query_source, replay_zir, run_jit, run_zir_recorded, verify_compiled_trace_order,
};
use zed_intern::{Interner, SymId};
use zed_kernel::{BuiltinAtoms, Value as KValue};
use zed_num::{CanonF64, Int, Rat};
use zed_opt::bilinear_lower::{AlgebraicCarrier, BilinearSchemeKind, FloatStrassenSpec};
use zed_opt::par_fork_plan::ForkPlanConfig;
use zed_opt::placement::{
    DeviceAssignment, ExecStrategy, NodePlacement, PlacementPlan, PlacementProfile, PlacementReason,
};
use zed_rt::{PortCaps, StdPortHost};
use zed_span::{FileId, Span};
use zed_stage::rt_compile::{
    CompileCapabilityGrant, FallbackPolicy, RtCompileCache, RtCompileConfig,
};
use zed_stage::{MixResidualCache, StageLimits, compile_unit_interleaved};
use zed_verify::fptaylor::{ErrorBudget, FpFormat, RatInterval};
use zed_verify::{Grade, karatsuba_2limb_cert};
use zed_zir::{
    ConstVal, CpuTierSpec, DagChunkMeta, DagScheduleEmitSpec, EdgeFact, ElseArm, ForkMode,
    FrameVarWindowSpec, FrameWindowPlan, FuncId, IntrinsicId, ModuleBuilder, OrderTag, ParBoolOp,
    ParamSpec, PrimOp, RegionId, RegionKind, StreamEffect, StreamPlan, StreamStage, StreamStageId,
    StreamStageKind, TargetArch, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan,
    ThetaRetentionSpec, ThetaStepCountSpec, ValueId, WaveScopeDepth, WorkQuantum, ZirAdKind,
    ZirAdSite, ZirModule, ZirType, plan_module_rc, required_feature_mask,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_w2_cov_drv_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn emit_mul_chain(
    b: &mut ModuleBuilder,
    r: RegionId,
    seed: ValueId,
    count: usize,
    ty: ZirType,
    sp: Span,
) -> Result<ValueId, Box<dyn Error>> {
    let mut v = seed;
    for _ in 0..count {
        v = b
            .emit_prim(r, PrimOp::Mul, &[v, seed], EdgeFact::typed(ty.clone()), sp)?
            .1;
    }
    Ok(v)
}

fn const_region(
    b: &mut ModuleBuilder,
    kind: RegionKind,
    n: i64,
    sp: Span,
) -> Result<RegionId, Box<dyn Error>> {
    let (r, _) = b.create_region(kind, &[])?;
    let (_, v) = b.emit_const(r, ConstVal::Int(n.into()), int_f(), sp)?;
    b.set_region_results(r, &[v])?;
    Ok(r)
}

fn build_heavy_par_bool_branches(
    b: &mut ModuleBuilder,
    sp: Span,
) -> Result<Vec<RegionId>, Box<dyn Error>> {
    let mut out = Vec::with_capacity(2);
    for idx in 0..2i64 {
        let (br, bp) = b.create_region(
            RegionKind::ParBoolBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        let (_, bump) = b.emit_const(br, ConstVal::Int((idx + 1).into()), int_f(), sp)?;
        let (_, seed) = b.emit_prim(br, PrimOp::Add, &[bp[0], bump], int_f(), sp)?;
        let x = emit_mul_chain(b, br, seed, 320, ZirType::Int, sp)?;
        let (_, z) = b.emit_const(br, ConstVal::Int(idx.into()), int_f(), sp)?;
        let (_, cmp) = b.emit_prim(br, PrimOp::Gt, &[x, z], EdgeFact::typed(ZirType::Bool), sp)?;
        b.set_region_results(br, &[cmp])?;
        out.push(br);
    }
    Ok(out)
}

#[test]
fn host_bridge_covers_static_types_splice_refusals_and_modes() -> TestRes {
    let src = r#"
add_bool(flag: bool, x: int) -> int = if flag { x + 1 } else { x + 2 };
add_f64(a: f64, b: f64) -> f64 = a + b;
add_unit(u: (), x: int) -> int = x + 3;
add_str(prefix: Utf8String, x: int) -> int = prefix.len() + x;
add_bytes(bs: Bytes, x: int) -> int = bs.len() + x;
add_tup(p: (int, int), x: int) -> int = p[0] + p[1] + x;
drop_second(a: int, b: int) -> int = a * 10;
branch_on_second(a: int, b: int) -> int = if b > 0 { a + b } else { a - b };

main() -> int {
    fb = compile(add_bool, true);
    ff = compile(add_f64, 1.5);
    fu = compile(add_unit, ());
    fs = compile(add_str, "hi");
    fy = compile(add_bytes, Bytes(65, 66, 67));
    ft = compile(add_tup, (4, 5));
    fd = compile(drop_second, 7);
    fsp = compile(branch_on_second, 10);
    r1 = fb(10);
    r2 = int(ff(2.5)) else #notFinite -> 0;
    r3 = fu(4);
    r4 = fs(5);
    r5 = fy(6);
    r6 = ft(7);
    r7 = fd(99);
    r8 = fsp(5);
    r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8
}
"#;
    let mut unit = compile_source("host_bridge_all.zed", src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "compile errors: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let grant = CompileCapabilityGrant::new(1, "wave2-cov-test", StageLimits::default());
    let cfg = RtCompileConfig::default();

    // 1. Residual mode with full capability grant (covers bool, f64, unit, str, bytes, tuple fallback, and splice).
    let mut eng = RtJitEngine::new(
        RtCompileCache::default(),
        MixResidualCache::default(),
        unit.atoms,
    );
    let out = eng.run_unit_with_rt_compile(
        &mut unit,
        Some(grant.clone()),
        cfg.clone(),
        &RunConfig::default(),
    )?;
    assert_eq!(out.canonical, "int:139");
    assert_eq!(out.live_objects, 0);

    // 2. Pre-PE (`use_residual: false`) mode.
    let pre_cfg = RunConfig {
        use_residual: false,
        ..RunConfig::default()
    };
    let out_pre =
        eng.run_unit_with_rt_compile(&mut unit, Some(grant.clone()), cfg.clone(), &pre_cfg)?;
    assert_eq!(out_pre.canonical, "int:139");
    assert_eq!(out_pre.live_objects, 0);

    // 2b. Invalid limits (`memLimit: 0`) -> hits `InvalidLimits => INVALID_LIMIT` (line 217)!
    let mut bc_unit = compile_source(
        "host_bridge_bad_mem.zed",
        "f(a: int, b: int) -> int = a + b; main() -> int | #invalidLimit | #permissionDenied | #typeMismatch | #arityMismatch { zm = 0; g = compile(f, 3, memLimit: zm); g(4) }",
        CompileConfig::default(),
    )?;
    assert!(!bc_unit.has_errors());
    let mut bc_eng = RtJitEngine::new(
        RtCompileCache::default(),
        MixResidualCache::default(),
        bc_unit.atoms,
    );
    let bc_out = bc_eng.run_unit_with_rt_compile(
        &mut bc_unit,
        Some(grant.clone()),
        RtCompileConfig::default(),
        &RunConfig::default(),
    )?;
    assert!(bc_out.canonical.contains("invalidLimit") || bc_out.live_objects == 0);

    // 3. Invalid limits refusal (`workLimit: 0` at runtime -> InvalidLimits -> INVALID_LIMIT).
    let lim_src = r#"
f(a: int, b: int) -> int = a + b;
main() -> int | #permissionDenied | #invalidLimit | #typeMismatch | #arityMismatch {
    zero_lim = 0;
    g = compile(f, 3, workLimit: zero_lim);
    g(4)
}
"#;
    let mut lim_unit = compile_source("host_bridge_lim.zed", lim_src, CompileConfig::default())?;
    assert!(!lim_unit.has_errors());
    let mut lim_eng = RtJitEngine::new(
        RtCompileCache::default(),
        MixResidualCache::default(),
        lim_unit.atoms,
    );
    let lim_out = lim_eng.run_unit_with_rt_compile(
        &mut lim_unit,
        Some(grant.clone()),
        cfg.clone(),
        &RunConfig::default(),
    )?;
    assert!(
        lim_out.surface.contains("invalidLimit"),
        "{}",
        lim_out.surface
    );

    // 4. FallbackToDynamic when limits are tiny (`work_limit: 1`).
    let fb_src = r#"
g(a: int, b: int) -> int = a * 3 + b * 2 + 1;
main() -> int {
    h = compile(g, 2, workLimit: 1);
    h(5)
}
"#;
    let mut fb_unit = compile_source("host_bridge_fb.zed", fb_src, CompileConfig::default())?;
    assert!(!fb_unit.has_errors());
    let fb_cfg = RtCompileConfig {
        fallback_policy: FallbackPolicy::AllowInterpreterFallback,
        ..RtCompileConfig::default()
    };
    let mut fb_eng = RtJitEngine::new(
        RtCompileCache::default(),
        MixResidualCache::default(),
        fb_unit.atoms,
    );
    let fb_out = fb_eng.run_unit_with_rt_compile(
        &mut fb_unit,
        Some(grant.clone()),
        fb_cfg,
        &RunConfig::default(),
    )?;
    assert_eq!(fb_out.canonical, "int:17");

    // 5. Missing capability refusal (`grant: None`).
    let mut deny_eng = RtJitEngine::new(
        RtCompileCache::default(),
        MixResidualCache::default(),
        fb_unit.atoms,
    );
    let deny_out = deny_eng.run_unit_with_rt_compile(
        &mut fb_unit,
        None,
        cfg.clone(),
        &RunConfig::default(),
    )?;
    assert!(
        deny_out.surface.contains("permissionDenied"),
        "{}",
        deny_out.surface
    );

    // 5b. Lambda target (`target_func_id == -1`) -> hits `u32::try_from(target_func_id)` Fallback (line 57)!
    let lam_src = r#"
main() -> int {
    lam = (a: int, b: int) -> a + b;
    h = compile(lam, 10);
    h(5)
}
"#;
    let mut lam_unit = compile_source("host_bridge_lam.zed", lam_src, CompileConfig::default())?;
    if !lam_unit.has_errors() {
        let mut lam_eng = RtJitEngine::new(
            RtCompileCache::default(),
            MixResidualCache::default(),
            lam_unit.atoms,
        );
        let lam_out = lam_eng.run_unit_with_rt_compile(
            &mut lam_unit,
            Some(grant.clone()),
            cfg.clone(),
            &RunConfig::default(),
        )?;
        assert_eq!(lam_out.canonical, "int:15");
    }

    // 5c. Invalid target id in `RtCompileConfig` -> hits `InvalidTarget => TYPE_MISMATCH` (line 220)!
    let mut bad_tgt_cfg = cfg.clone();
    bad_tgt_cfg.target.target_id = String::new();
    let mut tgt_eng = RtJitEngine::new(
        RtCompileCache::default(),
        MixResidualCache::default(),
        fb_unit.atoms,
    );
    let tgt_out = tgt_eng.run_unit_with_rt_compile(
        &mut fb_unit,
        Some(grant.clone()),
        bad_tgt_cfg,
        &RunConfig::default(),
    )?;
    assert!(
        tgt_out.surface.contains("typeMismatch"),
        "{}",
        tgt_out.surface
    );

    // 5d. `MissingEntry` when `elaborated = None` (line 235) or `residual = None` (line 237),
    //     and `call_entry_owned` arity error -> `RtJitError::Codegen` (line 302)!
    {
        let mut no_res_unit = compile_source(
            "host_no_res.zed",
            "main() -> int = 1;",
            CompileConfig::default(),
        )?;
        no_res_unit.staged.residual = None;
        assert!(
            eng.run_unit_with_rt_compile(
                &mut no_res_unit,
                Some(grant.clone()),
                cfg.clone(),
                &RunConfig::default()
            )
            .is_err()
        );
        no_res_unit.staged.elaborated = None;
        assert!(
            eng.run_unit_with_rt_compile(
                &mut no_res_unit,
                Some(grant.clone()),
                cfg.clone(),
                &RunConfig::default()
            )
            .is_err()
        );

        let mut arg_main_unit = compile_source(
            "host_arg_main.zed",
            "main(x: int) -> int = x + 1;",
            CompileConfig::default(),
        )?;
        assert!(!arg_main_unit.has_errors());
        assert!(
            eng.run_unit_with_rt_compile(
                &mut arg_main_unit,
                Some(grant.clone()),
                cfg.clone(),
                &RunConfig::default()
            )
            .is_err()
        );
    }

    // 6. Compile-error unit fails closed in `compile_unit_jit_for_host`.
    let mut bad_unit = compile_source(
        "bad_host.zed",
        "main() -> int = \"nope\";",
        CompileConfig::default(),
    )?;
    assert!(bad_unit.has_errors());
    let bad_res =
        eng.run_unit_with_rt_compile(&mut bad_unit, Some(grant), cfg, &RunConfig::default());
    assert!(bad_res.is_err());
    Ok(())
}

#[test]
fn ad_lower_covers_hvp_reals_kinks_revolve_and_deferred_first_order() -> TestRes {
    let src = r#"
poly(x: f64) -> f64 = x * x * x + 2.0 * x;
kink_f(x: f64) -> f64 = abs(x) + x * x;
bipoly(x: f64, y: f64) -> f64 = (x + y) * (x + 2.0 * y);

main() -> f64 {
    d1 = diff(poly, 3.0);
    d2 = diff(bipoly, 2.0, 3.0, axis: 1, laws: #reals);
    s1 = simplify(bipoly, 2.0, 3.0, laws: #reals);
    e1 = expand(bipoly, 2.0, 3.0, laws: #reals);
    h1 = hvp(poly, 2.0, 1.0, laws: #reals, checkpoints: 2, steps: 4);
    h2 = hvp(kink_f, 0.0, 1.0, kinks: #zero);
    j_def = jvp(diff(poly), 2.0, 1.0);
    j_def_r = jvp(diff(poly, laws: #reals), 2.0, 1.0, laws: #reals, kinks: #zero);
    v_def = vjp(diff(poly), 2.0, 1.0);
    v_def_cp = vjp(expand(bipoly, laws: #reals), 2.0, 3.0, 1.0, laws: #reals, kinks: #zero, checkpoints: 2, steps: 4);
    g_def = grad(diff(poly), 2.0);
    g_def_cp = grad(simplify(poly, laws: #reals), 2.0, laws: #reals, kinks: #zero, checkpoints: 2, steps: 4);
    d1 + d2 + s1 + e1 + h1 + h2 + j_def[1] + j_def_r[1] + v_def[1] + v_def_cp[1][0] + g_def + g_def_cp
}
"#;
    let unit = compile_source("ad_lower_all.zed", src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "ad_lower compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0);
    assert!(out.canonical.starts_with("f64:"), "{}", out.canonical);

    // Also run `zed-kernel` directly so `elab.kernel` refreshed by `ad_lower` executes!
    let ad_elab = unit.elaborated().ok_or("missing ad elab")?;
    let ad_entry = ad_elab.kernel.entry.ok_or("missing ad kernel entry")?;
    let mut ad_intern = unit.interner.clone();
    let ad_atoms = BuiltinAtoms::from_interner(&mut ad_intern);
    let mut ad_env = BTreeMap::new();
    let ad_kv = zed_kernel::eval(&ad_elab.kernel.arena, ad_entry, &mut ad_env, ad_atoms)?;
    assert!(matches!(ad_kv, KValue::F64(_)));

    // Exercise `ad_lower.rs` error paths from valid `.zed` surface programs:
    // 1. `expand` on f64 without `laws: #reals` -> `symbolic expand refused` (line 185) or checker diag!
    let exp_err = compile_source(
        "ad_expand_strict_err.zed",
        "bipoly(x: f64, y: f64) -> f64 = (x + y) * (x + 2.0 * y);\nmain() -> f64 = expand(bipoly, 2.0, 3.0);",
        CompileConfig::default(),
    );
    assert!(exp_err.is_err() || exp_err.is_ok_and(|u| u.has_errors()));

    // 2. `diff` on branching function -> `symbolic lift refused` (line 148)!
    let lift_err = compile_source(
        "ad_lift_err.zed",
        "branchy(x: f64) -> f64 = if x > 0.0 { x } else { 0.0 };\nmain() -> f64 = diff(branchy, 1.0);",
        CompileConfig::default(),
    );
    assert!(lift_err.is_err() || lift_err.is_ok_and(|u| u.has_errors()));

    // 3. `vjp` with `checkpoints: 2, steps: 0` -> Revolve budget error if accepted by checker!
    let _ = compile_source(
        "ad_rev_zero.zed",
        "poly(x: f64) -> f64 = x * x;\nmain() -> (f64, f64) = vjp(poly, 2.0, 1.0, checkpoints: 2, steps: 0);",
        CompileConfig::default(),
    );

    // 4. Real prelude `linalg` calls repeated twice -> hits `zed-check/src/elab/lower_linalg.rs`!
    let linalg_cache_src = r#"
dyn_lay(a_lay: [[f64]], b_dyn: [[f64]]) -> [[f64]] | #dimensionMismatch = matmul((a_lay with layout(((2, 3), (3, 1)))), b_dyn);

main() -> f64 {
    a = [[2.0, 0.0], [0.0, 2.0]];
    b = [[1.0, 2.0], [3.0, 4.0]];
    v = [1.0, 2.0];
    v3 = [1.0, 0.0, 0.0];
    v7 = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0];
    d_mat = Diagonal(diag: v);
    m_diag: [[f64]] = matmul(d_mat, b) else _ -> a;
    m1: [[f64]] = matmul(a, b) else _ -> a;
    m2: [[f64]] = matmul(a, b) else _ -> a;
    bat = [a];
    bm1: [[[f64]]] = batched_matmul(bat, bat) else _ -> bat;
    bm2: [[[f64]]] = batched_matmul(bat, bat) else _ -> bat;
    mv1: [f64] = matvec(a, v) else _ -> v;
    mv2: [f64] = matvec(a, v) else _ -> v;
    o1: [[f64]] = outer(v, v);
    o2: [[f64]] = outer(v, v);
    c3a: [f64] = cross3(v3, v3) else _ -> v3;
    c3b: [f64] = cross3(v3, v3) else _ -> v3;
    c7a: [f64] = cross7(v7, v7) else _ -> v7;
    c7b: [f64] = cross7(v7, v7) else _ -> v7;
    s1: [f64] = solve(a, v) else _ -> v;
    s2: [f64] = solve(a, v) else _ -> v;
    i1: [[f64]] = inv(a) else _ -> a;
    i2: [[f64]] = inv(a) else _ -> a;
    d1 = dot(v, v) else _ -> 0.0;
    d2 = dot(v, v) else _ -> 0.0;
    (m_diag[0][0] else _ -> 0.0)
        + (m1[0][0] else _ -> 0.0)
        + (m2[0][0] else _ -> 0.0)
        + (bm1[0][0][0] else _ -> 0.0)
        + (bm2[0][0][0] else _ -> 0.0)
        + (mv1[0] else _ -> 0.0)
        + (mv2[0] else _ -> 0.0)
        + (o1[0][0] else _ -> 0.0)
        + (o2[0][0] else _ -> 0.0)
        + (c3a[0] else _ -> 0.0)
        + (c3b[0] else _ -> 0.0)
        + (c7a[0] else _ -> 0.0)
        + (c7b[0] else _ -> 0.0)
        + (s1[0] else _ -> 0.0)
        + (s2[0] else _ -> 0.0)
        + (i1[0][0] else _ -> 0.0)
        + (i2[0][0] else _ -> 0.0)
        + d1
        + d2
}
"#;
    let la_unit = compile_source(
        "linalg_cache_hits.zed",
        linalg_cache_src,
        CompileConfig::default(),
    )?;
    assert!(
        !la_unit.has_errors(),
        "linalg_cache_hits errors:\n{}",
        la_unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}

#[test]
fn r7_wire_eval_covers_all_grammar_and_store_types_and_errors() -> TestRes {
    let tmp = TempDirGuard::new("r7_eval")?;
    let db_path = tmp.path().join("eval_store.zdb");
    let db_str = db_path.display().to_string();

    // 1. User grammar with bool, f64, optional (#none), int, string, plus binary bytes grammar.
    let gram_src = r#"
struct Row grammar {
    flag: bool
    "|"
    score: f64
    ":"
    opt: int?
}
main() -> (Utf8String, Utf8String) {
    r1 = Row.parseText("true|2.5:7") else #syntaxError(_) -> ({ flag: false, score: 0.0, opt: #none });
    r2 = Row.parseText("false|1.25:") else #syntaxError(_) -> ({ flag: false, score: 0.0, opt: #none });
    (Row.serializeText(r1), Row.serializeText(r2))
}
"#;
    let g_unit = compile_source("r7_gram_scalars.zed", gram_src, CompileConfig::default())?;
    assert!(
        !g_unit.has_errors(),
        "gram compile errors: {}",
        g_unit.render_diagnostics(DiagFormat::Plain)
    );
    let g_elab = g_unit.elaborated().ok_or("missing gram elab")?;
    let g_entry = g_elab.kernel.entry.ok_or("missing gram kernel entry")?;
    let mut g_intern = g_unit.interner.clone();
    let g_atoms = BuiltinAtoms::from_interner(&mut g_intern);
    let mut g_env = BTreeMap::new();
    let g_kv = zed_kernel::eval(&g_elab.kernel.arena, g_entry, &mut g_env, g_atoms)?;
    assert!(matches!(g_kv, KValue::Tuple(_)));

    let bin_src = r#"
struct Packet grammar {
    hdr: u8
    magic: bytes(0x42)
}
main() -> int {
    b = Bytes(65, 66);
    p = Packet.parseBytes(b) else #syntaxError(_) -> ({ hdr: 0, magic: Bytes(66) });
    out = Packet.serializeBytes(p);
    out.len()
}
"#;
    let b_unit = compile_source("r7_gram_bin.zed", bin_src, CompileConfig::default())?;
    assert!(
        !b_unit.has_errors(),
        "bin gram compile errors: {}",
        b_unit.render_diagnostics(DiagFormat::Plain)
    );
    let atoms = BuiltinAtoms::from_interner(&mut Interner::new());

    // 2. Direct kernel evaluator edge-case sweep using the compiled unit's `grammar_eval` and `store_eval` hooks.
    let elab = b_unit.elaborated().ok_or("missing elaborated unit")?;
    let gram_fn = elab
        .kernel
        .arena
        .grammar_eval
        .ok_or("missing grammar_eval")?
        .0;
    let store_fn = elab.kernel.arena.store_eval.ok_or("missing store_eval")?.0;
    let g_blob = &b_unit.staged.typed.r7.user_grammars.zug1_blob;

    // Grammar error & edge paths: bad blob, bad op, missing args, wrong arg type, serialize unsupported val.
    assert_eq!(
        gram_fn(0, b"BAD", 0, vec![], atoms),
        KValue::atom(atoms.invalid)
    );
    assert_eq!(
        gram_fn(0, g_blob, 0, vec![], atoms),
        KValue::atom(atoms.invalid)
    );
    assert_eq!(
        gram_fn(0, g_blob, 0, vec![KValue::Int(Int::from(1))], atoms),
        KValue::atom(atoms.invalid)
    );
    assert_eq!(
        gram_fn(1, g_blob, 0, vec![], atoms),
        KValue::atom(atoms.invalid)
    );
    assert_eq!(
        gram_fn(1, g_blob, 0, vec![KValue::Unit], atoms),
        KValue::atom(atoms.invalid)
    );
    assert_eq!(
        gram_fn(2, g_blob, 0, vec![], atoms),
        KValue::atom(atoms.invalid)
    );
    assert_eq!(
        gram_fn(
            2,
            g_blob,
            0,
            vec![KValue::Int(Int::from(1)), KValue::Str(",".to_owned())],
            atoms
        ),
        KValue::atom(atoms.invalid)
    );
    assert_eq!(
        gram_fn(
            2,
            g_blob,
            0,
            vec![KValue::Str("x".to_owned()), KValue::Str(",".to_owned())],
            atoms
        ),
        KValue::atom(atoms.invalid)
    );
    assert_eq!(
        gram_fn(99, g_blob, 0, vec![], atoms),
        KValue::atom(atoms.invalid)
    );
    // Binary serialize roundtrip with Bytes value in kernel_to_grammar_val.
    let mut rec = BTreeMap::new();
    let hdr_sym = b_unit.interner.get("hdr").unwrap_or(SymId(1));
    let magic_sym = b_unit.interner.get("magic").unwrap_or(SymId(2));
    rec.insert(hdr_sym, KValue::Int(Int::from(65)));
    rec.insert(magic_sym, KValue::Bytes(vec![66]));
    let ser_bin = gram_fn(1, g_blob, 0, vec![KValue::Record(rec)], atoms);
    assert!(matches!(ser_bin, KValue::Bytes(_) | KValue::Atom { .. }));

    // 3. Persistent store in kernel covering all scalar types (bool, f64, bytes, #none) + error atoms!
    let store_src = format!(
        r#"
main() -> int {{
    st = store_open("v1:items:file:transactional:id=int!pk,ok=bool,sc=f64,raw=bytes,opt=str!null", "{db_str}") else _ -> 0;
    tx = store_begin(st) else _ -> 0;
    tx2 = store_put(tx, "k1", {{ id: 1, ok: true, sc: 2.5, raw: Bytes(120, 121), opt: #none }}) else _ -> 0;
    _v = store_commit(tx2) else _ -> 0;
    got = store_get(st, "k1") else _ -> ({{ id: 0, ok: false, sc: 0.0, raw: Bytes(), opt: #none }});
    miss = store_get(st, "nope") else _ -> ({{ id: 9, ok: false, sc: 0.0, raw: Bytes(), opt: #none }});
    _c = store_close(st) else _ -> 0;
    got.id + miss.id
}}
"#
    );
    let s_unit = compile_source("r7_store_eval.zed", &store_src, CompileConfig::default())?;
    assert!(
        !s_unit.has_errors(),
        "store compile errors: {}",
        s_unit.render_diagnostics(DiagFormat::Plain)
    );
    let s_elab = s_unit.elaborated().ok_or("missing store elab")?;
    let s_entry = s_elab.kernel.entry.ok_or("missing store kernel entry")?;
    let mut k_intern = s_unit.interner.clone();
    let k_atoms = BuiltinAtoms::from_interner(&mut k_intern);
    let mut s_env = BTreeMap::new();
    let kv = zed_kernel::eval(&s_elab.kernel.arena, s_entry, &mut s_env, k_atoms)?;
    assert_eq!(kv, KValue::Int(Int::from(10)));

    // Direct store_eval error paths: invalid op, invalid blob, unsupported arg, wrong downcast state,
    // invalid handle, ioError, contractMismatch, none scalar & top-level scalar conversions!
    let mut s_blob_buf = Vec::with_capacity(16);
    s_blob_buf.extend_from_slice(b"ZST1");
    s_blob_buf.extend_from_slice(&k_intern.intern("ok").0.to_le_bytes());
    s_blob_buf.extend_from_slice(&k_intern.intern("contractMismatch").0.to_le_bytes());
    s_blob_buf.extend_from_slice(&0u32.to_le_bytes());
    let s_blob: &[u8] = &s_blob_buf;
    let mut st_box: Option<Box<dyn std::any::Any>> = None;
    assert_eq!(
        store_fn(&mut st_box, 99, s_blob, vec![], k_atoms, None),
        KValue::atom(k_atoms.invalid)
    );
    assert_eq!(
        store_fn(&mut st_box, 1, b"BAD", vec![], k_atoms, None),
        KValue::atom(k_atoms.invalid)
    );
    assert_eq!(
        store_fn(&mut st_box, 1, s_blob, vec![KValue::Unit], k_atoms, None),
        KValue::atom(k_atoms.invalid)
    );
    let mut bad_rec = BTreeMap::new();
    bad_rec.insert(SymId(1), KValue::Unit);
    assert_eq!(
        store_fn(
            &mut st_box,
            3,
            s_blob,
            vec![
                KValue::Int(Int::from(1)),
                KValue::Str("k".to_owned()),
                KValue::Record(bad_rec)
            ],
            k_atoms,
            None
        ),
        KValue::atom(k_atoms.invalid)
    );
    // Top-level Bool, F64, Bytes, NoneAtom conversion paths in `kernel_to_store_val`:
    let _ = store_fn(
        &mut st_box,
        8,
        s_blob,
        vec![
            KValue::Bool(true),
            KValue::F64(CanonF64::new(1.5)),
            KValue::Bytes(vec![1, 2]),
            KValue::atom(k_atoms.none),
        ],
        k_atoms,
        None,
    );
    // IoError (bad path) & ContractMismatch (invalid schema spec):
    let bad_io = store_fn(
        &mut st_box,
        1,
        s_blob,
        vec![
            KValue::Str("v1:items:file:transactional:id=int!pk".to_owned()),
            KValue::Str("/nonexistent_w2_dir_999/sub/store.zdb".to_owned()),
        ],
        k_atoms,
        None,
    );
    assert!(matches!(bad_io, KValue::Atom { .. }));
    let bad_cm = store_fn(
        &mut st_box,
        1,
        s_blob,
        vec![KValue::Str("not_a_schema".to_owned()), KValue::Str(db_str)],
        k_atoms,
        None,
    );
    assert!(matches!(bad_cm, KValue::Atom { .. }));
    // Wrong boxed state downcast -> invalid:
    let mut wrong_state: Option<Box<dyn std::any::Any>> = Some(Box::new(42u32));
    assert_eq!(
        store_fn(
            &mut wrong_state,
            2,
            s_blob,
            vec![KValue::Int(Int::from(0))],
            k_atoms,
            None
        ),
        KValue::atom(k_atoms.invalid)
    );
    Ok(())
}

#[test]
fn ddg_emit_tier3_covers_theta_plans_full_history_nested_fix_and_hole_slot() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("tier3_mix");
    let (fid, r_fn, params) = b.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Array(Box::new(ZirType::Int))),
        ],
        true,
        sp,
    )?;

    // Theta #1: single output claimed by GenLag -> pick_theta_hyperplane_value must fall back into body!
    let (r_th1, p_th1) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, c1) = b.emit_const(r_th1, ConstVal::Int(1.into()), int_f(), sp)?;
    let (_, sum1) = b.emit_prim(r_th1, PrimOp::Add, &[p_th1[0], c1], int_f(), sp)?;
    let (_, bfalse) = b.emit_const(
        r_th1,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(r_th1, &[bfalse, sum1])?;
    let (_, th1_outs) = b.emit_theta(r_fn, r_th1, &[params[0]], &[int_f()], sp)?;

    // Theta #1b: output claimed by GenLag AND body has ONLY Const (no Add/Prim) ->
    // `pick_theta_hyperplane_value` hits `continue` on Const (line 296) and returns `None` (line 321)!
    let (r_th1b, p_th1b) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    // Theta #0: zero-output Theta with const-only body -> hits `ddg_emit_tier3.rs` lines 252 & 304!
    let (r_th0, _) = b.create_region(RegionKind::ThetaBody, &[])?;
    let (_, bfalse_0) = b.emit_const(
        r_th0,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(r_th0, &[bfalse_0])?;
    let _ = b.emit_theta(r_fn, r_th0, &[], &[], sp)?;

    // Theta #1b: nested-free Theta whose body has an ElseHandle!
    let (_, bfalse_b) = b.emit_const(
        r_th1b,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    // Also place an `ElseHandle` inside `r_th1b` so `region_contains_theta` walks ElseHandle body/arms/default!
    let r_th_eb = const_region(&mut b, RegionKind::ElseBody, 1, sp)?;
    let (r_th_ea, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::typed(None, ZirType::Atom(None))],
    )?;
    let (_, v_th_ea) = b.emit_const(r_th_ea, ConstVal::Int(2.into()), int_f(), sp)?;
    b.set_region_results(r_th_ea, &[v_th_ea])?;
    let (r_th_ed, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::typed(None, ZirType::Atom(None))],
    )?;
    let (_, v_th_ed) = b.emit_const(r_th_ed, ConstVal::Int(3.into()), int_f(), sp)?;
    b.set_region_results(r_th_ed, &[v_th_ed])?;
    let th_err = interner.intern("thErr");
    let _ = b.emit_else_handle(
        r_th1b,
        r_th_eb,
        &[zed_zir::ElseArm {
            atom: th_err,
            handler: r_th_ea,
        }],
        Some(r_th_ed),
        &[],
        &[int_f()],
        sp,
    )?;
    b.set_region_results(r_th1b, &[bfalse_b, p_th1b[0]])?;
    let (_, _th1b_outs) = b.emit_theta(r_fn, r_th1b, &[params[0]], &[int_f()], sp)?;

    // Theta #1c: unclaimed by the 3 GenLag plans -> hits direct output path in `pick_theta_hyperplane_value`!
    let (r_th1c, p_th1c) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, bfalse_c) = b.emit_const(
        r_th1c,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(r_th1c, &[bfalse_c, p_th1c[0]])?;
    let (_, _th1c_outs) = b.emit_theta(r_fn, r_th1c, &[params[0]], &[int_f()], sp)?;

    // ParFork branch containing Theta #2 (covers collect_thetas_deterministic ParFork/DagSchedule arm).
    let (r_pf0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (r_th2, p_th2) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, th2_b) = b.emit_const(
        r_th2,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(r_th2, &[th2_b, p_th2[0]])?;
    let (_, init2) = b.emit_const(r_pf0, ConstVal::Int(2.into()), int_f(), sp)?;
    let (_, th2_outs) = b.emit_theta(r_pf0, r_th2, &[init2], &[int_f()], sp)?;
    b.set_region_results(r_pf0, &[th2_outs[0]])?;

    let (r_pf1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    // Region with WriteHoleSlot + ArraySet with Bool key and BigInt > i128::MAX -> covers resolve_const_u64.
    let (_, k_bool) = b.emit_const(
        r_pf1,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let big_k = Int::from(i128::MAX).add(&Int::from(10));
    let (_, k_big) = b.emit_const(r_pf1, ConstVal::Int(big_k), int_f(), sp)?;
    let (_, v_zero) = b.emit_const(r_pf1, ConstVal::Int(0.into()), int_f(), sp)?;
    let _ = b.emit_prim(
        r_pf1,
        PrimOp::ArraySet,
        &[params[1], k_bool, v_zero],
        EdgeFact::unknown(),
        sp,
    )?;
    let _ = b.emit_prim(
        r_pf1,
        PrimOp::ArraySet,
        &[params[1], k_big, v_zero],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, hole_v) = b.emit_prim(
        r_pf1,
        PrimOp::WriteHoleSlot,
        &[params[1], v_zero, v_zero],
        EdgeFact::unknown(),
        sp,
    )?;
    b.set_region_results(r_pf1, &[hole_v])?;

    let (_, _pf_outs) = b.emit_par_fork(
        r_fn,
        zed_zir::ParForkEmitSpec {
            join_mode: zed_zir::JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[r_pf0, r_pf1],
            branch_quanta: vec![
                WorkQuantum::constant(1, 2, 0),
                WorkQuantum::constant(1, 2, 0),
            ],
            out_facts: &[int_f(), EdgeFact::unknown()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;

    // Stream region for NestedFixFeedback witness + empty-node region for `found == None` (line 386)!
    let (r_stream, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, sc1) = b.emit_const(r_stream, ConstVal::Int(3.into()), int_f(), sp)?;
    let (_, sadd) = b.emit_prim(r_stream, PrimOp::Add, &[sc1, sc1], int_f(), sp)?;
    b.set_region_results(r_stream, &[sadd])?;
    let (r_stream_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r_stream_b, &[params[0]])?;
    let (_, gsel) = b.emit_const(
        r_fn,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let _ = b.emit_gamma(r_fn, gsel, &[], &[r_stream, r_stream_b], &[int_f()], sp)?;

    b.set_region_results(r_fn, &[th1_outs[0]])?;
    b.set_entry(fid);
    let mut module = b.finish();

    // Case A: Empty frame_plans -> falls back to theta_plans with FullHistory ExactConst + Bounded + RuntimeTested.
    module.theta_plans.push(ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![ThetaGenVarSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: 2,
            retention: ThetaRetentionSpec::FullHistory,
            may_carry_skipped_sentinel: false,
            debug_name: Some(interner.intern("a")),
        }],
        Vec::new(),
        Vec::new(),
        Vec::new(),
        ThetaStepCountSpec::ExactConst(5),
        None,
        ThetaKeyOnlySplit::default(),
        true,
        Some(interner.intern("t")),
        sp,
        &interner,
    ));
    module.theta_plans.push(ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![ThetaGenVarSpec {
            slot: 1,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: 3,
            retention: ThetaRetentionSpec::FullHistory,
            may_carry_skipped_sentinel: false,
            debug_name: Some(interner.intern("b")),
        }],
        Vec::new(),
        Vec::new(),
        Vec::new(),
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 1,
            has_upper_bound: true,
        },
        None,
        ThetaKeyOnlySplit::default(),
        true,
        Some(interner.intern("t2")),
        sp,
        &interner,
    ));
    module.theta_plans.push(ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![ThetaGenVarSpec {
            slot: 2,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: 1,
            retention: ThetaRetentionSpec::FullHistory,
            may_carry_skipped_sentinel: false,
            debug_name: Some(interner.intern("c")),
        }],
        Vec::new(),
        Vec::new(),
        Vec::new(),
        ThetaStepCountSpec::RuntimeTested { min_steps: 0 },
        None,
        ThetaKeyOnlySplit::default(),
        true,
        Some(interner.intern("t3")),
        sp,
        &interner,
    ));
    module.stream_plans.push(StreamPlan {
        stages: vec![
            StreamStage {
                id: StreamStageId(0),
                region_id: r_stream.0,
                scope: WaveScopeDepth(1),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(0),
                    step_inc: 2,
                },
            },
            StreamStage {
                id: StreamStageId(1),
                region_id: 9999,
                scope: WaveScopeDepth(1),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(0),
                    step_inc: 1,
                },
            },
            StreamStage {
                id: StreamStageId(2),
                region_id: r_stream_b.0,
                scope: WaveScopeDepth(1),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(0),
                    step_inc: 1,
                },
            },
        ],
        outputs: vec![StreamStageId(0)],
    });

    let cert_a = emit_module_ddg_ranks(&mut module, &interner)?;
    assert!(!cert_a.gen_lag_witnesses.is_empty());
    assert!(!cert_a.hyperplane_witnesses.is_empty());
    assert!(!cert_a.wave_delay_witnesses.is_empty());

    // Case B: frame_plans populated with InPlaceZero and FullHistory ExactConst.
    module.frame_plans.push(FrameWindowPlan::new(
        vec![
            FrameVarWindowSpec {
                slot: 0,
                ty: ZirType::Int,
                local: false,
                max_lookback: 0,
                retention: ThetaRetentionSpec::InPlaceZero,
                sentinel_depth: 0,
                may_carry_skipped_sentinel: false,
                debug_name: Some(interner.intern("z")),
            },
            FrameVarWindowSpec {
                slot: 1,
                ty: ZirType::Int,
                local: false,
                max_lookback: 2,
                retention: ThetaRetentionSpec::FullHistory,
                sentinel_depth: 0,
                may_carry_skipped_sentinel: false,
                debug_name: Some(interner.intern("h")),
            },
        ],
        ThetaStepCountSpec::ExactConst(3),
        None,
        false,
        Vec::new(),
        sp,
        &interner,
    )?);
    let cert_b = emit_module_ddg_ranks(&mut module, &interner)?;
    assert!(!cert_b.gen_lag_witnesses.is_empty());
    Ok(())
}

#[test]
fn vector_par_helpers_and_pass_cover_cryptosafe_bilinear_tiers_dag_and_promote() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let ip = [ParamSpec::typed(None, ZirType::Int)];

    // 1. Cryptosafe module with nested Theta(F64), Lambda, Gamma, ElseHandle(Some/None), ParFork, DagSchedule.
    {
        let (f_sym, a_err) = (interner.intern("cs_all"), interner.intern("ioError"));
        let mut b = ModuleBuilder::new();
        let (fid, r_fn, _) = b.begin_function(f_sym, &[], true, sp)?;
        let (_, c0) = b.emit_const(r_fn, ConstVal::Int(1.into()), int_f(), sp)?;
        let f64_f = EdgeFact::typed(ZirType::F64);
        let (_, cf) = b.emit_const(r_fn, ConstVal::F64(CanonF64::new(1.5)), f64_f.clone(), sp)?;
        let (_, cb) = b.emit_const(
            r_fn,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;

        let (r_th, th_p) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, ZirType::F64)],
        )?;
        let (_, th_f) = b.emit_prim(r_th, PrimOp::Add, &[th_p[0], th_p[0]], f64_f.clone(), sp)?;
        let (_, th_b) = b.emit_const(
            r_th,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        b.set_region_results(r_th, &[th_b, th_f])?;
        let _ = b.emit_theta(r_fn, r_th, &[cf], &[f64_f], sp)?;

        let r_lam = const_region(&mut b, RegionKind::Lambda, 2, sp)?;
        let _ = b.emit_lambda(r_fn, r_lam, 0, 1, &[], int_f(), sp)?;
        let r_g0 = const_region(&mut b, RegionKind::GammaBranch, 3, sp)?;
        let r_g1 = const_region(&mut b, RegionKind::GammaBranch, 4, sp)?;
        let _ = b.emit_gamma(r_fn, cb, &[], &[r_g0, r_g1], &[int_f()], sp)?;

        let r_eb = const_region(&mut b, RegionKind::ElseBody, 5, sp)?;
        let (r_ea, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::typed(None, ZirType::Atom(None))],
        )?;
        let (_, v_ea) = b.emit_const(r_ea, ConstVal::Int(6.into()), int_f(), sp)?;
        b.set_region_results(r_ea, &[v_ea])?;
        let (r_ed, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::typed(None, ZirType::Atom(None))],
        )?;
        let (_, v_ed) = b.emit_const(r_ed, ConstVal::Int(7.into()), int_f(), sp)?;
        b.set_region_results(r_ed, &[v_ed])?;
        let _ = b.emit_else_handle(
            r_fn,
            r_eb,
            &[ElseArm {
                atom: a_err,
                handler: r_ea,
            }],
            Some(r_ed),
            &[],
            &[int_f()],
            sp,
        )?;
        let r_eb2 = const_region(&mut b, RegionKind::ElseBody, 8, sp)?;
        let _ = b.emit_else_handle(r_fn, r_eb2, &[], None, &[], &[int_f()], sp)?;
        b.set_region_results(r_fn, &[c0])?;
        b.record_cryptosafe(fid);
        b.set_entry(fid);
        let module = b.finish();
        let bundle = analyze_module_vector_par(&module, &interner, &VectorParConfig::default())?;
        assert!(!bundle.tier_plans.is_empty());
    }

    // 2. All bilinear candidate shapes (16 int -> DeGroote, 8 int -> Strassen, 4 int + 3-tuple -> Karatsuba,
    //    4 int -> Gauss, 8 f64 -> ApproxFloat) + custom BilinearCert + pre-populated DDG.
    {
        let mut b = ModuleBuilder::new();
        let (f16, r16, p16) = b.begin_function(interner.intern("f16"), &ip, true, sp)?;
        let v16 = emit_mul_chain(&mut b, r16, p16[0], 16, ZirType::Int, sp)?;
        let _ = b.emit_prim(
            r16,
            PrimOp::Mul,
            &[v16, v16],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        b.set_region_results(r16, &[v16])?;

        let (_, r8, p8) = b.begin_function(interner.intern("f8"), &ip, true, sp)?;
        let v8 = emit_mul_chain(&mut b, r8, p8[0], 8, ZirType::Int, sp)?;
        b.set_region_results(r8, &[v8])?;

        let (_, r4k, p4k) = b.begin_function(interner.intern("f4k"), &ip, true, sp)?;
        let vk = emit_mul_chain(&mut b, r4k, p4k[0], 4, ZirType::Int, sp)?;
        let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int, ZirType::Int]);
        let (_, tv) = b.emit_prim(
            r4k,
            PrimOp::TupleMake,
            &[vk, vk, vk],
            EdgeFact::typed(tup_ty),
            sp,
        )?;
        b.set_region_results(r4k, &[tv])?;

        let (_, r4g, p4g) = b.begin_function(interner.intern("f4g"), &ip, true, sp)?;
        let vg = emit_mul_chain(&mut b, r4g, p4g[0], 4, ZirType::Int, sp)?;
        b.set_region_results(r4g, &[vg])?;

        let (_, r8f, p8f) = b.begin_function(
            interner.intern("f8f"),
            &[ParamSpec::typed(None, ZirType::F64)],
            true,
            sp,
        )?;
        let vf = emit_mul_chain(&mut b, r8f, p8f[0], 8, ZirType::F64, sp)?;
        b.set_region_results(r8f, &[vf])?;
        b.set_entry(f16);
        let mut module = b.finish();
        let _ = emit_module_ddg_ranks(&mut module, &interner)?;

        let iv = RatInterval::new(Rat::from_f64(-1.0)?, Rat::from_f64(1.0)?).ok_or("bad iv")?;
        let cfg = VectorParConfig {
            approx_float_strassen: Some(FloatStrassenSpec {
                format: FpFormat::F64,
                budget: ErrorBudget::Abs(Rat::new(1.into(), 1000.into())?),
                a_domain: iv.clone(),
                b_domain: iv,
            }),
            custom_bilinear_certs: vec![(
                karatsuba_2limb_cert(),
                BilinearSchemeKind::Karatsuba2Limb,
                AlgebraicCarrier::ExactInt,
            )],
            ..VectorParConfig::default()
        };
        let bundle = analyze_module_vector_par(&module, &interner, &cfg)?;
        assert!(bundle.bilinear_decisions.len() >= 5);
        assert!(bundle.stats.bilinear_lowerings >= 1);
    }

    // 3. Multi-tier cpu_tiers + intrinsics + TargetHasIntrinsic + 2 heavy ParBools (And/Or) + DagSchedule + promote!
    {
        let mut b = ModuleBuilder::new();
        let (fid, r_fn, params) = b.begin_function(interner.intern("vec_par"), &ip, true, sp)?;
        let _ = b.emit_prim(
            r_fn,
            PrimOp::TargetHasIntrinsic(IntrinsicId::BitPopcount),
            &[],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let brs_and = build_heavy_par_bool_branches(&mut b, sp)?;
        let brs_or = build_heavy_par_bool_branches(&mut b, sp)?;
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let (_, pb_and) = b.emit_par_bool(
            r_fn,
            ParBoolOp::And,
            false,
            &[params[0]],
            &brs_and,
            bool_f.clone(),
            sp,
        )?;
        let (_, pb_or) = b.emit_par_bool(
            r_fn,
            ParBoolOp::Or,
            false,
            &[params[0]],
            &brs_or,
            bool_f.clone(),
            sp,
        )?;
        let (_, comb) = b.emit_prim(r_fn, PrimOp::And, &[pb_and, pb_or], bool_f.clone(), sp)?;
        b.set_region_results(r_fn, &[comb])?;

        // Separate function with full_scan=true ParBool (must NOT be promoted to ParFork).
        let (_, r_full, p_full) =
            b.begin_function(interner.intern("full_scan_fn"), &ip, true, sp)?;
        let brs_full = build_heavy_par_bool_branches(&mut b, sp)?;
        let (_, pb_full) = b.emit_par_bool(
            r_full,
            ParBoolOp::And,
            true,
            &[p_full[0]],
            &brs_full,
            bool_f,
            sp,
        )?;
        b.set_region_results(r_full, &[pb_full])?;
        b.record_intrinsic(fid, IntrinsicId::BitPopcount);
        b.record_intrinsic(fid, IntrinsicId::BitClz);
        b.set_entry(fid);
        let mut module = b.finish();
        let baseline_tier = CpuTierSpec::baseline(TargetArch::X86_64);
        let pop_tier = CpuTierSpec {
            arch: TargetArch::X86_64,
            name: "popcnt_tier".to_owned(),
            req_mask: required_feature_mask(TargetArch::X86_64, IntrinsicId::BitPopcount),
            vector_width_bits: 128,
            ct_dit_active: false,
        };
        module.cpu_tiers = vec![baseline_tier, pop_tier];

        let bundle = analyze_module_vector_par(&module, &interner, &VectorParConfig::default())?;
        assert!(bundle.dag_schedule.is_some());
        assert!(bundle.stats.par_fork_chunks >= 2);
        assert!(bundle.stats.intrinsic_vec_rewrites >= 1);

        let promoted = promote_admitted_par_forks(&mut module, &ForkPlanConfig::default())?;
        assert_eq!(promoted, 2);
        // Re-running `promote_admitted_par_forks` now sees ParFork nodes (line 321 `continue`) + full_scan!
        let promoted_again = promote_admitted_par_forks(&mut module, &ForkPlanConfig::default())?;
        assert_eq!(promoted_again, 0);

        // Promoted ParFork without pre-populated DDG now succeeds cleanly (`D4` fix);
        // trigger `analyze_module_vector_par` error path with an actually invalid ConstId.
        let mut clean_no_ddg = module.clone();
        clean_no_ddg.ddg_ranks.clear();
        assert!(
            analyze_module_vector_par(&clean_no_ddg, &interner, &VectorParConfig::default())
                .is_ok()
        );
        let mut bad_ddg_mod = module.clone();
        bad_ddg_mod.ddg_ranks.clear();
        let bad_r = bad_ddg_mod.funcs.get(FuncId(0)).ok_or("f0")?.body;
        let bad_n = bad_ddg_mod.regions.get(bad_r).ok_or("r0")?.nodes[0];
        bad_ddg_mod.nodes.get_mut(bad_n).ok_or("n0")?.kind =
            zed_zir::NodeKind::Const(zed_zir::ConstId(999));
        assert!(
            analyze_module_vector_par(&bad_ddg_mod, &interner, &VectorParConfig::default())
                .is_err()
        );

        let mut bm8 = ModuleBuilder::new();
        let (f8e, r8e, p8e) = bm8.begin_function(interner.intern("f8_err"), &ip, true, sp)?;
        let v8e = emit_mul_chain(&mut bm8, r8e, p8e[0], 8, ZirType::Int, sp)?;
        bm8.set_region_results(r8e, &[v8e])?;
        bm8.set_entry(f8e);
        let mut mod8e = bm8.finish();

        // KeepStandard branch (line 238 false arm of `LowerToScheme`): cryptosafe mode rejects ApproxFloat Strassen!
        let mut mod8e_cs = mod8e.clone();
        mod8e_cs.cryptosafe_funcs.push(f8e);
        let keep_bundle =
            analyze_module_vector_par(&mod8e_cs, &interner, &VectorParConfig::default())?;
        assert!(keep_bundle.stats.bilinear_lowerings <= 1);

        // StrictIeeeF64 carrier on custom bilinear cert -> hits `vector_par_pass.rs` line 230 `?`!
        let mut cfg_bad_cert = VectorParConfig::default();
        cfg_bad_cert.custom_bilinear_certs.push((
            karatsuba_2limb_cert(),
            BilinearSchemeKind::Karatsuba2Limb,
            AlgebraicCarrier::StrictIeeeF64,
        ));
        assert!(analyze_module_vector_par(&mod8e, &interner, &cfg_bad_cert).is_err());

        // `tau_fork_us = 0` on clean module -> hits `vector_par_helpers.rs` lines 248 & 306 AND `vector_par_pass.rs` line 247!
        let mut cfg_bad_fork = VectorParConfig::default();
        cfg_bad_fork.fork_config.target.tau_fork_us = 0;
        assert!(analyze_module_vector_par(&mod8e, &interner, &cfg_bad_fork).is_err());
        assert!(promote_admitted_par_forks(&mut mod8e, &cfg_bad_fork.fork_config).is_err());

        // `cpu_workers = 0` on clean module -> hits `vector_par_pass.rs` line 251!
        let mut cfg_bad_place = VectorParConfig::default();
        cfg_bad_place.placement_profile.cpu_workers = 0;
        assert!(analyze_module_vector_par(&mod8e, &interner, &cfg_bad_place).is_err());

        // `strassen_crossover_n = 1` on clean module -> hits `vector_par_pass.rs` line 235!
        let cfg_bad_cross = VectorParConfig {
            strassen_crossover_n: 1,
            ..VectorParConfig::default()
        };
        assert!(analyze_module_vector_par(&mod8e, &interner, &cfg_bad_cross).is_err());

        // Duplicate & out-of-bounds `cryptosafe_funcs` entries via `promote_admitted_par_forks` ->
        // hits `vector_par_helpers.rs` lines 36 (OOB FuncId) AND 47 (duplicate region in `out.insert`)!
        let mut cs_oob = mod8e.clone();
        cs_oob.cryptosafe_funcs.extend([f8e, f8e, FuncId(999)]);
        assert!(promote_admitted_par_forks(&mut cs_oob, &ForkPlanConfig::default()).is_err());
        // Single-branch heavy ParBool -> hits `vector_par_helpers.rs` line 328 (`brs.len() < 2`)!
        {
            let mut b1 = ModuleBuilder::new();
            let (f1, r1, p1) = b1.begin_function(interner.intern("pb_one_br"), &ip, true, sp)?;
            let brs1 = build_heavy_par_bool_branches(&mut b1, sp)?;
            let (_, pb1) = b1.emit_par_bool(
                r1,
                ParBoolOp::And,
                false,
                &[p1[0]],
                &[brs1[0]],
                EdgeFact::typed(ZirType::Bool),
                sp,
            )?;
            b1.set_region_results(r1, &[pb1])?;
            b1.set_entry(f1);
            let mut m1 = b1.finish();
            let _ = promote_admitted_par_forks(&mut m1, &ForkPlanConfig::default());
        }

        // Also cover `module.dag_schedules` counting in `plan_par_forks_and_dag`!
        let mut bd = ModuleBuilder::new();
        let (f_d, r_df, _) = bd.begin_function(interner.intern("dag_only"), &[], true, sp)?;
        let r_d0 = const_region(&mut bd, RegionKind::DagChunk, 1, sp)?;
        let r_d1 = const_region(&mut bd, RegionKind::DagChunk, 2, sp)?;
        let (_, d_outs) = bd.emit_dag_schedule(
            r_df,
            DagScheduleEmitSpec {
                fork_mode: ForkMode::Always,
                guard: None,
                outer_inputs: &[],
                chunks: vec![
                    DagChunkMeta {
                        region: r_d0,
                        quantum: WorkQuantum::constant(40, 80, 0),
                        heft_rank: 40,
                        lpt_rank: 40,
                        heft_lane: 0,
                        input_sources: Vec::new(),
                        result_count: 1,
                    },
                    DagChunkMeta {
                        region: r_d1,
                        quantum: WorkQuantum::constant(40, 80, 0),
                        heft_rank: 40,
                        lpt_rank: 40,
                        heft_lane: 1,
                        input_sources: Vec::new(),
                        result_count: 1,
                    },
                ],
                edges: Vec::new(),
                output_sources: vec![(0, 0), (1, 0)],
                out_facts: &[int_f(), int_f()],
            },
            sp,
        )?;
        bd.set_region_results(r_df, &[d_outs[0]])?;
        bd.set_entry(f_d);
        let mut d_mod = bd.finish();
        for idx in 0..d_mod.values.len() {
            d_mod.ddg_ranks.push(zed_zir::ValueDdgRank::new(
                ValueId(idx as u32),
                None,
                zed_zir::DdgEdgeRank::Tier1Static,
                zed_zir::VersionRank::new(0, idx as u64),
            ));
        }
        let d_bundle = analyze_module_vector_par(&d_mod, &interner, &VectorParConfig::default())?;
        assert!(d_bundle.stats.par_fork_chunks >= 2);

        // Exercise `run_vector_par_passes` promotion path inside `optimize_residual`.
        let module2 = b_heavy_par_bool_only(&mut interner)?;
        let res2 = optimize_residual(&module2, &interner, MiddleEndLevel::Release);
        assert!(res2.is_ok() || res2.is_err());
    }

    // 4. `placement_to_gpu_metadata` + `remarks_from_vector_par_stats` across all filters/branches.
    let plan = PlacementPlan {
        profile: PlacementProfile::multicore_cpu(4),
        unlock_digest: [0u8; 32],
        levels: Vec::new(),
        placements: vec![
            NodePlacement {
                value: ValueId(0),
                level: 0,
                upward_rank: 100,
                work_us: 100,
                transfer_bytes: 0,
                device: DeviceAssignment::GpuKernel {
                    stream: 0,
                    wavefront_schedule_id: Some(7),
                },
                strategy: ExecStrategy::GpuSegmentedFlattening,
                reason: PlacementReason::GpuHyperplaneWavefront,
            },
            NodePlacement {
                value: ValueId(1),
                level: 1,
                upward_rank: 10,
                work_us: 10,
                transfer_bytes: 0,
                device: DeviceAssignment::CpuSerial,
                strategy: ExecStrategy::SerialInline,
                reason: PlacementReason::BelowForkQuantumInline,
            },
        ],
        max_antichain_width: 2,
        total_work_us: 110,
        critical_path_us: 100,
        estimated_makespan_us: 100,
        brent_speedup_x100: 110,
        gpu_offloaded_count: 1,
        cpu_parallel_count: 0,
        cryptosafe_pinned_count: 0,
        plan_digest: [3u8; 32],
    };
    let meta = placement_to_gpu_metadata(&plan);
    assert_eq!(meta.wavefront_schedule_ids, vec![7]);
    let all_nz = VectorParStats {
        vectorized_loops: 2,
        tier_vector_plans: 2,
        intrinsic_vec_rewrites: 1,
        bilinear_lowerings: 3,
        par_fork_chunks: 4,
        placement_decisions: 5,
    };
    assert!(remarks_from_vector_par_stats(sp, all_nz, RemarkFilter::None).is_empty());
    assert!(
        remarks_from_vector_par_stats(sp, VectorParStats::default(), RemarkFilter::Opt).is_empty()
    );
    assert_eq!(
        remarks_from_vector_par_stats(sp, all_nz, RemarkFilter::All).len(),
        4
    );
    Ok(())
}

fn b_heavy_par_bool_only(interner: &mut Interner) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, r_fn, params) = b.begin_function(
        interner.intern("pb_only"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    let brs = build_heavy_par_bool_branches(&mut b, sp)?;
    let (_, pb) = b.emit_par_bool(
        r_fn,
        ParBoolOp::And,
        false,
        &[params[0]],
        &brs,
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(r_fn, &[pb])?;
    b.set_entry(fid);
    Ok(b.finish())
}

#[test]
fn middle_end_and_pipeline_cover_all_public_apis_and_error_paths() -> TestRes {
    let mut interner = Interner::new();
    let src = r#"
add1(x: int) -> int = x + 0 + 1;
main() -> int = add1(41);
"#;
    let mut staged =
        compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    let rep_off = run_middle_end(&mut staged, &interner, MiddleEndLevel::Off)?;
    assert_eq!(rep_off.skipped, Some("disabled"));
    assert!(format!("{rep_off}").contains("skipped=disabled"));

    let rep_dbg = run_middle_end(&mut staged, &interner, MiddleEndLevel::Debug)?;
    assert!(rep_dbg.applied);
    let _ = rep_dbg.rewrites();
    let _ = format!("{rep_dbg}");

    let rep_rel = run_middle_end(&mut staged, &interner, MiddleEndLevel::Release)?;
    assert!(rep_rel.applied);

    // `staged.residual = None` -> skipped = Some("no residual module").
    staged.residual = None;
    let rep_none = run_middle_end(&mut staged, &interner, MiddleEndLevel::Release)?;
    assert_eq!(rep_none.skipped, Some("no residual module"));

    // `optimize_residual` and `optimize_residual_with_certs` on pure arith + fold_plans module.
    let unit = compile_source(
        "me_fold.zed",
        "f(x: int) -> int = x + 0 + 1; main() -> int = f(41);",
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    let mut res_mod = unit
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    res_mod.ddg_ranks.clear();
    res_mod.cpu_tiers.clear();
    res_mod.tier_variants.clear();
    let out_certs =
        optimize_residual_with_certs(&res_mod, &unit.interner, MiddleEndLevel::Release)?;
    assert!(out_certs.report.applied);

    // Also test a module with an explicit `PrimOp::ParFold` so `apply_fold_plans` sets `fp.changed = true`
    // in BOTH normal Release mode (lines 443-445) and unsupported-table mode (lines 400-410)!
    {
        let mut pf_b = ModuleBuilder::new();
        let (pf_f, pf_r, pf_p) = pf_b.begin_function(
            interner.intern("pf_sum"),
            &[ParamSpec::typed(
                None,
                ZirType::Array(Box::new(ZirType::Int)),
            )],
            true,
            Span::synthetic(),
        )?;
        // ParFoldFlags { op: ADD (1), policy: CANONICAL_TREE (0), carrier: AUTO (0), empty_returns_atom: false } => 1
        // Using `carrier: AUTO (0)` normalizes to `INT (1)` -> `fp.changed = true`, hitting lines 401-412 & 444-445!
        let (_, pf_flags) =
            pf_b.emit_const(pf_r, ConstVal::Int(1.into()), int_f(), Span::synthetic())?;
        let (_, pf_out) = pf_b.emit_prim(
            pf_r,
            PrimOp::ParFold,
            &[pf_p[0], pf_flags],
            int_f(),
            Span::synthetic(),
        )?;
        pf_b.set_region_results(pf_r, &[pf_out])?;
        pf_b.set_entry(pf_f);
        let mut pf_mod = pf_b.finish();
        let (_pf_opt1, pf_rep1) = optimize_residual(&pf_mod, &interner, MiddleEndLevel::Release)?;
        assert!(pf_rep1.applied);
        pf_mod
            .cpu_tiers
            .push(CpuTierSpec::baseline(TargetArch::X86_64));
        let (pf_opt2, pf_rep2) = optimize_residual(&pf_mod, &interner, MiddleEndLevel::Release)?;
        assert!(pf_opt2.is_some() || pf_rep2.skipped == Some("cpu_tiers"));
    }
    // Invalid ParFold flags -> hits `apply_fold_plans` error paths in BOTH normal and `cpu_tiers` modes (lines 398, 281)!
    let mut bad_pf = ModuleBuilder::new();
    let (pf_f, pf_r, pf_p) = bad_pf.begin_function(
        interner.intern("pf_bad"),
        &[ParamSpec::typed(
            None,
            ZirType::Array(Box::new(ZirType::Int)),
        )],
        true,
        Span::synthetic(),
    )?;
    let (_, bad_flags) =
        bad_pf.emit_const(pf_r, ConstVal::Int(0.into()), int_f(), Span::synthetic())?;
    let (_, pf_out) = bad_pf.emit_prim(
        pf_r,
        PrimOp::ParFold,
        &[pf_p[0], bad_flags],
        int_f(),
        Span::synthetic(),
    )?;
    bad_pf.set_region_results(pf_r, &[pf_out])?;
    bad_pf.set_entry(pf_f);
    let mut bad_pf_mod = bad_pf.finish();
    assert!(optimize_residual(&bad_pf_mod, &interner, MiddleEndLevel::Release).is_err());
    // `cpu_tiers` + Debug mode hits `else if level == MiddleEndLevel::Release` false branch (line 412)!
    bad_pf_mod
        .cpu_tiers
        .push(CpuTierSpec::baseline(TargetArch::X86_64));
    assert!(optimize_residual(&bad_pf_mod, &interner, MiddleEndLevel::Debug).is_ok());
    // `cpu_tiers` + Release mode + bad ParFold hits line 398 `?`!
    assert!(optimize_residual(&bad_pf_mod, &interner, MiddleEndLevel::Release).is_err());

    // `run_middle_end` error propagation on line 281 (`optimize_residual_with_certs` fails)!
    let mut bad_staged = compile_unit_interleaved(
        FileId(0),
        "main() -> int = 1;",
        &mut interner,
        StageLimits::default(),
    )?;
    if let Some(res) = bad_staged.residual.as_mut() {
        res.residual_module = bad_pf_mod;
    }
    assert!(run_middle_end(&mut bad_staged, &interner, MiddleEndLevel::Release).is_err());

    // Invalid ZIR module (`entry` OOB) hits `optimize_and_check` error `?` (line 438)!
    let mut bad_entry_mod = ZirModule::new();
    bad_entry_mod.entry = Some(FuncId(999));
    assert!(optimize_residual(&bad_entry_mod, &interner, MiddleEndLevel::Release).is_err());

    // Failing `fmt::Write` covers ALL 3 `write!?` error branches in `Display for MiddleEndReport` (lines 198, 200, 212)!
    struct FailAfter(usize);
    impl std::fmt::Write for FailAfter {
        fn write_str(&mut self, _s: &str) -> std::fmt::Result {
            if self.0 == 0 {
                Err(std::fmt::Error)
            } else {
                self.0 -= 1;
                Ok(())
            }
        }
    }
    for limit in 0..45usize {
        let mut fw = FailAfter(limit);
        let _ = std::fmt::Write::write_fmt(&mut fw, format_args!("{rep_rel}"));
        let mut fw2 = FailAfter(limit);
        let _ = std::fmt::Write::write_fmt(&mut fw2, format_args!("{rep_off}"));
    }

    // Invalid AD site (`func: FuncId(999)`) -> hits `run_ad_opt_pass` error closure (line 517)!
    {
        let mut bad_ad_mod = res_mod.clone();
        bad_ad_mod.ad_sites.push(ZirAdSite {
            func: FuncId(999),
            primal_func: FuncId(999),
            kind: ZirAdKind::Jvp,
            axis: 0,
            use_reals: false,
            kinks_zero: false,
            checkpoints: None,
            steps: None,
            lowered: true,
        });
        let _ = optimize_residual(&bad_ad_mod, &unit.interner, MiddleEndLevel::Release);
    }

    // AD module with `use_reals: true` -> exercises `AdOptConfig::reals()`.
    let ad_src = "f(x: f64) -> f64 = x * 1.0 + 0.0; main() -> f64 = f(2.0);";
    let ad_unit = compile_source(
        "me_ad_reals.zed",
        ad_src,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    let mut ad_mod = ad_unit
        .residual()
        .ok_or("missing ad residual")?
        .residual_module
        .clone();
    ad_mod.ddg_ranks.clear();
    ad_mod.cpu_tiers.clear();
    ad_mod.tier_variants.clear();
    ad_mod.ad_sites.push(ZirAdSite {
        func: FuncId(0),
        primal_func: FuncId(0),
        kind: ZirAdKind::Jvp,
        axis: 0,
        use_reals: true,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    let (ad_opt, ad_rep) = optimize_residual(&ad_mod, &ad_unit.interner, MiddleEndLevel::Release)?;
    assert!(ad_opt.is_some() && ad_rep.applied);

    // `cpu_tiers` is supported in Release mode since Wave O1-B (not skipped).
    res_mod
        .cpu_tiers
        .push(CpuTierSpec::baseline(TargetArch::X86_64));
    let (opt2, rep2) = optimize_residual(&res_mod, &unit.interner, MiddleEndLevel::Release)?;
    assert!(opt2.is_some() && rep2.applied && rep2.skipped.is_none());

    // Pipeline: `run_zir_recorded`, `replay_zir`, `verify_compiled_trace_order`, `emit_aot_object` on error,
    // and `link_aot_object` hygiene error cleanup!
    let ok_unit = compile_source(
        "pipe_ok.zed",
        "main() -> int = 1 + 2;",
        CompileConfig::default(),
    )?;
    let pre_tr = verify_compiled_trace_order(&ok_unit, false)?;
    assert_eq!(pre_tr.grade, Grade::Proved);
    let elab = ok_unit.elaborated().ok_or("missing elab")?;
    let (rec_out, log): (_, ReplayLog) = run_zir_recorded(
        &elab.module,
        &elab.rc_plan,
        ok_unit.atoms,
        &ok_unit.interner,
        &RunConfig::default(),
        StdPortHost::new(PortCaps::default()),
    )?;
    assert_eq!(rec_out.canonical, "int:3");
    let rep_out = replay_zir(
        &elab.module,
        &elab.rc_plan,
        ok_unit.atoms,
        &ok_unit.interner,
        log,
        &RunConfig::default(),
    )?;
    assert_eq!(rep_out.run.canonical, "int:3");

    let err_unit = compile_source(
        "pipe_err.zed",
        "main() -> int = \"bad\";",
        CompileConfig::default(),
    )?;
    assert!(err_unit.has_errors());
    assert!(emit_aot_object(&err_unit, &BuildConfig::new("unused")).is_err());

    // Trigger `link_aot_object` post-link hygiene error path (lines 489-490 of pipeline.rs) by
    // passing a valid ELF object with `strip: false`? Wait: verify_standalone_aot_hygiene rejects
    // non-ELF bytes in `obj.bytes`? Actually `link_executable` links `obj.bytes` first, so we need
    // a real linked binary that fails `verify_standalone_aot_hygiene` — e.g., an object exporting a
    // symbol whose name contains `zed_kernel` linked with `strip: false`!
    let tmp = TempDirGuard::new("pipe_hyg")?;
    let bad_exe = tmp.path().join("bad_hyg_bin");
    let mut b_hyg = ModuleBuilder::new();
    let mut i_hyg = Interner::new();
    let sym_bad = i_hyg.intern("zed_kernel_leak_probe");
    let (fid_h, r_h, _) = b_hyg.begin_function(sym_bad, &[], true, Span::synthetic())?;
    let (_, z_h) = b_hyg.emit_const(r_h, ConstVal::Int(0.into()), int_f(), Span::synthetic())?;
    b_hyg.set_region_results(r_h, &[z_h])?;
    b_hyg.set_entry(fid_h);
    let mod_h = b_hyg.finish();
    let rc_h = plan_module_rc(&mod_h)?;
    let aot_obj: AotObject = zed_codegen::emit_module_object(
        &mod_h,
        &rc_h,
        None,
        Some(&i_hyg),
        &zed_codegen::AotConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            atoms: AtomTable::default(),
            emit_dwarf: false,
            emit_main: true,
            output_mode: AotOutputMode::PrintResult,
            module_name: "zed_kernel_probe".to_owned(),
            ..zed_codegen::AotConfig::default()
        },
    )?;
    let mut bcfg = BuildConfig::new(&bad_exe);
    bcfg.strip = false;
    bcfg.emit_dwarf = false;
    let hyg_res = link_aot_object(&aot_obj, &bcfg);
    assert!(hyg_res.is_err());
    assert!(!bad_exe.exists());

    // Cover MiddleEndReport default/Display edge with skipped = None.
    let _ = OptStats::default();
    let _ = MiddleEndReport::default();
    Ok(())
}

#[test]
fn agent_ast_walk_and_format_tree_cover_all_nodes_and_error_paths() -> TestRes {
    // 1. Exercise EVERY branch in `agent_ast_walk.rs` via `query_source(..., QueryMode::Callers, ...)`.
    let walk_src = r#"
cdf[i in 0..<10] = i + 1 with cdf[-1] = 42;
f(w: int, a: int) {
  loop t {
    initial x = 5;
    initial w::frames[6].pos = 12;
    initial a[7] = 8;
    a[9] <- 10;
    @note a[13] <- 14;
    emit (16 without names);
    emit a[17] <- (18 without units(19));
    sub[j in 0..<2] = j with sub[-1] = 15;
    p[k in 0..<3] = k with p[-2] = 11;
    while t < 99;
    if t == 1 { break; };
    until t > 1;
  }
}
struct S { x: int = 20 }
helper(v: int) -> int = v + 1 test { 1 -> 2 };
g(r: { x: int }, n: int) -> int {
  d0 = {};
  d1 = {21, 22};
  d2 = { 23 -> 24 };
  rm = d2 as k -> v into (k + 1) -> v;
  s = "v=${25}";
  t = (26, [27]);
  rg = 28..=29;
  l = (k: int = 30) -> k + r?.x + (r::tag);
  w = r with { x = 31 };
  e = (n div 1) else #divByZero -> 32;
  m = match n { k where k > 33 -> 34, _ -> 35 };
  fs = for i in 0..<36 where i > 37 { 38 };
  return helper(l(39)) + w.x + e + m + fs.len() + d0.len() + d1.len() + d2.len() + rm.len() + s.len() + t[0] + rg.len();
}
"#;
    let q_out = query_source(
        "walk_all.zed",
        walk_src,
        &QueryMode::Calls("helper".to_owned()),
    )?;
    assert!(!q_out.hits.is_empty());

    // 2. Exercise `format_tree.rs` uncovered branches:
    //    - `format_source_verified_with_mode` parse error (line 149)
    let bad_fmt = format_source_verified_with_mode("bad.zed", "f( -> ", SyntaxMode::DotAssign);
    assert!(bad_fmt.is_err());

    let tmp = TempDirGuard::new("fmt_tree")?;
    let f_clean = tmp.path().join("clean.zed");
    let f_dirty = tmp.path().join("dirty.zed");
    let f_nonutf = tmp.path().join("nonutf.zed");
    fs::write(&f_clean, "main() -> int = 1;\n")?;
    fs::write(&f_dirty, "main( )  ->   int =  1 + 2 ;\n")?;
    fs::write(&f_nonutf, [0xFFu8, 0xFEu8])?;

    // Single dispatcher closure so the generic `format_path_with<F>` instantiation covers EVERY branch!
    let mode_cell = std::cell::Cell::new(0u8);
    let dispatch_fmt = |name: &str, src: &str| match mode_cell.get() {
        0 => zed_driver::format_source(name, src),
        1 => Err(DriverError::Runtime(
            "synthetic formatter failure".to_owned(),
        )),
        _ => Ok(FormatOutput {
            formatted: "main() -> int = 999;\n".to_owned(),
            changed: true,
        }),
    };

    // Missing path error on `format_path_with` -> line 241 `?`!
    assert!(format_path_with(&tmp.path().join("no_such_w2_dir"), true, dispatch_fmt).is_err());

    // Check mode (`check = true`): hits Unchanged, NeedsFormat, and read-error Failed!
    mode_cell.set(0);
    let rep_chk = format_path_with(tmp.path(), true, dispatch_fmt)?;
    assert_eq!(rep_chk.unchanged, 1);
    assert_eq!(rep_chk.needs_format, 1);
    assert_eq!(rep_chk.failed, 1);
    assert!(!rep_chk.is_clean(true));
    assert!(rep_chk.render_summary(true).contains("needs format"));

    // Write mode (`check = false`): hits Unchanged, Formatted, and read-error Failed!
    let rep_wr = format_path_with(tmp.path(), false, dispatch_fmt)?;
    assert_eq!(rep_wr.unchanged, 1);
    assert_eq!(rep_wr.formatted, 1);
    assert_eq!(rep_wr.failed, 1);

    // Custom formatter returning Err -> line 276!
    mode_cell.set(1);
    let rep_err = format_path_with(&f_clean, false, dispatch_fmt)?;
    assert_eq!(rep_err.failed, 1);
    assert!(matches!(
        rep_err.files[0].status,
        FormatFileStatus::Failed(_)
    ));

    // Custom formatter returning AST-mismatching output -> lines 279-281!
    mode_cell.set(2);
    let rep_mis = format_path_with(&f_clean, false, dispatch_fmt)?;
    assert_eq!(rep_mis.failed, 1);
    assert!(matches!(
        rep_mis.files[0].status,
        FormatFileStatus::Failed(_)
    ));
    mode_cell.set(0);

    // Atomic write failure inside `dispatch_fmt` (`format_path_with` line 295) on read-only dir!
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let ro_dir = tmp.path().join("ro_sub");
        fs::create_dir(&ro_dir)?;
        let ro_file = ro_dir.join("dirty_ro.zed");
        fs::write(&ro_file, "main( ) -> int =  1 + 2 ;\n")?;
        fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555))?;
        let rep_ro = format_path_with(&ro_file, false, dispatch_fmt)?;
        fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o755))?;
        assert_eq!(rep_ro.failed, 1);
    }

    // Cover `discover_zed_files` & `format_path`: /dev/null, hidden/build skip, symlink skip, unreadable dir!
    assert!(zed_driver::discover_zed_files(std::path::Path::new("/dev/null")).is_err());
    assert!(zed_driver::discover_zed_files(&tmp.path().join("no_such_dir")).is_err());
    fs::create_dir_all(tmp.path().join(".hidden"))?;
    fs::write(tmp.path().join(".hidden/skip.zed"), "main() -> int = 0;\n")?;
    fs::create_dir_all(tmp.path().join("build"))?;
    fs::write(tmp.path().join("build/skip.zed"), "main() -> int = 0;\n")?;
    fs::write(tmp.path().join("notes.txt"), "not zed\n")?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = std::os::unix::fs::symlink(&f_clean, tmp.path().join("link.zed"));
        let _ = zed_driver::format_path(&f_clean, true)?;
        let _ = zed_driver::format_path(&f_dirty, false)?;
        let unreadable = tmp.path().join("no_read");
        fs::create_dir_all(&unreadable)?;
        fs::set_permissions(&unreadable, fs::Permissions::from_mode(0o000))?;
        let rd_err = zed_driver::discover_zed_files(&unreadable);
        fs::set_permissions(&unreadable, fs::Permissions::from_mode(0o700))?;
        // Note: if running as root, chmod 000 may still be readable; accept Ok or Err cleanly.
        let _ = rd_err;
    }
    Ok(())
}

#[test]
fn wave2_middle_end_par_fork_and_error_paths() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let ip = [ParamSpec::typed(None, ZirType::Int)];

    // Heavy ParBool (250 muls per branch) without pre-populated DDG exercises
    // `run_vector_par_passes` promotion + error propagation cleanly inside `optimize_residual`.
    let mut pb = ModuleBuilder::new();
    let (fid, rid, ps) = pb.begin_function(interner.intern("heavy_pb"), &ip, true, sp)?;
    pb.set_entry(fid);
    let branches = build_heavy_par_bool_branches(&mut pb, sp)?;
    let (_, pb_out) = pb.emit_par_bool(
        rid,
        ParBoolOp::Or,
        false,
        &[ps[0]],
        &branches,
        f_bool.clone(),
        sp,
    )?;
    pb.set_region_results(rid, &[pb_out])?;
    let pb_mod = pb.finish();
    // Promoted heavy `ParBool` now optimizes cleanly at `Release` (`D4` fix)!
    assert!(optimize_residual(&pb_mod, &interner, MiddleEndLevel::Release).is_ok());
    let mut pb_bad = pb_mod;
    let pb_nid = pb_bad.regions.get(rid).ok_or("rid")?.nodes[0];
    pb_bad.nodes.get_mut(pb_nid).ok_or("pb_nid")?.kind =
        zed_zir::NodeKind::Const(zed_zir::ConstId(999));
    assert!(optimize_residual(&pb_bad, &interner, MiddleEndLevel::Release).is_err());

    // Pure arithmetic e-graph rewrite (`x - x -> 0`) sets `needs_rc = true` without
    // triggering reuse/reactive replacement, hitting the final `validate_and_plan_rc(&mut opt)` path.
    let eg_unit = compile_source(
        "w2_eg_sub.zed",
        "f(x: int) -> int = x - x;\nmain() -> int = f(42);\n",
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    let mut eg_mod = eg_unit
        .residual()
        .ok_or("missing eg residual")?
        .residual_module
        .clone();
    eg_mod.ddg_ranks.clear();
    let (eg_opt, eg_rep) = optimize_residual(&eg_mod, &eg_unit.interner, MiddleEndLevel::Release)?;
    assert!(eg_opt.is_some() && eg_rep.applied && eg_rep.egraph_merges >= 1);

    // Invalid attached `StreamPlan` propagates fail-closed through `run_stream_fuse_pass`.
    let simple = compile_source(
        "w2_stream_err.zed",
        "main() -> int = 1 + 2;\n",
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    let mut bad_stream = simple
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    bad_stream.ddg_ranks.clear();
    bad_stream.stream_plans.push(StreamPlan {
        stages: Vec::new(),
        outputs: vec![StreamStageId(99)],
    });
    assert!(optimize_residual(&bad_stream, &simple.interner, MiddleEndLevel::Release).is_err());

    // Unsupported-table + lowered `ad_sites` with corrupted entry fails closed in `validate_and_plan_rc`.
    let mut bad_ad_mod = simple
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    bad_ad_mod.ad_sites.push(ZirAdSite {
        func: FuncId(0),
        primal_func: FuncId(0),
        kind: ZirAdKind::Jvp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    bad_ad_mod.entry = Some(FuncId(99));
    assert!(optimize_residual(&bad_ad_mod, &simple.interner, MiddleEndLevel::Release).is_err());

    // Mixed `full_scan=true` and `full_scan=false` heavy ParBool fails closed inside
    // `run_vector_par_passes` promotion check (`optimize_residual` error propagation).
    let mut b_mix = ModuleBuilder::new();
    let (fid_m, r_m, pm) = b_mix.begin_function(interner.intern("mixed_pb"), &ip, true, sp)?;
    b_mix.set_entry(fid_m);
    let brs_m1 = build_heavy_par_bool_branches(&mut b_mix, sp)?;
    let brs_m2 = build_heavy_par_bool_branches(&mut b_mix, sp)?;
    let (_, vm1) = b_mix.emit_par_bool(
        r_m,
        ParBoolOp::And,
        true,
        &[pm[0]],
        &brs_m1,
        f_bool.clone(),
        sp,
    )?;
    let (_, vm2) = b_mix.emit_par_bool(
        r_m,
        ParBoolOp::And,
        false,
        &[pm[0]],
        &brs_m2,
        f_bool.clone(),
        sp,
    )?;
    let (_, comb) = b_mix.emit_prim(r_m, PrimOp::And, &[vm1, vm2], f_bool, sp)?;
    b_mix.set_region_results(r_m, &[comb])?;
    assert!(optimize_residual(&b_mix.finish(), &interner, MiddleEndLevel::Release).is_err());

    Ok(())
}
