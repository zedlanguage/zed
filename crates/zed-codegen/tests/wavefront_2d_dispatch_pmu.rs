//! End-to-end 2D wavefront real dispatch, boundary unswitching, 4-way differential parity,
//! degenerate-grid & `@cryptosafe` isolation, and Core-0 Hardware-PMU `1x -> 8x` scaling suite.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::{env, fs};

use object::{Object, ObjectSymbol};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::proof_opts::analyze_module_opts;
use zed_codegen::wavefront_tiled::{
    WavefrontDispatchPolicy, WavefrontElemKind as ElemKind, WavefrontTiled2DPlan,
    compile_wavefront_tiled_2d_jit_ex as compile_wf, dump_wavefront_tiled_2d_clif_ex as dump_clif,
    exec_wavefront_tiled_edit_jit as exec_u8, exec_wavefront_tiled_flat_i64_jit as exec_i64,
    extract_wavefront_2d_families as extract_fams, unswitch_wavefront_2d_interior_body as unswitch,
};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, BodyBinOp, BodyInst, JitConfig, JitModule, LinkConfig,
    LoopBodyKind, LoopBodyProgram, OptLevel, compute_loop_body_digest, emit_module_object,
    eval_wavefront_2d_body_ref, find_disallowed_symbols, link_executable,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{MainLimits, PortCaps, RtContext, plan_wavefront_hyperplane};
use zed_span::{SourceMap, Span};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ValueDdgRank,
    VersionRank, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const MAX_AOT_ELF_BYTES: u64 = 1_048_576;
const STACK_LIMIT: u32 = 4_096;
const DISALLOWED_SYMS: &[&str] = &["zed_check", "zed_opt", "cranelift", "zed_wf_auto_"];
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const WF_DP_LIB: &str = "\
local type Sym = int[0..=3]; local type U31 = int[0..=2147483647];
local gen_seq(len: int[0..=100000], seed: U31) = loop i {
  initial .syms: [Sym] = []; initial .state: U31 = seed; while i < len;
  s = bitAnd(state * 1103515245 + 12345, 2147483647); state' = s; syms' = syms.push(bitAnd(shr(s, 16), 3));
};
lev_2d(a: [Sym], b: [Sym], m: int[0..=100000], n: int[0..=100000]) -> int {
  d[i in 1..=m][j in 1..=n] = min(min(d[i - 1][j] + 1, d[i][j - 1] + 1),
    d[i - 1][j - 1] + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then 0 else 1))
    with d[0][j in 0..=n] = j, d[i in 1..=m][0] = i; d[m][n] else #notFound -> 0
}
lcs_2d(a: [Sym], b: [Sym], m: int[0..=100000], n: int[0..=100000]) -> int {
  d[i in 1..=m][j in 1..=n] = if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0)
  then d[i - 1][j - 1] + 1 else max(d[i - 1][j], d[i][j - 1])
    with d[0][j in 0..=n] = 0, d[i in 1..=m][0] = 0; d[m][n] else #notFound -> 0
}";

const WF_CRYPTOSAFE_SRC: &str = "\
@cryptosafe
local secret_lev(a: [int], b: [int], m: int[0..=1000], n: int[0..=1000]) -> int {
  d[i in 1..=m][j in 1..=n] = min(min(d[i - 1][j] + 1, d[i][j - 1] + 1),
    d[i - 1][j - 1] + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then 0 else 1))
    with d[0][j in 0..=n] = j, d[i in 1..=m][0] = i; d[m][n] else #notFound -> 0
}
main() -> int { secret_lev([1, 2, 3, 4, 5], [1, 3, 3, 5, 6], 5, 5) }";

fn gen_u8(len: usize, mul: usize, add: usize) -> Vec<u8> {
    (0..len).map(|i| ((i * mul + add) % 13) as u8).collect()
}

fn aot_cfg(name: &str, atoms: AtomTable) -> AotConfig {
    AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: true,
        stack_limit: STACK_LIMIT,
        port_caps: PortCaps::default(),
        main_limits: MainLimits::unbounded(),
        output_mode: AotOutputMode::PrintResult,
        comp_dir: "/workspace".to_owned(),
        module_name: name.to_owned(),
        target: zed_codegen::strategy::TargetSpec::default(),
    }
}

fn elab_src(
    tag: &str,
    src: &str,
) -> Result<(SourceMap, Interner, zed_check::ElaboratedUnit), Box<dyn Error>> {
    let mut sources = SourceMap::new();
    let fid = sources.add_file(format!("{tag}.zed"), src.to_owned())?;
    let mut interner = Interner::new();
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    if !p.errors.is_empty() || r.has_errors() || t.has_errors() {
        return Err(format!("{tag}: check failed").into());
    }
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    Ok((sources, interner, elab))
}

fn build_boundary_guarded_wf_body() -> LoopBodyProgram {
    use BodyBinOp::{Add, Le, Lt, Ne, Or};
    use BodyInst::{Bin, ConstInt, Param, Select};
    let s = |cond, then_val, else_val| Select {
        cond,
        then_val,
        else_val,
    };
    let mut insts: Vec<BodyInst> = (0..7).map(Param).collect();
    insts.push(ConstInt(1));
    let bins = [
        (Le, 5, 7),
        (Le, 6, 7),
        (Or, 8, 9),
        (Ne, 0, 1),
        (Add, 4, 11),
        (Lt, 2, 3),
    ];
    insts.extend(bins.into_iter().map(|(op, a, b)| Bin(op, a, b)));
    insts.extend([
        s(13, 2, 3),
        Bin(Add, 14, 7),
        Bin(Lt, 12, 15),
        s(16, 12, 15),
        ConstInt(2),
        Bin(Add, 17, 18),
        s(10, 19, 17),
    ]);
    let digest = compute_loop_body_digest(
        LoopBodyKind::Wavefront2D,
        7,
        &insts,
        20,
        false,
        Digest::ZERO,
    );
    LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count: 7,
        insts,
        result_slot: 20,
        has_guard_fail: false,
        module_alpha_digest: Digest::ZERO,
        digest,
    }
}

fn make_o20_plan(sym: &str, body: LoopBodyProgram) -> Result<WavefrontTiled2DPlan, Box<dyn Error>> {
    let schedule = plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]])?;
    Ok(WavefrontTiled2DPlan {
        symbol: sym.to_owned(),
        schedule,
        body: Some(body),
        policy: WavefrontDispatchPolicy::default(),
        static_dims: None,
    })
}

fn obj_syms(bytes: &[u8]) -> Result<Vec<String>, Box<dyn Error>> {
    let f = object::File::parse(bytes)?;
    Ok(f.symbols()
        .filter_map(|s| s.name().ok().filter(|n| !n.is_empty()).map(str::to_owned))
        .collect())
}

fn build_unextractable_certified_theta_zir() -> Result<ZirModule, Box<dyn Error>> {
    let (sp, mut it, mut mb) = (Span::synthetic(), Interner::new(), ModuleBuilder::new());
    let (mf, mr, _) = mb.begin_function(it.intern("main"), &[], true, sp)?;
    mb.set_entry(mf);
    let (i_f, b_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let (_, k0) = mb.emit_const(mr, ConstVal::Int(Int::from(0)), i_f.clone(), sp)?;
    let (_, k1) = mb.emit_const(mr, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
    let (_, kf) = mb.emit_const(mr, ConstVal::Bool(false), b_f, sp)?;
    let ps = [ParamSpec {
        name: None,
        fact: i_f.clone(),
    }];
    let (ir, ip) = mb.create_region(RegionKind::ThetaBody, &ps)?;
    let (_, in1) = mb.emit_prim(ir, PrimOp::Add, &[ip[0], k1], i_f.clone(), sp)?;
    mb.set_region_results(ir, &[kf, in1])?;
    let (or, op) = mb.create_region(RegionKind::ThetaBody, &ps)?;
    let (_, io) = mb.emit_theta(or, ir, &[op[0]], std::slice::from_ref(&i_f), sp)?;
    mb.set_region_results(or, &[kf, io[0]])?;
    let (_, oo) = mb.emit_theta(mr, or, &[k0], &[i_f], sp)?;
    mb.set_region_results(mr, &[oo[0]])?;
    let mut zir = mb.finish();
    for (idx, value) in [k0, k1, kf, op[0], ip[0], in1, io[0], oo[0]]
        .into_iter()
        .enumerate()
    {
        zir.ddg_ranks.push(ValueDdgRank {
            value,
            version_rank: VersionRank::new(0, idx as u64),
            edge_rank: DdgEdgeRank::Tier3Hyperplane { schedule_id: 1 },
            source: None,
        });
    }
    Ok(zir)
}

#[test]
fn zero_dead_zed_wf_auto_stubs_and_real_family_dispatch() -> TestRes {
    let unext = build_unextractable_certified_theta_zir()?;
    let rc0 = plan_module_rc(&unext)?;
    let cfg0 = aot_cfg("wf_no_stub", AtomTable::default());
    let obj0 = emit_module_object(&unext, &rc0, None, None, &cfg0)?;
    assert!(
        !obj_syms(&obj0.bytes)?
            .iter()
            .any(|s| s.contains("zed_wf_auto_"))
    );
    let s0 = JitModule::compile(&unext, &rc0, JitConfig::default())?.vec_backend_summary();
    assert_eq!(
        (s0.wavefront_certified_thetas, s0.wavefront_tiled_2d_kernels),
        (1, 0)
    );

    let src = format!(
        "{WF_DP_LIB}\nmain() -> int {{ a = gen_seq(16, 7); b = gen_seq(16, 19); lev_2d(a.syms, b.syms, 16, 16) + lcs_2d(a.syms, b.syms, 16, 16) }}"
    );
    let (sources, mut interner, elab) = elab_src("wf_real_dispatch", &src)?;
    let opt = analyze_module_opts(&elab.module, &elab.rc_plan, true);
    assert_eq!(extract_fams(&elab.module, &opt).len(), 2);
    let atoms = AtomTable::from_interner(&mut interner);
    let cfg = aot_cfg("wf_real_dispatch", atoms);
    let obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(&sources),
        Some(&interner),
        &cfg,
    )?;
    let syms = obj_syms(&obj.bytes)?;
    assert!(
        !syms.iter().any(|s| s.contains("zed_wf_auto_"))
            && syms.iter().any(|s| s.contains("zed_wf_fam_"))
    );
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };
    let jit = JitModule::compile(&elab.module, &elab.rc_plan, jcfg)?;
    assert!(jit.vec_backend_summary().wavefront_tiled_2d_kernels >= 2);
    Ok(())
}

#[test]
fn o20_boundary_unswitching_degenerate_grids_and_1core_ncore_determinism() -> TestRes {
    let body = build_boundary_guarded_wf_body();
    assert!(unswitch(&body).interior_body.is_some());
    let plan = make_o20_plan("wf_o20_unswitch", body.clone())?;
    let (u8k, i64k, spd) = (ElemKind::BytesU8, ElemKind::DenseI64, OptLevel::Speed);
    let clif = dump_clif(&plan, u8k, false)?;
    assert!(
        clif.contains("icmp sgt")
            && clif.contains("smin")
            && clif.contains("zed_rt_wavefront_tiled_2d_run")
    );
    assert!(!dump_clif(&plan, i64k, true)?.contains("zed_rt_wavefront_tiled_2d_run"));
    let k_u8 = compile_wf(&plan, u8k, false, spd)?;
    let k_i64 = compile_wf(&plan, i64k, false, spd)?;
    let k_cs = compile_wf(&plan, i64k, true, spd)?;
    for (m, n) in [(0, 0), (1, 1), (1, 17), (17, 1), (257, 513), (512, 512)] {
        let (a_u8, b_u8) = (gen_u8(m, 7, 3), gen_u8(n, 11, 5));
        let a_i: Vec<i64> = a_u8.iter().map(|&x| i64::from(x)).collect();
        let b_i: Vec<i64> = b_u8.iter().map(|&x| i64::from(x)).collect();
        let r1 = exec_u8(&k_u8, &a_u8, &b_u8, 1)?;
        let r4 = exec_u8(&k_u8, &a_u8, &b_u8, 4)?;
        let ri1 = exec_i64(&k_i64, &a_i, &b_i, 1)?;
        let ri4 = exec_i64(&k_i64, &a_i, &b_i, 4)?;
        let rcs = exec_i64(&k_cs, &a_i, &b_i, 4)?;
        assert_eq!((&r1, &r1, &ri1, &ri1), (&r4, &ri1, &ri4, &rcs));
        if m <= 32 && n <= 32 {
            assert_eq!(r1.0, eval_wavefront_2d_body_ref(&body, &a_u8, &b_u8)?);
        }
    }
    Ok(())
}

fn eval_jit(
    elab: &zed_check::ElaboratedUnit,
    opt: OptLevel,
    pe: bool,
    atoms: AtomTable,
) -> Result<String, Box<dyn Error>> {
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: opt,
            enable_proof_opts: pe,
            atoms,
        },
    )?;
    let mut ctx = RtContext::new(STACK_LIMIT);
    let w = jit.call_entry_owned(&mut ctx)?;
    let out = format!("int:{}", w.as_raw_word().as_int().ok_or("non-int")?);
    ctx.heap.release(w)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(out)
}

fn link_aot(
    tag: &str,
    src: &str,
) -> Result<(TempDir, PathBuf, Interner, zed_check::ElaboratedUnit), Box<dyn Error>> {
    let (sources, mut interner, elab) = elab_src(tag, src)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("zed-wf2d-{tag}-{}-{id}", std::process::id()));
    fs::create_dir_all(&dir)?;
    let tmp = TempDir(dir);
    let cfg = aot_cfg(tag, atoms);
    let obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(&sources),
        Some(&interner),
        &cfg,
    )?;
    let linked = link_executable(&obj, &LinkConfig::new(tmp.0.join(tag)))?;
    assert!(linked.size_bytes < MAX_AOT_ELF_BYTES);
    assert!(find_disallowed_symbols(&fs::read(&linked.path)?, DISALLOWED_SYMS)?.is_empty());
    Ok((tmp, linked.path, interner, elab))
}

fn assert_four_way_parity(tag: &str, src: &str, expect_fams: usize) -> TestRes {
    let (_tmp, exe, mut interner, elab) = link_aot(tag, src)?;
    let main_sym = interner.intern("main");
    let opt = analyze_module_opts(&elab.module, &elab.rc_plan, true);
    assert_eq!(extract_fams(&elab.module, &opt).len(), expect_fams);
    let k_int = match elab.kernel.eval_call(main_sym, &[], &mut interner)? {
        zed_kernel::Value::Int(ref n) => format!("int:{n}"),
        other => return Err(format!("{tag}: got {other:?}").into()),
    };
    let atoms = AtomTable::from_interner(&mut interner);
    let pre_s = eval_jit(&elab, OptLevel::Fast, false, atoms)?;
    let post_s = eval_jit(&elab, OptLevel::Speed, true, atoms)?;
    let run = Command::new(&exe).output()?;
    assert_eq!(run.status.code(), Some(0));
    let aot_s = String::from_utf8(run.stdout)?.trim().to_owned();
    assert_eq!((&k_int, &k_int, &k_int), (&pre_s, &post_s, &aot_s));
    Ok(())
}

#[test]
fn four_way_differential_parity_levenshtein_lcs_and_cryptosafe() -> TestRes {
    let lev_lcs_src = format!(
        "{WF_DP_LIB}\nmain() -> int {{ a0 = gen_seq(0, 1); b0 = gen_seq(0, 2); a1 = gen_seq(1, 3); b1 = gen_seq(1, 6); a7 = gen_seq(7, 5); b7 = gen_seq(7, 4); am = gen_seq(18, 7); bn = gen_seq(21, 8); lev_2d(a0.syms, b0.syms, 0, 0) + lev_2d(a1.syms, b1.syms, 1, 1) + lev_2d(a1.syms, b7.syms, 1, 7) + lev_2d(a7.syms, b1.syms, 7, 1) + lev_2d(am.syms, bn.syms, 18, 21) + lcs_2d(a0.syms, b0.syms, 0, 0) + lcs_2d(a1.syms, b1.syms, 1, 1) + lcs_2d(a1.syms, b7.syms, 1, 7) + lcs_2d(a7.syms, b1.syms, 7, 1) + lcs_2d(am.syms, bn.syms, 18, 21) }}"
    );
    assert_four_way_parity("wf_lev_lcs_4way", &lev_lcs_src, 2)?;
    assert_four_way_parity("wf_cryptosafe_4way", WF_CRYPTOSAFE_SRC, 0)?;
    let big_src = format!(
        "{WF_DP_LIB}\nmain() -> int {{ a = gen_seq(257, 101); b = gen_seq(513, 202); lev_2d(a.syms, b.syms, 257, 513) * 10000 + lcs_2d(a.syms, b.syms, 257, 513) }}"
    );
    let (_tmp, exe, _, _) = link_aot("wf_257x513", &big_src)?;
    let run_t = |t| {
        Command::new(&exe)
            .env("ZED_THREADS", t)
            .env("ZED_RT_ASSERT_UNIQUE", "1")
            .output()
    };
    let (out1, out4) = (run_t("1")?, run_t("4")?);
    assert_eq!(
        (out1.status.code(), out4.status.code(), &out1.stdout),
        (Some(0), Some(0), &out4.stdout)
    );
    Ok(())
}

fn log_and_assert_linear(rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[wf2d_pmu] {}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    Ok(())
}

fn prep_dp_jit(tag: &str, fn_name: &str, n: usize) -> Option<(JitModule, RefCell<RtContext>)> {
    let src = format!(
        "{WF_DP_LIB}\nmain() -> int {{ a = gen_seq(64, 42); b = gen_seq({n}, 99); {fn_name}(a.syms, b.syms, 64, {n}) }}"
    );
    let (_, mut interner, elab) = elab_src(tag, &src).ok()?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: AtomTable::from_interner(&mut interner),
    };
    let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg).ok()?;
    let mut ctx = RtContext::new(STACK_LIMIT);
    let w = jit.call_entry_owned(&mut ctx).ok()?;
    ctx.heap.release(w).ok()?;
    (ctx.heap.live_objects() == 0).then_some((jit, RefCell::new(ctx)))
}

fn run_dp_pmu(name: &str, tag: &str, fn_name: &str) -> TestRes {
    let rep = check_scaling(
        name,
        256,
        5,
        |n| prep_dp_jit(tag, fn_name, n),
        |state| {
            if let Some((jit, ctx)) = state {
                let mut c = ctx.borrow_mut();
                if let Ok(w) = jit.call_entry_owned(&mut c) {
                    black_box(w.as_raw_word().as_int());
                    let _ = c.heap.release(w);
                }
            }
        },
    )?;
    log_and_assert_linear(&rep)
}

#[test]
fn pmu_wavefront_2d_levenshtein_lcs_unswitch_scaling_and_negative_controls() -> TestRes {
    run_dp_pmu("wf2d_levenshtein_m64_n256_to_2048", "pmu_lev", "lev_2d")?;
    run_dp_pmu("wf2d_lcs_m64_n256_to_2048", "pmu_lcs", "lcs_2d")?;
    let plan = make_o20_plan("wf_o20_pmu", build_boundary_guarded_wf_body())?;
    let k_u8 = compile_wf(&plan, ElemKind::BytesU8, false, OptLevel::Speed)?;
    let unsw_rep = check_scaling(
        "wf2d_o20_unswitched_m512_n256_to_2048",
        256,
        5,
        |n| (gen_u8(512, 7, 3), gen_u8(n, 11, 5)),
        |(a, b)| {
            if let Ok((d, _, _)) = exec_u8(&k_u8, a, b, 1) {
                black_box(d);
            }
        },
    )?;
    log_and_assert_linear(&unsw_rep)?;
    let quad_res = check_scaling(
        "wf2d_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let alloc_rep = check_scaling(
        "wf2d_neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            black_box((0..n as u64).collect::<Vec<_>>().len());
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    Ok(())
}
