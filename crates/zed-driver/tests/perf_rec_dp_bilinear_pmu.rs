//! 4-way `< 1 MB` ELF parity, `O(min(m, n))` 2D DP reuse, bilinear/placement certs, and Core-0 PMU scaling.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
    list_elf_symbols,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, RunConfig, build_aot, compile_source_with_mode, inspect_elf64, run_zir_jit,
    verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_num::{Int, Rat};
use zed_opt::bilinear_lower::{
    AlgebraicCarrier, BilinearLowerError, BilinearLoweringDecision, BilinearLoweringPolicy,
    BilinearSchemeKind, FloatStrassenSpec, checked_in_template_cert, eval_bilinear_cert_exact,
    verify_and_lower_bilinear, verify_custom_bilinear_cert,
};
use zed_opt::placement::{
    DeviceAssignment, PlacementConfig, PlacementError, PlacementPlan, PlacementProfile,
    PlacementReason, PlacementTargetKind, hash_placement_plan, plan_placement,
    verify_placement_plan,
};
use zed_opt::{RecDpConfig, rec_dp_module};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_verify::fptaylor::{ErrorBudget, FpFormat, RatInterval};
use zed_zir::{
    ConstVal, CostHint, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ValueDdgRank,
    VersionRank, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed-recdp-bil-place-{tag}-{}-{seq}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const DP_2D_CORE_ZED: &str = r#"
gen_bytes(len: int[0..=4096], seed: int) -> Bytes = (loop i {
  initial .out: Utf8String = ""; initial .s: int = seed; while i < len;
  ns = bitAnd(s * 1103515245 + 12345, 2147483647); s' = ns;
  out' = out ++ from_codepoint(65 + bitAnd(shr(ns, 16), 3));
}.out).bytes();
gen_ints(len: int[0..=4096], seed: int) -> [int] = loop i {
  initial .out: [int] = []; initial .s: int = seed; while i < len;
  ns = bitAnd(s * 1103515245 + 12345, 2147483647); s' = ns;
  out' = out.push(bitAnd(shr(ns, 16), 3));
}.out;
levenshtein_dp(a: Bytes, b: Bytes, m: int[0..=100000], n: int[0..=100000]) -> int {
  d[i in 1..=m][j in 1..=n] = min(
    min(d[i - 1][j] + 1, d[i][j - 1] + 1),
    d[i - 1][j - 1]
      + (if (a[i - 1] else #outOfBounds -> -1) == (b[j - 1] else #outOfBounds -> -2) then 0 else 1),
  ) with d[0][j in 0..=n] = j, d[i in 1..=m][0] = i;
  d[m][n] else #notFound -> -1
}
wavefront_dp_lcs(a: [int], b: [int], m: int[0..=100000], n: int[0..=100000]) -> int {
  d[i in 1..=m][j in 1..=n] = if (a[i - 1] else #outOfBounds -> -1) == (b[j - 1] else #outOfBounds -> -2)
    then d[i - 1][j - 1] + 1 else max(d[i - 1][j], d[i][j - 1])
    with d[0][j in 0..=n] = 0, d[i in 1..=m][0] = 0;
  d[m][n] else #notFound -> 0
}
"#;

const DP_2D_PARITY_TAIL: &str = r#"
grid_point0(m: int[0..=200], n: int[0..=200]) -> int {
  d[i in 1..=m][j in 1..=n] = bitAnd(d[i - 1][j] + d[i][j - 1] + 1, 65535)
    with d[0][j in 1..=n] = j, d[0][0] = 3, d[i in 1..=m][0] = i + 3;
  d[m][n] else #notFound -> -1
}
lev_rec_2d(a: [int], b: [int], i: int[0..], j: int[0..]) -> int {
  if i == 0 { j } else if j == 0 { i } else {
    c = if (a[i - 1] else #outOfBounds -> -1) == (b[j - 1] else #outOfBounds -> -2) then 0 else 1;
    u = min(lev_rec_2d(a, b, i - 1, j) + 1, lev_rec_2d(a, b, i, j - 1) + 1);
    min(u, lev_rec_2d(a, b, i - 1, j - 1) + c)
  }
}
main() -> (int, int, int, int, int, int, int, int) {
  b_s = gen_bytes(8, 42); b_w = gen_bytes(80, 1337);
  i_s = gen_ints(8, 77); i_w = gen_ints(80, 99);
  d_e = levenshtein_dp(Bytes(), b_s, 0, 8) + levenshtein_dp(b_s, Bytes(), 8, 0) + grid_point0(5, 19);
  d_w = levenshtein_dp(b_s, b_w, 8, 80); d_t = levenshtein_dp(b_w, b_s, 80, 8);
  l_w = wavefront_dp_lcs(i_s, i_w, 8, 80); l_t = wavefront_dp_lcs(i_w, i_s, 80, 8);
  r_w = lev_rec_2d(i_s, i_w, 4, 7); r_t = lev_rec_2d(i_w, i_s, 7, 4);
  (d_e, d_w, d_t, l_w, l_t, r_w, r_t, (d_w - d_t) + (l_w - l_t) + (r_w - r_t))
}
"#;

fn assert_4way_elf_and_zero_leaks(tag: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let fname = format!("{tag}.zed");
    let diff = verify_differential_with_mode(&fname, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(diff.kernel_canonical, diff.jit_pre_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.jit_post_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.aot_canonical);
    assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let mut unit = compile_source_with_mode(&fname, src, cfg, DotAssign)?;
    assert!(unit.middle_end.as_ref().ok_or("me")?.rec_dp_wavefronts >= 4);
    let res = unit.staged.residual.as_ref().ok_or("residual")?;
    let atoms = AtomTable::from_interner(&mut unit.interner);
    let rcfg = RunConfig {
        opt_level: OptLevel::Speed,
        use_residual: false,
        ..RunConfig::default()
    };
    let (rm, rrc) = (&res.residual_module, &res.residual_rc_plan);
    let jit = run_zir_jit(rm, rrc, atoms, &unit.interner, &rcfg, None)?;
    assert_eq!(
        (jit.canonical.as_str(), jit.live_objects),
        (diff.kernel_canonical.as_str(), 0)
    );
    let tmp = TempDir::new(tag)?;
    let bin = tmp.0.join(format!("{tag}.elf"));
    let mut bcfg = BuildConfig::new(&bin);
    (bcfg.strip, bcfg.emit_dwarf, bcfg.opt_level) = (true, false, OptLevel::Speed);
    let _ = build_aot(&unit, &bcfg)?;
    let elf = fs::read(&bin)?;
    assert!(elf.len() < MAX_STANDALONE_AOT_BYTES as usize);
    assert_eq!(inspect_elf64(&elf)?.debug_bytes, 0);
    check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let has_denied = list_elf_symbols(&elf)?
        .iter()
        .any(|s| COMPILER_SYMBOL_DENYLIST.iter().any(|d| s.contains(d)));
    assert!(!has_denied);
    Ok(unit)
}

#[test]
fn t01_four_way_parity_stripped_elf_and_symmetric_min_mn_dp() -> TestRes {
    let src = format!("{DP_2D_CORE_ZED}\n{DP_2D_PARITY_TAIL}");
    let unit = assert_4way_elf_and_zero_leaks("dp_2d_min_mn", &src)?;
    let mut idemp = unit.residual().ok_or("res")?.residual_module.clone();
    let st = rec_dp_module(&mut idemp, &unit.interner, &RecDpConfig::default())?;
    assert_eq!(st.funcs_lowered, 0);
    let off = RecDpConfig {
        enable_wavefront: false,
        ..RecDpConfig::default()
    };
    assert_eq!(
        rec_dp_module(&mut idemp, &unit.interner, &off)?.wavefront_lowered,
        0
    );
    Ok(())
}

#[test]
fn t02_bilinear_cert_and_placement_verifier_invariants_and_neg_controls() -> TestRes {
    for scheme in BilinearSchemeKind::ALL {
        let cert = checked_in_template_cert(scheme);
        let a: Vec<Int> = (0..cert.dim_a)
            .map(|i| Int::from(i64::from(i) * 3 - 5))
            .collect();
        let b: Vec<Int> = (0..cert.dim_b)
            .map(|j| Int::from(7 - i64::from(j) * 2))
            .collect();
        let got = eval_bilinear_cert_exact(&cert, &a, &b)?;
        let mut exp = vec![Int::zero(); cert.dim_c as usize];
        for t in &cert.target {
            exp[t.k as usize] =
                exp[t.k as usize].add(&t.value.mul(&a[t.i as usize]).mul(&b[t.j as usize]));
        }
        assert_eq!(got, exp);
    }
    let (pol, sw) = (
        BilinearLoweringPolicy::standard(64, false),
        BilinearSchemeKind::StrassenWinograd2x2,
    );
    assert!(matches!(
        verify_and_lower_bilinear(sw, &AlgebraicCarrier::ExactInt, 32, &pol)?,
        BilinearLoweringDecision::KeepSchoolbook { .. }
    ));
    assert!(matches!(
        verify_and_lower_bilinear(sw, &AlgebraicCarrier::StrictIeeeF64, 128, &pol),
        Err(BilinearLowerError::StrictFloatForbidden { .. })
    ));
    let one = Rat::from_int(Int::from(1));
    let iv = RatInterval::new(one.clone(), Rat::from_int(Int::from(2))).ok_or("iv")?;
    let approx = AlgebraicCarrier::ApproxFloat(FloatStrassenSpec {
        format: FpFormat::F64,
        budget: ErrorBudget::Abs(one),
        a_domain: iv.clone(),
        b_domain: iv,
    });
    let cs_pol = BilinearLoweringPolicy::standard(64, true);
    assert!(matches!(
        verify_and_lower_bilinear(sw, &approx, 128, &cs_pol),
        Err(BilinearLowerError::CryptosafeApproxForbidden)
    ));
    let dec = verify_and_lower_bilinear(sw, &approx, 128, &pol)?;
    assert!(matches!(
        dec,
        BilinearLoweringDecision::LowerToScheme {
            float_bundle: Some(_),
            ..
        }
    ));
    let mut forged = checked_in_template_cert(BilinearSchemeKind::GaussComplex3Mul);
    forged.w[0].value = Int::from(99);
    let custom = verify_custom_bilinear_cert(
        &forged,
        BilinearSchemeKind::GaussComplex3Mul,
        &AlgebraicCarrier::ExactInt,
        &pol,
    );
    assert!(custom.is_err());

    let (m_place, cfg_place) = build_placement_fixture(16);
    let plan = plan_placement(&m_place, None, &cfg_place)?;
    verify_placement_plan(&m_place, &plan, &cfg_place)?;
    let rehash = |mut p: PlacementPlan| {
        p.plan_digest = hash_placement_plan(&p);
        p
    };
    let mutators: [fn(&mut PlacementPlan); 6] = [
        |p| p.placements[0].upward_rank += 77,
        |p| p.placements.iter_mut().for_each(|x| x.level += 1),
        |p| p.total_work_us += 1,
        |p| p.max_antichain_width += 1,
        |p| p.critical_path_us += 1,
        |p| p.brent_speedup_x100 += 1,
    ];
    for mutate in mutators {
        let mut bad = plan.clone();
        mutate(&mut bad);
        assert!(matches!(
            verify_placement_plan(&m_place, &rehash(bad), &cfg_place),
            Err(PlacementError::PlanInvariantViolation(_))
        ));
    }
    let mut sec_cfg = cfg_place;
    sec_cfg.secret_values.insert(m_place.ddg_ranks[0].value);
    let mut bad_sec = plan_placement(&m_place, None, &sec_cfg)?;
    verify_placement_plan(&m_place, &bad_sec, &sec_cfg)?;
    bad_sec.placements[0].device = DeviceAssignment::CpuWorker { lane: 0 };
    bad_sec.placements[0].reason = PlacementReason::AntichainHeftParallel;
    assert!(verify_placement_plan(&m_place, &rehash(bad_sec), &sec_cfg).is_err());
    Ok(())
}

struct RuntimeDpSuite {
    jit: JitModule,
    syms: (SymId, SymId, SymId),
}

impl RuntimeDpSuite {
    fn compile() -> Option<Self> {
        let src = format!(
            "{DP_2D_CORE_ZED}\n\
             run_dp(ab: Bytes, bb: Bytes, ai: [int], bi: [int], \
                    m: int[0..=100000], n: int[0..=100000]) -> int = \
               levenshtein_dp(ab, bb, m, n) + wavefront_dp_lcs(ai, bi, m, n);\n\
             main() -> int = 0;\n"
        );
        let cfg = CompileConfig::at(MiddleEndLevel::Release);
        let mut u = compile_source_with_mode("pmu_dp.zed", &src, cfg, DotAssign).ok()?;
        let atoms = AtomTable::from_interner(&mut u.interner);
        let syms = (
            u.interner.intern("run_dp"),
            u.interner.intern("gen_bytes"),
            u.interner.intern("gen_ints"),
        );
        let res = u.staged.residual.as_ref()?;
        let jcfg = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg).ok()?;
        Some(Self { jit, syms })
    }

    fn make_inputs(
        &self,
        rt: &mut RtContext,
        wide: bool,
        outer_n: usize,
    ) -> Option<[OwnedWord; 6]> {
        let (m, n) = if wide { (72, outer_n) } else { (outer_n, 72) };
        let (wm, wn) = (OwnedWord::int(m as i64), OwnedWord::int(n as i64));
        let s = [17, 91, 23, 57].map(OwnedWord::int);
        let call = |sym, len: &OwnedWord, seed: &OwnedWord, rt: &mut RtContext| {
            self.jit.call_by_name_owned(sym, rt, &[len, seed]).ok()
        };
        Some([
            call(self.syms.1, &wm, &s[0], rt)?,
            call(self.syms.1, &wn, &s[1], rt)?,
            call(self.syms.2, &wm, &s[2], rt)?,
            call(self.syms.2, &wn, &s[3], rt)?,
            wm,
            wn,
        ])
    }
}

fn build_placement_fixture(layers: usize) -> (ZirModule, PlacementConfig) {
    let (mut it, mut mb, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let prof = PlacementProfile::hybrid_cpu_gpu(4, PlacementTargetKind::GpuCuda);
    let p_fact = EdgeFact::typed(ZirType::Int).with_cost(CostHint::Constant(50));
    let Ok((reg, ps)) = mb.create_region(RegionKind::Function, &[ParamSpec::new(p_fact)]) else {
        return (ZirModule::new(), PlacementConfig::new(prof));
    };
    let mk_rk = |v, src, step: u64| {
        ValueDdgRank::new(v, src, DdgEdgeRank::Tier1Static, VersionRank::new(0, step))
    };
    let (mut ranks, mut prev) = (vec![mk_rk(ps[0], None, 0)], [ps[0]; 4]);
    for lvl in 0..layers {
        let mut cur = prev;
        for lane in 0..4 {
            let work = if lane == 0 { 800 } else { 120 };
            let cost = CostHint::Bounded {
                work,
                alloc_bytes: 2_048,
            };
            let fact = EdgeFact::typed(ZirType::Int).with_cost(cost);
            let cv = ConstVal::Int(Int::from((lvl * 4 + lane) as i64));
            if let Ok((_, v)) = mb.emit_const(reg, cv, fact, sp) {
                ranks.push(mk_rk(v, Some(prev[lane]), (lvl as u64) + 1));
                cur[lane] = v;
            }
        }
        prev = cur;
    }
    let _ = mb.set_region_results(reg, &[prev[0]]);
    if let Ok(fid) = mb.add_function(it.intern("bench_place"), reg, true, sp) {
        mb.set_entry(fid);
    }
    let mut m = mb.finish();
    m.ddg_ranks = ranks;
    (m, PlacementConfig::new(prof))
}

fn build_rec_dp_compile_fixture(funcs: usize) -> (ZirModule, Interner) {
    let mut src = String::with_capacity(funcs * 140 + 64);
    for idx in 0..funcs {
        src.push_str(&format!(
            "dp2_{idx}(i: int[0..], j: int[0..]) -> int = \
             if i == 0 || j == 0 then 1 else dp2_{idx}(i - 1, j) + dp2_{idx}(i, j - 1);\n"
        ));
    }
    src.push_str("main() -> int = dp2_0(2, 2);\n");
    let cfg = CompileConfig::at(MiddleEndLevel::Off);
    let Ok(unit) = compile_source_with_mode("recdp_scale.zed", &src, cfg, DotAssign) else {
        return (ZirModule::new(), Interner::new());
    };
    let Some(res) = unit.residual() else {
        return (ZirModule::new(), Interner::new());
    };
    (res.residual_module.clone(), unit.interner)
}

fn check_linear_rep(rep: &ScalingReport, max_bytes_ratio: f64) -> Result<(), BenchError> {
    println!(
        "[pmu] {}: {:?} work={:.2}x bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    assert!(!rep.above_preferred && rep.work_ratio <= PREFERRED_RATIO);
    assert!(rep.bytes_ratio.unwrap_or(99.0) <= max_bytes_ratio);
    Ok(())
}

#[test]
fn t03_core0_pmu_min_mn_memory_linear_compile_and_negative_controls() -> TestRes {
    let suite = RuntimeDpSuite::compile().ok_or("suite")?;
    for (name, wide) in [
        ("dp_2d_wide_72x200_to_1600", true),
        ("dp_2d_tall_200_to_1600x72", false),
    ] {
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        let in_s = suite.make_inputs(&mut rt, wide, 200).ok_or("in_s")?;
        let in_l = suite.make_inputs(&mut rt, wide, 1600).ok_or("in_l")?;
        let base_live = rt.heap.live_objects();
        let rep = check_scaling(
            name,
            200,
            5,
            |n| if n == 200 { &in_s } else { &in_l },
            |ins| {
                let args = [&ins[0], &ins[1], &ins[2], &ins[3], &ins[4], &ins[5]];
                if let Ok(w) = suite.jit.call_by_name_owned(suite.syms.0, &mut rt, &args) {
                    let _ = rt.heap.release(w);
                }
                assert_eq!(rt.heap.live_objects(), base_live);
            },
        )?;
        for w in in_s.into_iter().chain(in_l) {
            let _ = rt.heap.release(w);
        }
        assert_eq!(rt.heap.live_objects(), 0);
        check_linear_rep(&rep, 1.5)?;
    }
    let rep_recdp = check_scaling(
        "rec_dp_compile_16_to_128_funcs",
        16,
        8,
        build_rec_dp_compile_fixture,
        |(m, it)| {
            let mut copy = m.clone();
            let cfg = RecDpConfig::default();
            let lowered = rec_dp_module(&mut copy, it, &cfg).map_or(0, |s| s.wavefront_lowered);
            assert!(lowered >= 16);
            black_box(lowered)
        },
    )?;
    check_linear_rep(&rep_recdp, PREFERRED_RATIO)?;
    let rep_place = check_scaling(
        "placement_solve_verify_64_to_512_layers",
        64,
        8,
        build_placement_fixture,
        |(m, cfg)| {
            let Ok(p) = plan_placement(m, None, cfg) else {
                return [0u8; 32];
            };
            assert!(verify_placement_plan(m, &p, cfg).is_ok());
            black_box(p.plan_digest)
        },
    )?;
    check_linear_rep(&rep_place, PREFERRED_RATIO)?;
    let pol = BilinearLoweringPolicy::standard(64, false);
    let rep_zero = check_scaling(
        "bilinear_policy_o1_expect_zero",
        64,
        8,
        |n| (n as u64, AlgebraicCarrier::ModRing { modulus: 65_537 }),
        |&(sz, ref car)| {
            let ok = (0..128).fold(0u64, |a, _| {
                a + u64::from(pol.validate().is_ok() && car.supports_exact_scale(&Int::from(6)))
            });
            black_box((ok, sz))
        },
    )?;
    rep_zero.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_zero.assert_bytes(BytesExpectation::ExpectZero)?;
    let quad_fn =
        |&n: &usize| black_box((0..n * n).fold(0u64, |a, k| a.wrapping_add((k & 31) as u64)));
    assert!(matches!(
        check_scaling("neg_quadratic_work", 64, 8, |n| n, quad_fn),
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_alloc = check_scaling(
        "neg_unexpected_alloc",
        64,
        8,
        |n| n,
        |&n| black_box(vec![7u64; n]),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        neg_alloc.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    assert!(neg_alloc.bytes_ratio.unwrap_or(0.0) > 1.5);
    Ok(())
}
