//! Physika Gap 6: `zed-stage` partial-evaluation specialization fan-out cap &
//! profitability gate end-to-end verification:
//! 1. Low-yield fan-out cap (`<= 2` clones instead of 8) + `< 1 MB` stripped
//!    AOT ELF `.text` savings + 4-way differential parity (`zed-kernel` ==
//!    Pre-PE JIT == Post-PE JIT == stripped AOT ELF, `live_objects == 0`).
//! 2. High-yield specialization preservation (branch-eliminating multi-mode
//!    dispatch + explicit `mix_function` staging) with 4-way parity.
//! 3. Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) over
//!    `16 -> 128` distinct constant call sites + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    build_aot, compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_stage::{
    BtaSeeds, MixConfig, MixResidualCache, SpecArg, StageLevel, mix_function, mix_module,
    mix_staged_unit,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirError, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const SP: Span = Span::synthetic();

const LOW_YIELD_FANOUT_SOURCE: &str = r#"
worker(tag: int, n: int, seed: int) -> int = loop i {
  initial s = seed;
  initial k = 0;
  while k < n;
  a = (s + k + tag) * 3 - (k mod 7);
  b = (a + tag * 5) - (s mod 11);
  s' = (b + k) mod 1000003;
  k' = k + 1;
  s'
};
dispatch(all: bool, seed: int) -> int = if all {
  worker(1, 512, seed) + worker(2, 400, seed)
    + worker(3, 512, seed) + worker(4, 64, seed)
    + worker(5, 300, seed) + worker(6, 200, seed)
    + worker(7, 150, seed) + worker(8, 100, seed)
} else {
  worker(0, 10, seed)
};
main() -> int = dispatch(true, 7) + dispatch(false, 3);
"#;

const PROMPT_MINIMAL_REPRO: &str = r#"
worker(tag: int, n: int) -> int = loop i {
  initial s = 0;
  initial k = 0;
  while k < n;
  s' = s + k + tag;
  k' = k + 1;
  s'
};
dispatch(all: bool) -> int = if all {
  worker(1, 512) + worker(2, 400) + worker(3, 512) + worker(4, 64)
} else {
  worker(0, 10)
};
main() -> int = dispatch(true) + dispatch(false);
"#;

const HIGH_YIELD_MODES_SOURCE: &str = r#"
mode_eval(mode: int, x: int) -> int = if mode == 0 {
  a = x * 3 + 1; b = a * 2 + 5; c = b + x; c * 2 - 1
} else if mode == 1 {
  a = x * 5 - 2; b = a + x * 4; c = b * 3 + 7; c + 11
} else if mode == 2 {
  a = x * 7 + 3; b = a * 2 - x; c = b + 19; c * 4 + 2
} else if mode == 3 {
  a = x * 11 - 5; b = a + 23; c = b * 2 + x; c - 9
} else {
  a = x * 13 + 7; b = a * 3 + 1; c = b - x * 2; c + 31
};
run_modes(x: int) -> int =
  mode_eval(0, x) + mode_eval(1, x) + mode_eval(2, x) + mode_eval(3, x) + mode_eval(4, x);
main() -> int = run_modes(17);
"#;

fn count_clones(module: &ZirModule, interner: &Interner, prefix: &str) -> usize {
    module
        .funcs
        .iter_enumerated()
        .filter(|(_, f)| interner.resolve(f.name).is_some_and(|n| n.contains(prefix)))
        .count()
}

fn verify_4way_and_stripped_elf(src: &str, tag: &str) -> Result<(u64, u64), Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag}: live_objects leaked");

    let d = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(
        [
            &d.kernel_canonical,
            &d.jit_pre_pe_canonical,
            &d.jit_post_pe_canonical,
            &d.aot_canonical,
        ],
        [&jit_out.canonical; 4],
        "{tag}: 4-way differential parity mismatch"
    );
    assert!(
        d.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT >= 1 MB"
    );

    let elf_path =
        std::env::temp_dir().join(format!("zed_fanout_{tag}_{}.elf", std::process::id()));
    let _ = fs::remove_file(&elf_path);
    let mut bcfg = BuildConfig::new(elf_path.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let elf_bytes = fs::read(&elf_path)?;
    let _ = fs::remove_file(&elf_path);

    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    eprintln!(
        "[fanout_e2e] {tag} canonical={} stripped_elf={} B text={} B live_objects=0",
        d.aot_canonical, audit.total_bytes, audit.text_bytes
    );
    Ok((audit.total_bytes, audit.text_bytes))
}

fn ef(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}
fn ci(b: &mut ModuleBuilder, r: RegionId, v: i64, f: &EdgeFact) -> Result<ValueId, ZirError> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(v)), f.clone(), SP)?
        .1)
}
fn pr(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    f: &EdgeFact,
) -> Result<ValueId, ZirError> {
    Ok(b.emit_prim(r, op, ins, f.clone(), SP)?.1)
}

/// Builds a synthetic ZIR module with one large loop callee `worker(tag, n, seed)`
/// called at `call_sites` distinct constant `(tag, n)` pairs with dynamic `seed`.
fn build_fanout_zir_module(
    interner: &mut Interner,
    call_sites: usize,
) -> Result<(ZirModule, FuncId), ZirError> {
    let (int_f, bool_f) = (ef(ZirType::Int), ef(ZirType::Bool));
    let mut mb = ModuleBuilder::new();
    let ps = ParamSpec::new(int_f.clone());
    let (wfid, wrid, wp) = mb.begin_function(
        interner.intern("worker"),
        &[ps.clone(), ps.clone(), ps.clone()],
        false,
        SP,
    )?;
    let z0 = ci(&mut mb, wrid, 0, &int_f)?;
    let (tb, tp) = mb.create_region(
        RegionKind::ThetaBody,
        &[ps.clone(), ps.clone(), ps.clone(), ps],
    )?;
    let c1 = ci(&mut mb, tb, 1, &int_f)?;
    let c3 = ci(&mut mb, tb, 3, &int_f)?;
    let c5 = ci(&mut mb, tb, 5, &int_f)?;
    let sum1 = pr(&mut mb, tb, PrimOp::Add, &[tp[0], tp[1]], &int_f)?;
    let sum2 = pr(&mut mb, tb, PrimOp::Add, &[sum1, tp[2]], &int_f)?;
    let mul1 = pr(&mut mb, tb, PrimOp::Mul, &[sum2, c3], &int_f)?;
    let add5 = pr(&mut mb, tb, PrimOp::Add, &[mul1, c5], &int_f)?;
    let next_k = pr(&mut mb, tb, PrimOp::Add, &[tp[1], c1], &int_f)?;
    let cont = pr(&mut mb, tb, PrimOp::Lt, &[next_k, tp[3]], &bool_f)?;
    mb.set_region_results(tb, &[cont, add5, next_k, tp[2], tp[3]])?;
    let t_outs = mb
        .emit_node(
            wrid,
            NodeKind::Theta { body: tb },
            &[wp[2], z0, wp[0], wp[1]],
            &[int_f.clone(), int_f.clone(), int_f.clone(), int_f.clone()],
            SP,
        )?
        .1;
    mb.set_region_results(wrid, &[t_outs[0]])?;

    let (mfid, mrid, mp) = mb.begin_function(
        interner.intern("dispatch_n"),
        &[ParamSpec::new(int_f.clone())],
        true,
        SP,
    )?;
    mb.set_entry(mfid);
    let mut acc = ci(&mut mb, mrid, 0, &int_f)?;
    for idx in 0..call_sites {
        let tag_v = ci(&mut mb, mrid, (idx as i64) + 1, &int_f)?;
        let n_v = ci(&mut mb, mrid, 64 + ((idx as i64) * 17) % 512, &int_f)?;
        let call_out = mb
            .emit_apply(
                mrid,
                ApplyTarget::Direct(wfid),
                &[tag_v, n_v, mp[0]],
                std::slice::from_ref(&int_f),
                SP,
            )?
            .1[0];
        acc = pr(&mut mb, mrid, PrimOp::Add, &[acc, call_out], &int_f)?;
    }
    mb.set_region_results(mrid, &[acc])?;
    Ok((mb.finish(), wfid))
}

#[test]
fn low_yield_fanout_capped_with_4way_elf_parity() -> TestRes {
    let mut interner = Interner::new();
    let (zir, wfid) = build_fanout_zir_module(&mut interner, 8)?;
    let mut cache = MixResidualCache::default();
    let out = mix_module(
        &zir,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    let capped_clones = count_clones(&out.residual.residual_module, &interner, "worker__mix_");
    assert!(capped_clones <= 2 && out.stats.specialized_funcs <= 2);

    // Explicit S0 static_params seed bypasses the low-yield cap (high-value exemption).
    let mut s0_seeds = BtaSeeds::default();
    s0_seeds
        .static_params
        .insert((wfid, 0), StageLevel::COMPILE_TIME);
    let mut s0_cache = MixResidualCache::default();
    let s0_out = mix_module(
        &zir,
        &s0_seeds,
        &mut interner,
        MixConfig::default(),
        &mut s0_cache,
    )?;
    let s0_clones = count_clones(&s0_out.residual.residual_module, &interner, "worker__mix_");
    assert_eq!(
        s0_clones, 8,
        "explicit S0 static_params must preserve all 8 specializations"
    );

    // Explicit mix_function staging on a large callee still specializes cleanly.
    let mut mf_cache = MixResidualCache::default();
    let mf_out = mix_function(
        &zir,
        wfid,
        &[
            SpecArg::Const(ConstVal::Int(Int::from(9))),
            SpecArg::Const(ConstVal::Int(Int::from(128))),
            SpecArg::Dynamic,
        ],
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut mf_cache,
    )?;
    assert!(
        mf_out.stats.specialized_funcs >= 1,
        "explicit mix_function must specialize"
    );

    let fanout_dyn = LOW_YIELD_FANOUT_SOURCE.replace(
        "main() -> int = dispatch(true, 7) + dispatch(false, 3);",
        "main(seed: int) -> int = dispatch(true, seed) + dispatch(false, seed);",
    );
    let mut fanout_unit = compile_source_with_mode(
        "low_yield_fanout_dyn",
        &fanout_dyn,
        CompileConfig::at(MiddleEndLevel::Off),
        DotAssign,
    )?;
    let mut e2e_int = fanout_unit.interner.clone();
    let mut e2e_cache = MixResidualCache::default();
    let e2e_mix = mix_staged_unit(
        &fanout_unit.staged,
        &mut e2e_int,
        MixConfig::default(),
        &mut e2e_cache,
    )?
    .ok_or("missing mix_staged_unit output")?;
    let e2e_worker_clones =
        count_clones(&e2e_mix.residual.residual_module, &e2e_int, "worker__mix_");
    assert!(
        e2e_worker_clones <= 2,
        "mix_staged_unit on real Zed fan-out must cap worker__mix_ clones <= 2, got {e2e_worker_clones}"
    );
    let uncapped_nodes = fanout_unit
        .staged
        .residual
        .as_ref()
        .map_or(0, |r| r.residual_module.nodes.len());
    let capped_nodes = e2e_mix.residual.residual_module.nodes.len();
    let build_text = |u: &zed_driver::CompiledUnit, label: &str| -> Result<u64, Box<dyn Error>> {
        let p = std::env::temp_dir().join(format!("zed_fanout_{label}_{}.elf", std::process::id()));
        let mut bc = BuildConfig::new(p.clone());
        bc.strip = true;
        let _ = build_aot(u, &bc)?;
        let a = check_standalone_elf(
            &fs::read(&p)?,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES),
        )?;
        let _ = fs::remove_file(&p);
        Ok(a.text_bytes)
    };
    let uncapped_text = build_text(&fanout_unit, "uncapped")?;
    fanout_unit.staged.residual = Some(e2e_mix.residual.clone());
    let capped_text = build_text(&fanout_unit, "capped")?;
    assert!(
        capped_text < uncapped_text && capped_nodes < uncapped_nodes,
        "capped mix residual must shrink ELF .text ({} vs {}) and IR nodes ({} vs {})",
        capped_text,
        uncapped_text,
        capped_nodes,
        uncapped_nodes
    );
    eprintln!(
        "[fanout] clones=8->{e2e_worker_clones} nodes={uncapped_nodes}->{capped_nodes} text={}->{} B",
        uncapped_text, capped_text
    );

    let (fanout_elf, fanout_text) =
        verify_4way_and_stripped_elf(LOW_YIELD_FANOUT_SOURCE, "low_yield_fanout")?;
    let (repro_elf, repro_text) =
        verify_4way_and_stripped_elf(PROMPT_MINIMAL_REPRO, "prompt_repro")?;
    assert!(fanout_elf < MAX_STANDALONE_AOT_BYTES && repro_elf < MAX_STANDALONE_AOT_BYTES);
    assert!(fanout_text > 0 && repro_text > 0);
    Ok(())
}

#[test]
fn high_yield_branch_eliminating_modes_preserve_specialization_and_parity() -> TestRes {
    let dyn_src = HIGH_YIELD_MODES_SOURCE.replace(
        "main() -> int = run_modes(17);",
        "main(x: int) -> int = run_modes(x);",
    );
    let unit = compile_source_with_mode(
        "high_yield_modes_dyn",
        &dyn_src,
        CompileConfig::at(MiddleEndLevel::Off),
        DotAssign,
    )?;
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    let mode_clones = count_clones(&res.residual_module, &unit.interner, "mode_eval__spec_");
    assert!(
        mode_clones == 5 && unit.staged.staging.mix_specializations >= 5,
        "high-yield dispatch must preserve 5 branch-pruned clones (clones={mode_clones}, specs={})",
        unit.staged.staging.mix_specializations
    );

    let (mode_elf, mode_text) =
        verify_4way_and_stripped_elf(HIGH_YIELD_MODES_SOURCE, "high_yield_modes")?;
    assert!(mode_elf < MAX_STANDALONE_AOT_BYTES && mode_text > 0);
    Ok(())
}

#[test]
fn mix_fanout_gate_pmu_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    let seeds = BtaSeeds::default();
    let cfg = MixConfig::default();

    let rep = check_scaling(
        "mix_fanout_capped_16_to_128",
        16,
        128,
        |n| {
            let mut interner = Interner::new();
            let zir = build_fanout_zir_module(&mut interner, n)
                .ok()
                .map(|(z, _)| z);
            (zir, interner)
        },
        |(zir, interner)| {
            if let Some(zir) = zir {
                let mut intern = interner.clone();
                let mut cache = MixResidualCache::default();
                if let Ok(out) = mix_module(zir, &seeds, &mut intern, cfg, &mut cache) {
                    assert!(out.stats.specialized_funcs <= 2);
                    black_box(out.stats.specialized_funcs);
                }
            }
        },
    )?;
    eprintln!(
        "[fanout_pmu] {} {:?} work={:.2}x ({}->{}) bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: PREFERRED_RATIO,
    })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.bytes_ratio.is_none_or(|b| b <= PREFERRED_RATIO),
        "{} bytes {:?}",
        rep.name,
        rep.bytes_ratio
    );

    // O(1) ExpectZero control: constant-time SpecArg::is_dynamic scan over fixed-arity slice.
    let o1_rep = check_scaling(
        "mix_spec_arg_check_o1",
        16,
        128,
        |n| SpecArg::Const(ConstVal::Int(Int::from(n as i64))),
        |arg| {
            let mut acc = 0usize;
            for _ in 0..4096 {
                acc += usize::from(!black_box(arg).is_dynamic());
            }
            black_box(acc);
        },
    )?;
    eprintln!(
        "[fanout_pmu] {} {:?} work={:.2}x ({}->{}) bytes={:?}",
        o1_rep.name,
        o1_rep.metric,
        o1_rep.work_ratio,
        o1_rep.work_small,
        o1_rep.work_large,
        o1_rep.bytes_ratio
    );
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // Negative control 1: quadratic work blowup must fail with WorkLimitExceeded.
    let quad_err = check_scaling(
        "neg_ctrl_quadratic_blowup",
        64,
        512,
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
        quad_err,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // Negative control 2: unexpected heap allocation under ExpectZero must fail.
    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        16,
        128,
        |n| n,
        |&n| {
            black_box((0..n as u64).collect::<Vec<u64>>().len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
