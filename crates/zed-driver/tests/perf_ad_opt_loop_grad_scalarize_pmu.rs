//! End-to-end ZIR, 4-way differential parity, stripped AOT ELF audit, and
//! Core-0 Hardware-PMU `1x -> 8x` scaling suite for loop-interior scalar
//! `grad`/`vjp` inlining, dead-component pruning, and AD unboxing
//! (`crates/zed-opt/src/ad_opt/`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, JitConfig, JitModule, OptLevel,
    check_standalone_elf, inspect_function_codegen,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, build_aot,
    compile_source, compile_source_with_mode, verify_differential_with_mode,
};
use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_opt::ad_opt::{AdOptConfig, optimize_ad_module};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{ApplyTarget, FuncId, NodeKind, PrimOp, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const PURE_GRAD_LOOP: &str = r#"
local energy(x: f64, y: f64) -> f64 = 0.25 * (x * x - 1.0) * (x * x - 1.0) + 0.5 * y * y;

bench_scalar(n: int[0..=100000]) -> f64 {
    loop i {
        initial .s = 0.5;
        while i < n;
        (gx, _) = grad(energy, s, 0.5);
        s' = s - 0.01 * gx;
    }.s
}

main() -> f64 = bench_scalar(10);
"#;

const HURWITZ_AD_GRAD: &str = r#"
local energy(x: f64, y: f64) -> f64 = 0.25 * (x * x - 1.0) * (x * x - 1.0) + 0.5 * y * y;

bench_q(n: int[0..=100000]) -> f64 {
    dq = quat4(0.9998, 0.011, -0.013, 0.010);
    loop i {
        initial .q = quat4(1.0, 0.0, 0.0, 0.0);
        initial .s = 0.0;
        while i < n;
        (gx, _) = grad(energy, s, 0.5);
        q' = alg_mul(q, dq);
        s' = s + re(q') - 0.01 * gx;
    }.s
}

main() -> f64 = bench_q(10);
"#;

const VJP_JVP_LOOP: &str = r#"
local poly(x: f64, y: f64) -> f64 = x * x * x + 2.0 * x * y + y * y;

bench_vjp(n: int[0..=100000]) -> f64 {
    loop i {
        initial .x = 0.25;
        while i < n;
        (val, pb) = vjp(poly, x, 1.5);
        (gx, _) = pb(1.0);
        x' = x + 0.001 * (gx - 0.1 * val);
    }.x
}

main() -> f64 = bench_vjp(10);
"#;

const STRICT_IEEE_EDGE: &str = r#"
local sq_shift(x: f64, y: f64) -> f64 = x * x + y * 0.0;

main() -> f64 {
    neg_z = -0.0;
    (gx0, gy0) = grad(sq_shift, neg_z, 1.0);
    s0 = gx0 + gy0 + neg_z;
    if s0 == 0.0 then 1.0 / (s0 + neg_z) else 0.0
}
"#;

const CRYPTOSAFE_GUARD: &str = r#"
local energy(x: f64, y: f64) -> f64 = 0.25 * (x * x - 1.0) * (x * x - 1.0) + 0.5 * y * y;

@cryptosafe
secret_step(x: f64) -> f64 {
    (gx, _) = grad(energy, x, 0.5);
    x - 0.01 * gx
}

main() -> f64 = secret_step(0.5);
"#;

struct CompiledFn {
    jit: JitModule,
    interner: Interner,
}

impl CompiledFn {
    fn build(tag: &str, src: &str, level: MiddleEndLevel) -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_source_with_mode(tag, src, CompileConfig::at(level), DotAssign)?;
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let atoms = AtomTable::from_interner(&mut unit.interner);
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing function `{name}`").into())
    }

    fn call_i64_to_f64(&self, ctx: &mut RtContext, sym: SymId, n: usize) -> f64 {
        let mut err_msg: Option<String> = None;
        let mut out_val = f64::NAN;
        match i64::try_from(n) {
            Ok(v) => {
                let arg = OwnedWord::int(v);
                match self.jit.call_by_name_owned(sym, ctx, &[&arg]) {
                    Ok(out) => {
                        match out.as_ref(&ctx.heap) {
                            Ok(wref) => match wref.as_f64() {
                                Some(f) => out_val = f,
                                None => err_msg = Some("non-f64 JIT result".to_owned()),
                            },
                            Err(e) => err_msg = Some(e.to_string()),
                        }
                        if let Err(e) = ctx.heap.release(out) {
                            err_msg = Some(e.to_string());
                        }
                    }
                    Err(e) => err_msg = Some(e.to_string()),
                }
            }
            Err(e) => err_msg = Some(e.to_string()),
        }
        assert_eq!(err_msg, None, "JIT entry call failed");
        assert_eq!(ctx.heap.live_objects(), 0, "heap leak after call");
        out_val
    }
}

fn find_func_by_name(m: &ZirModule, interner: &Interner, name: &str) -> Option<FuncId> {
    let target = interner.get(name)?;
    m.funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == target).then_some(fid))
}

fn theta_ad_counts(m: &ZirModule, fid: FuncId) -> (usize, usize, usize, usize) {
    let ad_funcs: std::collections::HashSet<FuncId> = m.ad_sites.iter().map(|s| s.func).collect();
    let f = &m.funcs.as_slice()[fid.index()];
    let (mut ad_calls, mut tuple_makes, mut tuple_gets, mut theta_nodes) = (0, 0, 0, 0);
    let mut stack = vec![(f.body, false)];
    while let Some((rid, in_theta)) = stack.pop() {
        let reg = &m.regions.as_slice()[rid.index()];
        if in_theta {
            theta_nodes += reg.nodes.len();
        }
        for &nid in &reg.nodes {
            match m.nodes.as_slice()[nid.index()].kind {
                NodeKind::Theta { body } => stack.push((body, true)),
                NodeKind::Gamma { branches } => {
                    for &b in m.gamma_branches(branches).unwrap_or(&[]) {
                        stack.push((b, in_theta));
                    }
                }
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } if in_theta && (ad_funcs.is_empty() || ad_funcs.contains(&callee)) => {
                    ad_calls += 1;
                }
                NodeKind::Prim(PrimOp::TupleMake) if in_theta => tuple_makes += 1,
                NodeKind::Prim(PrimOp::TupleGet(_)) if in_theta => tuple_gets += 1,
                _ => {}
            }
        }
    }
    (ad_calls, tuple_makes, tuple_gets, theta_nodes)
}

fn count_clif_calls(clif: &str) -> usize {
    clif.lines()
        .filter(|l| l.contains(" call ") || l.contains(" call_indirect "))
        .count()
}

#[test]
fn ad_opt_inlines_and_prunes_loop_grad_zir_and_codegen() -> TestRes {
    for (tag, src, fn_name) in [
        ("pure_grad", PURE_GRAD_LOOP, "bench_scalar"),
        ("hurwitz_ad_grad", HURWITZ_AD_GRAD, "bench_q"),
    ] {
        let mut pre =
            compile_source_with_mode(tag, src, CompileConfig::at(MiddleEndLevel::Off), DotAssign)?;
        let pre_atoms = AtomTable::from_interner(&mut pre.interner);
        let pre_res = pre.residual().ok_or("missing pre residual")?;
        let ad_only = optimize_ad_module(&pre_res.residual_module, &AdOptConfig::strict_ieee())?;
        zed_zir::validate_module(&ad_only.module)?;
        assert_eq!(
            ad_only.module.funcs.len(),
            pre_res.residual_module.funcs.len(),
            "{tag}: FuncId count must be preserved 1-to-1"
        );
        let fid = find_func_by_name(&ad_only.module, &pre.interner, fn_name)
            .ok_or("missing target func")?;
        let (pre_ad_calls, _, _, pre_tnodes) = theta_ad_counts(&pre_res.residual_module, fid);
        let (post_ad_calls, post_tmakes, post_tgets, post_tnodes) =
            theta_ad_counts(&ad_only.module, fid);
        assert!(
            pre_ad_calls >= 1,
            "{tag}: expected pre-opt AD call in Theta"
        );
        assert_eq!(
            post_ad_calls, 0,
            "{tag}: grad call must be inlined in Theta"
        );
        assert_eq!(post_tmakes, 0, "{tag}: TupleMake in Theta");
        assert_eq!(post_tgets, 0, "{tag}: TupleGet must be eliminated in Theta");

        let mut rel = compile_source_with_mode(
            tag,
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            DotAssign,
        )?;
        let rel_atoms = AtomTable::from_interner(&mut rel.interner);
        let rel_res = rel.residual().ok_or("missing release residual")?;
        let pre_sym = pre.interner.get(fn_name).ok_or("missing pre sym")?;
        let rel_sym = rel.interner.get(fn_name).ok_or("missing rel sym")?;
        let pre_cg = inspect_function_codegen(
            &pre_res.residual_module,
            &pre_res.residual_rc_plan,
            pre_atoms,
            Some(&pre.interner),
            pre_sym,
            InspectConfig {
                emit: EmitKind::Clif,
                opt_level: OptLevel::Speed,
                ..InspectConfig::default()
            },
        )?;
        let rel_cg = inspect_function_codegen(
            &rel_res.residual_module,
            &rel_res.residual_rc_plan,
            rel_atoms,
            Some(&rel.interner),
            rel_sym,
            InspectConfig {
                emit: EmitKind::Clif,
                opt_level: OptLevel::Speed,
                ..InspectConfig::default()
            },
        )?;
        let pre_calls = count_clif_calls(&pre_cg.clif);
        let rel_calls = count_clif_calls(&rel_cg.clif);
        if fn_name == "bench_scalar" {
            assert!(rel_cg.code_bytes < pre_cg.code_bytes && rel_calls == 0);
        } else {
            assert!(rel_calls <= 25 && rel_cg.code_bytes <= 4_500);
        }
        eprintln!(
            "[{tag}] theta_nodes: {pre_tnodes}->{post_tnodes} ad_calls: {pre_ad_calls}->{post_ad_calls} \
             code_bytes: {}->{} calls: {pre_calls}->{rel_calls}",
            pre_cg.code_bytes, rel_cg.code_bytes
        );
    }

    // Verify @cryptosafe caller boundary is preserved fail-closed.
    let crypto_pre = compile_source_with_mode(
        "crypto_guard",
        CRYPTOSAFE_GUARD,
        CompileConfig::at(MiddleEndLevel::Off),
        DotAssign,
    )?;
    let crypto_res = crypto_pre.residual().ok_or("missing crypto residual")?;
    let crypto_out = optimize_ad_module(&crypto_res.residual_module, &AdOptConfig::strict_ieee())?;
    zed_zir::validate_module(&crypto_out.module)?;
    let cfid = find_func_by_name(&crypto_out.module, &crypto_pre.interner, "secret_step")
        .ok_or("missing secret_step")?;
    let mut crypto_calls = 0usize;
    let body = crypto_out.module.funcs.as_slice()[cfid.index()].body;
    for &nid in &crypto_out.module.regions.as_slice()[body.index()].nodes {
        if matches!(
            crypto_out.module.nodes.as_slice()[nid.index()].kind,
            NodeKind::Apply { .. }
        ) {
            crypto_calls += 1;
        }
    }
    assert!(
        crypto_calls >= 1,
        "@cryptosafe caller must NOT inline AD callee across boundary"
    );
    Ok(())
}

#[test]
fn four_way_differential_parity_and_stripped_aot_elf() -> TestRes {
    for (tag, src) in [
        ("pure_grad", PURE_GRAD_LOOP),
        ("hurwitz_ad_grad", HURWITZ_AD_GRAD),
        ("vjp_jvp_loop", VJP_JVP_LOOP),
        ("strict_ieee_edge", STRICT_IEEE_EDGE),
        ("cryptosafe_guard", CRYPTOSAFE_GUARD),
    ] {
        let d = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(d.kernel_canonical, d.jit_pre_pe_canonical, "{tag}: pre-PE");
        assert_eq!(
            d.kernel_canonical, d.jit_post_pe_canonical,
            "{tag}: post-PE"
        );
        assert_eq!(d.kernel_canonical, d.aot_canonical, "{tag}: AOT");
        assert!(
            d.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "{tag}: AOT >= 1MB"
        );
        eprintln!(
            "[4way:{tag}] canonical={} aot={} B",
            d.aot_canonical, d.aot_size_bytes
        );
    }

    // Stripped standalone AOT ELF audit on hurwitz_ad_grad.
    let unit = compile_source("hurwitz_elf", HURWITZ_AD_GRAD, CompileConfig::default())?;
    let elf_path =
        std::env::temp_dir().join(format!("zed_ad_opt_hurwitz_{}.bin", std::process::id()));
    let _ = fs::remove_file(&elf_path);
    let mut bcfg = BuildConfig::new(elf_path.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&elf_path)?;
    let _ = fs::remove_file(&elf_path);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "stripped ELF must have 0 debug bytes");
    assert!(
        extract_elf_rpaths(&bytes)?.is_empty(),
        "stripped ELF must have 0 RPATH entries"
    );
    eprintln!(
        "[elf_audit:hurwitz_ad_grad] stripped={} B debug=0 B rpaths=0",
        audit.total_bytes
    );
    Ok(())
}

#[test]
fn pmu_scaling_pure_grad_and_hurwitz_zero_alloc_before_vs_after() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    for (tag, src, fn_name) in [
        ("pure_grad", PURE_GRAD_LOOP, "bench_scalar"),
        ("hurwitz_ad_grad", HURWITZ_AD_GRAD, "bench_q"),
    ] {
        let off = CompiledFn::build(tag, src, MiddleEndLevel::Off)?;
        let rel = CompiledFn::build(tag, src, MiddleEndLevel::Release)?;
        let sym_off = off.sym(fn_name)?;
        let sym_rel = rel.sym(fn_name)?;

        let r_off = off.call_i64_to_f64(&mut ctx, sym_off, 1_000);
        let r_rel = rel.call_i64_to_f64(&mut ctx, sym_rel, 1_000);
        assert_eq!(
            r_off.to_bits(),
            r_rel.to_bits(),
            "{tag}: Off vs Release bit-exact mismatch ({r_off} vs {r_rel})"
        );

        let before = check_scaling(
            &format!("{tag}_before_off"),
            1_000,
            5,
            |n| n,
            |&n| black_box(off.call_i64_to_f64(&mut ctx, sym_off, n)),
        )?;
        let after = check_scaling(
            &format!("{tag}_after_release"),
            1_000,
            5,
            |n| n,
            |&n| black_box(rel.call_i64_to_f64(&mut ctx, sym_rel, n)),
        )?;
        after.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        after.assert_bytes(BytesExpectation::ExpectZero)?;
        assert!(
            after.work_ratio <= LINEAR_WORK_CAP,
            "{tag}: work ratio {:.2}x exceeded {LINEAR_WORK_CAP:.2}x",
            after.work_ratio
        );
        assert!(
            after.work_large < before.work_large,
            "{tag}: expected retired-insn reduction at n=8000 (before={}, after={})",
            before.work_large,
            after.work_large
        );
        assert_eq!(after.bytes_small, 0);
        assert_eq!(after.bytes_large, 0);
        assert_eq!(ctx.heap.live_objects(), 0, "{tag}: live_objects must be 0");
        eprintln!(
            "[pmu:{tag}] metric={:?} n1=1000: {}->{} n2=8000: {}->{} delta={} ratio={:.2}x bytes=0B",
            after.metric,
            before.work_small,
            after.work_small,
            before.work_large,
            after.work_large,
            after.work_large as i128 - before.work_large as i128,
            after.work_ratio
        );
    }
    Ok(())
}

#[test]
fn pmu_negative_controls_quadratic_and_hidden_alloc() -> TestRes {
    let quad = check_scaling(
        "neg_quadratic_work",
        250,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic control must fail closed with WorkLimitExceeded, got {quad:?}"
    );

    let alloc_rep = check_scaling(
        "neg_hidden_alloc",
        1_000,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "hidden heap allocation must fail BytesExpectation::ExpectZero"
    );
    alloc_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(alloc_rep.bytes_large > alloc_rep.bytes_small);
    Ok(())
}
