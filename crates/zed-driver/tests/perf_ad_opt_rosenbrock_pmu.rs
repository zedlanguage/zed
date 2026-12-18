//! End-to-end ZIR, CLIF, 4-way differential parity, stripped AOT ELF audit, and
//! Core-0 Hardware-PMU `1x -> 8x` scaling suite for reverse-mode AD `grad`/`vjp`
//! loop specialization and zero-alloc `NewtonWorkspace` fixed-point solving.

#![forbid(unsafe_code)]

use std::collections::HashSet;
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
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_opt::ad_opt::{AdOptConfig, optimize_ad_module};
use zed_opt::newton_fix::{
    NewtonConfig, NewtonWorkspace, PolySystem, PolyTerm, PolyVar, TropicalU64,
    kleene_star_matrix_into, solve_kleene_naive, solve_newton, solve_newton_scc_into,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{ApplyTarget, FuncId, NodeKind, PrimOp, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const ROSEN_SCALAR_VJP: &str = r#"
local rosen(a: f64, b: f64) -> f64 { d = b - a * a; o = 1.0 - a; 100.0 * d * d + o * o }
bench_rosen_scalar(n: int[0..=100000]) -> f64 {
    loop i {
        initial .a = -1.2; initial .b = 1.0; initial .acc = 0.0;
        while i < n;
        (val, gp) = vjp(rosen, a, b, 1.0); (da, db) = gp;
        a' = a - 0.0001 * da; b' = b - 0.0001 * db; acc' = acc + 0.0001 * val;
    }.acc
}
main() -> f64 = bench_rosen_scalar(16);
"#;

const VJP_PULLBACK_LOOP: &str = r#"
local poly(x: f64, y: f64) -> f64 = x * x * x + 2.0 * x * y + y * y;
bench_vjp_pb(n: int[0..=100000]) -> f64 {
    loop i {
        initial .x = 0.25; while i < n;
        (val, pb) = vjp(poly, x, 1.5); (gx, _) = pb(1.0);
        x' = x + 0.001 * (gx - 0.1 * val);
    }.x
}
main() -> f64 = bench_vjp_pb(16);
"#;

const ROSEN_VEC_GRAD: &str = r#"
local rosen(a: f64, b: f64) -> f64 { d = b - a * a; o = 1.0 - a; 100.0 * d * d + o * o }
bench_rosen_vec(n: int[2..=100000]) -> f64 {
    xs = loop i { initial .v: [f64] = []; while i < n; v' = v.push(-1.2); }.v;
    g0 = loop i { initial .v: [f64] = []; while i < n; v' = v.push(0.0); }.v;
    res = loop i {
        initial .loss = 0.0; initial .g: [f64] = g0; while i + 1 < n;
        a = xs[i] else #outOfBounds -> 0.0; b = xs[i + 1] else #outOfBounds -> 0.0;
        (val, gp) = vjp(rosen, a, b, 1.0); (da, db) = gp;
        ga = g[i] else #outOfBounds -> 0.0;
        g1 = g.set(i, ga + da) else #outOfBounds -> g;
        gb = g1[i + 1] else #outOfBounds -> 0.0;
        g' = g1.set(i + 1, gb + db) else #outOfBounds -> g1;
        loss' = loss + val;
    };
    (res.loss + (res.g[0] else #outOfBounds -> 0.0)) + (res.g[n - 1] else #outOfBounds -> 0.0)
}
main() -> f64 = bench_rosen_vec(16);
"#;

const IEEE_EDGE_ROSEN: &str = r#"
local rosen(a: f64, b: f64) -> f64 { d = b - a * a; o = 1.0 - a; 100.0 * d * d + o * o }
local signed_sq(x: f64) -> f64 = x * x;
main() -> f64 {
    nz = -0.0; (v0, g0) = vjp(rosen, nz, nz, 1.0); (da0, db0) = g0;
    (gs,) = grad(signed_sq, nz); s = gs + nz;
    inv = if s == 0.0 then 1.0 / (s + nz) else 0.0;
    v0 + da0 + db0 + (if inv < 0.0 then -1.0 else 1.0)
}
"#;

const CRYPTOSAFE_ROSEN: &str = r#"
local rosen(a: f64, b: f64) -> f64 { d = b - a * a; o = 1.0 - a; 100.0 * d * d + o * o }
@cryptosafe
secret_rosen(a: f64, b: f64) -> f64 {
    (val, gp) = vjp(rosen, a, b, 1.0); (da, db) = gp; val + da + db
}
main() -> f64 = secret_rosen(-1.2, 1.0);
"#;

struct CompiledFn {
    jit: JitModule,
    interner: Interner,
}

impl CompiledFn {
    fn build(tag: &str, src: &str, level: MiddleEndLevel) -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_source_with_mode(tag, src, CompileConfig::at(level), DotAssign)?;
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let cfg = JitConfig {
            atoms: AtomTable::from_interner(&mut unit.interner),
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }

    fn call_i64_to_f64(&self, ctx: &mut RtContext, sym: SymId, n: usize) -> f64 {
        let arg = OwnedWord::int(i64::try_from(n).unwrap_or(0));
        let out = self.jit.call_by_name_owned(sym, ctx, &[&arg]);
        assert!(out.is_ok(), "JIT call failed: {out:?}");
        let mut val = f64::NAN;
        if let Ok(owned) = out {
            val = owned
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|w| w.as_f64())
                .unwrap_or(f64::NAN);
            assert!(ctx.heap.release(owned).is_ok());
        }
        assert_eq!(ctx.heap.live_objects(), 0, "heap leak");
        val
    }
}

fn find_func(m: &ZirModule, interner: &Interner, name: &str) -> Option<FuncId> {
    let t = interner.get(name)?;
    m.funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == t).then_some(fid))
}

fn theta_stats(m: &ZirModule, fid: FuncId) -> [usize; 6] {
    let ads: HashSet<FuncId> = m.ad_sites.iter().map(|s| s.func).collect();
    let mut st = [0usize; 6]; // [ad_calls, indirect, lambdas, tmakes, tgets, nodes]
    let mut stack = vec![(m.funcs.as_slice()[fid.index()].body, false)];
    while let Some((rid, in_t)) = stack.pop() {
        let reg = &m.regions.as_slice()[rid.index()];
        st[5] += usize::from(in_t) * reg.nodes.len();
        for &nid in &reg.nodes {
            match m.nodes.as_slice()[nid.index()].kind {
                NodeKind::Theta { body } => stack.push((body, true)),
                NodeKind::Gamma { branches } => {
                    for &b in m.gamma_branches(branches).unwrap_or(&[]) {
                        stack.push((b, in_t));
                    }
                }
                NodeKind::Lambda { body, .. } => {
                    st[2] += usize::from(in_t);
                    stack.push((body, in_t));
                }
                NodeKind::Apply {
                    target: ApplyTarget::Direct(c),
                } if in_t && (ads.is_empty() || ads.contains(&c)) => st[0] += 1,
                NodeKind::Apply {
                    target: ApplyTarget::Indirect,
                } if in_t => st[1] += 1,
                NodeKind::Prim(PrimOp::TupleMake) if in_t => st[3] += 1,
                NodeKind::Prim(PrimOp::TupleGet(_)) if in_t => st[4] += 1,
                _ => {}
            }
        }
    }
    st
}

fn inspect_clif(
    tag: &str,
    src: &str,
    fn_name: &str,
    level: MiddleEndLevel,
) -> Result<(usize, usize), Box<dyn Error>> {
    let mut u = compile_source_with_mode(tag, src, CompileConfig::at(level), DotAssign)?;
    let atoms = AtomTable::from_interner(&mut u.interner);
    let res = u.residual().ok_or("missing residual")?;
    let sym = u.interner.get(fn_name).ok_or("missing sym")?;
    let cfg = InspectConfig {
        emit: EmitKind::Clif,
        opt_level: OptLevel::Speed,
        ..InspectConfig::default()
    };
    let cg = inspect_function_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        atoms,
        Some(&u.interner),
        sym,
        cfg,
    )?;
    let calls = cg
        .clif
        .lines()
        .filter(|l| l.contains(" call ") || l.contains(" call_indirect "))
        .count();
    Ok((calls, cg.code_bytes))
}

#[test]
fn ad_opt_specializes_rosenbrock_vjp_and_pullback_lambda() -> TestRes {
    for (tag, src, fn_name, zero_calls) in [
        (
            "rosen_scalar_vjp",
            ROSEN_SCALAR_VJP,
            "bench_rosen_scalar",
            true,
        ),
        ("vjp_pullback_beta", VJP_PULLBACK_LOOP, "bench_vjp_pb", true),
        ("rosen_vec_grad", ROSEN_VEC_GRAD, "bench_rosen_vec", false),
    ] {
        let pre =
            compile_source_with_mode(tag, src, CompileConfig::at(MiddleEndLevel::Off), DotAssign)?;
        let pre_res = pre.residual().ok_or("missing pre residual")?;
        let ad = optimize_ad_module(&pre_res.residual_module, &AdOptConfig::strict_ieee())?;
        zed_zir::validate_module(&ad.module)?;
        assert_eq!(ad.module.funcs.len(), pre_res.residual_module.funcs.len());
        let fid = find_func(&ad.module, &pre.interner, fn_name).ok_or("missing func")?;
        let pre_st = theta_stats(&pre_res.residual_module, fid);
        let post_st = theta_stats(&ad.module, fid);
        assert!(pre_st[0] >= 1, "{tag}: expected pre AD call");
        assert_eq!(&post_st[..5], &[0, 0, 0, 0, 0]);
        let (pre_c, pre_b) = inspect_clif(tag, src, fn_name, MiddleEndLevel::Off)?;
        let (rel_c, rel_b) = inspect_clif(tag, src, fn_name, MiddleEndLevel::Release)?;
        assert!(if zero_calls {
            rel_c == 0
        } else {
            rel_c < pre_c
        });
        eprintln!(
            "[{tag}] nodes:{}->{} ad:{}->0 ind:{}->0 lam:{}->0 clif:{pre_c}->{rel_c} b:{pre_b}->{rel_b}",
            pre_st[5], post_st[5], pre_st[0], pre_st[1], pre_st[2]
        );
    }

    let cpre = compile_source_with_mode(
        "cryptosafe_rosen",
        CRYPTOSAFE_ROSEN,
        CompileConfig::at(MiddleEndLevel::Off),
        DotAssign,
    )?;
    let cres = cpre.residual().ok_or("missing crypto residual")?;
    let cout = optimize_ad_module(&cres.residual_module, &AdOptConfig::strict_ieee())?;
    zed_zir::validate_module(&cout.module)?;
    let cfid = find_func(&cout.module, &cpre.interner, "secret_rosen").ok_or("missing fn")?;
    let cbody = cout.module.funcs.as_slice()[cfid.index()].body;
    let applies = cout.module.regions.as_slice()[cbody.index()]
        .nodes
        .iter()
        .filter(|&&n| {
            matches!(
                cout.module.nodes.as_slice()[n.index()].kind,
                NodeKind::Apply { .. }
            )
        })
        .count();
    assert!(applies >= 1, "@cryptosafe must block AD inlining");
    Ok(())
}

#[test]
fn four_way_parity_and_stripped_aot_elf_rosenbrock() -> TestRes {
    for (tag, src) in [
        ("rosen_scalar_vjp", ROSEN_SCALAR_VJP),
        ("vjp_pullback_beta", VJP_PULLBACK_LOOP),
        ("rosen_vec_grad", ROSEN_VEC_GRAD),
        ("ieee_edge_rosen", IEEE_EDGE_ROSEN),
        ("cryptosafe_rosen", CRYPTOSAFE_ROSEN),
    ] {
        let d = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(d.kernel_canonical, d.jit_pre_pe_canonical, "{tag}: pre-PE");
        assert_eq!(
            d.kernel_canonical, d.jit_post_pe_canonical,
            "{tag}: post-PE"
        );
        assert_eq!(d.kernel_canonical, d.aot_canonical, "{tag}: AOT");
        assert!(d.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
        eprintln!(
            "[4way:{tag}] canonical={} aot={} B",
            d.aot_canonical, d.aot_size_bytes
        );
    }

    let unit = compile_source_with_mode(
        "rosen_elf",
        ROSEN_VEC_GRAD,
        CompileConfig::default(),
        DotAssign,
    )?;
    let elf = std::env::temp_dir().join(format!("zed_ad_rosen_{}.bin", std::process::id()));
    let _ = fs::remove_file(&elf);
    let mut bcfg = BuildConfig::new(elf.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&elf)?;
    let _ = fs::remove_file(&elf);
    let a = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(a.total_bytes < MAX_STANDALONE_AOT_BYTES && a.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());
    eprintln!(
        "[elf_audit:rosen_vec_grad] stripped={} B debug=0 B rpaths=0",
        a.total_bytes
    );
    Ok(())
}

#[test]
fn pmu_scaling_rosenbrock_vjp_pullback_and_zero_alloc_newton() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    for (tag, src, fn_name, n_small, zero_heap) in [
        (
            "rosen_scalar_vjp",
            ROSEN_SCALAR_VJP,
            "bench_rosen_scalar",
            1_000usize,
            true,
        ),
        (
            "vjp_pullback_beta",
            VJP_PULLBACK_LOOP,
            "bench_vjp_pb",
            1_000usize,
            true,
        ),
        (
            "rosen_vec_grad",
            ROSEN_VEC_GRAD,
            "bench_rosen_vec",
            512usize,
            false,
        ),
    ] {
        let off = CompiledFn::build(tag, src, MiddleEndLevel::Off)?;
        let rel = CompiledFn::build(tag, src, MiddleEndLevel::Release)?;
        let (s_off, s_rel) = (off.sym(fn_name)?, rel.sym(fn_name)?);
        assert_eq!(
            off.call_i64_to_f64(&mut ctx, s_off, n_small).to_bits(),
            rel.call_i64_to_f64(&mut ctx, s_rel, n_small).to_bits(),
        );
        let before = check_scaling(
            &format!("{tag}_off"),
            n_small,
            5,
            |n| n,
            |&n| black_box(off.call_i64_to_f64(&mut ctx, s_off, n)),
        )?;
        let after = check_scaling(
            &format!("{tag}_rel"),
            n_small,
            5,
            |n| n,
            |&n| black_box(rel.call_i64_to_f64(&mut ctx, s_rel, n)),
        )?;
        after.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        assert!(after.work_ratio <= LINEAR_CAP && after.work_large < before.work_large);
        if zero_heap {
            after.assert_bytes(BytesExpectation::ExpectZero)?;
            assert_eq!((after.bytes_small, after.bytes_large), (0, 0));
        }
        assert_eq!(ctx.heap.live_objects(), 0);
        let sp = before.work_large as f64 / after.work_large.max(1) as f64;
        eprintln!(
            "[pmu:{tag}] {:?} 1x:{}->{} 8x:{}->{} speedup={sp:.2}x ratio={:.2}x bytes={}->{}",
            after.metric,
            before.work_small,
            after.work_small,
            before.work_large,
            after.work_large,
            after.work_ratio,
            after.bytes_small,
            after.bytes_large
        );
    }

    let mut sys = PolySystem::<TropicalU64>::with_vars(3);
    for (v, c, vars) in [
        (0u32, 5u64, vec![]),
        (0, 1, vec![PolyVar(1)]),
        (1, 2, vec![]),
        (1, 1, vec![PolyVar(2), PolyVar(2)]),
        (2, 1, vec![]),
        (2, 2, vec![PolyVar(0)]),
    ] {
        sys.push_term(PolyVar(v), PolyTerm::new(TropicalU64::Finite(c), vars))?;
    }
    let (exp_n, _) = solve_newton(&sys, NewtonConfig::default())?;
    assert_eq!(exp_n, solve_kleene_naive(&sys, 64)?.0);

    let (comp, g2l) = ([0usize, 1, 2], [0u32, 1, 2]);
    let mut vals = [TropicalU64::Inf; 3];
    let mut ws = NewtonWorkspace::<TropicalU64>::with_capacity(3, 3);
    let mut mat = [TropicalU64::Finite(2); 9];
    kleene_star_matrix_into(&mut mat, 3, &mut ws)?;

    let rep = check_scaling(
        "newton_workspace_zero_alloc",
        500,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for _ in 0..n {
                vals.fill(TropicalU64::Inf);
                if let Ok((_, true)) = solve_newton_scc_into(
                    &sys,
                    &comp,
                    &g2l,
                    &mut vals,
                    NewtonConfig::default(),
                    &mut ws,
                ) && let TropicalU64::Finite(w) = vals[0]
                {
                    acc = acc.wrapping_add(w);
                }
            }
            black_box(acc)
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(rep.work_ratio <= LINEAR_CAP && rep.bytes_small == 0 && rep.bytes_large == 0);
    assert_eq!(vals.as_slice(), exp_n.as_slice());
    eprintln!(
        "[pmu:newton_workspace] {:?} 1x={} 8x={} ratio={:.2}x bytes=0->0 B",
        rep.metric, rep.work_small, rep.work_large, rep.work_ratio
    );
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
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
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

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
            .is_err()
    );
    alloc_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(alloc_rep.bytes_large > alloc_rep.bytes_small);
    Ok(())
}
