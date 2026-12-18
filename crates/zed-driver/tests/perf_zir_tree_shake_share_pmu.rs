//! Whole-Module ZIR Tree-Shaking & Sharing-Promotion Soundness/Size Verification:
//! 1. Demand-driven dead-const/dead-closure pruning + canonical ConstVal dedup (9 variants).
//! 2. UnboxedScalar non-contamination, hoisted `SharedLambdaCapture`, zero-seed fast path.
//! 3. 4-way differential parity (`zed-kernel` == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    `< 1 MB`, `0` compiler symbols, `0` debug bytes, `live_objects == 0`) + smaller ELF.
//! 4. Core-0 Hardware-PMU `1x -> 8x` scaling + `O(1)` `ExpectZero` + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{AotConfig, COMPILER_SYMBOL_DENYLIST, check_standalone_elf, emit_module_object};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, RunConfig, compile_source_with_mode, link_aot_object, run_jit,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ModuleRcPlan, NodeId, NodeKind, ParamSpec,
    PrimOp, PromoteKind, RcKind, RegionId, RegionKind, ShareMode, ShareRoots, TreeShakeRoots,
    ValueId, ZirError, ZirModule, ZirType, alpha_hash_module, analyze_share, plan_module_rc,
    tree_shake_module, validate_module, verify_share_plan,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
type RVal = Result<ValueId, ZirError>;
const SP: Span = Span::synthetic();

const MULTI_HELPER_APP: &str = r#"
dead_table_a(n: int) -> int = loop i {
  initial s = 0; initial k = 0; while k < n;
  a = (s + k * 7 + 13) mod 1000003; b = (a * 3 + 29) mod 1000003;
  s' = b + k; k' = k + 1; s'
};
dead_table_b(x: int) -> int = dead_table_a(x + 11) + dead_table_a(x + 23);
dead_table_c(x: int) -> int = dead_table_b(x * 2 + 1) + dead_table_b(x * 3 + 5);
dead_text(flag: bool) -> Utf8String = if flag { "unused-alpha-001" } else { "unused-beta-002" };
live_step(acc: int, k: int) -> int = (acc + k * 3 + 17) mod 1000003;
live_sum(n: int) -> int = loop i {
  initial s = 17; initial k = 0; while k < n;
  s' = live_step(s, k); k' = k + 1; s'
};
main() -> int = live_sum(64) + live_step(17, 5);
"#;

fn ef(t: ZirType) -> EdgeFact {
    EdgeFact::typed(t)
}
fn cv(b: &mut ModuleBuilder, r: RegionId, c: ConstVal, t: ZirType) -> RVal {
    Ok(b.emit_const(r, c, ef(t), SP)?.1)
}
fn ci(b: &mut ModuleBuilder, r: RegionId, v: i64) -> RVal {
    cv(b, r, ConstVal::Int(Int::from(v)), ZirType::Int)
}
fn cf(b: &mut ModuleBuilder, r: RegionId, v: f64) -> RVal {
    cv(b, r, ConstVal::F64(CanonF64::new(v)), ZirType::F64)
}
fn pr(b: &mut ModuleBuilder, r: RegionId, op: PrimOp, xs: &[ValueId], t: ZirType) -> RVal {
    Ok(b.emit_prim(r, op, xs, ef(t), SP)?.1)
}
fn aget(b: &mut ModuleBuilder, r: RegionId, a: ValueId, i: ValueId) -> RVal {
    pr(b, r, PrimOp::ArrayGet, &[a, i], ZirType::F64)
}
fn eq_dup(b: &mut ModuleBuilder, r: RegionId, c: ConstVal, t: ZirType) -> RVal {
    let x = cv(b, r, c.clone(), t.clone())?;
    let y = cv(b, r, c, t)?;
    pr(b, r, PrimOp::Eq, &[x, y], ZirType::Bool)
}
fn check_lin(r: &ScalingReport) -> TestRes {
    eprintln!(
        "[pmu] {} {:?} work={:.2}x bytes={:?}",
        r.name, r.metric, r.work_ratio, r.bytes_ratio
    );
    r.assert_work(WorkExpectation::Sublinear {
        max_ratio: PREFERRED_RATIO,
    })?;
    r.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(r.bytes_ratio.is_none_or(|b| b <= PREFERRED_RATIO));
    Ok(())
}

fn build_shake_workload(n: usize) -> Result<(ZirModule, Interner), ZirError> {
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let sym = interner.intern("tag_ok");
    let aty = ZirType::Atom(Some(sym));
    let fn_i = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let ps = [ParamSpec::new(ef(ZirType::Int))];

    let (dead_fid, dr, dp) = mb.begin_function(interner.intern("dead_fn"), &ps, false, SP)?;
    let d1 = ci(&mut mb, dr, 999)?;
    let d2 = pr(&mut mb, dr, PrimOp::Add, &[dp[0], d1], ZirType::Int)?;
    mb.set_region_results(dr, &[d2])?;

    let (main_fid, mr, mp) = mb.begin_function(interner.intern("main"), &ps, true, SP)?;
    mb.set_entry(main_fid);
    let mut acc = mp[0];
    let dead_samples = [
        (ConstVal::Unit, ZirType::Unit),
        (ConstVal::Bool(true), ZirType::Bool),
        (ConstVal::F32(CanonF32::new(1.5)), ZirType::F32),
        (
            ConstVal::Rat(Rat::new(Int::from(1), Int::from(3)).unwrap_or_default()),
            ZirType::Rat,
        ),
        (ConstVal::Str("dup".into()), ZirType::Str),
        (ConstVal::Bytes(vec![1, 2]), ZirType::Bytes),
        (ConstVal::Atom(sym), aty.clone()),
    ];
    for i in 0..n {
        let c_int = ci(&mut mb, mr, (i % 4) as i64)?;
        let _ = ci(&mut mb, mr, 50_000 + i as i64)?;
        for (c, t) in &dead_samples {
            let _ = cv(&mut mb, mr, c.clone(), t.clone())?;
        }
        let (lb, lp) = mb.create_region(RegionKind::Lambda, &ps)?;
        let t = ApplyTarget::Direct(dead_fid);
        let cd = mb.emit_apply(lb, t, &[lp[0]], &[ef(ZirType::Int)], SP)?.1[0];
        mb.set_region_results(lb, &[cd])?;
        let k = NodeKind::Lambda {
            body: lb,
            param_count: 1,
            result_count: 1,
        };
        let _ = mb.emit_node(mr, k, &[], &[ef(fn_i.clone())], SP)?;
        acc = pr(&mut mb, mr, PrimOp::Add, &[acc, c_int], ZirType::Int)?;
    }

    let (pz, nz, pz2) = (
        cf(&mut mb, mr, 0.0)?,
        cf(&mut mb, mr, -0.0)?,
        cf(&mut mb, mr, 0.0)?,
    );
    let f1 = pr(&mut mb, mr, PrimOp::Add, &[pz, nz], ZirType::F64)?;
    let f2 = pr(&mut mb, mr, PrimOp::Add, &[f1, pz2], ZirType::F64)?;
    let outs = [
        acc,
        f2,
        eq_dup(&mut mb, mr, ConstVal::Str("live_s".into()), ZirType::Str)?,
        eq_dup(&mut mb, mr, ConstVal::Bytes(vec![7, 8]), ZirType::Bytes)?,
        eq_dup(&mut mb, mr, ConstVal::Atom(sym), aty)?,
        eq_dup(&mut mb, mr, ConstVal::Unit, ZirType::Unit)?,
    ];
    mb.set_region_results(mr, &outs)?;
    Ok((mb.finish(), interner))
}

struct ShareCase {
    module: ZirModule,
    roots: ShareRoots,
    shared_src: ValueId,
    local_scratch: ValueId,
    local_closure: ValueId,
    local_cap_arr: ValueId,
    shared_lam_nid: NodeId,
    outer_arr: ValueId,
}

fn build_share_workload(n: usize) -> Result<ShareCase, ZirError> {
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let arr_t = ZirType::Array(Box::new(ZirType::F64));
    let fn_f = ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    };
    let ps_f = [ParamSpec::new(ef(ZirType::F64))];
    let ps_a = [ParamSpec::new(ef(arr_t.clone()))];
    let (fid, mr, mp) = mb.begin_function(interner.intern("main"), &ps_a, true, SP)?;
    mb.set_entry(fid);
    let (shared_src, idx0, zf) = (mp[0], ci(&mut mb, mr, 0)?, cf(&mut mb, mr, 1.0)?);

    let mut local_scratch = pr(&mut mb, mr, PrimOp::ArrayMake, &[zf], arr_t.clone())?;
    for _ in 0..n {
        let e = aget(&mut mb, mr, shared_src, idx0)?;
        let ins = [local_scratch, idx0, e];
        local_scratch = pr(&mut mb, mr, PrimOp::ArraySet, &ins, arr_t.clone())?;
    }

    let local_cap_arr = pr(&mut mb, mr, PrimOp::ArrayMake, &[zf], arr_t.clone())?;
    let (loc_lb, loc_lp) = mb.create_region(RegionKind::Lambda, &ps_f)?;
    let ce = aget(&mut mb, loc_lb, local_cap_arr, idx0)?;
    let cs = pr(&mut mb, loc_lb, PrimOp::Add, &[loc_lp[0], ce], ZirType::F64)?;
    mb.set_region_results(loc_lb, &[cs])?;
    let lk = NodeKind::Lambda {
        body: loc_lb,
        param_count: 1,
        result_count: 1,
    };
    let local_closure = mb.emit_node(mr, lk, &[], &[ef(fn_f.clone())], SP)?.1[0];
    let s_arg = aget(&mut mb, mr, shared_src, idx0)?;
    let _ = mb.emit_apply(
        mr,
        ApplyTarget::Indirect,
        &[local_closure, s_arg],
        &[ef(ZirType::F64)],
        SP,
    )?;

    let outer_arr = pr(&mut mb, mr, PrimOp::ArrayMake, &[zf], arr_t)?;
    let (sh_lb, sh_lp) = mb.create_region(RegionKind::Lambda, &ps_f)?;
    let mut acc_sh = sh_lp[0];
    for _ in 0..3 {
        let r = aget(&mut mb, sh_lb, outer_arr, idx0)?;
        acc_sh = pr(&mut mb, sh_lb, PrimOp::Add, &[acc_sh, r], ZirType::F64)?;
    }
    mb.set_region_results(sh_lb, &[acc_sh])?;
    let sk = NodeKind::Lambda {
        body: sh_lb,
        param_count: 1,
        result_count: 1,
    };
    let (shared_lam_nid, sh_outs) = mb.emit_node(mr, sk, &[], &[ef(fn_f)], SP)?;
    let shared_lam_val = sh_outs[0];
    mb.set_region_results(mr, &[local_scratch, shared_lam_val])?;

    let mut roots = ShareRoots::default();
    roots.shared_values.extend([shared_src, shared_lam_val]);
    Ok(ShareCase {
        module: mb.finish(),
        roots,
        shared_src,
        local_scratch,
        local_closure,
        local_cap_arr,
        shared_lam_nid,
        outer_arr,
    })
}

fn build_and_audit_elf(
    m: &ZirModule,
    rc: &ModuleRcPlan,
    u: &CompiledUnit,
    tag: &str,
) -> Result<(usize, u64, u64), Box<dyn Error>> {
    let obj = emit_module_object(
        m,
        rc,
        Some(&u.sources),
        Some(&u.interner),
        &AotConfig::default(),
    )?;
    let p = std::env::temp_dir().join(format!("zed_shake_{tag}_{}.elf", std::process::id()));
    let _ = fs::remove_file(&p);
    let mut bc = BuildConfig::new(p.clone());
    bc.strip = true;
    let _ = link_aot_object(&obj, &bc)?;
    let bytes = fs::read(&p)?;
    let _ = fs::remove_file(&p);
    let cap = Some(MAX_STANDALONE_AOT_BYTES);
    let a = check_standalone_elf(&bytes, COMPILER_SYMBOL_DENYLIST, cap)?;
    assert!(a.total_bytes < MAX_STANDALONE_AOT_BYTES && a.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());
    Ok((obj.bytes.len(), a.total_bytes, a.text_bytes))
}

#[test]
fn tree_shake_prunes_dead_closures_and_dedups_all_const_variants() -> TestRes {
    let (raw, interner) = build_shake_workload(24)?;
    let (shaken, stats) = tree_shake_module(&raw, &TreeShakeRoots::EntryAndExported)?;
    validate_module(&shaken)?;
    assert_eq!(shaken.funcs.len(), 1);
    assert!(stats.funcs_removed == 1 && stats.nodes_removed > 24);
    assert!(shaken.consts.len() < raw.consts.len());
    let f64_bits: Vec<u64> = shaken
        .consts
        .as_slice()
        .iter()
        .filter_map(|c| match c {
            ConstVal::F64(v) => Some(v.to_bits()),
            _ => None,
        })
        .collect();
    assert!(f64_bits.contains(&0.0_f64.to_bits()) && f64_bits.contains(&(-0.0_f64).to_bits()));

    let (shaken2, stats2) = tree_shake_module(&shaken, &TreeShakeRoots::EntryAndExported)?;
    assert!(stats2.funcs_removed == 0 && stats2.nodes_removed == 0 && stats2.regions_removed == 0);
    assert_eq!(
        alpha_hash_module(&shaken, &interner)?,
        alpha_hash_module(&shaken2, &interner)?
    );

    let mut with_dead = shaken.clone();
    with_dead.consts.push(ConstVal::Str("orphan".into()));
    let (compacted, c_stats) = tree_shake_module(&with_dead, &TreeShakeRoots::EntryAndExported)?;
    assert_eq!(compacted.consts.len(), shaken.consts.len());
    assert_eq!(c_stats.funcs_removed, 0);
    validate_module(&compacted)?;
    Ok(())
}

#[test]
fn share_scalar_projection_hoisted_outer_ref_and_soundness() -> TestRes {
    let sc = build_share_workload(8)?;
    let plan = analyze_share(&sc.module, &sc.roots)?;
    verify_share_plan(&sc.module, &sc.roots, &plan)?;
    assert_eq!(plan.value_mode(sc.shared_src), ShareMode::MaybeShared);
    assert_eq!(plan.value_mode(sc.local_scratch), ShareMode::Local);
    assert_eq!(
        plan.rc_kind(&sc.module, sc.local_scratch),
        RcKind::NonAtomic
    );
    assert_eq!(plan.value_mode(sc.local_closure), ShareMode::Local);
    assert_eq!(plan.value_mode(sc.local_cap_arr), ShareMode::Local);
    assert_eq!(plan.value_mode(sc.outer_arr), ShareMode::MaybeShared);

    let hoisted: Vec<_> = plan
        .promote_to_atomic
        .iter()
        .filter(|s| s.kind == PromoteKind::SharedLambdaCapture && s.value == sc.outer_arr)
        .collect();
    assert_eq!(hoisted.len(), 1);
    assert_eq!(hoisted[0].node, Some(sc.shared_lam_nid));

    let mut bad = plan.clone();
    bad.promote_to_atomic.clear();
    assert!(verify_share_plan(&sc.module, &sc.roots, &bad).is_err());

    let seq = analyze_share(&sc.module, &ShareRoots::default())?;
    verify_share_plan(&sc.module, &ShareRoots::default(), &seq)?;
    assert_eq!(seq.stats(&sc.module).shared_heap_values, 0);
    assert!(seq.promote_to_atomic.is_empty());
    Ok(())
}

#[test]
fn whole_module_tree_shake_4way_parity_and_smaller_stripped_elf() -> TestRes {
    let cfg = CompileConfig::default();
    let unit = compile_source_with_mode("app", MULTI_HELPER_APP, cfg, DotAssign)?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0);
    let oc = OracleConfig::default();
    let d = verify_differential_with_mode("app", MULTI_HELPER_APP, &oc, DotAssign)?;
    assert_eq!(
        [
            &d.kernel_canonical,
            &d.jit_pre_pe_canonical,
            &d.jit_post_pe_canonical,
            &d.aot_canonical
        ],
        [&jit_out.canonical; 4],
    );
    assert!(d.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let off_cfg = CompileConfig::at(MiddleEndLevel::Off);
    let off = compile_source_with_mode("app_off", MULTI_HELPER_APP, off_cfg, DotAssign)?;
    let res = off.staged.residual.as_ref().ok_or("no residual")?;
    let pre_res = &res.residual_module;
    let (pre_obj, pre_elf, pre_text) =
        build_and_audit_elf(pre_res, &res.residual_rc_plan, &off, "raw")?;
    let entry = pre_res.entry.ok_or("no entry")?;
    let (shaken, stats) = tree_shake_module(pre_res, &TreeShakeRoots::Explicit(vec![entry]))?;
    assert!(shaken.funcs.len() < pre_res.funcs.len() && shaken.nodes.len() < pre_res.nodes.len());
    assert!(shaken.consts.len() < pre_res.consts.len());
    let post_rc = plan_module_rc(&shaken)?;
    let (post_obj, post_elf, post_text) = build_and_audit_elf(&shaken, &post_rc, &off, "shaken")?;
    eprintln!(
        "[shake_elf] canonical={} rm_f={} rm_n={} obj={}->{}B text={}->{}B elf={}->{}B",
        d.aot_canonical,
        stats.funcs_removed,
        stats.nodes_removed,
        pre_obj,
        post_obj,
        pre_text,
        post_text,
        pre_elf,
        post_elf
    );
    assert!(post_obj < pre_obj && post_text <= pre_text && post_elf <= pre_elf);
    Ok(())
}

#[test]
fn tree_shake_and_share_pmu_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    let r1 = check_scaling(
        "tree_shake_dead_closures_dedup_64_to_512",
        64,
        512,
        |n| build_shake_workload(n).ok().map(|(m, _)| m),
        |m| {
            if let Some(m) = m
                && let Ok((o, s)) = tree_shake_module(m, &TreeShakeRoots::EntryAndExported)
            {
                black_box((o.consts.len(), s.nodes_removed));
            }
        },
    )?;
    check_lin(&r1)?;
    let r2 = check_scaling(
        "share_scalar_proj_hoist_64_to_512",
        64,
        512,
        |n| build_share_workload(n).ok(),
        |sc| {
            if let Some(sc) = sc
                && let Ok(p) = analyze_share(&sc.module, &sc.roots)
            {
                let ok = verify_share_plan(&sc.module, &sc.roots, &p).is_ok();
                black_box((ok, p.promote_to_atomic.len()));
            }
        },
    )?;
    check_lin(&r2)?;
    let o1 = check_scaling(
        "share_value_mode_query_o1",
        64,
        512,
        |n| {
            let sc = build_share_workload(n).ok()?;
            Some((analyze_share(&sc.module, &sc.roots).ok()?, sc.local_scratch))
        },
        |p| {
            if let Some((plan, val)) = p {
                let mut acc = 0usize;
                for _ in 0..4096 {
                    let m = black_box(plan).value_mode(black_box(*val));
                    acc += usize::from(m == ShareMode::Local);
                }
                black_box(acc);
            }
        },
    )?;
    eprintln!(
        "[pmu] {} {:?} work={:.2}x bytes={:?}",
        o1.name, o1.metric, o1.work_ratio, o1.bytes_ratio
    );
    o1.assert_bytes(BytesExpectation::ExpectZero)?;
    o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    let qw = check_scaling(
        "neg_ctrl_quad_work",
        64,
        512,
        |n| n,
        |&n| {
            let mut a = 0u64;
            for i in 0..n {
                for j in 0..n {
                    a = a.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(a);
        },
    );
    assert!(matches!(qw, Err(BenchError::WorkLimitExceeded { .. })));
    let qb = check_scaling(
        "neg_ctrl_quad_bytes",
        16,
        128,
        |n| n,
        |&n| {
            black_box((0..(n * n) as u64).collect::<Vec<u64>>().len());
        },
    );
    assert!(matches!(
        qb,
        Err(BenchError::BytesLimitExceeded { .. }) | Err(BenchError::WorkLimitExceeded { .. })
    ));
    let ua = check_scaling(
        "neg_ctrl_unexpected_alloc",
        16,
        128,
        |n| n,
        |&n| {
            black_box((0..n as u64).collect::<Vec<u64>>().len());
        },
    )?;
    assert!(matches!(
        ua.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
