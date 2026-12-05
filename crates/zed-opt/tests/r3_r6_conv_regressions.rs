//! Ring-R3 Round-6 convergence (`R3-R6-CONV`) `#1077` regressions for `zed-opt`:
//! - `R6-U1` Law 7 (`EmptyFold`): refuses out-of-`i64` `RangeMake` bounds
//!   (preventing silent `#intOverflow` -> `[]` miscompilation in live JIT) and
//!   refuses non-`i64`/atom `flags` (`inputs[1]`), while accepting valid empty
//!   `i64` ranges with `Grade::Proved` and live JIT parity;
//! - `R6-U3` Law 14 (`GenUnfoldingPeel`): refuses 1-parameter and 3-parameter
//!   step lambdas with `SCAN_FAST_OP_MASK == 0` (so the fast-op check cannot
//!   mask the arity check), while accepting 2-parameter step lambdas.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, find_disallowed_symbols, link_executable, rt_owned,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{LawConfig, apply_law};
use zed_rt::RtContext;
use zed_span::Span;
use zed_verify::{AlgebraLawId, Grade, LawReplayContext, replay_law_cert};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    ZirType, plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

const SCAN_FLAG_HAS_INIT: i64 = 16;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_rng_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))
}

fn eval_jit(module: &ZirModule) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    let jit = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
            atoms: AtomTable::default(),
        },
    )?;
    let mut ctx = RtContext::default();
    let entry = module.entry.ok_or("module missing entry")?;
    let out = jit.call_func_owned(entry, &mut ctx, &[])?;
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in JIT execution");
    Ok(text)
}

static AOT_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = AOT_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r6-l7-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn eval_aot_stripped(tag: &str, module: &ZirModule) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    let obj = emit_module_object(module, &rc, None, None, &AotConfig::default())?;
    let disallowed = find_disallowed_symbols(&obj.bytes, COMPILER_SYMBOL_DENYLIST)?;
    assert!(
        disallowed.is_empty(),
        "{tag}: unexpected compiler/kernel symbols in AOT object: {disallowed:?}"
    );
    let tmp = TempDir::new(tag)?;
    let bin = link_executable(&obj, &LinkConfig::new(tmp.0.join(tag)))?;
    assert!(bin.stripped, "{tag}: AOT binary must be stripped");
    assert!(
        bin.size_bytes < 1_000_000,
        "{tag}: stripped AOT ELF {} bytes >= 1 MB",
        bin.size_bytes
    );
    let out = Command::new(&bin.path).output()?;
    assert_eq!(
        out.status.code(),
        Some(0),
        "{tag}: AOT binary failed (stderr={})",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(String::from_utf8(out.stdout)?.trim().to_owned())
}

fn emit_add_lambda(b: &mut ModuleBuilder, rid: RegionId) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, res) = b.emit_prim(lr, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?;
    b.set_region_results(lr, &[res])?;
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int, ZirType::Int],
        results: vec![ZirType::Int],
    });
    Ok(b.emit_lambda(rid, lr, 2, 1, &[], fn_ty, sp())?.1)
}

#[test]
fn r6_u1_law7_refuses_out_of_i64_range_make_and_preserves_jit_int_overflow() -> TestRes {
    let mut interner = Interner::new();
    let cfg = LawConfig::release();
    let cases = [
        // Both endpoints overflow i64 (exclusive & inclusive).
        (
            false,
            Int::from(i64::MAX).add(&Int::from(2)),
            Int::from(i64::MAX).add(&Int::from(1)),
            0usize,
            "atom:2",
        ),
        (
            true,
            Int::from(i64::MAX).add(&Int::from(2)),
            Int::from(i64::MAX).add(&Int::from(1)),
            0,
            "atom:2",
        ),
        // `lo` overflows i64 while `hi` fits i64 (exercises `lo.to_i64().is_none()` alone).
        (
            false,
            Int::from(i64::MAX).add(&Int::one()),
            Int::zero(),
            0,
            "atom:2",
        ),
        // `lo` fits i64 while `hi` underflows i64 (exercises `hi.to_i64().is_none()` alone).
        (
            false,
            Int::zero(),
            Int::from(i64::MIN).sub(&Int::one()),
            0,
            "atom:2",
        ),
        // Positive control: in-range empty `5..<3` folds to `[]` and certifies `Proved`.
        (false, Int::from(5), Int::from(3), 1, "array:[]"),
        (true, Int::from(5), Int::from(4), 1, "array:[]"),
    ];

    for (inclusive, lo, hi, expect_rewrites, expect_jit) in cases {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("l7_rng_i64"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, c_lo) = b.emit_const(rid, ConstVal::Int(lo), f_int(), sp())?;
        let (_, c_hi) = b.emit_const(rid, ConstVal::Int(hi), f_int(), sp())?;
        let (_, rng) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive },
            &[c_lo, c_hi],
            f_rng_int(),
            sp(),
        )?;
        let (_, fl) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(SCAN_FLAG_HAS_INIT)),
            f_int(),
            sp(),
        )?;
        let add = emit_add_lambda(&mut b, rid)?;
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[rng, fl, add, z0],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let before = b.finish();
        let jit_before = eval_jit(&before)?;
        assert_eq!(jit_before, expect_jit);
        let res = apply_law(&before, &interner, AlgebraLawId::EmptyFold, &cfg)?;
        assert_eq!(res.stats.rewrites_applied, expect_rewrites);
        if expect_rewrites == 1 {
            let rep = replay_law_cert(
                &before,
                &res.module,
                &res.cert,
                &interner,
                &LawReplayContext::strict(),
            )?;
            assert_eq!(rep, Grade::Proved);
        }
        let jit_after = eval_jit(&res.module)?;
        assert_eq!(jit_after, expect_jit);
        if !inclusive && (expect_rewrites == 0 || expect_jit == "array:[]") {
            let tag = if expect_rewrites == 0 {
                "l7_overflow"
            } else {
                "l7_empty"
            };
            assert_eq!(eval_aot_stripped(tag, &res.module)?, expect_jit);
        }
    }
    Ok(())
}

#[test]
fn r6_u1_law7_refuses_non_i64_and_atom_flags() -> TestRes {
    let mut interner = Interner::new();
    let boom = interner.intern("boom");
    let cfg = LawConfig::release();
    let flag_cases = [
        (
            ConstVal::Atom(boom),
            EdgeFact::typed(ZirType::Atom(Some(boom))),
            0usize,
        ),
        (ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), 0usize),
        (
            ConstVal::Int(Int::from(i64::MAX).add(&Int::one())),
            f_int(),
            0usize,
        ),
        (ConstVal::Int(Int::from(SCAN_FLAG_HAS_INIT)), f_int(), 1),
    ];

    for (flag_val, flag_fact, expect_rewrites) in flag_cases {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("l7_flags"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, empty) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (_, fl) = b.emit_const(rid, flag_val, flag_fact, sp())?;
        let add = emit_add_lambda(&mut b, rid)?;
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[empty, fl, add, z0],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let before = b.finish();
        let res = apply_law(&before, &interner, AlgebraLawId::EmptyFold, &cfg)?;
        assert_eq!(res.stats.rewrites_applied, expect_rewrites);
        if expect_rewrites == 1 {
            let rep = replay_law_cert(
                &before,
                &res.module,
                &res.cert,
                &interner,
                &LawReplayContext::strict(),
            )?;
            assert_eq!(rep, Grade::Proved);
        }
    }
    Ok(())
}

/// Applies Law 14 to `PrefixScan([10, 20], HAS_INIT, step, 1)` where `step`
/// takes `n_params` `Int` parameters and returns its first one (with no
/// fast-op bits set so the arity check is directly exercised).
fn law14_rewrites_for_step_arity(n_params: u32) -> Result<usize, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(interner.intern("l14_arity"), &[], true, sp())?;
    b.set_entry(fid);
    let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, c20) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c10, c20], f_arr_int(), sp())?;
    let (_, fl) = b.emit_const(
        rid,
        ConstVal::Int(Int::from(SCAN_FLAG_HAS_INIT)),
        f_int(),
        sp(),
    )?;
    let specs: Vec<ParamSpec> = (0..n_params).map(|_| ParamSpec::new(f_int())).collect();
    let (lr, lp) = b.create_region(RegionKind::Lambda, &specs)?;
    b.set_region_results(lr, &[lp[0]])?;
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int; n_params as usize],
        results: vec![ZirType::Int],
    });
    let (_, step) = b.emit_lambda(rid, lr, n_params, 1, &[], fn_ty, sp())?;
    let (_, init) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, scan) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[arr, fl, step, init],
        f_arr_int(),
        sp(),
    )?;
    b.set_region_results(rid, &[scan])?;
    let res = apply_law(
        &b.finish(),
        &interner,
        AlgebraLawId::GenUnfoldingPeel,
        &LawConfig::release(),
    )?;
    Ok(res.stats.rewrites_applied)
}

#[test]
fn r6_u3_law14_refuses_step_arity_other_than_two_without_fast_op() -> TestRes {
    assert_eq!(law14_rewrites_for_step_arity(1)?, 0, "1-parameter step");
    assert_eq!(law14_rewrites_for_step_arity(3)?, 0, "3-parameter step");
    // Positive control: 2-parameter step peels cleanly.
    assert_eq!(law14_rewrites_for_step_arity(2)?, 1, "2-parameter step");
    Ok(())
}
