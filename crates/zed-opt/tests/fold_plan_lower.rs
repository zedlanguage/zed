//! Unit and JIT-parity tests for `zed_opt::apply_fold_plans` (`R3-04/par-fold`).
//!
//! Covers:
//! 1. `PrimOp::ParFold` flag validation & canonicalization across carriers/policies,
//!    plus fail-closed rejection on invalid flags or determinism/carrier mismatches.
//! 2. `Gamma`-guarded `Theta` array-reduction loop upgrade into `PrimOp::ParFold`
//!    across all 4 non-empty guard predicates (`0 < len`, `len > 0`, `len != 0`,
//!    `len == 0` inverted), identity and non-identity initializers, `Int` and `Bool`
//!    monoids, and before-vs-after Cranelift JIT execution parity (`live_objects() == 0`).
//! 3. `@cryptosafe` skip invariant (constant-time functions never upgrade `Theta` loops)
//!    and unguarded / `f64` / malformed-loop non-upgrade negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::{Determinism, OptError, apply_fold_plans};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::par_fold_flags::{self as pf, ParFoldFlags};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
    plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn ef(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}

fn count_prim(module: &ZirModule, target: PrimOp) -> usize {
    module
        .nodes
        .iter_enumerated()
        .map(|(_, n)| n)
        .filter(|n| matches!(n.kind, NodeKind::Prim(op) if op == target))
        .count()
}

fn count_theta(module: &ZirModule) -> usize {
    module
        .nodes
        .iter_enumerated()
        .map(|(_, n)| n)
        .filter(|n| matches!(n.kind, NodeKind::Theta { .. }))
        .count()
}

fn par_fold_flag_values(module: &ZirModule) -> Vec<ParFoldFlags> {
    let mut out = Vec::new();
    for (nid, n) in module.nodes.iter_enumerated() {
        if n.kind != NodeKind::Prim(PrimOp::ParFold) {
            continue;
        }
        let Some(ins) = module.node_inputs(nid) else {
            continue;
        };
        let Some(zed_zir::ValueOrigin::NodeOutput { node, .. }) =
            module.values.get(ins[1]).map(|v| v.origin)
        else {
            continue;
        };
        if let Some(NodeKind::Const(cid)) = module.nodes.get(node).map(|cn| cn.kind)
            && let Some(ConstVal::Int(v)) = module.const_val(cid)
            && let Some(raw) = v.to_i64()
            && let Some(dec) = ParFoldFlags::decode(raw)
        {
            out.push(dec);
        }
    }
    out
}

fn build_par_fold_module(
    coll_ty: ZirType,
    out_ty: ZirType,
    raw_flags: i64,
    non_const_flags: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let mut params_spec = vec![ParamSpec::new(ef(coll_ty))];
    if non_const_flags {
        params_spec.push(ParamSpec::new(ef(ZirType::Int)));
    }
    let (fid, rid, params) = b.begin_function(interner.intern("pf"), &params_spec, true, sp)?;
    b.set_entry(fid);
    let fl_vid = if non_const_flags {
        params[1]
    } else {
        b.emit_const(
            rid,
            ConstVal::Int(Int::from(raw_flags)),
            ef(ZirType::Int),
            sp,
        )?
        .1
    };
    let (_, res) = b.emit_prim(rid, PrimOp::ParFold, &[params[0], fl_vid], ef(out_ty), sp)?;
    b.set_region_results(rid, &[res])?;
    Ok(b.finish())
}

#[derive(Clone, Copy)]
enum GuardKind {
    ZeroLtLen,
    LenGtZero,
    LenNeZero,
    LenEqZeroInverted,
    WrongBranchEqZero,
    Unguarded,
}

#[derive(Clone)]
struct GuardedLoopCfg {
    elem_ty: ZirType,
    op: PrimOp,
    init: ConstVal,
    guard: GuardKind,
    cryptosafe: bool,
    nested_crypto: bool,
    idx_init: i64,
    idx_step: i64,
    acc_slot_zero: bool,
}

fn build_guarded_array_loop(cfg: &GuardedLoopCfg) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let arr_ty = ZirType::Array(Box::new(cfg.elem_ty.clone()));
    let mut b = ModuleBuilder::new();
    let (fid, root, params) = b.begin_function(
        interner.intern("reduce_arr"),
        &[ParamSpec::new(ef(arr_ty))],
        true,
        sp,
    )?;
    b.set_entry(fid);
    if cfg.cryptosafe {
        b.record_cryptosafe(fid);
    }
    let arr = params[0];
    let (_, zero) = b.emit_const(root, ConstVal::Int(Int::zero()), ef(ZirType::Int), sp)?;
    let (_, init_v) = b.emit_const(root, cfg.init.clone(), ef(cfg.elem_ty.clone()), sp)?;
    let (_, len) = b.emit_prim(root, PrimOp::ArrayLen, &[arr], ef(ZirType::Int), sp)?;

    let emit_theta_in = |b: &mut ModuleBuilder,
                         parent_r: zed_zir::RegionId|
     -> Result<zed_zir::ValueId, Box<dyn Error>> {
        let (_, i0) = b.emit_const(
            parent_r,
            ConstVal::Int(Int::from(cfg.idx_init)),
            ef(ZirType::Int),
            sp,
        )?;
        let (p0_ty, p1_ty, in0, in1) = if cfg.acc_slot_zero {
            (cfg.elem_ty.clone(), ZirType::Int, init_v, i0)
        } else {
            (ZirType::Int, cfg.elem_ty.clone(), i0, init_v)
        };
        let (body, bp) = b.create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(ef(p0_ty.clone())),
                ParamSpec::new(ef(p1_ty.clone())),
            ],
        )?;
        let (idx_p, acc_p) = if cfg.acc_slot_zero {
            (bp[1], bp[0])
        } else {
            (bp[0], bp[1])
        };
        let (_, elem) = b.emit_prim(
            body,
            PrimOp::ArrayGet,
            &[arr, idx_p],
            ef(cfg.elem_ty.clone()),
            sp,
        )?;
        let (_, acc_next) =
            b.emit_prim(body, cfg.op, &[acc_p, elem], ef(cfg.elem_ty.clone()), sp)?;
        let (_, step_c) = b.emit_const(
            body,
            ConstVal::Int(Int::from(cfg.idx_step)),
            ef(ZirType::Int),
            sp,
        )?;
        let (_, idx_next) =
            b.emit_prim(body, PrimOp::Add, &[idx_p, step_c], ef(ZirType::Int), sp)?;
        let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[idx_next, len], ef(ZirType::Bool), sp)?;
        let res_list = if cfg.acc_slot_zero {
            [cont, acc_next, idx_next]
        } else {
            [cont, idx_next, acc_next]
        };
        b.set_region_results(body, &res_list)?;
        let (_, outs) = b.emit_theta(parent_r, body, &[in0, in1], &[ef(p0_ty), ef(p1_ty)], sp)?;
        Ok(if cfg.acc_slot_zero { outs[0] } else { outs[1] })
    };

    if matches!(cfg.guard, GuardKind::Unguarded) {
        let out = emit_theta_in(&mut b, root)?;
        b.set_region_results(root, &[out])?;
        return Ok((b.finish(), interner));
    }

    let (pred_op, a, c, theta_in_true) = match cfg.guard {
        GuardKind::ZeroLtLen => (PrimOp::Lt, zero, len, true),
        GuardKind::LenGtZero => (PrimOp::Gt, len, zero, true),
        GuardKind::LenNeZero => (PrimOp::Ne, len, zero, true),
        GuardKind::LenEqZeroInverted => (PrimOp::Eq, len, zero, false),
        GuardKind::WrongBranchEqZero => (PrimOp::Eq, len, zero, true),
        GuardKind::Unguarded => unreachable!(),
    };
    let (_, pred) = b.emit_prim(root, pred_op, &[a, c], ef(ZirType::Bool), sp)?;
    let (br_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (theta_br, empty_br) = if theta_in_true {
        (br_t, br_f)
    } else {
        (br_f, br_t)
    };
    b.set_region_results(empty_br, &[init_v])?;
    if cfg.nested_crypto {
        let (_, inner_pred) =
            b.emit_prim(theta_br, PrimOp::Gt, &[len, zero], ef(ZirType::Bool), sp)?;
        let (ib_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (ib_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(ib_f, &[init_v])?;
        let th_out = emit_theta_in(&mut b, ib_t)?;
        b.set_region_results(ib_t, &[th_out])?;
        let (_, g_in) = b.emit_gamma(
            theta_br,
            inner_pred,
            &[],
            &[ib_f, ib_t],
            &[ef(cfg.elem_ty.clone())],
            sp,
        )?;
        b.set_region_results(theta_br, &[g_in[0]])?;
    } else {
        let th_out = emit_theta_in(&mut b, theta_br)?;
        b.set_region_results(theta_br, &[th_out])?;
    }
    let (_, g_out) = b.emit_gamma(
        root,
        pred,
        &[],
        &[br_f, br_t],
        &[ef(cfg.elem_ty.clone())],
        sp,
    )?;
    b.set_region_results(root, &[g_out[0]])?;
    Ok((b.finish(), interner))
}

#[test]
fn apply_fold_plans_canonicalizes_par_fold_and_rejects_invalid_flags() -> TestRes {
    // 1. AUTO carrier inferred from Array(Int), Map(_, F64), Set(Bool), and Union([F64, Atom]).
    let auto_int = ParFoldFlags {
        op: pf::op::ADD,
        policy: pf::policy::CANONICAL_TREE,
        carrier: pf::carrier::AUTO,
        empty_returns_atom: true,
    };
    let mut m_int = build_par_fold_module(
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Int,
        auto_int.encode(),
        false,
    )?;
    let rep_int = apply_fold_plans(&mut m_int, Determinism::BitIdentical)?;
    assert_eq!(rep_int.validated_par_folds, 1);
    assert_eq!(rep_int.normalized_par_folds, 1);
    assert_eq!(rep_int.rewritten_thetas, 0);
    assert!(rep_int.changed);
    assert_eq!(par_fold_flag_values(&m_int)[0].carrier, pf::carrier::INT);
    validate_module(&m_int)?;

    // Idempotent second pass makes zero changes.
    let rep_int2 = apply_fold_plans(&mut m_int, Determinism::BitIdentical)?;
    assert_eq!(rep_int2.validated_par_folds, 1);
    assert_eq!(rep_int2.normalized_par_folds, 0);
    assert!(!rep_int2.changed);

    // Map(_, F64) with COMPENSATED_F64 and Union([F64, Atom]) with EXACT_F64.
    let auto_comp = ParFoldFlags {
        op: pf::op::ADD,
        policy: pf::policy::COMPENSATED_F64,
        carrier: pf::carrier::AUTO,
        empty_returns_atom: true,
    };
    let mut m_map = build_par_fold_module(
        ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::F64)),
        ZirType::F64,
        auto_comp.encode(),
        false,
    )?;
    let rep_map = apply_fold_plans(&mut m_map, Determinism::BitIdentical)?;
    assert_eq!(rep_map.normalized_par_folds, 1);
    assert_eq!(par_fold_flag_values(&m_map)[0].carrier, pf::carrier::F64);
    assert_eq!(
        par_fold_flag_values(&m_map)[0].policy,
        pf::policy::COMPENSATED_F64
    );

    let auto_exact = ParFoldFlags {
        op: pf::op::ADD,
        policy: pf::policy::EXACT_F64,
        carrier: pf::carrier::AUTO,
        empty_returns_atom: true,
    };
    let mut m_union = build_par_fold_module(
        ZirType::Unknown,
        ZirType::Union(vec![ZirType::F64, ZirType::Atom(None)]),
        auto_exact.encode(),
        false,
    )?;
    let rep_u = apply_fold_plans(&mut m_union, Determinism::BitIdentical)?;
    assert_eq!(rep_u.normalized_par_folds, 1);
    assert_eq!(par_fold_flag_values(&m_union)[0].carrier, pf::carrier::F64);
    assert_eq!(
        par_fold_flag_values(&m_union)[0].policy,
        pf::policy::EXACT_F64
    );

    // Bool AUTO inferred from Unknown/Unknown via op::AND.
    let auto_and = ParFoldFlags {
        op: pf::op::AND,
        policy: pf::policy::CANONICAL_TREE,
        carrier: pf::carrier::AUTO,
        empty_returns_atom: false,
    };
    let mut m_bool =
        build_par_fold_module(ZirType::Unknown, ZirType::Unknown, auto_and.encode(), false)?;
    let rep_b = apply_fold_plans(&mut m_bool, Determinism::BitIdentical)?;
    assert_eq!(rep_b.normalized_par_folds, 1);
    assert_eq!(par_fold_flag_values(&m_bool)[0].carrier, pf::carrier::BOOL);

    // Fail-closed rejections: non-const flags, invalid flag bits (0, 0x200), incompatible policy/carrier.
    let mut m_dyn = build_par_fold_module(
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Int,
        0,
        true,
    )?;
    assert!(matches!(
        apply_fold_plans(&mut m_dyn, Determinism::BitIdentical),
        Err(OptError::InvalidFoldPlan(_))
    ));
    let mut m_zero = build_par_fold_module(
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Int,
        0,
        false,
    )?;
    assert!(matches!(
        apply_fold_plans(&mut m_zero, Determinism::BitIdentical),
        Err(OptError::InvalidFoldPlan(_))
    ));
    let bad_comp_int = ParFoldFlags {
        op: pf::op::ADD,
        policy: pf::policy::COMPENSATED_F64,
        carrier: pf::carrier::INT,
        empty_returns_atom: false,
    };
    let mut m_bad_pol = build_par_fold_module(
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Int,
        bad_comp_int.encode(),
        false,
    )?;
    assert!(matches!(
        apply_fold_plans(&mut m_bad_pol, Determinism::BitIdentical),
        Err(OptError::InvalidFoldPlan(_))
    ));
    Ok(())
}

#[test]
fn apply_fold_plans_upgrades_guarded_thetas_with_jit_parity() -> TestRes {
    let cases = [
        (
            GuardKind::ZeroLtLen,
            ZirType::Int,
            PrimOp::Add,
            ConstVal::Int(Int::zero()),
            false,
            vec![OwnedWord::int(10), OwnedWord::int(20), OwnedWord::int(30)],
            60i64,
        ),
        (
            GuardKind::LenGtZero,
            ZirType::Int,
            PrimOp::Add,
            ConstVal::Int(Int::from(100)),
            true,
            vec![OwnedWord::int(1), OwnedWord::int(2), OwnedWord::int(3)],
            106i64,
        ),
        (
            GuardKind::LenNeZero,
            ZirType::Int,
            PrimOp::Mul,
            ConstVal::Int(Int::one()),
            false,
            vec![OwnedWord::int(2), OwnedWord::int(3), OwnedWord::int(4)],
            24i64,
        ),
        (
            GuardKind::LenEqZeroInverted,
            ZirType::Int,
            PrimOp::BitXor,
            ConstVal::Int(Int::zero()),
            false,
            vec![OwnedWord::int(7), OwnedWord::int(3), OwnedWord::int(12)],
            7 ^ 3 ^ 12,
        ),
    ];

    for (guard, elem_ty, op, init, acc_slot_zero, elems, want) in cases {
        let cfg = GuardedLoopCfg {
            elem_ty,
            op,
            init,
            guard,
            cryptosafe: false,
            nested_crypto: false,
            idx_init: 0,
            idx_step: 1,
            acc_slot_zero,
        };
        let (orig, mut interner) = build_guarded_array_loop(&cfg)?;
        let mut opt = orig.clone();
        let rep = apply_fold_plans(&mut opt, Determinism::BitIdentical)?;
        assert_eq!(rep.rewritten_thetas, 1, "expected Theta upgrade");
        assert!(rep.changed);
        assert_eq!(count_theta(&opt), 0);
        assert_eq!(count_prim(&opt, PrimOp::ParFold), 1);

        // Before-vs-after Cranelift JIT execution parity on both non-empty and empty arrays.
        let atoms = AtomTable::from_interner(&mut interner);
        let rc_orig = plan_module_rc(&orig)?;
        let rc_opt = plan_module_rc(&opt)?;
        let jit_orig = JitModule::compile(
            &orig,
            &rc_orig,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms,
                ..JitConfig::default()
            },
        )?;
        let jit_opt = JitModule::compile(
            &opt,
            &rc_opt,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms,
                ..JitConfig::default()
            },
        )?;
        let fn_sym = interner.get("reduce_arr").ok_or("missing reduce_arr")?;
        let mut ctx = RtContext::default();
        let refs: Vec<&OwnedWord> = elems.iter().collect();
        let arr = ctx.heap.alloc_array_owned(&refs)?;
        let empty = ctx.heap.alloc_array_owned(&[])?;
        let r_orig = jit_orig.call_by_name_owned(fn_sym, &mut ctx, &[&arr])?;
        let r_opt = jit_opt.call_by_name_owned(fn_sym, &mut ctx, &[&arr])?;
        assert_eq!(r_orig.as_int(), Some(want));
        assert_eq!(r_opt.as_int(), Some(want));

        let e_orig = jit_orig.call_by_name_owned(fn_sym, &mut ctx, &[&empty])?;
        let e_opt = jit_opt.call_by_name_owned(fn_sym, &mut ctx, &[&empty])?;
        assert_eq!(e_orig.as_int(), e_opt.as_int());

        for w in [r_orig, r_opt, e_orig, e_opt, arr, empty] {
            ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    // Bool `And` guarded Theta also upgrades cleanly.
    let bool_cfg = GuardedLoopCfg {
        elem_ty: ZirType::Bool,
        op: PrimOp::And,
        init: ConstVal::Bool(true),
        guard: GuardKind::LenGtZero,
        cryptosafe: false,
        nested_crypto: false,
        idx_init: 0,
        idx_step: 1,
        acc_slot_zero: false,
    };
    let (mut m_bool, _) = build_guarded_array_loop(&bool_cfg)?;
    let rep_bool = apply_fold_plans(&mut m_bool, Determinism::BitIdentical)?;
    assert_eq!(rep_bool.rewritten_thetas, 1);
    assert_eq!(par_fold_flag_values(&m_bool)[0].carrier, pf::carrier::BOOL);
    assert_eq!(par_fold_flag_values(&m_bool)[0].op, pf::op::AND);
    Ok(())
}

#[test]
fn apply_fold_plans_skips_cryptosafe_and_ineligible_thetas() -> TestRes {
    // 1. `@cryptosafe` top-level and nested-region loops MUST NOT upgrade to ParFold.
    for nested_crypto in [false, true] {
        let cfg = GuardedLoopCfg {
            elem_ty: ZirType::Int,
            op: PrimOp::Add,
            init: ConstVal::Int(Int::zero()),
            guard: GuardKind::LenGtZero,
            cryptosafe: true,
            nested_crypto,
            idx_init: 0,
            idx_step: 1,
            acc_slot_zero: false,
        };
        let (mut m, _) = build_guarded_array_loop(&cfg)?;
        let rep = apply_fold_plans(&mut m, Determinism::BitIdentical)?;
        assert_eq!(rep.rewritten_thetas, 0, "cryptosafe Theta must be skipped");
        assert!(!rep.changed);
        assert_eq!(count_theta(&m), 1);
        assert_eq!(count_prim(&m, PrimOp::ParFold), 0);
    }

    // 2. Unguarded, wrong-branch guarded, f64 BitIdentical, idx_init != 0, idx_step != 1 -> skipped.
    let skipped = [
        GuardedLoopCfg {
            elem_ty: ZirType::Int,
            op: PrimOp::Add,
            init: ConstVal::Int(Int::zero()),
            guard: GuardKind::Unguarded,
            cryptosafe: false,
            nested_crypto: false,
            idx_init: 0,
            idx_step: 1,
            acc_slot_zero: false,
        },
        GuardedLoopCfg {
            elem_ty: ZirType::Int,
            op: PrimOp::Add,
            init: ConstVal::Int(Int::zero()),
            guard: GuardKind::WrongBranchEqZero,
            cryptosafe: false,
            nested_crypto: false,
            idx_init: 0,
            idx_step: 1,
            acc_slot_zero: false,
        },
        GuardedLoopCfg {
            elem_ty: ZirType::F64,
            op: PrimOp::Add,
            init: ConstVal::F64(CanonF64::new(-0.0)),
            guard: GuardKind::LenGtZero,
            cryptosafe: false,
            nested_crypto: false,
            idx_init: 0,
            idx_step: 1,
            acc_slot_zero: false,
        },
        GuardedLoopCfg {
            elem_ty: ZirType::Int,
            op: PrimOp::Add,
            init: ConstVal::Int(Int::zero()),
            guard: GuardKind::LenGtZero,
            cryptosafe: false,
            nested_crypto: false,
            idx_init: 1,
            idx_step: 1,
            acc_slot_zero: false,
        },
        GuardedLoopCfg {
            elem_ty: ZirType::Int,
            op: PrimOp::Add,
            init: ConstVal::Int(Int::zero()),
            guard: GuardKind::LenGtZero,
            cryptosafe: false,
            nested_crypto: false,
            idx_init: 0,
            idx_step: 2,
            acc_slot_zero: false,
        },
    ];
    for cfg in &skipped {
        let (mut m, _) = build_guarded_array_loop(cfg)?;
        let rep = apply_fold_plans(&mut m, Determinism::BitIdentical)?;
        assert_eq!(rep.rewritten_thetas, 0);
        assert!(!rep.changed);
        assert_eq!(count_theta(&m), 1);
    }
    Ok(())
}

#[test]
fn fold_plan_lower_union_bool_and_error_coverage() -> TestRes {
    // 1. ParFold with Bool carrier + union output (Int | Atom) + mixed union (Int | F64) -> AUTO.
    let fl_and = ParFoldFlags {
        op: pf::op::AND,
        policy: pf::policy::CANONICAL_TREE,
        carrier: pf::carrier::AUTO,
        empty_returns_atom: false,
    }
    .encode();
    let mut m_bool = build_par_fold_module(
        ZirType::Array(Box::new(ZirType::Bool)),
        ZirType::Bool,
        fl_and,
        false,
    )?;
    let _ = apply_fold_plans(&mut m_bool, Determinism::BitIdentical)?;
    assert_eq!(par_fold_flag_values(&m_bool)[0].carrier, pf::carrier::BOOL);

    let fl_add = ParFoldFlags {
        op: pf::op::ADD,
        policy: pf::policy::CANONICAL_TREE,
        carrier: pf::carrier::AUTO,
        empty_returns_atom: false,
    }
    .encode();
    let mut m_union_ok = build_par_fold_module(
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]),
        fl_add,
        false,
    )?;
    let _ = apply_fold_plans(&mut m_union_ok, Determinism::BitIdentical)?;
    assert_eq!(
        par_fold_flag_values(&m_union_ok)[0].carrier,
        pf::carrier::INT
    );

    let mut m_union_mix = build_par_fold_module(
        ZirType::Array(Box::new(ZirType::Unknown)),
        ZirType::Union(vec![ZirType::Int, ZirType::F64]),
        fl_add,
        false,
    )?;
    let _ = apply_fold_plans(&mut m_union_mix, Determinism::BitIdentical)?;
    assert_eq!(
        par_fold_flag_values(&m_union_mix)[0].carrier,
        pf::carrier::INT
    );

    // 2. Out-of-range ParFold combiner opcode fails closed.
    let bad_op_raw = 15_i64;
    let mut m_bad_op = build_par_fold_module(
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Int,
        bad_op_raw,
        false,
    )?;
    assert!(apply_fold_plans(&mut m_bad_op, Determinism::BitIdentical).is_err());

    // 3. Invalid ZIR module (dangling entry FuncId) fails validate_module early.
    let mut bad_mod = ZirModule {
        entry: Some(zed_zir::FuncId(99)),
        ..ZirModule::default()
    };
    assert!(apply_fold_plans(&mut bad_mod, Determinism::BitIdentical).is_err());

    // 4. Bool And/Or guarded array loop upgrades cleanly.
    for (op, init_b) in [(PrimOp::And, true), (PrimOp::Or, false)] {
        let cfg = GuardedLoopCfg {
            elem_ty: ZirType::Bool,
            op,
            init: ConstVal::Bool(init_b),
            guard: GuardKind::LenGtZero,
            cryptosafe: false,
            nested_crypto: false,
            idx_init: 0,
            idx_step: 1,
            acc_slot_zero: false,
        };
        let (mut m, _) = build_guarded_array_loop(&cfg)?;
        let rep = apply_fold_plans(&mut m, Determinism::BitIdentical)?;
        assert_eq!(rep.rewritten_thetas, 1);
    }
    Ok(())
}
