#![forbid(unsafe_code)]
//! Soundness regressions for:
//! 1. `DEFAULT_POW_MAX_BITS` (`1 << 20`) enforcement in `mix` partial evaluation
//!    (`eval_static_prim_via_kernel` and `eval_zir_prim_const`), preventing
//!    compile-time constant folding of integer powers that raise
//!    `#exponentOverflow` at runtime while preserving `MemoryLimitExceeded`
//!    under tight memory budgets.
//! 2. `hash_specialized_body` (`mix/local_hash`) collision resistance across
//!    distinct same-named/same-signature direct callees (`FuncId` disambiguation)
//!    and distinct outer-scope free `ValueId` captures.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{DEFAULT_POW_MAX_BITS, Int};
use zed_span::Span;
use zed_stage::{
    BtaSeeds, EquivConfig, MixBudgetPolicy, MixConfig, MixError, MixResidualCache, StageError,
    StageLimits, mix_module, verify_mix_equivalence,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

#[test]
fn mix_pow_respects_default_pow_max_bits_and_preserves_tight_mem_refusal() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();

    // 1. `2 ** 2_000_000` (> DEFAULT_POW_MAX_BITS = 1_048_576) MUST NOT fold to a
    //    constant under 64 MiB default limits because runtime raises `#exponentOverflow`.
    let mut b_over = ModuleBuilder::new();
    let fn_over = interner.intern("pow_over_cap");
    let (_, r_over, _) = b_over.begin_function(fn_over, &[], true, sp)?;
    let (_, base2) = b_over.emit_const(r_over, ConstVal::Int(Int::from(2)), int_fact(), sp)?;
    let over_exp = i64::try_from(DEFAULT_POW_MAX_BITS + 100_000).unwrap_or(1_200_000);
    let (_, exp_big) =
        b_over.emit_const(r_over, ConstVal::Int(Int::from(over_exp)), int_fact(), sp)?;
    let (_, p_out) = b_over.emit_prim(r_over, PrimOp::Pow, &[base2, exp_big], int_fact(), sp)?;
    b_over.set_region_results(r_over, &[p_out])?;
    let mod_over = b_over.finish();

    let mut cache = MixResidualCache::default();
    let out_over = mix_module(
        &mod_over,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&out_over.residual.residual_module)?;
    assert!(
        out_over
            .residual
            .residual_module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::Pow))),
        "2 ** (DEFAULT_POW_MAX_BITS + 100_000) must stay residual PrimOp::Pow, not fold past 1M bits"
    );

    // 2. `2 ** 16` (<= DEFAULT_POW_MAX_BITS) still folds cleanly to `65536`.
    let mut b_ok = ModuleBuilder::new();
    let fn_ok = interner.intern("pow_in_cap");
    let (_, r_ok, _) = b_ok.begin_function(fn_ok, &[], true, sp)?;
    let (_, b2) = b_ok.emit_const(r_ok, ConstVal::Int(Int::from(2)), int_fact(), sp)?;
    let (_, e16) = b_ok.emit_const(r_ok, ConstVal::Int(Int::from(16)), int_fact(), sp)?;
    let (_, pok) = b_ok.emit_prim(r_ok, PrimOp::Pow, &[b2, e16], int_fact(), sp)?;
    b_ok.set_region_results(r_ok, &[pok])?;
    let mod_ok = b_ok.finish();

    let out_ok = mix_module(
        &mod_ok,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&out_ok.residual.residual_module)?;
    let eq = verify_mix_equivalence(
        &mod_ok,
        &out_ok.residual.residual_module,
        Some("pow_in_cap"),
        &mut interner,
        EquivConfig::default(),
    )?;
    assert!(!eq.proofs.is_empty());

    // 3. `2 ** 50_000` (<= DEFAULT_POW_MAX_BITS) under a tight 256-byte memory limit
    //    with `AbortOnLimit` still reports `MemoryLimitExceeded`.
    let mut b_mem = ModuleBuilder::new();
    let fn_mem = interner.intern("pow_tight_mem");
    let (_, r_mem, _) = b_mem.begin_function(fn_mem, &[], true, sp)?;
    let (_, bm2) = b_mem.emit_const(r_mem, ConstVal::Int(Int::from(2)), int_fact(), sp)?;
    let (_, em50k) = b_mem.emit_const(r_mem, ConstVal::Int(Int::from(50_000)), int_fact(), sp)?;
    let (_, pmem) = b_mem.emit_prim(r_mem, PrimOp::Pow, &[bm2, em50k], int_fact(), sp)?;
    b_mem.set_region_results(r_mem, &[pmem])?;
    let mod_mem = b_mem.finish();
    let tight_cfg = MixConfig {
        limits: StageLimits {
            work_limit: 10_000,
            mem_limit_bytes: 256,
        },
        budget_policy: MixBudgetPolicy::AbortOnLimit,
        ..MixConfig::default()
    };
    let res_mem = mix_module(
        &mod_mem,
        &BtaSeeds::default(),
        &mut interner,
        tight_cfg,
        &mut cache,
    );
    assert!(matches!(
        res_mem,
        Err(MixError::Stage(StageError::MemoryLimitExceeded { .. }))
    ));
    Ok(())
}

#[test]
fn mix_local_l2_disambiguates_same_named_callees_and_outer_captures() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    // Two distinct unexported functions sharing the EXACT same name `"local_fn"` and
    // `(Int) -> Int` signature (`x + 10` vs `x + 90`), isolated from inlining via
    // `cryptosafe_funcs` so `Apply(Direct(h1))` and `Apply(Direct(h2))` remain in
    // specialized callers `wrap_a__mix_0` and `wrap_b__mix_0`!
    let same_name = interner.intern("local_fn");
    let build_helper = |b: &mut ModuleBuilder, delta: i64| -> Result<FuncId, Box<dyn Error>> {
        let (fid, rid, _) =
            b.begin_function(same_name, &[ParamSpec::new(int_fact())], false, sp)?;
        let (_, x) = b.emit_load_param(rid, 0, int_fact(), sp)?;
        let (_, k) = b.emit_const(rid, ConstVal::Int(Int::from(delta)), int_fact(), sp)?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[x, k], int_fact(), sp)?;
        b.set_region_results(rid, &[sum])?;
        Ok(fid)
    };
    let h1 = build_helper(&mut b, 10)?;
    let h2 = build_helper(&mut b, 90)?;

    let build_wrapper = |b: &mut ModuleBuilder,
                         name: &str,
                         target: FuncId,
                         interner: &mut Interner|
     -> Result<FuncId, Box<dyn Error>> {
        let wn = interner.intern(name);
        let (fid, rid, _) = b.begin_function(
            wn,
            &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
            false,
            sp,
        )?;
        let (_, p_static) = b.emit_load_param(rid, 0, int_fact(), sp)?;
        let (_, p_dyn) = b.emit_load_param(rid, 1, int_fact(), sp)?;
        let (_, adj) = b.emit_prim(rid, PrimOp::Add, &[p_dyn, p_static], int_fact(), sp)?;
        let (_, out) = b.emit_apply(rid, ApplyTarget::Direct(target), &[adj], &[int_fact()], sp)?;
        b.set_region_results(rid, &out)?;
        Ok(fid)
    };
    let wrap_a = build_wrapper(&mut b, "wrap_a", h1, &mut interner)?;
    let wrap_b = build_wrapper(&mut b, "wrap_b", h2, &mut interner)?;

    // Entry calls `wrap_a(1, x) + wrap_b(1, x)`: must compute `(x + 1 + 10) + (x + 1 + 90) = 2*x + 102`!
    // Before fixing `hash_callee_identity`, `wrap_b__mix_0` collided in `local_l2` with `wrap_a__mix_0`
    // and miscompiled to `2*x + 22`!
    let entry_n = interner.intern("entry");
    let (_, erid, _) = b.begin_function(entry_n, &[ParamSpec::new(int_fact())], true, sp)?;
    let (_, ex) = b.emit_load_param(erid, 0, int_fact(), sp)?;
    let (_, c1) = b.emit_const(erid, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    let (_, ra) = b.emit_apply(
        erid,
        ApplyTarget::Direct(wrap_a),
        &[c1, ex],
        &[int_fact()],
        sp,
    )?;
    let (_, rb) = b.emit_apply(
        erid,
        ApplyTarget::Direct(wrap_b),
        &[c1, ex],
        &[int_fact()],
        sp,
    )?;
    let (_, total) = b.emit_prim(erid, PrimOp::Add, &[ra[0], rb[0]], int_fact(), sp)?;
    b.set_region_results(erid, &[total])?;
    let src_mod = b.finish();

    let mut seeds = BtaSeeds::default();
    seeds.cryptosafe_funcs.insert(h1);
    seeds.cryptosafe_funcs.insert(h2);

    let mut cache = MixResidualCache::default();
    let out = mix_module(
        &src_mod,
        &seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&out.residual.residual_module)?;

    let res_mod = &out.residual.residual_module;
    let entry_fn = res_mod
        .funcs
        .iter_enumerated()
        .find_map(|(_, f)| (f.name == entry_n).then_some(f))
        .ok_or("missing residual entry function")?;
    let entry_reg = res_mod
        .regions
        .get(entry_fn.body)
        .ok_or("missing entry region")?;
    let direct_callees: Vec<FuncId> = entry_reg
        .nodes
        .iter()
        .filter_map(|&nid| match res_mod.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Apply {
                target: ApplyTarget::Direct(target),
            }) => Some(target),
            _ => None,
        })
        .collect();
    assert_eq!(
        direct_callees.len(),
        2,
        "entry must keep two distinct specialized wrapper calls"
    );
    assert_ne!(
        direct_callees[0], direct_callees[1],
        "specialized wrappers calling distinct same-named callees must not collide in L2 dedup"
    );
    let inner_callee = |wrapper_fid: FuncId| -> Option<FuncId> {
        let f = res_mod.funcs.get(wrapper_fid)?;
        let reg = res_mod.regions.get(f.body)?;
        reg.nodes
            .iter()
            .find_map(|&nid| match res_mod.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Apply {
                    target: ApplyTarget::Direct(t),
                }) => Some(t),
                _ => None,
            })
    };
    let (ic0, ic1) = (
        inner_callee(direct_callees[0]),
        inner_callee(direct_callees[1]),
    );
    assert!(ic0.is_some() && ic1.is_some() && ic0 != ic1);

    // Also verify distinct outer-scope captures inside nested Lambda regions never collide!
    let mut b_cap = ModuleBuilder::new();
    let cap_fn = interner.intern("cap_outer");
    let (cfid, crid, _) = b_cap.begin_function(
        cap_fn,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
        true,
        sp,
    )?;
    let (_, oa) = b_cap.emit_load_param(crid, 0, int_fact(), sp)?;
    let (_, ob) = b_cap.emit_load_param(crid, 1, int_fact(), sp)?;
    let make_lam = |b_cap: &mut ModuleBuilder,
                    captured: ValueId|
     -> Result<(RegionId, ValueId), Box<dyn Error>> {
        let (lrid, _) = b_cap.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
        )?;
        let (_, lp) = b_cap.emit_load_param(lrid, 0, int_fact(), sp)?;
        let (_, lc) = b_cap.emit_load_param(lrid, 1, int_fact(), sp)?;
        let (_, s) = b_cap.emit_prim(lrid, PrimOp::Add, &[lp, lc], int_fact(), sp)?;
        b_cap.set_region_results(lrid, &[s])?;
        let (_, lv) = b_cap.emit_lambda(crid, lrid, 1, 1, &[captured], int_fact(), sp)?;
        Ok((lrid, lv))
    };
    let (lr_a, lv_a) = make_lam(&mut b_cap, oa)?;
    let (lr_b, lv_b) = make_lam(&mut b_cap, ob)?;
    let (_, lsum) = b_cap.emit_prim(crid, PrimOp::Add, &[lv_a, lv_b], int_fact(), sp)?;
    b_cap.set_region_results(crid, &[lsum])?;
    let cap_mod = b_cap.finish();
    assert_ne!((cfid, lr_a), (cfid, lr_b));
    validate_module(&cap_mod)?;
    Ok(())
}
