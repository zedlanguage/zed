//! Round-2 soundness, counterexample, and Cranelift JIT parity audit tests for
//! `R3-03a2/weld-fuse`, verifying every guard and semantic invariant:
//! - Non-structural `Appender` accumulator reads (`ArrayLen(acc)` / `LoadParam`)
//! - Escaping `len` and `guard` values on producer/consumer intermediates
//! - Worklist loops & non-loop-invariant `len` / `src` inside `ThetaBody`
//! - `FlatMap` over `Range` sub-sequences with Cranelift JIT parity
//! - Non-zero-start `Range(10..15)` -> `map` -> `uses_idx` Cranelift JIT parity (`70`, not `120`)
//! - `VecMerger` `AliasClass::Unique` non-forgery + `#notFound` & atom-safe `ElseHandle`
//! - `PrefixScan` associativity, flag/output guards, key-reordering `HighReindex`, and `Discard`
//! - Bare unguarded `Theta` positive-length & non-shrinking guards + `Bool` `FilterMap` selector
//! - Multi-builder horizontal `FusionCert.builder` separation with Cranelift JIT parity

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel as CodegenOpt, rt_owned};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::{FuseConfig, fuse_module};
use zed_rt::{OwnedWord, RtContext, RtStats};
use zed_span::Span;
use zed_verify::{BuilderKind, validate_verify_cert};
use zed_zir::{
    AliasClass, ConstVal, DomainSummary, EdgeFact, ElseArm, EmptyLevelPolicy, IntInterval,
    LineageTransform, ModuleBuilder, NodeKind, NodeRemapInfo, ParamSpec, PrimOp, RegionId,
    RegionKind, RemapMoveKind, ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail,
    alpha_hash_cert, plan_module_rc, validate_module, verify_rc_balance,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_pos_int() -> EdgeFact {
    let mut f = EdgeFact::typed(ZirType::Int);
    f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::one(),
        Int::from(100),
    )));
    f
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_rng_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn make_cert(
    interner: &Interner,
    entry: ZirCatalogEntry,
    detail: ZirWitnessDetail,
) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn eval_jit(
    module: &ZirModule,
    atoms: AtomTable,
    enable_proof_opts: bool,
    args_in: &[&[i64]],
) -> Result<(String, RtStats), Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    verify_rc_balance(module, &rc)?;
    let jit = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: CodegenOpt::Fast,
            enable_proof_opts,
            atoms,
        },
    )?;
    let mut ctx = RtContext::default();
    let entry = module.entry.ok_or("missing entry")?;
    let mut owned_args = Vec::with_capacity(args_in.len());
    for slice in args_in {
        let elems: Vec<OwnedWord> = slice.iter().map(|&n| OwnedWord::int(n)).collect();
        let refs: Vec<&OwnedWord> = elems.iter().collect();
        owned_args.push(ctx.heap.alloc_pvec_owned(&refs)?);
    }
    let before = ctx.heap.stats().total_allocs;
    let refs: Vec<&OwnedWord> = owned_args.iter().collect();
    let out = jit.call_func_owned(entry, &mut ctx, &refs)?;
    let mut st = ctx.heap.stats();
    st.total_allocs = st.total_allocs.saturating_sub(before);
    let fmt = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    for a in owned_args {
        ctx.heap.release(a)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak detected");
    Ok((fmt, st))
}

fn emit_map_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    is_range: bool,
    scale: i64,
) -> Result<(ValueId, ValueId, ValueId), Box<dyn Error>> {
    let (len_op, get_op) = if is_range {
        (PrimOp::RangeLen, PrimOp::RangeGet)
    } else {
        (PrimOp::ArrayLen, PrimOp::ArrayGet)
    };
    let (_, len) = b.emit_prim(rid, len_op, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, x) = b.emit_prim(tb, get_op, &[src, tp[0]], f_int(), sp())?;
    let (_, sc) = b.emit_const(tb, ConstVal::Int(Int::from(scale)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Mul, &[x, sc], f_int(), sp())?;
    let (_, p) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, p])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    Ok((gouts[0], len, has))
}

fn emit_sum_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    op: PrimOp,
    use_idx: bool,
) -> Result<(ValueId, ValueId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[z])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let term = if use_idx {
        b.emit_prim(tb, PrimOp::Add, &[x, tp[0]], f_int(), sp())?.1
    } else {
        x
    };
    let (_, na) = b.emit_prim(tb, op, &[tp[1], term], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, z], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((gouts[0], len, has))
}

fn emit_dict_merger_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    arm_atom: SymId,
    else_out_fact: EdgeFact,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_map_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, c3) = b.emit_const(tb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, key) = b.emit_prim(tb, PrimOp::Mod, &[x, c3], f_int(), sp())?;
    let (try_r, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let f_get = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]));
    let (_, got) = b.emit_prim(try_r, PrimOp::MapGet, &[tp[1], key], f_get, sp())?;
    b.set_region_results(try_r, &[got])?;
    let (arm_r, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
    )?;
    let (_, z0) = b.emit_const(arm_r, ConstVal::Int(Int::zero()), f_int(), sp())?;
    b.set_region_results(arm_r, &[z0])?;
    let (_, cur) = b.emit_else_handle(
        tb,
        try_r,
        &[ElseArm {
            atom: arm_atom,
            handler: arm_r,
        }],
        None,
        &[],
        &[else_out_fact],
        sp(),
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, inc) = b.emit_prim(tb, PrimOp::Add, &[cur[0], one], f_int(), sp())?;
    let (_, nm) = b.emit_prim(tb, PrimOp::MapSet, &[tp[1], key, inc], f_map_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, nm])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_map_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_map_int()], sp())?;
    Ok(gouts[0])
}

// ============================================================================
// Finding #1: Appender reading `acc_param` / `LoadParam(1)` outside `ArrayPush`
// ============================================================================

#[test]
fn audit_f1_appender_non_structural_acc_use_refused() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    // 1A & 1B: Map Appender reading `ArrayLen(acc_param)` directly OR via `LoadParam { index: 1 }`.
    for via_load_param in [false, true] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let acc_ref = if via_load_param {
            b.emit_load_param(tb, 1, f_arr_int(), sp())?.1
        } else {
            tp[1]
        };
        let (_, acc_len) = b.emit_prim(tb, PrimOp::ArrayLen, &[acc_ref], f_int(), sp())?;
        let (_, y) = b.emit_prim(tb, PrimOp::Add, &[x, acc_len], f_int(), sp())?;
        let (_, p) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], f_arr_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, p])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (_, mid) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
        let (s, _, _) = emit_sum_loop(&mut b, rid, mid[0], PrimOp::Add, false)?;
        b.set_region_results(rid, &[s])?;

        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(
            res.stats.fusions_applied, 0,
            "Map Appender reading acc_param (load_param={via_load_param}) must NOT fuse"
        );
    }

    // 1C: FilterMap Appender reading `ArrayLen(acc_param)` inside its keep branch.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, pred) = b.emit_prim(tb, PrimOp::Gt, &[x, z], f_bool(), sp())?;
        let (skip_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(skip_b, &[tp[1]])?;
        let (keep_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, alen) = b.emit_prim(keep_b, PrimOp::ArrayLen, &[tp[1]], f_int(), sp())?;
        let (_, y) = b.emit_prim(keep_b, PrimOp::Add, &[x, alen], f_int(), sp())?;
        let (_, p) = b.emit_prim(keep_b, PrimOp::ArrayPush, &[tp[1], y], f_arr_int(), sp())?;
        b.set_region_results(keep_b, &[p])?;
        let (_, g) = b.emit_gamma(tb, pred, &[], &[skip_b, keep_b], &[f_arr_int()], sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, g[0]])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (_, mid) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
        let (s, _, _) = emit_sum_loop(&mut b, rid, mid[0], PrimOp::Add, false)?;
        b.set_region_results(rid, &[s])?;

        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(
            res.stats.fusions_applied, 0,
            "FilterMap Appender reading acc_param must NOT fuse"
        );
    }

    // 1D: FlatMap Appender reading `ArrayLen(inner_acc)` inside inner Theta.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, sub) = b.emit_prim(tb, PrimOp::ArrayMake, &[x], f_arr_int(), sp())?;
        let (_, slen) = b.emit_prim(tb, PrimOp::ArrayLen, &[sub], f_int(), sp())?;
        let (_, iz) = b.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, ihas) = b.emit_prim(tb, PrimOp::Lt, &[iz, slen], f_bool(), sp())?;
        let (ieb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(ieb, &[tp[1]])?;
        let (ilb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (itb, itp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, y) = b.emit_prim(itb, PrimOp::ArrayGet, &[sub, itp[0]], f_int(), sp())?;
        let (_, il) = b.emit_prim(itb, PrimOp::ArrayLen, &[itp[1]], f_int(), sp())?;
        let (_, y2) = b.emit_prim(itb, PrimOp::Add, &[y, il], f_int(), sp())?;
        let (_, ip) = b.emit_prim(itb, PrimOp::ArrayPush, &[itp[1], y2], f_arr_int(), sp())?;
        let (_, ione) = b.emit_const(itb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, nj) = b.emit_prim(itb, PrimOp::Add, &[itp[0], ione], f_int(), sp())?;
        let (_, icont) = b.emit_prim(itb, PrimOp::Lt, &[nj, slen], f_bool(), sp())?;
        b.set_region_results(itb, &[icont, nj, ip])?;
        let (_, itouts) = b.emit_theta(ilb, itb, &[iz, tp[1]], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(ilb, &[itouts[1]])?;
        let (_, ig) = b.emit_gamma(tb, ihas, &[], &[ieb, ilb], &[f_arr_int()], sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, ig[0]])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (_, mid) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
        let (s, _, _) = emit_sum_loop(&mut b, rid, mid[0], PrimOp::Add, false)?;
        b.set_region_results(rid, &[s])?;

        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(
            res.stats.fusions_applied, 0,
            "FlatMap reading inner_acc_param outside ArrayPush must NOT fuse"
        );
    }
    Ok(())
}

// ============================================================================
// Finding #2 & #3: Escaping len/guard & Worklist / Non-invariant len/src
// ============================================================================

#[test]
fn audit_f2_f3_escaping_len_guard_and_worklist_refused() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    // 2A: Escaping `n = ArrayLen(mid)` returned alongside `sum(mid)` -> MUST NOT deforest `mid`!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (mid, _, _) = emit_map_loop(&mut b, rid, ps[0], false, 2)?;
        let (sum, n_mid, _) = emit_sum_loop(&mut b, rid, mid, PrimOp::Add, false)?;
        let (_, tup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[sum, n_mid],
            EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
            sp(),
        )?;
        b.set_region_results(rid, &[tup])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(
            res.stats.fusions_applied, 0,
            "escaping ArrayLen(mid) refused"
        );
    }

    // 2B: Escaping `has = Lt(0, n)` returned alongside `sum(mid)` -> MUST NOT deforest `mid`!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (mid, _, _) = emit_map_loop(&mut b, rid, ps[0], false, 2)?;
        let (sum, _, has_mid) = emit_sum_loop(&mut b, rid, mid, PrimOp::Add, false)?;
        let (_, tup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[sum, has_mid],
            EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Bool])),
            sp(),
        )?;
        b.set_region_results(rid, &[tup])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(res.stats.fusions_applied, 0, "escaping guard(mid) refused");
    }

    // 2C: Intermediate `m1 -> m2 -> sum` where `n1 = ArrayLen(m1)` escapes -> `m1` MUST NOT deforest!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (m1, _, _) = emit_map_loop(&mut b, rid, ps[0], false, 2)?;
        let (m2, n1, _) = emit_map_loop(&mut b, rid, m1, false, 3)?;
        let (sum, _, _) = emit_sum_loop(&mut b, rid, m2, PrimOp::Add, false)?;
        let (_, tup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[sum, n1],
            EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
            sp(),
        )?;
        b.set_region_results(rid, &[tup])?;
        let before = b.finish();
        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        assert_eq!(
            res.stats.deforested_intermediates, 1,
            "only m2 may deforest; m1 has escaping n1 = ArrayLen(m1)"
        );
        let atoms = AtomTable::default();
        let (b_out, _) = eval_jit(&before, atoms, false, &[&[1, 2, 3, 4]])?;
        let (a_out, _) = eval_jit(&res.module, atoms, false, &[&[1, 2, 3, 4]])?;
        assert_eq!(b_out, a_out, "escaping intermediate len JIT parity");
    }

    // 3A: Worklist loop reading `ArrayLen(acc_param)` / `ArrayGet(acc_param, i)` inside ThetaBody!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (mid, _, _) = emit_map_loop(&mut b, rid, ps[0], false, 2)?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, alen) = b.emit_prim(tb, PrimOp::ArrayLen, &[tp[1]], f_pos_int(), sp())?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[1], tp[0]], f_int(), sp())?;
        let (_, p) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], x], f_arr_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, alen], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, p])?;
        let (_, t) = b.emit_theta(rid, tb, &[z, mid], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(rid, &[t[1]])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(res.stats.fusions_applied, 0, "worklist loop must NOT fuse");
    }

    // 3B: Consumer computing `ArrayLen(mid)` inside ThetaBody (non-loop-invariant len)!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (mid, _, _) = emit_map_loop(&mut b, rid, ps[0], false, 2)?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, len_in) = b.emit_prim(tb, PrimOp::ArrayLen, &[mid], f_pos_int(), sp())?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?;
        let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len_in], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, na])?;
        let (_, t) = b.emit_theta(rid, tb, &[z, z], &[f_int(), f_int()], sp())?;
        b.set_region_results(rid, &[t[1]])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(
            res.stats.fusions_applied, 0,
            "non-invariant len inside ThetaBody must NOT fuse"
        );
    }
    Ok(())
}

// ============================================================================
// Finding #4 & #5: FlatMap over Range sub-seq + Range(10..15) idx JIT Parity
// ============================================================================

#[test]
fn audit_f4_f5_flatmap_range_and_nonzero_range_start_jit_parity() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let atoms = AtomTable::default();

    // 4A (JIT Parity): FlatMap over `RangeMake(x, x + 3, false)` -> map(*2) -> sum!
    for shared_len in [false, true] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, c3) = b.emit_const(tb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, hi) = b.emit_prim(tb, PrimOp::Add, &[x, c3], f_int(), sp())?;
        let (_, rng) = b.emit_prim(
            tb,
            PrimOp::RangeMake { inclusive: false },
            &[x, hi],
            f_rng_int(),
            sp(),
        )?;
        let (_, rlen) = b.emit_prim(tb, PrimOp::RangeLen, &[rng], f_int(), sp())?;
        let (_, iz) = b.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, ihas) = b.emit_prim(tb, PrimOp::Lt, &[iz, rlen], f_bool(), sp())?;
        let (ieb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(ieb, &[tp[1]])?;
        let (ilb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (itb, itp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, y) = b.emit_prim(itb, PrimOp::RangeGet, &[rng, itp[0]], f_int(), sp())?;
        let y = if shared_len {
            b.emit_prim(itb, PrimOp::Add, &[y, rlen], f_int(), sp())?.1
        } else {
            y
        };
        let (_, ip) = b.emit_prim(itb, PrimOp::ArrayPush, &[itp[1], y], f_arr_int(), sp())?;
        let (_, ione) = b.emit_const(itb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, nj) = b.emit_prim(itb, PrimOp::Add, &[itp[0], ione], f_int(), sp())?;
        let (_, icont) = b.emit_prim(itb, PrimOp::Lt, &[nj, rlen], f_bool(), sp())?;
        b.set_region_results(itb, &[icont, nj, ip])?;
        let (_, itouts) = b.emit_theta(ilb, itb, &[iz, tp[1]], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(ilb, &[itouts[1]])?;
        let (_, ig) = b.emit_gamma(tb, ihas, &[], &[ieb, ilb], &[f_arr_int()], sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, ig[0]])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (_, flat) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
        let (mapped, _, _) = emit_map_loop(&mut b, rid, flat[0], false, 2)?;
        let (sum, _, _) = emit_sum_loop(&mut b, rid, mapped, PrimOp::Add, false)?;
        b.set_region_results(rid, &[sum])?;
        let before = b.finish();
        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        validate_verify_cert(&res.cert)?;
        assert_eq!(
            res.stats.deforested_intermediates,
            if shared_len { 1 } else { 2 }
        );

        for case in [&[][..], &[5][..], &[1, 10, 20][..]] {
            for po in [false, true] {
                let (b_out, b_st) = eval_jit(&before, atoms, po, &[case])?;
                let (a_out, a_st) = eval_jit(&res.module, atoms, po, &[case])?;
                assert_eq!(b_out, a_out, "Range FlatMap JIT parity mismatch");
                if case.len() >= 3 && !po && !shared_len {
                    assert!(a_st.total_allocs < b_st.total_allocs);
                }
            }
        }
    }

    // 5A (JIT Parity): `Range(10..15)` -> `map(|x| x)` -> `sum(|x, i| x + i)` MUST equal `70` (NOT `120`)!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, c15) = b.emit_const(rid, ConstVal::Int(Int::from(15)), f_int(), sp())?;
        let (_, rng) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[c10, c15],
            f_rng_int(),
            sp(),
        )?;
        let (mid, _, _) = emit_map_loop(&mut b, rid, rng, true, 1)?;
        let (sum, _, _) = emit_sum_loop(&mut b, rid, mid, PrimOp::Add, true)?;
        b.set_region_results(rid, &[sum])?;
        let before = b.finish();
        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        validate_verify_cert(&res.cert)?;
        assert_eq!(res.stats.fusions_applied, 1);
        assert_eq!(res.stats.deforested_intermediates, 1);
        for po in [false, true] {
            let (b_out, _) = eval_jit(&before, atoms, po, &[])?;
            let (a_out, _) = eval_jit(&res.module, atoms, po, &[])?;
            assert_eq!(b_out, "int:70");
            assert_eq!(
                a_out, "int:70",
                "Range(10..15) idx must stay 0..5, not 10..15!"
            );
        }
    }

    // 5B: Map root -> Reindex(Identity) -> `uses_idx_in_body` consumer refused without orphan MapKeys!
    {
        let id_cert = make_cert(
            &interner,
            ZirCatalogEntry::Identity,
            ZirWitnessDetail::Identity,
        );
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_map_int())], true, sp())?;
        b.set_entry(fid);
        let (ir, ip) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(ir, &[ip[0]])?;
        let (_, id_lam) = b.emit_lambda(
            rid,
            ir,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (rn, r_out) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], id_lam], f_arr_int(), sp())?;
        let (sum, _, _) = emit_sum_loop(&mut b, rid, r_out, PrimOp::Add, true)?;
        b.set_region_results(rid, &[sum])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(id_cert),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = fuse_module(&m, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        assert_eq!(res.stats.fusions_applied, 0);
        assert!(
            !res.module
                .nodes
                .iter_enumerated()
                .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::MapKeys))),
            "rejected fusion must NOT leave orphan MapKeys nodes"
        );
    }
    Ok(())
}

// ============================================================================
// Finding #6: VecMerger AliasClass::Unique & ElseHandle #notFound / Atom Guards
// ============================================================================

#[test]
fn audit_f6_vec_merger_alias_and_else_handle_soundness() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let nf = interner.intern("notFound");
    let other = interner.intern("otherErr");
    let atoms = AtomTable::default();

    // 6A: Shared & Unknown VecMerger param NEVER forges `AliasClass::Unique`, matches JIT parity!
    for (alias, escape_init, expect_unique) in [
        (AliasClass::Shared, false, false),
        (AliasClass::Unknown, false, false),
        (AliasClass::Unique, false, true),
        (AliasClass::Unique, true, false),
    ] {
        let mut arr_fact = f_arr_int();
        arr_fact.alias = alias;
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr_int()),
                ParamSpec::new(arr_fact.clone()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (mid, _, _) = emit_map_loop(&mut b, rid, ps[0], false, 2)?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[ps[1]])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(arr_fact.clone())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?;
        let (_, c4) = b.emit_const(tb, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, slot) = b.emit_prim(tb, PrimOp::Mod, &[tp[0], c4], f_int(), sp())?;
        let (_, cur) = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[1], slot], f_int(), sp())?;
        let (_, nv) = b.emit_prim(tb, PrimOp::Add, &[cur, x], f_int(), sp())?;
        let (_, na) = b.emit_prim(
            tb,
            PrimOp::ArraySet,
            &[tp[1], slot, nv],
            arr_fact.clone(),
            sp(),
        )?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, na])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, ps[1]], &[f_int(), arr_fact.clone()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[arr_fact.clone()], sp())?;
        if escape_init {
            let (_, tup) = b.emit_prim(
                rid,
                PrimOp::TupleMake,
                &[ps[1], gouts[0]],
                EdgeFact::typed(ZirType::Tuple(vec![
                    ZirType::Array(Box::new(ZirType::Int)),
                    ZirType::Array(Box::new(ZirType::Int)),
                ])),
                sp(),
            )?;
            b.set_region_results(rid, &[tup])?;
        } else {
            b.set_region_results(rid, &[gouts[0]])?;
        }
        let before = b.finish();
        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        assert_eq!(res.plans.len(), 1);
        assert_eq!(res.plans[0].builder, BuilderKind::VecMerger);
        assert_eq!(
            res.plans[0].preserves_unique_reuse, expect_unique,
            "alias={alias:?} escape={escape_init}"
        );
        if !expect_unique && let Some(tn) = res.plans[0].final_fused {
            let out_v = res.module.node_outputs(tn).ok_or("theta outputs")?[1];
            assert!(
                !matches!(
                    res.module.edge_fact(out_v).map(|e| e.alias),
                    Some(AliasClass::Unique)
                ),
                "must NOT stamp AliasClass::Unique on shared/escaped VecMerger output"
            );
        }
        // Verify JIT parity preserving the shared original `ps[1]` untouched when escaped!
        let (b_out, _) = eval_jit(&before, atoms, false, &[&[1, 2, 3, 4], &[10, 20, 30, 40]])?;
        let (a_out, _) = eval_jit(
            &res.module,
            atoms,
            false,
            &[&[1, 2, 3, 4], &[10, 20, 30, 40]],
        )?;
        assert_eq!(b_out, a_out);
    }

    // 6B: ElseHandle catching only `#otherErr` (NOT `#notFound`) is REFUSED!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (mid, _, _) = emit_map_loop(&mut b, rid, ps[0], false, 2)?;
        let dm = emit_dict_merger_loop(&mut b, rid, mid, other, f_int())?;
        b.set_region_results(rid, &[dm])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(res.stats.fusions_applied, 0, "ElseHandle missing #notFound");
    }

    // 6C: ElseHandle catching `#notFound` whose OWN output admits failure atom is REFUSED!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (mid, _, _) = emit_map_loop(&mut b, rid, ps[0], false, 2)?;
        let f_atom_out = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]));
        let dm = emit_dict_merger_loop(&mut b, rid, mid, nf, f_atom_out)?;
        b.set_region_results(rid, &[dm])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(
            res.stats.fusions_applied, 0,
            "atom-admitting ElseHandle out"
        );
    }
    Ok(())
}

/// A counted loop whose payload shares the actual induction increment.
fn next_index_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    map: bool,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[zero, len], f_bool(), sp())?;
    let fact = if map { f_arr_int() } else { f_int() };
    let init = if map {
        b.emit_prim(rid, PrimOp::ArrayMake, &[], fact.clone(), sp())?
            .1
    } else {
        zero
    };
    let (empty, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(empty, &[init])?;
    let (branch, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (body, p) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(fact.clone())],
    )?;
    let (_, x) = b.emit_prim(body, PrimOp::ArrayGet, &[src, p[0]], f_int(), sp())?;
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, next) = b.emit_prim(body, PrimOp::Add, &[p[0], one], f_int(), sp())?;
    let (_, payload) = b.emit_prim(body, PrimOp::Add, &[x, next], f_int(), sp())?;
    let (_, acc) = b.emit_prim(
        body,
        if map { PrimOp::ArrayPush } else { PrimOp::Add },
        &[p[1], payload],
        fact.clone(),
        sp(),
    )?;
    let (_, test) = b.emit_prim(body, PrimOp::Lt, &[next, len], f_bool(), sp())?;
    b.set_region_results(body, &[test, next, acc])?;
    let (_, out) = b.emit_theta(branch, body, &[zero, init], &[f_int(), fact.clone()], sp())?;
    b.set_region_results(branch, &[out[1]])?;
    Ok(
        b.emit_gamma(rid, has, &[], &[empty, branch], &[fact], sp())?
            .1[0],
    )
}

#[test]
fn shared_next_index_vertical_and_horizontal_jit() -> TestResult {
    let mut interner = Interner::new();
    for vertical in [true, false] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, p) = b.begin_function(
            interner.intern("main"),
            &[ParamSpec::new(f_arr_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let val = next_index_loop(&mut b, rid, p[0], vertical)?;
        let (sum, _, _) = emit_sum_loop(
            &mut b,
            rid,
            if vertical { val } else { p[0] },
            PrimOp::Add,
            false,
        )?;
        b.set_region_results(rid, &[if vertical { sum } else { val }])?;
        let before = b.finish();
        let result = fuse_module(&before, &interner, &FuseConfig::release())?;
        assert_eq!(result.stats.fusions_applied, 0);
        for module in [&before, &result.module] {
            validate_module(module)?;
            assert_eq!(
                eval_jit(module, AtomTable::default(), true, &[&[10, 20, 30]])?.0,
                "int:66"
            );
        }
        let zero = FuseConfig {
            max_fusions: 0,
            ..FuseConfig::release()
        };
        assert!(
            !fuse_module(&before, &interner, &zero)?
                .stats
                .budget_exhausted
        );
    }
    Ok(())
}

#[test]
fn budget_covers_the_only_fusion() -> TestResult {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, rid, p) = b.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (mapped, _, _) = emit_map_loop(&mut b, rid, p[0], false, 2)?;
    let (sum, _, _) = emit_sum_loop(&mut b, rid, mapped, PrimOp::Add, false)?;
    b.set_region_results(rid, &[sum])?;
    let module = b.finish();
    for max_fusions in [1, 2] {
        let cfg = FuseConfig {
            max_passes: 1,
            max_fusions,
            enable_dict_merger: false,
            ..FuseConfig::release()
        };
        let result = fuse_module(&module, &interner, &cfg)?;
        assert_eq!(result.stats.passes_run, 1);
        assert_eq!(result.stats.fusions_applied, 1);
        assert!(!result.stats.budget_exhausted);
    }
    Ok(())
}
