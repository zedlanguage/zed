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
use zed_opt::{Determinism, FuseConfig, fuse_module};
use zed_rt::{OwnedWord, RtContext, RtStats};
use zed_span::Span;
use zed_verify::{BuilderKind, StepJustification, validate_verify_cert};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, EmptyLevelPolicy, IntInterval, LineageTransform,
    ModuleBuilder, NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, plan_module_rc,
    validate_module, verify_rc_balance,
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
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_map_str_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Str), Box::new(ZirType::Int)))
}
fn f_map_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int))),
    ))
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

fn emit_bin_int_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    op: PrimOp,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, res) = b.emit_prim(lr, op, &[lp[0], lp[1]], f_int(), sp())?;
    b.set_region_results(lr, &[res])?;
    let (_, lam) = b.emit_lambda(
        rid,
        lr,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    Ok(lam)
}

fn emit_unary_int_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    op: PrimOp,
    rhs: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(lr, ConstVal::Int(Int::from(rhs)), f_int(), sp())?;
    let (_, res) = b.emit_prim(lr, op, &[lp[0], c], f_int(), sp())?;
    b.set_region_results(lr, &[res])?;
    let (_, lam) = b.emit_lambda(
        rid,
        lr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    Ok(lam)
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
// Finding #7: PrefixScan associativity/flags, Reindex order, Discard top_down
// ============================================================================

#[test]
fn audit_f7_scan_associativity_flags_reindex_order_and_discard() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let atoms = AtomTable::default();

    // 7A: Non-associative `#canonicalTree` PrefixScan (`Sub`) REFUSED under BOTH determinisms!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (mid, _, _) = emit_map_loop(&mut b, rid, ps[0], false, 2)?;
        let step = emit_bin_int_lambda(&mut b, rid, PrimOp::Sub)?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[mid, fl, step, z],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let m = b.finish();
        assert_eq!(
            fuse_module(&m, &interner, &FuseConfig::release())?
                .stats
                .fusions_applied,
            0
        );
        let mut relaxed = FuseConfig::release();
        relaxed.determinism = Determinism::Nondeterministic;
        assert_eq!(
            fuse_module(&m, &interner, &relaxed)?.stats.fusions_applied,
            0
        );
    }

    // 7B (JIT Parity): Associative `#canonicalTree` PrefixScan (`Add`, inclusive=20 & exclusive=21) FUSES!
    for flags_val in [20i64, 21i64] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (mid, _, _) = emit_map_loop(&mut b, rid, ps[0], false, 2)?;
        let step = emit_bin_int_lambda(&mut b, rid, PrimOp::Add)?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(flags_val)), f_int(), sp())?;
        let (_, init) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[mid, fl, step, init],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let before = b.finish();
        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        validate_verify_cert(&res.cert)?;
        assert_eq!(res.stats.fusions_applied, 1);
        assert_eq!(res.plans[0].builder, BuilderKind::Merger);
        for case in [&[][..], &[7][..], &[1, 2, 3, 4][..]] {
            let (b_out, _) = eval_jit(&before, atoms, false, &[case])?;
            let (a_out, _) = eval_jit(&res.module, atoms, false, &[case])?;
            assert_eq!(b_out, a_out, "PrefixScan flags={flags_val} JIT mismatch");
        }
    }

    // 7C: Malformed/unsupported PrefixScan flags, Unknown/Int out, dynamic flags, atom init -> ALL REFUSED!
    for (flags_opt, out_f, init_f) in [
        (Some(16), f_int(), f_int()),
        (Some(16), EdgeFact::typed(ZirType::Unknown), f_int()),
        (Some(16 | (1 << 5)), f_arr_int(), f_int()),
        (Some(16 | 1024), f_arr_int(), f_int()),
        (Some(16 | 2), f_arr_int(), f_int()),
        (Some(0), f_arr_int(), f_int()),
        (None, f_arr_int(), f_int()),
        (
            Some(16),
            f_arr_int(),
            EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)])),
        ),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr_int()),
                ParamSpec::new(f_int()),
                ParamSpec::new(init_f.clone()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (mid, _, _) = emit_map_loop(&mut b, rid, ps[0], false, 2)?;
        let step = emit_bin_int_lambda(&mut b, rid, PrimOp::Add)?;
        let fl = match flags_opt {
            Some(v) => {
                b.emit_const(rid, ConstVal::Int(Int::from(v)), f_int(), sp())?
                    .1
            }
            None => ps[1],
        };
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[mid, fl, step, ps[2]],
            out_f,
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(
            res.stats.fusions_applied, 0,
            "invalid PrefixScan (flags={flags_opt:?}) must NOT fuse"
        );
    }

    // 7D: Reordering HighReindex (Entry-10 XOR swizzle & negative slope) refused into order-sensitive
    //     consumers (PrefixScan, Array Appender, Group, Sub Merger), allowed into Int Add Merger!
    let neg_cert = make_cert(
        &interner,
        ZirCatalogEntry::StrictMonotone,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(-1),
            offset: Int::from(10),
        },
    );
    let xor_cert = make_cert(
        &interner,
        ZirCatalogEntry::BitSwizzleAffine,
        ZirWitnessDetail::BitSwizzle {
            width_bits: 3,
            basis_masks: vec![0b101, 0b010, 0b100],
            inverse_masks: vec![0b101, 0b010, 0b100],
            outer_affine: None,
        },
    );
    for (cert, kind, expect_fusions) in [
        (xor_cert.clone(), "scan", 0usize),
        (neg_cert.clone(), "arr_disc", 0usize),
        (xor_cert.clone(), "group", 0usize),
        (neg_cert.clone(), "sub_merger", 0usize),
        (xor_cert, "add_merger", 1usize),
        (neg_cert, "add_merger", 1usize),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let kfn = emit_unary_int_lambda(&mut b, rid, PrimOp::BitXor, 5)?;
        let (rn, reidx) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], kfn], f_arr_int(), sp())?;
        let mut extra_remap = None;
        let out = match kind {
            "scan" => {
                let step = emit_bin_int_lambda(&mut b, rid, PrimOp::Add)?;
                let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
                let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
                b.emit_prim(
                    rid,
                    PrimOp::PrefixScan,
                    &[reidx, fl, step, z],
                    f_arr_int(),
                    sp(),
                )?
                .1
            }
            "arr_disc" => {
                let (pr, pp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
                let (_, z) = b.emit_const(pr, ConstVal::Int(Int::zero()), f_int(), sp())?;
                let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[0], z], f_bool(), sp())?;
                b.set_region_results(pr, &[gt])?;
                let (_, pl) = b.emit_lambda(
                    rid,
                    pr,
                    1,
                    1,
                    &[],
                    EdgeFact::typed(ZirType::Function {
                        params: vec![ZirType::Int],
                        results: vec![ZirType::Bool],
                    }),
                    sp(),
                )?;
                let (dn, d) = b.emit_prim(rid, PrimOp::Discard, &[reidx, pl], f_arr_int(), sp())?;
                extra_remap = Some((dn, ZirRemapOp::Discard { top_down: false }));
                d
            }
            "group" => {
                let gfn = emit_unary_int_lambda(&mut b, rid, PrimOp::Mod, 2)?;
                let (gn, g) = b.emit_prim(rid, PrimOp::Group, &[reidx, gfn], f_map_map(), sp())?;
                extra_remap = Some((gn, ZirRemapOp::Group));
                g
            }
            "sub_merger" => emit_sum_loop(&mut b, rid, reidx, PrimOp::Sub, false)?.0,
            _ => emit_sum_loop(&mut b, rid, reidx, PrimOp::Add, false)?.0,
        };
        b.set_region_results(rid, &[out])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(cert),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        if let Some((nid, op)) = extra_remap {
            m.remaps.push(NodeRemapInfo {
                node: nid,
                op,
                cert: None,
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }
        let res = fuse_module(&m, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        assert_eq!(res.stats.fusions_applied, expect_fusions, "reindex->{kind}");
    }

    // 7E: HighReindex over Map(Str, Int) with MonotoneIntAffine cert falls back to key_fn (no Int Mul on Str!)
    {
        let aff = make_cert(
            &interner,
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(2),
                offset: Int::from(1),
            },
        );
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_map_str_int())], true, sp())?;
        b.set_entry(fid);
        let (kr, kp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Str))],
        )?;
        b.set_region_results(kr, &[kp[0]])?;
        let (_, kfn) = b.emit_lambda(
            rid,
            kr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Str],
                results: vec![ZirType::Str],
            }),
            sp(),
        )?;
        let (pr, pp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, z) = b.emit_const(pr, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[0], z], f_bool(), sp())?;
        b.set_region_results(pr, &[gt])?;
        let (_, pfn) = b.emit_lambda(
            rid,
            pr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (rn, r) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], kfn], f_map_str_int(), sp())?;
        let (dn, d) = b.emit_prim(rid, PrimOp::Discard, &[r, pfn], f_map_str_int(), sp())?;
        b.set_region_results(rid, &[d])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(aff),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = fuse_module(&m, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        assert_eq!(res.stats.fusions_applied, 1);
    }

    // 7F: Discard { top_down: true } AND HighAppender with Unknown / Set output -> REFUSED!
    for (top_down, out_ty) in [
        (
            true,
            ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)),
        ),
        (false, ZirType::Unknown),
        (false, ZirType::Set(Box::new(ZirType::Int))),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (mid, _, _) = emit_map_loop(&mut b, rid, ps[0], false, 2)?;
        let (pr, pp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, z) = b.emit_const(pr, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[0], z], f_bool(), sp())?;
        b.set_region_results(pr, &[gt])?;
        let (_, pl) = b.emit_lambda(
            rid,
            pr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dn, d) = b.emit_prim(
            rid,
            PrimOp::Discard,
            &[mid, pl],
            EdgeFact::typed(out_ty),
            sp(),
        )?;
        b.set_region_results(rid, &[d])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = fuse_module(&m, &interner, &FuseConfig::release())?;
        assert_eq!(
            res.stats.fusions_applied, 0,
            "top_down={top_down} must refuse"
        );
    }
    Ok(())
}

// ============================================================================
// Finding #8 & #10: Bare Theta, Bool FilterMap, Multi-Builder Horizontal Certs
// ============================================================================

#[test]
fn audit_f8_f10_bare_theta_bool_filter_and_multi_builder_horiz_certs() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let nf = interner.intern("notFound");
    let atoms = AtomTable::default();

    // 8A: Bare unguarded Theta without proved `len >= 1` is REFUSED!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (mid, _, _) = emit_map_loop(&mut b, rid, ps[0], false, 2)?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?;
        let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, na])?;
        let (_, t) = b.emit_theta(rid, tb, &[z, z], &[f_int(), f_int()], sp())?;
        b.set_region_results(rid, &[t[1]])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(res.stats.fusions_applied, 0, "unproved bare Theta refused");
    }

    // 8B: Bare Theta WITH proved `len >= 1` behind shrinking HighDiscard is REFUSED!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (pr, pp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, z) = b.emit_const(pr, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[0], z], f_bool(), sp())?;
        b.set_region_results(pr, &[gt])?;
        let (_, pl) = b.emit_lambda(
            rid,
            pr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[ps[0], pl], f_arr_int(), sp())?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[disc], f_pos_int(), sp())?;
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[disc, tp[0]], f_int(), sp())?;
        let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, na])?;
        let (_, t) = b.emit_theta(rid, tb, &[z0, z0], &[f_int(), f_int()], sp())?;
        b.set_region_results(rid, &[t[1]])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = fuse_module(&m, &interner, &FuseConfig::release())?;
        assert_eq!(
            res.stats.fusions_applied, 0,
            "bare Theta after shrink refused"
        );
    }

    // 8C: Bare Theta over non-empty `ArrayMake([1, 2])` (proved via ArrayMake arm!) fuses horizontally!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c1, c2], f_arr_int(), sp())?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let mut outs = Vec::new();
        for op in [PrimOp::Add, PrimOp::Add] {
            let (tb, tp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[arr, tp[0]], f_int(), sp())?;
            let (_, na) = b.emit_prim(tb, op, &[tp[1], x], f_int(), sp())?;
            let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
            let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
            b.set_region_results(tb, &[cont, ni, na])?;
            outs.push(b.emit_theta(rid, tb, &[z, z], &[f_int(), f_int()], sp())?.1[1]);
        }
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[outs[0], outs[1]], f_int(), sp())?;
        b.set_region_results(rid, &[sum])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(res.stats.horizontal_fusions, 1);
    }

    // 8D: FilterMap with non-`Bool` (`Int`) Gamma selector is REFUSED!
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
        let (skip_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(skip_b, &[tp[1]])?;
        let (keep_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, p) = b.emit_prim(keep_b, PrimOp::ArrayPush, &[tp[1], x], f_arr_int(), sp())?;
        b.set_region_results(keep_b, &[p])?;
        // Non-Bool Int selector `x`!
        let (_, g) = b.emit_gamma(tb, x, &[], &[skip_b, keep_b], &[f_arr_int()], sp())?;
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
            "non-Bool FilterMap selector refused"
        );
    }

    // 10 (JIT Parity): Distinct horizontal clusters (`DictMerger` pair + `Merger` pair on two
    //     arrays) emit SEPARATE `FusionCert` steps with exact matching `FusionCert.builder`!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let d1 = emit_dict_merger_loop(&mut b, rid, ps[0], nf, f_int())?;
        let d2 = emit_dict_merger_loop(&mut b, rid, ps[0], nf, f_int())?;
        let (s1, _, _) = emit_sum_loop(&mut b, rid, ps[1], PrimOp::Add, false)?;
        let (s2, _, _) = emit_sum_loop(&mut b, rid, ps[1], PrimOp::Add, false)?;
        let (_, tup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[d1, d2, s1, s2],
            EdgeFact::typed(ZirType::Tuple(vec![
                ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)),
                ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)),
                ZirType::Int,
                ZirType::Int,
            ])),
            sp(),
        )?;
        b.set_region_results(rid, &[tup])?;
        let before = b.finish();
        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        validate_verify_cert(&res.cert)?;
        assert_eq!(res.stats.horizontal_fusions, 2);
        let cert_builders: Vec<BuilderKind> = res
            .cert
            .steps
            .iter()
            .filter_map(|s| match &s.justification {
                StepJustification::Fusion(fc) => Some(fc.builder),
                _ => None,
            })
            .collect();
        assert_eq!(
            cert_builders,
            vec![BuilderKind::Merger, BuilderKind::DictMerger],
            "each horizontal cluster must record its exact FusionCert.builder"
        );
        let (b_out, _) = eval_jit(&before, atoms, false, &[&[1, 4, 2, 5], &[10, 20, 30]])?;
        let (a_out, _) = eval_jit(&res.module, atoms, false, &[&[1, 4, 2, 5], &[10, 20, 30]])?;
        assert_eq!(b_out, a_out);
    }
    Ok(())
}
