//! Round-3 key-validity & `cur.key` soundness + Cranelift JIT parity tests for
//! `R3-03a2/weld-fuse`:
//! - (a) `Range(10..13) -> ThetaApp(Map, x*2) -> HighDiscard(|v| v > 0)` (`Map`):
//!   fuses and produces `{0=>20, 1=>22, 2=>24}` (not `{10=>20, ...}`) matching JIT!
//! - (b) `FilterMap -> HighDiscard` (`Map` out or 2-arg pred) refused; 1-arg `Array` fuses!
//! - (c) `FlatMap -> HighDiscard(Map) / HighReindex / HighGroup(2-arg)` refused;
//!   `FlatMap -> HighGroup(1-arg) / PrefixScan` still fuses cleanly!
//! - (d) Multi-stage `key_valid` propagation across `HighDiscard(Array)` and non-identity `HighReindex(Array)`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel as CodegenOpt, rt_owned};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{FuseConfig, fuse_module};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_verify::{BuilderKind, validate_verify_cert};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeRemapInfo,
    ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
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
) -> Result<String, Box<dyn Error>> {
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
    let refs: Vec<&OwnedWord> = owned_args.iter().collect();
    let out = jit.call_func_owned(entry, &mut ctx, &refs)?;
    let fmt = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    for a in owned_args {
        ctx.heap.release(a)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak detected");
    Ok(fmt)
}

fn emit_pred_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arity: usize,
    use_key_eq_zero: bool,
    thr: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(RegionKind::Lambda, &vec![ParamSpec::new(f_int()); arity])?;
    let res = if use_key_eq_zero {
        let (_, z) = b.emit_const(lr, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.emit_prim(lr, PrimOp::Eq, &[lp[0], z], f_bool(), sp())?.1
    } else {
        let (_, c) = b.emit_const(lr, ConstVal::Int(Int::from(thr)), f_int(), sp())?;
        b.emit_prim(lr, PrimOp::Gt, &[lp[arity - 1], c], f_bool(), sp())?
            .1
    };
    b.set_region_results(lr, &[res])?;
    let (_, lam) = b.emit_lambda(
        rid,
        lr,
        u32::try_from(arity)?,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int; arity],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    Ok(lam)
}

fn emit_filter_map_gt(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    thr: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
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
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, tc) = b.emit_const(tb, ConstVal::Int(Int::from(thr)), f_int(), sp())?;
    let (_, pred) = b.emit_prim(tb, PrimOp::Gt, &[x, tc], f_bool(), sp())?;
    let (sb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(sb, &[tp[1]])?;
    let (kb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, p) = b.emit_prim(kb, PrimOp::ArrayPush, &[tp[1], x], f_arr_int(), sp())?;
    b.set_region_results(kb, &[p])?;
    let (_, g) = b.emit_gamma(tb, pred, &[], &[sb, kb], &[f_arr_int()], sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, g[0]])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    Ok(gouts[0])
}

fn emit_flat_map_pair(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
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
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, c10) = b.emit_const(tb, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, x10) = b.emit_prim(tb, PrimOp::Add, &[x, c10], f_int(), sp())?;
    let (_, sub) = b.emit_prim(tb, PrimOp::ArrayMake, &[x, x10], f_arr_int(), sp())?;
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
    let (_, ip) = b.emit_prim(itb, PrimOp::ArrayPush, &[itp[1], y], f_arr_int(), sp())?;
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
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    Ok(gouts[0])
}

#[test]
fn round3_a_range_map_to_high_discard_map_jit_parity() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let atoms = AtomTable::default();

    // (a) `Range(10..13) -> ThetaApp(Map, x*2) -> HighDiscard(|v| v > 0)` (`Map(Int, Int)`)
    // MUST produce `{0=>20, 1=>22, 2=>24}` (keys reset by `Map` to `cur.idx = 0..3`, NOT `10..13`)!
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
    b.set_entry(fid);
    let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, c13) = b.emit_const(rid, ConstVal::Int(Int::from(13)), f_int(), sp())?;
    let (_, rng) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c10, c13],
        f_rng_int(),
        sp(),
    )?;
    let (_, rlen) = b.emit_prim(rid, PrimOp::RangeLen, &[rng], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, rlen], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::RangeGet, &[rng, tp[0]], f_int(), sp())?;
    let (_, c2) = b.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Mul, &[x, c2], f_int(), sp())?;
    let (_, p) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, rlen], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, p])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, mid) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    let pred = emit_pred_lambda(&mut b, rid, 1, false, 0)?;
    let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[mid[0], pred], f_map_int(), sp())?;
    b.set_region_results(rid, &[disc])?;
    let mut before = b.finish();
    before.remaps.push(NodeRemapInfo {
        node: dn,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let res = fuse_module(&before, &interner, &FuseConfig::release())?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;
    assert_eq!(res.stats.fusions_applied, 1);
    assert_eq!(res.stats.deforested_intermediates, 1);
    assert_eq!(res.plans[0].builder, BuilderKind::Appender);
    for po in [false, true] {
        let b_out = eval_jit(&before, atoms, po, &[])?;
        let a_out = eval_jit(&res.module, atoms, po, &[])?;
        assert_eq!(b_out, a_out, "Range->Map->HighDiscard(Map) key mismatch");
        assert!(
            a_out.contains("int:0") && a_out.contains("int:20") && !a_out.contains("int:10"),
            "expected keys 0..3 not 10..13, got {a_out}"
        );
    }
    Ok(())
}

#[test]
fn round3_b_c_filter_and_flat_map_key_validity_guards() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let atoms = AtomTable::default();

    // (b) FilterMap -> HighDiscard is REFUSED for BOTH Map and Array outputs (Discard returns
    //     a key-preserving Map at runtime and FilterMap invalidates logical keys); meanwhile
    //     FilterMap -> PrefixScan FUSES with exact Cranelift JIT parity!
    for (pred_arity, map_out) in [
        (1usize, true),
        (2usize, true),
        (2usize, false),
        (1usize, false),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let fm = emit_filter_map_gt(&mut b, rid, ps[0], 2)?;
        let pred = emit_pred_lambda(&mut b, rid, pred_arity, pred_arity == 2, 3)?;
        let out_f = if map_out { f_map_int() } else { f_arr_int() };
        let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[fm, pred], out_f, sp())?;
        b.set_region_results(rid, &[disc])?;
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
        validate_module(&res.module)?;
        assert_eq!(
            res.stats.fusions_applied, 0,
            "FilterMap->Discard(arity={pred_arity}, map_out={map_out}) must refuse"
        );
    }
    // Positive control for FilterMap -> PrefixScan (JIT parity) + Map -> Reindex(Identity, Array)!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let fm = emit_filter_map_gt(&mut b, rid, ps[0], 2)?;
        let (sr, sps) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, add) = b.emit_prim(sr, PrimOp::Add, &[sps[0], sps[1]], f_int(), sp())?;
        b.set_region_results(sr, &[add])?;
        let (_, sl) = b.emit_lambda(
            rid,
            sr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, scan) =
            b.emit_prim(rid, PrimOp::PrefixScan, &[fm, fl, sl, z], f_arr_int(), sp())?;
        b.set_region_results(rid, &[scan])?;
        let before = b.finish();
        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        assert_eq!(res.stats.fusions_applied, 1);
        let b_out = eval_jit(&before, atoms, false, &[&[1, 2, 3, 4, 5]])?;
        let a_out = eval_jit(&res.module, atoms, false, &[&[1, 2, 3, 4, 5]])?;
        assert_eq!(b_out, a_out);
    }
    {
        let id_c = make_cert(
            &interner,
            ZirCatalogEntry::Identity,
            ZirWitnessDetail::Identity,
        );
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(kr, &[kp[0]])?;
        let (_, kl) = b.emit_lambda(
            rid,
            kr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (r1n, r1) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], kl], f_arr_int(), sp())?;
        let (r2n, r2) = b.emit_prim(rid, PrimOp::Reindex, &[r1, kl], f_arr_int(), sp())?;
        b.set_region_results(rid, &[r2])?;
        let mut m = b.finish();
        for nid in [r1n, r2n] {
            m.remaps.push(NodeRemapInfo {
                node: nid,
                op: ZirRemapOp::Reindex {
                    move_kind: RemapMoveKind::Repack,
                    has_val_fn: false,
                },
                cert: Some(id_c.clone()),
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }
        let res = fuse_module(&m, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        assert_eq!(res.stats.fusions_applied, 1);
        assert_eq!(res.plans[0].builder, BuilderKind::Appender);
    }

    // (c) FlatMap -> HighDiscard(Map) / HighReindex / HighGroup(1-arg or 2-arg) REFUSED
    //     (Group preserves original source keys in nested Map(K2, Map(K1, V)) buckets);
    //     FlatMap -> PrefixScan FUSES!
    let id_cert = make_cert(
        &interner,
        ZirCatalogEntry::Identity,
        ZirWitnessDetail::Identity,
    );
    for (kind, expect_fusions) in [
        ("disc_map", 0usize),
        ("reindex", 0usize),
        ("group_2", 0usize),
        ("group_1", 0usize),
        ("scan", 1usize),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let fm = emit_flat_map_pair(&mut b, rid, ps[0])?;
        let mut remap = None;
        let out = match kind {
            "disc_map" => {
                let pred = emit_pred_lambda(&mut b, rid, 1, false, 0)?;
                let (dn, d) = b.emit_prim(rid, PrimOp::Discard, &[fm, pred], f_map_int(), sp())?;
                remap = Some((dn, ZirRemapOp::Discard { top_down: false }, None));
                d
            }
            "reindex" => {
                let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
                b.set_region_results(kr, &[kp[0]])?;
                let (_, kl) = b.emit_lambda(
                    rid,
                    kr,
                    1,
                    1,
                    &[],
                    EdgeFact::typed(ZirType::Function {
                        params: vec![ZirType::Int],
                        results: vec![ZirType::Int],
                    }),
                    sp(),
                )?;
                let (rn, r) = b.emit_prim(rid, PrimOp::Reindex, &[fm, kl], f_map_int(), sp())?;
                remap = Some((
                    rn,
                    ZirRemapOp::Reindex {
                        move_kind: RemapMoveKind::Repack,
                        has_val_fn: false,
                    },
                    Some(id_cert.clone()),
                ));
                r
            }
            "group_2" | "group_1" => {
                let arity = if kind == "group_2" { 2 } else { 1 };
                let (kr, kp) =
                    b.create_region(RegionKind::Lambda, &vec![ParamSpec::new(f_int()); arity])?;
                let (_, c2) = b.emit_const(kr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
                let (_, km) = b.emit_prim(kr, PrimOp::Mod, &[kp[0], c2], f_int(), sp())?;
                b.set_region_results(kr, &[km])?;
                let (_, kl) = b.emit_lambda(
                    rid,
                    kr,
                    u32::try_from(arity)?,
                    1,
                    &[],
                    EdgeFact::typed(ZirType::Function {
                        params: vec![ZirType::Int; arity],
                        results: vec![ZirType::Int],
                    }),
                    sp(),
                )?;
                let (gn, g) = b.emit_prim(rid, PrimOp::Group, &[fm, kl], f_map_map(), sp())?;
                remap = Some((gn, ZirRemapOp::Group, None));
                g
            }
            _ => {
                let (sr, sps) = b.create_region(
                    RegionKind::Lambda,
                    &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
                )?;
                let (_, add) = b.emit_prim(sr, PrimOp::Add, &[sps[0], sps[1]], f_int(), sp())?;
                b.set_region_results(sr, &[add])?;
                let (_, sl) = b.emit_lambda(
                    rid,
                    sr,
                    2,
                    1,
                    &[],
                    EdgeFact::typed(ZirType::Function {
                        params: vec![ZirType::Int, ZirType::Int],
                        results: vec![ZirType::Int],
                    }),
                    sp(),
                )?;
                let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
                let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
                b.emit_prim(rid, PrimOp::PrefixScan, &[fm, fl, sl, z], f_arr_int(), sp())?
                    .1
            }
        };
        b.set_region_results(rid, &[out])?;
        let mut m = b.finish();
        if let Some((nid, op, cert)) = remap {
            m.remaps.push(NodeRemapInfo {
                node: nid,
                op,
                cert,
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }
        let res = fuse_module(&m, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        assert_eq!(res.stats.fusions_applied, expect_fusions, "FlatMap->{kind}");
    }

    // (d) Multi-stage chain `key_valid` checks inside `verify_stage_properties`:
    //     1) `FilterMap -> HighDiscard(2-arg, Array) -> PrefixScan` refused!
    //     2) `FilterMap -> HighReindex(Identity, Array) -> PrefixScan` refused!
    //     3) `Array -> HighDiscard(1-arg, Array) -> HighDiscard(1-arg, Map)` refused!
    //     4) `Array -> HighReindex(slope=2, Array) -> HighDiscard(1-arg, Map)` refused!
    for case in 0u8..4 {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let mut remaps = Vec::new();
        let out = match case {
            0 => {
                let fm = emit_filter_map_gt(&mut b, rid, ps[0], 0)?;
                let p2 = emit_pred_lambda(&mut b, rid, 2, true, 0)?;
                let (dn, d) = b.emit_prim(rid, PrimOp::Discard, &[fm, p2], f_arr_int(), sp())?;
                remaps.push((dn, ZirRemapOp::Discard { top_down: false }, None));
                let (sr, sps) = b.create_region(
                    RegionKind::Lambda,
                    &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
                )?;
                let (_, add) = b.emit_prim(sr, PrimOp::Add, &[sps[0], sps[1]], f_int(), sp())?;
                b.set_region_results(sr, &[add])?;
                let (_, sl) = b.emit_lambda(
                    rid,
                    sr,
                    2,
                    1,
                    &[],
                    EdgeFact::typed(ZirType::Function {
                        params: vec![ZirType::Int, ZirType::Int],
                        results: vec![ZirType::Int],
                    }),
                    sp(),
                )?;
                let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
                let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
                b.emit_prim(rid, PrimOp::PrefixScan, &[d, fl, sl, z], f_arr_int(), sp())?
                    .1
            }
            1 => {
                let fm = emit_filter_map_gt(&mut b, rid, ps[0], 0)?;
                let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
                b.set_region_results(kr, &[kp[0]])?;
                let (_, kl) = b.emit_lambda(
                    rid,
                    kr,
                    1,
                    1,
                    &[],
                    EdgeFact::typed(ZirType::Function {
                        params: vec![ZirType::Int],
                        results: vec![ZirType::Int],
                    }),
                    sp(),
                )?;
                let (rn, r) = b.emit_prim(rid, PrimOp::Reindex, &[fm, kl], f_arr_int(), sp())?;
                remaps.push((
                    rn,
                    ZirRemapOp::Reindex {
                        move_kind: RemapMoveKind::Repack,
                        has_val_fn: false,
                    },
                    Some(id_cert.clone()),
                ));
                let (sr, sps) = b.create_region(
                    RegionKind::Lambda,
                    &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
                )?;
                let (_, add) = b.emit_prim(sr, PrimOp::Add, &[sps[0], sps[1]], f_int(), sp())?;
                b.set_region_results(sr, &[add])?;
                let (_, sl) = b.emit_lambda(
                    rid,
                    sr,
                    2,
                    1,
                    &[],
                    EdgeFact::typed(ZirType::Function {
                        params: vec![ZirType::Int, ZirType::Int],
                        results: vec![ZirType::Int],
                    }),
                    sp(),
                )?;
                let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
                let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
                b.emit_prim(rid, PrimOp::PrefixScan, &[r, fl, sl, z], f_arr_int(), sp())?
                    .1
            }
            2 => {
                let p1 = emit_pred_lambda(&mut b, rid, 1, false, 0)?;
                let (d1n, d1) =
                    b.emit_prim(rid, PrimOp::Discard, &[ps[0], p1], f_arr_int(), sp())?;
                let (d2n, d2) = b.emit_prim(rid, PrimOp::Discard, &[d1, p1], f_map_int(), sp())?;
                remaps.push((d1n, ZirRemapOp::Discard { top_down: false }, None));
                remaps.push((d2n, ZirRemapOp::Discard { top_down: false }, None));
                d2
            }
            _ => {
                let aff_cert = make_cert(
                    &interner,
                    ZirCatalogEntry::StrictMonotone,
                    ZirWitnessDetail::MonotoneIntAffine {
                        slope: Int::from(2),
                        offset: Int::zero(),
                    },
                );
                let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
                let (_, c2) = b.emit_const(kr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
                let (_, mul) = b.emit_prim(kr, PrimOp::Mul, &[kp[0], c2], f_int(), sp())?;
                b.set_region_results(kr, &[mul])?;
                let (_, kl) = b.emit_lambda(
                    rid,
                    kr,
                    1,
                    1,
                    &[],
                    EdgeFact::typed(ZirType::Function {
                        params: vec![ZirType::Int],
                        results: vec![ZirType::Int],
                    }),
                    sp(),
                )?;
                let (rn, r) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], kl], f_arr_int(), sp())?;
                let p1 = emit_pred_lambda(&mut b, rid, 1, false, 0)?;
                let (dn, d) = b.emit_prim(rid, PrimOp::Discard, &[r, p1], f_map_int(), sp())?;
                remaps.push((
                    rn,
                    ZirRemapOp::Reindex {
                        move_kind: RemapMoveKind::Repack,
                        has_val_fn: false,
                    },
                    Some(aff_cert),
                ));
                remaps.push((dn, ZirRemapOp::Discard { top_down: false }, None));
                d
            }
        };
        b.set_region_results(rid, &[out])?;
        let mut m = b.finish();
        for (nid, op, cert) in remaps {
            m.remaps.push(NodeRemapInfo {
                node: nid,
                op,
                cert,
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }
        let res = fuse_module(&m, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        assert_eq!(
            res.stats.fusions_applied, 0,
            "multi-stage key_valid case {case}"
        );
    }
    Ok(())
}
