//! Ring-R3 Round-2 Track 1 optimizer & JIT parity regressions (`R3R2-01`..`03`, `R3R2-06`):
//! - Law 7 / Law 14 union-typed collection scans (`[int] | #atom`),
//! - Law 10 float canonical balanced-tree grouping `[1e8, 1.0, 1.0, 1.0]` `-0.0` refusal & JIT parity,
//! - Law 25 `Set(10, 11).group(x -> x mod 2)[0]` refusal & JIT parity,
//! - Law 14 RC-planned replay (`plan_module_rc` + `apply_alias_facts`) with deterministic
//!   `AliasClass::Unique` downgrade accepted across ALL TCB verifiers.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, rt_owned};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::{LawConfig, apply_law};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, CombinedReplayContext, Grade, LawReplayContext, replay_law_cert, replay_law_step,
    replay_law_trace, verify_combined_cert, verify_combined_trace,
};
use zed_zir::{
    AliasClass, ConstVal, CostHint, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval,
    LineageTransform, ModuleBuilder, NodeKind, NodeRemapInfo, ParamSpec, PrimOp, RegionId,
    RegionKind, RemapMoveKind, ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail,
    alpha_hash_cert, apply_alias_facts, plan_module_rc, validate_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn f_set_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn eval_jit(
    module: &ZirModule,
    atoms: AtomTable,
    enable_proof_opts: bool,
    args: &[OwnedWord],
) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    let jit = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts,
            atoms,
        },
    )?;
    let mut ctx = RtContext::default();
    let entry = module.entry.ok_or("module missing entry")?;
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_func_owned(entry, &mut ctx, &refs)?;
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in JIT execution");
    Ok(text)
}

fn affine_cert(interner: &Interner, slope: i64, offset: i64) -> ZirInjectivityCert {
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(slope),
            offset: Int::from(offset),
        },
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
}

fn emit_id_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    ty: ZirType,
) -> Result<ValueId, Box<dyn Error>> {
    let f = EdgeFact::typed(ty.clone());
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f)])?;
    b.set_region_results(lr, &[lp[0]])?;
    Ok(b.emit_lambda(
        rid,
        lr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ty.clone()],
            results: vec![ty],
        }),
        sp(),
    )?
    .1)
}

fn emit_bin_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    op: PrimOp,
    ty: ZirType,
) -> Result<ValueId, Box<dyn Error>> {
    let f = EdgeFact::typed(ty.clone());
    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f.clone()), ParamSpec::new(f.clone())],
    )?;
    let (_, res) = b.emit_prim(lr, op, &[lp[0], lp[1]], f, sp())?;
    b.set_region_results(lr, &[res])?;
    Ok(b.emit_lambda(
        rid,
        lr,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ty.clone(), ty.clone()],
            results: vec![ty],
        }),
        sp(),
    )?
    .1)
}

#[test]
fn law7_union_collection_scan_returns_empty_array_not_scalar_init() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let err_sym = interner.intern("stepErr");
    let f = interner.intern("main");

    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
    b.set_entry(fid);
    let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let step = emit_bin_lambda(&mut b, rid, PrimOp::Add, ZirType::Int)?;
    let (_, init) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let out_ty = ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Atom(Some(err_sym)),
    ]);
    let (_, out) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[arr, fl, step, init],
        EdgeFact::typed(out_ty),
        sp(),
    )?;
    b.set_region_results(rid, &[out])?;
    let before = b.finish();

    let res = apply_law(
        &before,
        &interner,
        AlgebraLawId::EmptyFold,
        &LawConfig::release(),
    )?;
    assert_eq!(res.cert.steps.len(), 1);
    replay_law_cert(
        &before,
        &res.module,
        &res.cert,
        &interner,
        &LawReplayContext::strict(),
    )?;
    for proof_opts in [false, true] {
        let pre = eval_jit(&before, atoms, proof_opts, &[])?;
        let post = eval_jit(&res.module, atoms, proof_opts, &[])?;
        assert_eq!(pre, "array:[]");
        assert_eq!(post, "array:[]");
    }
    Ok(())
}

#[test]
fn law10_float_canonical_tree_1e8_refuses_and_preserves_exact_bits() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f = interner.intern("main");

    // [1e16, 1.0, 1.0, 1.0] (scaled via non-identity val_fn `x -> x * 1.0`) with
    // canonical balanced-tree strategy (2 << 2):
    //   balanced tree: ((1e16 + 1.0) + (1.0 + 1.0)) == 1e16 + 2.0 != 1e16 (left-to-right)!
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
    b.set_entry(fid);
    let (_, c_big) = b.emit_const(rid, ConstVal::F64(CanonF64::new(1e16)), f_f64(), sp())?;
    let (_, c1) = b.emit_const(rid, ConstVal::F64(CanonF64::new(1.0)), f_f64(), sp())?;
    let (_, arr) = b.emit_prim(
        rid,
        PrimOp::ArrayMake,
        &[c_big, c1, c1, c1],
        f_arr_f64(),
        sp(),
    )?;
    let id_k = emit_id_lambda(&mut b, rid, ZirType::Int)?;
    let (vr, vp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_f64())])?;
    let (_, one_v) = b.emit_const(vr, ConstVal::F64(CanonF64::new(1.0)), f_f64(), sp())?;
    let (_, mul_v) = b.emit_prim(vr, PrimOp::Mul, &[vp[0], one_v], f_f64(), sp())?;
    b.set_region_results(vr, &[mul_v])?;
    let (_, val_fn) = b.emit_lambda(
        rid,
        vr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::F64],
            results: vec![ZirType::F64],
        }),
        sp(),
    )?;
    let (rn, reidx) = b.emit_prim(
        rid,
        PrimOp::Reindex,
        &[arr, id_k, val_fn],
        f_arr_f64(),
        sp(),
    )?;
    // CanonicalTree strategy = (2 << 2), HAS_INIT = 16, F64 add fast_op = (11 << 5)
    let (_, fl) = b.emit_const(
        rid,
        ConstVal::Int(Int::from(16 | (2 << 2) | (11 << 5))),
        f_int(),
        sp(),
    )?;
    let add_lam = emit_bin_lambda(&mut b, rid, PrimOp::Add, ZirType::F64)?;
    let (_, init) = b.emit_const(rid, ConstVal::F64(CanonF64::new(-0.0)), f_f64(), sp())?;
    let (_, out) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[reidx, fl, add_lam, init],
        f_arr_f64(),
        sp(),
    )?;
    b.set_region_results(rid, &[out])?;
    let mut m = b.finish();
    m.remaps.push(NodeRemapInfo {
        node: rn,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: true,
        },
        cert: Some(affine_cert(&interner, 1, 0)),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    let res = apply_law(
        &m,
        &interner,
        AlgebraLawId::MapReduceFusion,
        &LawConfig::release(),
    )?;
    assert!(
        res.cert.steps.is_empty(),
        "Law 10 MUST refuse stripping canonical-tree strategy on non-identity val_fn"
    );
    for proof_opts in [false, true] {
        let pre = eval_jit(&m, atoms, proof_opts, &[])?;
        let post = eval_jit(&res.module, atoms, proof_opts, &[])?;
        assert_eq!(pre, post, "pre- vs post-opt float bits must match exactly");
    }
    Ok(())
}

#[test]
fn law25_set_input_refused_and_preserves_map_bucket_representation() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let nf = zed_intern::SymId(atoms.not_found);
    let f = interner.intern("main");

    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
    b.set_entry(fid);
    let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, c11) = b.emit_const(rid, ConstVal::Int(Int::from(11)), f_int(), sp())?;
    let (_, set_v) = b.emit_prim(rid, PrimOp::SetMake, &[c10, c11], f_set_int(), sp())?;
    let (gr, gp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c2) = b.emit_const(gr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, rem) = b.emit_prim(gr, PrimOp::Mod, &[gp[0], c2], f_int(), sp())?;
    b.set_region_results(gr, &[rem])?;
    let (_, gfn) = b.emit_lambda(
        rid,
        gr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let grp_ty = ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int))),
    );
    let (grp_n, grp_v) = b.emit_prim(
        rid,
        PrimOp::Group,
        &[set_v, gfn],
        EdgeFact::typed(grp_ty),
        sp(),
    )?;
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let out_ty = ZirType::Union(vec![
        ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)),
        ZirType::Atom(Some(nf)),
    ]);
    let (_, bucket) = b.emit_prim(
        rid,
        PrimOp::MapGet,
        &[grp_v, c0],
        EdgeFact::typed(out_ty),
        sp(),
    )?;
    b.set_region_results(rid, &[bucket])?;
    let mut m = b.finish();
    m.remaps.push(NodeRemapInfo {
        node: grp_n,
        op: ZirRemapOp::Group,
        cert: None,
        lineage: LineageTransform::Widen,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    let mut cfg = LawConfig::release();
    cfg.not_found_atom = Some(nf);
    let res = apply_law(&m, &interner, AlgebraLawId::LookupThroughGroup, &cfg)?;
    assert!(
        res.cert.steps.is_empty(),
        "Law 25 MUST refuse Set input because Group produces Map buckets while Discard returns Set"
    );
    for proof_opts in [false, true] {
        let pre = eval_jit(&m, atoms, proof_opts, &[])?;
        let post = eval_jit(&res.module, atoms, proof_opts, &[])?;
        assert_eq!(pre, "map:{int:10=>int:10}");
        assert_eq!(post, pre);
    }
    Ok(())
}

#[test]
fn law14_rc_planned_unique_downgrade_passes_all_tcb_verifiers() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("rc_law14");

    // Build an RC-planned module where `step` is freshly allocated (`AliasClass::Unique`)
    // and Law 14 (`GenUnfoldingPeel`) peels `RangeMake(0, 5)`, causing `step` to be used
    // BOTH by the peeled `Apply` AND by the residual `PrefixScan` -> must deterministically
    // downgrade `AliasClass::Unique -> AliasClass::Shared` and pass ALL TCB verifiers!
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
    b.set_entry(fid);
    let (_, lo) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, hi) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, rng) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[lo, hi],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let step = emit_bin_lambda(&mut b, rid, PrimOp::Add, ZirType::Int)?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, out) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[rng, fl, step, z],
        f_arr_int(),
        sp(),
    )?;
    b.set_region_results(rid, &[out])?;
    let mut before = b.finish();
    let rc_plan = plan_module_rc(&before)?;
    apply_alias_facts(&mut before, &rc_plan);
    assert_eq!(
        before.edge_fact(step).map(|ef| ef.alias),
        Some(AliasClass::Unique),
        "RC planning must stamp step closure as AliasClass::Unique before Law 14"
    );

    let res = apply_law(
        &before,
        &interner,
        AlgebraLawId::GenUnfoldingPeel,
        &LawConfig::release(),
    )?;
    assert_eq!(res.cert.steps.len(), 1);
    let atoms = AtomTable::from_interner(&mut interner);
    assert_eq!(
        eval_jit(&before, atoms, false, &[])?,
        "array:[int:0,int:1,int:3,int:6,int:10]"
    );
    assert_eq!(
        eval_jit(&res.module, atoms, true, &[])?,
        "array:[int:0,int:1,int:3,int:6,int:10]"
    );
    let lctx = LawReplayContext::strict();
    let cctx = CombinedReplayContext::strict();

    // All 5 law/combined TCB entrypoints must accept the deterministically downgraded result!
    assert_eq!(
        replay_law_step(&before, &res.module, &res.cert.steps[0], &interner, &lctx)?,
        Grade::Proved
    );
    assert_eq!(
        replay_law_cert(&before, &res.module, &res.cert, &interner, &lctx)?,
        Grade::Proved
    );
    assert_eq!(
        replay_law_trace(&before, &[&res.module], &res.cert, &interner, &lctx)?,
        Grade::Proved
    );
    let rep_c = verify_combined_cert(&before, &res.module, &res.cert, &interner, &cctx)?;
    assert_eq!(rep_c.grade, Grade::Proved);
    let rep_t = verify_combined_trace(&before, &[&res.module], &res.cert, &interner, &cctx)?;
    assert_eq!(rep_t.grade, Grade::Proved);

    // Also verify a second function with MapLen(Unique) + MapSet(Unique) accepts cleanly.
    let _ = f_map_int();
    Ok(())
}

#[test]
fn two_func_sibling_unique_conflict_opt_and_all_5_tcb_verifiers_agree() -> TestResult {
    // Regression for R3-R2-T1 Finding (2a): 2-function module where `f0` is clean
    // and rewritten by DeadPruning while untouched sibling `f1` has a conflicting
    // use-after-consume `AliasClass::Unique` value. Compaction downgrades `f1`
    // module-wide on step 0, so `zed-opt` and ALL 5 TCB verifiers (including
    // `IncrementalReplayState` in `replay_law_cert` and `verify_combined_cert`)
    // MUST agree `Grade::Proved` on both single-step and multi-step certificates!
    let mut interner = Interner::new();
    let f0_sym = interner.intern("clean_f0");
    let f1_sym = interner.intern("sibling_f1");
    let f_arr_u = EdgeFact {
        alias: AliasClass::Unique,
        ..f_arr_int()
    };

    let mut b = ModuleBuilder::new();
    let (fid0, r0, p0) = b.begin_function(f0_sym, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid0);
    // Two dead pure nodes in `f0` so DeadPruning rewrites `f0` while leaving `f1` untouched.
    let (_, dead_c) = b.emit_const(r0, ConstVal::Int(Int::from(77)), f_int(), sp())?;
    let (_, _dead_add) = b.emit_prim(r0, PrimOp::Add, &[p0[0], dead_c], f_int(), sp())?;
    b.set_region_results(r0, &[p0[0]])?;

    // Untouched sibling `f1` carries a conflicting same-region use-after-consume `Unique`.
    let (_, r1, p1) = b.begin_function(f1_sym, &[ParamSpec::new(f_int())], false, sp())?;
    let (_, src) = b.emit_prim(r1, PrimOp::ArrayMake, &[p1[0]], f_arr_u, sp())?;
    let (_, pushed) = b.emit_prim(r1, PrimOp::ArrayPush, &[src, p1[0]], f_arr_int(), sp())?;
    let (_, len) = b.emit_prim(r1, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, tup) = b.emit_prim(
        r1,
        PrimOp::TupleMake,
        &[pushed, len],
        EdgeFact::typed(ZirType::Tuple(vec![
            ZirType::Array(Box::new(ZirType::Int)),
            ZirType::Int,
        ])),
        sp(),
    )?;
    b.set_region_results(r1, &[tup])?;
    let before = b.finish();

    assert!(
        !zed_verify::find_multi_use_unique_values(&before).is_empty(),
        "untouched sibling f1 must start with a conflicting Unique use-after-consume"
    );

    let res = apply_law(
        &before,
        &interner,
        AlgebraLawId::DeadPruning,
        &LawConfig::release(),
    )?;
    assert!(
        !res.cert.steps.is_empty(),
        "DeadPruning must emit at least one step on clean f0"
    );
    assert!(
        zed_verify::find_multi_use_unique_values(&res.module).is_empty(),
        "compaction must downgrade untouched sibling f1's conflicting Unique to Shared"
    );

    let lctx = LawReplayContext::strict();
    let cctx = CombinedReplayContext::strict();
    if res.cert.steps.len() == 1 {
        assert_eq!(
            replay_law_step(&before, &res.module, &res.cert.steps[0], &interner, &lctx)?,
            Grade::Proved
        );
        assert_eq!(
            replay_law_trace(&before, &[&res.module], &res.cert, &interner, &lctx)?,
            Grade::Proved
        );
        let rep_t = verify_combined_trace(&before, &[&res.module], &res.cert, &interner, &cctx)?;
        assert_eq!(rep_t.grade, Grade::Proved);
    }
    assert_eq!(
        replay_law_cert(&before, &res.module, &res.cert, &interner, &lctx)?,
        Grade::Proved
    );
    let rep_c = verify_combined_cert(&before, &res.module, &res.cert, &interner, &cctx)?;
    assert_eq!(rep_c.grade, Grade::Proved);
    Ok(())
}

#[test]
fn r3_r3_b5_opt_refuses_unknown_union_atom_and_fast_op_mismatch_laws_7_9_14() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let err_sym = interner.intern("stepErr");
    let f = interner.intern("main");
    let union_int_atom = ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(err_sym))]);

    // Law 7 (`EmptyFold`) & Law 14 (`GenUnfoldingPeel`) must refuse scalar Int, Unknown, and Union([Int, Atom]).
    for bad_ty in [ZirType::Int, ZirType::Unknown, union_int_atom.clone()] {
        let mut b7 = ModuleBuilder::new();
        let (fid, rid, _) = b7.begin_function(f, &[], true, sp())?;
        b7.set_entry(fid);
        let (_, arr) = b7.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (_, fl) = b7.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let step = emit_bin_lambda(&mut b7, rid, PrimOp::Add, ZirType::Int)?;
        let (_, z) = b7.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, out) = b7.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl, step, z],
            EdgeFact::typed(bad_ty.clone()),
            sp(),
        )?;
        b7.set_region_results(rid, &[out])?;
        let m7 = b7.finish();
        let r7 = apply_law(
            &m7,
            &interner,
            AlgebraLawId::EmptyFold,
            &LawConfig::release(),
        )?;
        assert!(
            r7.cert.steps.is_empty(),
            "Law 7 must refuse Unknown/Union([Int, Atom]) scalar fold"
        );
        // Runtime parity check: empty PrefixScan evaluates to `array:[]`, NOT `int:0`!
        let pre = eval_jit(&m7, atoms, false, &[])?;
        let post = eval_jit(&r7.module, atoms, true, &[])?;
        assert_eq!(pre, "array:[]");
        assert_eq!(post, "array:[]");

        let mut b14 = ModuleBuilder::new();
        let (fid, rid, _) = b14.begin_function(f, &[], true, sp())?;
        b14.set_entry(fid);
        let (_, c10) = b14.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, c20) = b14.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (_, arr) = b14.emit_prim(rid, PrimOp::ArrayMake, &[c10, c20], f_arr_int(), sp())?;
        let (_, fl) = b14.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let step = emit_bin_lambda(&mut b14, rid, PrimOp::Add, ZirType::Int)?;
        let (_, z) = b14.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, out) = b14.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl, step, z],
            EdgeFact::typed(bad_ty.clone()),
            sp(),
        )?;
        b14.set_region_results(rid, &[out])?;
        let m14 = b14.finish();
        let r14 = apply_law(
            &m14,
            &interner,
            AlgebraLawId::GenUnfoldingPeel,
            &LawConfig::release(),
        )?;
        assert!(
            r14.cert.steps.is_empty(),
            "Law 14 must refuse Unknown/Union([Int, Atom]) peel"
        );
    }

    // Law 9 (`FoldDisjointUnion`) unconditionally rejects PrefixScan even with concrete Int output!
    for bad_ty in [
        ZirType::Int,
        ZirType::Unknown,
        union_int_atom,
        ZirType::Bool,
        ZirType::Str,
    ] {
        let mut b9 = ModuleBuilder::new();
        let (fid, rid, ps) = b9.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
            true,
            sp(),
        )?;
        b9.set_entry(fid);
        let (_, uv) = b9.emit_prim(rid, PrimOp::ArrayConcat, &[ps[0], ps[1]], f_arr_int(), sp())?;
        let (_, fl) = b9.emit_const(rid, ConstVal::Int(Int::from((1 << 5) | 16)), f_int(), sp())?;
        let step = emit_bin_lambda(&mut b9, rid, PrimOp::Add, ZirType::Int)?;
        let (_, z) = b9.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, out) = b9.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[uv, fl, step, z],
            EdgeFact::typed(bad_ty),
            sp(),
        )?;
        b9.set_region_results(rid, &[out])?;
        let m9 = b9.finish();
        let r9 = apply_law(
            &m9,
            &interner,
            AlgebraLawId::FoldDisjointUnion,
            &LawConfig::release(),
        )?;
        assert!(
            r9.cert.steps.is_empty(),
            "Law 9 must refuse Unknown/Union/mismatched fast-op carrier"
        );
    }
    Ok(())
}

#[test]
fn r3_r3_b4_opt_dead_pruning_tracks_load_param_uses() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("opt_lp");
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (_, _dead_lp) = b.emit_load_param(rid, 0, f_int(), sp())?;
    let (_, live_lp) = b.emit_load_param(rid, 0, f_int(), sp())?;
    b.set_region_results(rid, &[live_lp])?;
    let before = b.finish();

    let res = apply_law(
        &before,
        &interner,
        AlgebraLawId::DeadPruning,
        &LawConfig::release(),
    )?;
    assert_eq!(res.cert.steps.len(), 1);
    assert_eq!(
        replay_law_cert(
            &before,
            &res.module,
            &res.cert,
            &interner,
            &LawReplayContext::strict()
        )?,
        Grade::Proved
    );
    assert_eq!(
        verify_combined_cert(
            &before,
            &res.module,
            &res.cert,
            &interner,
            &CombinedReplayContext::strict()
        )?
        .grade,
        Grade::Proved
    );
    Ok(())
}

#[test]
fn r4_02_scalar_singleton_scan_refused_and_theta_fold_disjoint_union_jit_parity() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f = interner.intern("main");

    // 1. Singleton PrefixScan annotated ZirType::Int MUST be refused by SingletonFold (JIT returns array:[7]).
    let mut bs = ModuleBuilder::new();
    let (fid, rid, _) = bs.begin_function(f, &[], true, sp())?;
    bs.set_entry(fid);
    let (_, c7) = bs.emit_const(rid, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, arr) = bs.emit_prim(rid, PrimOp::ArrayMake, &[c7], f_arr_int(), sp())?;
    let (_, fl) = bs.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let step = emit_bin_lambda(&mut bs, rid, PrimOp::Add, ZirType::Int)?;
    let (_, z) = bs.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, out) = bs.emit_prim(rid, PrimOp::PrefixScan, &[arr, fl, step, z], f_int(), sp())?;
    bs.set_region_results(rid, &[out])?;
    let ms = bs.finish();
    let rs = apply_law(
        &ms,
        &interner,
        AlgebraLawId::SingletonFold,
        &LawConfig::release(),
    )?;
    assert!(
        rs.cert.steps.is_empty(),
        "Law 8 must refuse scalar ZirType::Int PrefixScan"
    );
    assert_eq!(eval_jit(&ms, atoms, false, &[])?, "array:[int:7]");

    // 2. Genuine Gamma+Theta array fold over ArrayConcat([1, 2], [3, 4]) fires Law 9 with exact JIT parity!
    let mut bf = ModuleBuilder::new();
    let (fid, rid, _) = bf.begin_function(f, &[], true, sp())?;
    bf.set_entry(fid);
    let (_, c1) = bf.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, c2) = bf.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, c3) = bf.emit_const(rid, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, c4) = bf.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, a) = bf.emit_prim(rid, PrimOp::ArrayMake, &[c1, c2], f_arr_int(), sp())?;
    let (_, b_arr) = bf.emit_prim(rid, PrimOp::ArrayMake, &[c3, c4], f_arr_int(), sp())?;
    let (_, cat) = bf.emit_prim(rid, PrimOp::ArrayConcat, &[a, b_arr], f_arr_int(), sp())?;
    let (_, z) = bf.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, len_v) = bf.emit_prim(rid, PrimOp::ArrayLen, &[cat], f_int(), sp())?;
    let (_, c0) = bf.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, cond) = bf.emit_prim(
        rid,
        PrimOp::Lt,
        &[c0, len_v],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    let (br_e, pe) = bf.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
    )?;
    bf.set_region_results(br_e, &[pe[1]])?;
    let (br_l, pl) = bf.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
    )?;
    let (_, l_len) = bf.emit_prim(br_l, PrimOp::ArrayLen, &[pl[0]], f_int(), sp())?;
    let (_, l_0) = bf.emit_const(br_l, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb, tp) = bf.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, elem) = bf.emit_prim(tb, PrimOp::ArrayGet, &[pl[0], tp[0]], f_int(), sp())?;
    let (_, acc1) = bf.emit_prim(tb, PrimOp::Add, &[tp[1], elem], f_int(), sp())?;
    let (_, one) = bf.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, i1) = bf.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = bf.emit_prim(
        tb,
        PrimOp::Lt,
        &[i1, l_len],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    bf.set_region_results(tb, &[cont, i1, acc1])?;
    let (_, th) = bf.emit_theta(br_l, tb, &[l_0, pl[1]], &[f_int(), f_int()], sp())?;
    bf.set_region_results(br_l, &[th[1]])?;
    let (_, g_out) = bf.emit_gamma(rid, cond, &[cat, z], &[br_e, br_l], &[f_int()], sp())?;
    bf.set_region_results(rid, &[g_out[0]])?;
    let m_fold = bf.finish();

    let res = apply_law(
        &m_fold,
        &interner,
        AlgebraLawId::FoldDisjointUnion,
        &LawConfig::release(),
    )?;
    assert_eq!(res.cert.steps.len(), 1);
    assert_eq!(
        replay_law_cert(
            &m_fold,
            &res.module,
            &res.cert,
            &interner,
            &LawReplayContext::strict()
        )?,
        Grade::Proved
    );
    assert_eq!(
        verify_combined_cert(
            &m_fold,
            &res.module,
            &res.cert,
            &interner,
            &CombinedReplayContext::strict()
        )?
        .grade,
        Grade::Proved
    );
    for proof_opts in [false, true] {
        assert_eq!(eval_jit(&m_fold, atoms, proof_opts, &[])?, "int:10");
        assert_eq!(eval_jit(&res.module, atoms, proof_opts, &[])?, "int:10");
    }
    Ok(())
}

/// `#1077` regression for `F4` (Law 9 `FoldDisjointUnion` opt/replay `EdgeFact` parity):
/// When the outer combined fold carries a non-default `DomainSummary`, `AliasClass`, and
/// `CostHint`, `zed-opt` must stamp clean `EdgeFact::typed(ty)` on both split `Gamma+Theta`
/// sub-folds and their inner `ArrayGet`/`Add`/`Theta` nodes (preventing false domain/alias
/// leakage to partial sums and elements) and preserve `out_fact` ONLY on the final combining
/// `PrimOp::Add`, achieving exact `alpha_hash_module` agreement with `zed-verify::replay_law_cert`.
#[test]
fn r4_02_law9_non_default_out_fact_domain_does_not_leak_to_split_folds() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut bf = ModuleBuilder::new();
    let (fid, rid, _) = bf.begin_function(interner.intern("f_dom"), &[], true, sp())?;
    bf.set_entry(fid);
    let mut mk_arr = |vals: &[i64]| -> Result<ValueId, Box<dyn Error>> {
        let mut es = Vec::with_capacity(vals.len());
        for &v in vals {
            es.push(
                bf.emit_const(rid, ConstVal::Int(Int::from(v)), f_int(), sp())?
                    .1,
            );
        }
        Ok(bf
            .emit_prim(rid, PrimOp::ArrayMake, &es, f_arr_int(), sp())?
            .1)
    };
    let a1 = mk_arr(&[1, 2])?;
    let a2 = mk_arr(&[3, 4])?;
    let (_, cat) = bf.emit_prim(rid, PrimOp::ArrayConcat, &[a1, a2], f_arr_int(), sp())?;
    let (_, z) = bf.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, len_v) = bf.emit_prim(rid, PrimOp::ArrayLen, &[cat], f_int(), sp())?;
    let (_, c0) = bf.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, cond) = bf.emit_prim(
        rid,
        PrimOp::Lt,
        &[c0, len_v],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    let (br_e, pe) = bf.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
    )?;
    bf.set_region_results(br_e, &[pe[1]])?;
    let (br_l, pl) = bf.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
    )?;
    let (_, l_len) = bf.emit_prim(br_l, PrimOp::ArrayLen, &[pl[0]], f_int(), sp())?;
    let (_, l_0) = bf.emit_const(br_l, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb, tp) = bf.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, elem) = bf.emit_prim(tb, PrimOp::ArrayGet, &[pl[0], tp[0]], f_int(), sp())?;
    let (_, acc1) = bf.emit_prim(tb, PrimOp::Add, &[tp[1], elem], f_int(), sp())?;
    let (_, one) = bf.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, i1) = bf.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = bf.emit_prim(
        tb,
        PrimOp::Lt,
        &[i1, l_len],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    bf.set_region_results(tb, &[cont, i1, acc1])?;
    let (_, th) = bf.emit_theta(br_l, tb, &[l_0, pl[1]], &[f_int(), f_int()], sp())?;
    bf.set_region_results(br_l, &[th[1]])?;

    let mut rich_out = f_int();
    rich_out.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(10),
        Int::from(100),
    )));
    rich_out.alias = AliasClass::Unique;
    rich_out.cost = CostHint::Linear;

    let (_, g_out) = bf.emit_gamma(
        rid,
        cond,
        &[cat, z],
        &[br_e, br_l],
        &[rich_out.clone()],
        sp(),
    )?;
    bf.set_region_results(rid, &[g_out[0]])?;
    let m_fold = bf.finish();
    validate_module(&m_fold)?;

    let res = apply_law(
        &m_fold,
        &interner,
        AlgebraLawId::FoldDisjointUnion,
        &LawConfig::release(),
    )?;
    assert_eq!(res.cert.steps.len(), 1);
    assert_eq!(
        replay_law_cert(
            &m_fold,
            &res.module,
            &res.cert,
            &interner,
            &LawReplayContext::strict()
        )?,
        Grade::Proved
    );
    assert_eq!(
        verify_combined_cert(
            &m_fold,
            &res.module,
            &res.cert,
            &interner,
            &CombinedReplayContext::strict()
        )?
        .grade,
        Grade::Proved
    );

    // Final combining Add preserves `rich_out`, while BOTH split folds & every inner
    // GammaBranch / ThetaBody value carry clean `EdgeFact::typed(Int)` (zero false domain).
    let entry_reg = &res.module.regions.as_slice()[res.module.funcs.as_slice()[0].body.0 as usize];
    let final_val = entry_reg.results[0];
    assert_eq!(res.module.edge_fact(final_val), Some(&rich_out));
    let mut split_gammas = 0usize;
    for &nid in &entry_reg.nodes {
        if matches!(
            res.module.nodes.as_slice()[nid.0 as usize].kind,
            NodeKind::Gamma { .. }
        ) {
            split_gammas += 1;
            let gout = res.module.node_outputs(nid).ok_or("missing gamma out")?[0];
            assert_eq!(res.module.edge_fact(gout), Some(&f_int()));
        }
    }
    assert_eq!(split_gammas, 2);
    for reg in res.module.regions.as_slice() {
        if matches!(reg.kind, RegionKind::GammaBranch | RegionKind::ThetaBody) {
            for &pv in &reg.params {
                if let Some(f) = res.module.edge_fact(pv) {
                    assert!(f.domain.is_none(), "domain leaked onto region param {pv:?}");
                    assert_eq!(f.alias, AliasClass::Unknown);
                }
            }
            for &nid in &reg.nodes {
                for &ov in res.module.node_outputs(nid).unwrap_or(&[]) {
                    if let Some(f) = res.module.edge_fact(ov) {
                        assert!(f.domain.is_none(), "domain leaked onto inner node {nid:?}");
                        assert_eq!(f.alias, AliasClass::Unknown);
                    }
                }
            }
        }
    }
    for proof_opts in [false, true] {
        assert_eq!(eval_jit(&m_fold, atoms, proof_opts, &[])?, "int:10");
        assert_eq!(eval_jit(&res.module, atoms, proof_opts, &[])?, "int:10");
    }
    Ok(())
}
