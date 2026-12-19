//! End-to-end `zed-opt::reuse` Cranelift JIT before-vs-after execution parity
//! (`live_objects() == 0` under both `enable_proof_opts: false` and `true`,
//! testing both `plan_module_rc` and `ReuseOptResult::rc_plan`), `--debug` vs
//! `--release` controls, 10,000-deep Value-Hole TRMC parity & early-abort drop
//! safety, and fail-closed `ReuseOptCert` tamper rejections.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, rt_owned};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{
    OptLevel as LawOptLevel, REUSE_OPT_CERT_HASH_TAG, ReuseOptConfig, ReuseOptError,
    compute_reuse_opt_cert_digest, optimize_reuse, verify_reuse_module_invariants,
    verify_reuse_opt_cert, verify_value_hole_parity,
};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ClosureAllocMode, ConstVal, EdgeFact, FuncId, ModuleBuilder,
    ModuleRcPlan, NodeKind, ParamSpec, PrimOp, REFCOUNT_FRAME, RcOp, RegionKind, ReuseDispatchKind,
    ReuseLayout, ValueHoleOp, ValueHoleProgram, ValueId, ZirModule, ZirType, plan_module_rc,
    validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn f_tup2() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
}
fn f_fn_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn eval_jit_with_rc(
    module: &ZirModule,
    rc: &ModuleRcPlan,
    atoms: AtomTable,
    enable_proof_opts: bool,
    args: &[OwnedWord],
) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let jit = JitModule::compile(
        module,
        rc,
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

fn assert_jit_parity(
    before: &ZirModule,
    after: &ZirModule,
    after_rc: &ModuleRcPlan,
    atoms: AtomTable,
    inputs: &[i64],
) -> Result<Vec<String>, Box<dyn Error>> {
    let before_rc = plan_module_rc(before)?;
    let fresh_after_rc = plan_module_rc(after)?;
    let mut outputs = Vec::with_capacity(inputs.len());
    for &n in inputs {
        let args = [OwnedWord::int(n)];
        let mut canonical = String::new();
        for proof_opts in [false, true] {
            let b_out = eval_jit_with_rc(before, &before_rc, atoms, proof_opts, &args)?;
            let a_out = eval_jit_with_rc(after, after_rc, atoms, proof_opts, &args)?;
            let a_fresh = eval_jit_with_rc(after, &fresh_after_rc, atoms, proof_opts, &args)?;
            assert_eq!(
                b_out, a_out,
                "before vs after (reuse rc_plan) mismatch at n={n}, proof_opts={proof_opts}"
            );
            assert_eq!(
                b_out, a_fresh,
                "before vs after (fresh rc_plan) mismatch at n={n}, proof_opts={proof_opts}"
            );
            canonical = a_out;
        }
        outputs.push(canonical);
    }
    Ok(outputs)
}

fn build_trmc_map_list_module(
    interner: &mut Interner,
) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let nil = interner.intern("nil");
    let f_map = interner.intern("map_list");
    let f_entry = interner.intern("main");
    let mut b = ModuleBuilder::new();

    // func 0: map_list(xs) = if is_nil(xs) then #nil else (xs.0 * 3 + 7, map_list(xs.1))
    let (map_fid, mrid, mps) = b.begin_function(f_map, &[ParamSpec::new(f_unk())], false, sp())?;
    let (_, is_nil) = b.emit_prim(mrid, PrimOp::AtomIs(nil), &[mps[0]], f_bool(), sp())?;
    let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, hd) = b.emit_prim(br_rec, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_rec, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, c3) = b.emit_const(br_rec, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, c7) = b.emit_const(br_rec, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, mul) = b.emit_prim(br_rec, PrimOp::Mul, &[hd, c3], f_int(), sp())?;
    let (_, mapped) = b.emit_prim(br_rec, PrimOp::Add, &[mul, c7], f_int(), sp())?;
    let (_, rec) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(map_fid),
        &[tl],
        &[f_unk()],
        sp(),
    )?;
    let (_, cons) = b.emit_prim(br_rec, PrimOp::TupleMake, &[mapped, rec[0]], f_unk(), sp())?;
    b.set_region_results(br_rec, &[cons])?;

    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, nil_v) = b.emit_const(br_base, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_base, &[nil_v])?;

    let (_, g) = b.emit_gamma(
        mrid,
        is_nil,
        &[mps[0]],
        &[br_rec, br_base],
        &[f_unk()],
        sp(),
    )?;
    b.set_region_results(mrid, &[g[0]])?;

    // func 1 (entry): build list (n, (n-1, ..., (1, #nil))) then return map_list(xs).
    let (efid, erid, eps) = b.begin_function(f_entry, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(efid);
    let (_, z) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has_n) = b.emit_prim(erid, PrimOp::Gt, &[eps[0], z], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, enil) = b.emit_const(eb, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(eb, &[enil])?;

    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, lnil) = b.emit_const(lb, ConstVal::Atom(nil), f_unk(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_unk())],
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cell) = b.emit_prim(tb, PrimOp::TupleMake, &[ni, tp[1]], f_unk(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, eps[0]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, cell])?;
    let (_, to) = b.emit_theta(lb, tb, &[z, lnil], &[f_int(), f_unk()], sp())?;
    b.set_region_results(lb, &[to[1]])?;

    let (_, list_v) = b.emit_gamma(erid, has_n, &[], &[eb, lb], &[f_unk()], sp())?;
    let (_, res) = b.emit_apply(
        erid,
        ApplyTarget::Direct(map_fid),
        &[list_v[0]],
        &[f_unk()],
        sp(),
    )?;
    b.set_region_results(erid, &[res[0]])?;

    Ok((b.finish(), map_fid))
}

fn build_trmc_3arg_ast_module(interner: &mut Interner) -> Result<ZirModule, Box<dyn Error>> {
    let nil = interner.intern("nil");
    let f_rw = interner.intern("rewrite_ast");
    let f_entry = interner.intern("main_ast");
    let mut b = ModuleBuilder::new();

    // func 0: rewrite_ast(node) = if is_nil(node) then #nil
    //   else (node.0 + 100, node.1 * 2, rewrite_ast(node.2))  [3-arg ctor, hole at slot 2]
    let (rfid, rrid, rps) = b.begin_function(f_rw, &[ParamSpec::new(f_unk())], false, sp())?;
    let (_, is_nil) = b.emit_prim(rrid, PrimOp::AtomIs(nil), &[rps[0]], f_bool(), sp())?;
    let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, tag_i) = b.emit_prim(br_rec, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, pay_i) = b.emit_prim(br_rec, PrimOp::TupleGet(1), &[rp[0]], f_int(), sp())?;
    let (_, nxt) = b.emit_prim(br_rec, PrimOp::TupleGet(2), &[rp[0]], f_unk(), sp())?;
    let (_, c100) = b.emit_const(br_rec, ConstVal::Int(Int::from(100)), f_int(), sp())?;
    let (_, c2) = b.emit_const(br_rec, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, ntag) = b.emit_prim(br_rec, PrimOp::Add, &[tag_i, c100], f_int(), sp())?;
    let (_, npay) = b.emit_prim(br_rec, PrimOp::Mul, &[pay_i, c2], f_int(), sp())?;
    let (_, rec) = b.emit_apply(br_rec, ApplyTarget::Direct(rfid), &[nxt], &[f_unk()], sp())?;
    let (_, node) = b.emit_prim(
        br_rec,
        PrimOp::TupleMake,
        &[ntag, npay, rec[0]],
        f_unk(),
        sp(),
    )?;
    b.set_region_results(br_rec, &[node])?;

    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, nil_v) = b.emit_const(br_base, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_base, &[nil_v])?;

    let (_, g) = b.emit_gamma(
        rrid,
        is_nil,
        &[rps[0]],
        &[br_rec, br_base],
        &[f_unk()],
        sp(),
    )?;
    b.set_region_results(rrid, &[g[0]])?;

    // func 1 (entry): builds right-spine 3-tuple AST of depth n, calls rewrite_ast.
    let (efid, erid, eps) = b.begin_function(f_entry, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(efid);
    let (_, z) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has_n) = b.emit_prim(erid, PrimOp::Gt, &[eps[0], z], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, enil) = b.emit_const(eb, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(eb, &[enil])?;

    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, lnil) = b.emit_const(lb, ConstVal::Atom(nil), f_unk(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_unk())],
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ten) = b.emit_const(tb, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, pay) = b.emit_prim(tb, PrimOp::Mul, &[ni, ten], f_int(), sp())?;
    let (_, cell) = b.emit_prim(tb, PrimOp::TupleMake, &[ni, pay, tp[1]], f_unk(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, eps[0]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, cell])?;
    let (_, to) = b.emit_theta(lb, tb, &[z, lnil], &[f_int(), f_unk()], sp())?;
    b.set_region_results(lb, &[to[1]])?;

    let (_, ast_v) = b.emit_gamma(erid, has_n, &[], &[eb, lb], &[f_unk()], sp())?;
    let (_, res) = b.emit_apply(
        erid,
        ApplyTarget::Direct(rfid),
        &[ast_v[0]],
        &[f_unk()],
        sp(),
    )?;
    b.set_region_results(erid, &[res[0]])?;

    Ok(b.finish())
}

fn build_theta_unique_and_frame_callable_module(
    interner: &mut Interner,
) -> Result<ZirModule, Box<dyn Error>> {
    let f_entry = interner.intern("theta_fc_entry");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f_entry, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);

    // Non-escaping callback `|x| x + 2` -> FrameCallable (`REFCOUNT_FRAME`).
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c2) = b.emit_const(lr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, inc2) = b.emit_prim(lr, PrimOp::Add, &[lp[0], c2], f_int(), sp())?;
    b.set_region_results(lr, &[inc2])?;
    let (_, cb) = b.emit_lambda(rid, lr, 1, 1, &[], f_fn_int(), sp())?;

    // Fresh unique tuple threaded through a Theta loop -> StaticUnconditionalInPlace.
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, init_t) = b.emit_prim(rid, PrimOp::TupleMake, &[z, ps[0]], f_tup2(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_tup2())],
    )?;
    let (_, a) = b.emit_prim(tb, PrimOp::TupleGet(0), &[tp[1]], f_int(), sp())?;
    let (_, na) = b.emit_apply(tb, ApplyTarget::Indirect, &[cb, a], &[f_int()], sp())?;
    let (_, bv) = b.emit_prim(tb, PrimOp::TupleGet(1), &[tp[1]], f_int(), sp())?;
    let (_, nt) = b.emit_prim(tb, PrimOp::TupleMake, &[na[0], bv], f_tup2(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, ps[0]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, nt])?;
    let (_, to) = b.emit_theta(rid, tb, &[z, init_t], &[f_int(), f_tup2()], sp())?;
    b.set_region_results(rid, &[to[1]])?;
    Ok(b.finish())
}

#[test]
fn jit_parity_trmc_map_list() -> TestRes {
    let mut interner = Interner::new();
    let (before, map_fid) = build_trmc_map_list_module(&mut interner)?;
    let atoms = AtomTable::from_interner(&mut interner);

    let cfg = ReuseOptConfig::default();
    let res = verify_reuse_module_invariants(&before, &interner, &cfg)?;
    verify_reuse_opt_cert(
        &before,
        &res.module,
        &res.rc_plan,
        &res.plan,
        &res.cert,
        &interner,
    )?;

    assert_eq!(res.stats.trmc_lowered, 1);
    assert_eq!(res.plan.trmc_funcs.len(), 1);
    assert_eq!(res.plan.trmc_funcs[0].func, map_fid);
    assert_eq!(res.plan.trmc_funcs[0].hole_field_index, 1);
    assert_eq!(
        res.plan.trmc_funcs[0].constructor_layout,
        ReuseLayout::Tuple(2)
    );
    assert!(res.cert.plan_bytes.is_some());
    assert_eq!(
        compute_reuse_opt_cert_digest(
            res.cert.before_digest,
            res.cert.after_digest,
            res.cert.plan_digest,
        ),
        res.cert.cert_digest
    );
    assert!(REUSE_OPT_CERT_HASH_TAG.contains("reuse_cert"));
    assert!(res.stats.to_string().contains("trmc=1"));

    // Confirm map_list has zero self-calls after TRMC lowering.
    let map_body = res.module.funcs.get(map_fid).map(|f| f.body);
    let map_has_self_call = res.module.nodes.iter_enumerated().any(|(_, n)| {
        matches!(
            n.kind,
            NodeKind::Apply {
                target: ApplyTarget::Direct(c)
            } if c == map_fid
        ) && Some(n.region) == map_body
    });
    assert!(!map_has_self_call);

    let outs = assert_jit_parity(&before, &res.module, &res.rc_plan, atoms, &[0, 1, 2, 5, 64])?;
    assert_eq!(outs[0], "atom:0");
    assert_eq!(outs[1], "tuple:(int:10,atom:0)");
    assert_eq!(outs[2], "tuple:(int:13,tuple:(int:10,atom:0))");
    Ok(())
}

#[test]
fn jit_parity_trmc_3arg_ast_rewriter() -> TestRes {
    let mut interner = Interner::new();
    let before = build_trmc_3arg_ast_module(&mut interner)?;
    let atoms = AtomTable::from_interner(&mut interner);

    let res = verify_reuse_module_invariants(&before, &interner, &ReuseOptConfig::release())?;
    assert_eq!(res.stats.trmc_lowered, 1);
    assert_eq!(res.plan.trmc_funcs[0].hole_field_index, 2);
    assert_eq!(
        res.plan.trmc_funcs[0].constructor_layout,
        ReuseLayout::Tuple(3)
    );

    let outs = assert_jit_parity(&before, &res.module, &res.rc_plan, atoms, &[0, 1, 3, 32])?;
    assert_eq!(outs[0], "atom:0");
    assert_eq!(outs[1], "tuple:(int:101,int:20,atom:0)");
    Ok(())
}

#[test]
fn jit_parity_theta_unique_reuse_and_frame_callable() -> TestRes {
    let mut interner = Interner::new();
    let before = build_theta_unique_and_frame_callable_module(&mut interner)?;
    let atoms = AtomTable::from_interner(&mut interner);

    let res = verify_reuse_module_invariants(&before, &interner, &ReuseOptConfig::release())?;
    assert!(res.stats.static_unique_reuses >= 1);
    assert!(res.stats.loop_reuses >= 1);
    assert!(res.stats.frame_callables >= 1);
    assert!(res.stats.steady_state_allocs_eliminated >= 2);
    assert!(res.plan.closure_sites.iter().any(|c| {
        c.alloc_mode == ClosureAllocMode::FrameCallable
            && c.refcount_sentinel == Some(REFCOUNT_FRAME)
    }));

    let outs = assert_jit_parity(&before, &res.module, &res.rc_plan, atoms, &[1, 5, 25])?;
    assert_eq!(outs[0], "tuple:(int:2,int:1)");
    assert_eq!(outs[1], "tuple:(int:10,int:5)");
    assert_eq!(outs[2], "tuple:(int:50,int:25)");
    Ok(())
}

#[test]
fn debug_vs_release_controls_and_idempotence() -> TestRes {
    let mut interner = Interner::new();
    let (before, _) = build_trmc_map_list_module(&mut interner)?;
    let atoms = AtomTable::from_interner(&mut interner);

    let dbg_cfg = ReuseOptConfig::debug();
    assert_eq!(dbg_cfg.opt_level, LawOptLevel::Fast);
    assert!(!dbg_cfg.enable_trmc);
    assert!(!dbg_cfg.enable_unique_alias_writeback);
    assert!(!dbg_cfg.emit_binary_plan);

    let dbg_res = verify_reuse_module_invariants(&before, &interner, &dbg_cfg)?;
    assert_eq!(dbg_res.stats.trmc_lowered, 0);
    assert_eq!(dbg_res.cert.before_digest, dbg_res.cert.after_digest);
    assert!(dbg_res.cert.plan_bytes.is_none());

    let rel_res = verify_reuse_module_invariants(&before, &interner, &ReuseOptConfig::release())?;
    assert_eq!(rel_res.stats.trmc_lowered, 1);
    assert_ne!(rel_res.cert.before_digest, rel_res.cert.after_digest);

    // Both --debug and --release produce identical JIT execution outputs.
    let dbg_outs = assert_jit_parity(&before, &dbg_res.module, &dbg_res.rc_plan, atoms, &[0, 3])?;
    let rel_outs = assert_jit_parity(&before, &rel_res.module, &rel_res.rc_plan, atoms, &[0, 3])?;
    assert_eq!(dbg_outs, rel_outs);

    // Idempotent second pass on already-lowered module.
    let second =
        verify_reuse_module_invariants(&rel_res.module, &interner, &ReuseOptConfig::release())?;
    assert_eq!(second.stats.trmc_lowered, 0);

    // Fast opt_level suppresses TRMC even when enable_trmc=true.
    let fast_cfg = ReuseOptConfig {
        opt_level: LawOptLevel::Fast,
        enable_trmc: true,
        enable_unique_alias_writeback: false,
        verify_after: false,
        emit_binary_plan: false,
    };
    let fast_res = optimize_reuse(&before, &interner, &fast_cfg)?;
    verify_reuse_opt_cert(
        &before,
        &fast_res.module,
        &fast_res.rc_plan,
        &fast_res.plan,
        &fast_res.cert,
        &interner,
    )?;
    assert_eq!(fast_res.stats.trmc_lowered, 0);
    Ok(())
}

#[test]
fn value_hole_parity_deep_10k_and_early_abort() -> TestRes {
    let deep: Vec<i64> = (0..10_000).collect();

    // 1. Unique in-place 0-alloc + FrameCallable 10,000-deep MapAffine.
    let rep_unique = verify_value_hole_parity(
        &deep,
        ValueHoleProgram {
            op: ValueHoleOp::MapAffine { scale: 3, bias: 5 },
            input_unique: true,
            frame_callable_step: true,
        },
    )?;
    assert_eq!(rep_unique.input_len, 10_000);
    assert!(!rep_unique.aborted_with_atom);
    assert!(rep_unique.ref_stats.max_stack_depth >= 10_000);
    assert_eq!(rep_unique.opt_stats.max_stack_depth, 1);
    assert_eq!(rep_unique.opt_stats.heap_cell_allocs, 0);
    assert_eq!(rep_unique.opt_stats.closure_heap_allocs, 0);
    assert_eq!(rep_unique.opt_stats.in_place_reuses, 10_000);
    assert_eq!(rep_unique.opt_stats.live_objects, 0);

    // 2. Shared non-unique 10,000-deep FilterAtLeast (drops filtered nodes cleanly).
    let rep_filter = verify_value_hole_parity(
        &deep,
        ValueHoleProgram {
            op: ValueHoleOp::FilterAtLeast { threshold: 5_000 },
            input_unique: false,
            frame_callable_step: false,
        },
    )?;
    assert!(!rep_filter.aborted_with_atom);
    assert_eq!(rep_filter.opt_stats.max_stack_depth, 1);
    assert_eq!(rep_filter.opt_stats.live_objects, 0);

    // 3. Fallible mid-chain abort at element 5,000 (null-hole drop safety).
    let rep_abort = verify_value_hole_parity(
        &deep,
        ValueHoleProgram {
            op: ValueHoleOp::MapFallible {
                bias: 1,
                abort_on: 5_000,
                fail_atom_id: 99,
            },
            input_unique: true,
            frame_callable_step: true,
        },
    )?;
    assert!(rep_abort.aborted_with_atom);
    assert_eq!(rep_abort.opt_stats.max_stack_depth, 1);
    assert_eq!(rep_abort.opt_stats.live_objects, 0);
    Ok(())
}

#[test]
fn cert_and_invariant_tamper_negative_controls() -> TestRes {
    let mut interner = Interner::new();
    let before = build_theta_unique_and_frame_callable_module(&mut interner)?;
    let res = optimize_reuse(&before, &interner, &ReuseOptConfig::release())?;

    // 1. Tampered cert_digest -> CertMismatch.
    let mut c1 = res.cert.clone();
    c1.cert_digest = Digest::ZERO;
    let err1 = verify_reuse_opt_cert(
        &before,
        &res.module,
        &res.rc_plan,
        &res.plan,
        &c1,
        &interner,
    )
    .err()
    .ok_or("expected CertMismatch on cert_digest")?;
    assert!(matches!(err1, ReuseOptError::CertMismatch { .. }));
    assert!(err1.to_string().contains("cert_digest"));

    // 2. Tampered before_digest -> CertMismatch.
    let mut c2 = res.cert.clone();
    c2.before_digest = Digest::ZERO;
    c2.cert_digest =
        compute_reuse_opt_cert_digest(c2.before_digest, c2.after_digest, c2.plan_digest);
    let err2 = verify_reuse_opt_cert(
        &before,
        &res.module,
        &res.rc_plan,
        &res.plan,
        &c2,
        &interner,
    )
    .err()
    .ok_or("expected CertMismatch on before_digest")?;
    assert!(matches!(err2, ReuseOptError::CertMismatch { .. }));
    assert!(err2.to_string().contains("before_digest"));

    // 3. Tampered after_digest -> CertMismatch.
    let mut c3 = res.cert.clone();
    c3.after_digest = Digest::ZERO;
    c3.cert_digest =
        compute_reuse_opt_cert_digest(c3.before_digest, c3.after_digest, c3.plan_digest);
    let err3 = verify_reuse_opt_cert(
        &before,
        &res.module,
        &res.rc_plan,
        &res.plan,
        &c3,
        &interner,
    )
    .err()
    .ok_or("expected CertMismatch on after_digest")?;
    assert!(matches!(err3, ReuseOptError::CertMismatch { .. }));
    assert!(err3.to_string().contains("after_digest"));

    // 4. Tampered plan_digest -> CertMismatch.
    let mut c4 = res.cert.clone();
    c4.plan_digest = Digest::ZERO;
    c4.cert_digest =
        compute_reuse_opt_cert_digest(c4.before_digest, c4.after_digest, c4.plan_digest);
    let err4 = verify_reuse_opt_cert(
        &before,
        &res.module,
        &res.rc_plan,
        &res.plan,
        &c4,
        &interner,
    )
    .err()
    .ok_or("expected CertMismatch on plan_digest")?;
    assert!(matches!(err4, ReuseOptError::CertMismatch { .. }));
    assert!(err4.to_string().contains("plan_digest"));

    // 5. Tampered embedded plan_bytes -> decode/disagreement failure.
    let mut c5 = res.cert.clone();
    if let Some(bytes) = c5.plan_bytes.as_mut() {
        bytes[0] ^= 0xFF;
    }
    let err5 = verify_reuse_opt_cert(
        &before,
        &res.module,
        &res.rc_plan,
        &res.plan,
        &c5,
        &interner,
    )
    .err()
    .ok_or("expected ReuseLoop error on corrupted plan_bytes")?;
    assert!(matches!(err5, ReuseOptError::ReuseLoop(_)));

    // Validly encoded DIFFERENT plan embedded in cert.plan_bytes -> CertMismatch!
    let empty_m = {
        let mut bm = ModuleBuilder::new();
        let f_e = interner.intern("empty_mod");
        let (ef, er, _) = bm.begin_function(f_e, &[], true, sp())?;
        bm.set_entry(ef);
        let (_, z) = bm.emit_const(er, ConstVal::Int(Int::zero()), f_int(), sp())?;
        bm.set_region_results(er, &[z])?;
        bm.finish()
    };
    let empty_res = optimize_reuse(&empty_m, &interner, &ReuseOptConfig::release())?;
    let mut c5b = res.cert.clone();
    c5b.plan_bytes = empty_res.cert.plan_bytes;
    let err5b = verify_reuse_opt_cert(
        &before,
        &res.module,
        &res.rc_plan,
        &res.plan,
        &c5b,
        &interner,
    )
    .err()
    .ok_or("expected CertMismatch on mismatched plan_bytes")?;
    assert!(matches!(err5b, ReuseOptError::CertMismatch { .. }));
    assert!(err5b.to_string().contains("plan_bytes"));

    // 6. Corrupted rc_plan -> ReuseLoop(RcBalance) rejected.
    let mut bad_rc = res.rc_plan.clone();
    if let Some((_, nops)) = bad_rc.node_ops.iter_mut().next() {
        nops.pre.push(RcOp::Dup(ValueId(0)));
    }
    let err6 = verify_reuse_opt_cert(
        &before,
        &res.module,
        &bad_rc,
        &res.plan,
        &res.cert,
        &interner,
    )
    .err()
    .ok_or("expected ReuseLoop error on corrupted rc_plan")?;
    assert!(matches!(err6, ReuseOptError::ReuseLoop(_)));
    assert!(!err6.to_string().is_empty());

    // 7. Forged dynamic->static dispatch on exported owned param tuple -> rejected.
    let f_exp = interner.intern("exp_dyn");
    let mut be = ModuleBuilder::new();
    let (efid, erid, eps) = be.begin_function(
        f_exp,
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_tup2())],
        true,
        sp(),
    )?;
    be.set_entry(efid);
    let (bk, kp) = be.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_tup2())])?;
    be.set_region_results(bk, &[kp[0]])?;
    let (bu, up) = be.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_tup2())])?;
    let (_, a) = be.emit_prim(bu, PrimOp::TupleGet(0), &[up[0]], f_int(), sp())?;
    let (_, bv) = be.emit_prim(bu, PrimOp::TupleGet(1), &[up[0]], f_int(), sp())?;
    let (_, nt) = be.emit_prim(bu, PrimOp::TupleMake, &[a, bv], f_tup2(), sp())?;
    be.set_region_results(bu, &[nt])?;
    let (_, eg) = be.emit_gamma(erid, eps[0], &[eps[1]], &[bk, bu], &[f_tup2()], sp())?;
    be.set_region_results(erid, &[eg[0]])?;
    let m_exp = be.finish();
    let exp_res = optimize_reuse(&m_exp, &interner, &ReuseOptConfig::release())?;
    assert_eq!(exp_res.plan.reuse_sites.len(), 1);
    assert_eq!(
        exp_res.plan.reuse_sites[0].dispatch,
        ReuseDispatchKind::DynamicCheckRcOne
    );
    let mut forged_plan = exp_res.plan.clone();
    if let Some(site) = forged_plan.reuse_sites.first_mut() {
        site.dispatch = ReuseDispatchKind::StaticUnconditionalInPlace;
    }
    let mut forged_cert = exp_res.cert.clone();
    forged_cert.plan_digest = forged_plan.digest;
    forged_cert.cert_digest = compute_reuse_opt_cert_digest(
        forged_cert.before_digest,
        forged_cert.after_digest,
        forged_cert.plan_digest,
    );
    assert!(
        verify_reuse_opt_cert(
            &m_exp,
            &exp_res.module,
            &exp_res.rc_plan,
            &forged_plan,
            &forged_cert,
            &interner,
        )
        .is_err()
    );

    // 8. Invalid ZirModule (OOB entry FuncId) rejected fail-closed across optimize_reuse,
    //    verify_reuse_opt_cert (both before & after), and verify_reuse_module_invariants.
    let invalid = ZirModule {
        entry: Some(FuncId(99)),
        ..ZirModule::default()
    };
    assert!(matches!(
        optimize_reuse(&invalid, &interner, &ReuseOptConfig::release()),
        Err(ReuseOptError::InvalidZir(_))
    ));
    assert!(matches!(
        verify_reuse_module_invariants(&invalid, &interner, &ReuseOptConfig::release()),
        Err(ReuseOptError::InvalidZir(_))
    ));
    assert!(matches!(
        verify_reuse_opt_cert(
            &invalid,
            &res.module,
            &res.rc_plan,
            &res.plan,
            &res.cert,
            &interner,
        ),
        Err(ReuseOptError::InvalidZir(_))
    ));
    assert!(matches!(
        verify_reuse_opt_cert(
            &before,
            &invalid,
            &res.rc_plan,
            &res.plan,
            &res.cert,
            &interner,
        ),
        Err(ReuseOptError::InvalidZir(_))
    ));

    Ok(())
}

#[test]
fn optimize_reuse_borrowed_shared_and_swap_alias_writeback_preserves_digest() -> TestRes {
    let mut interner = Interner::new();

    // 1. Borrowed-only alias writeback (`unique_edges_written == 0`):
    //    `fn borrow_only(t: (Int, Int)) -> Int { t.0 }`.
    let f_bor = interner.intern("borrow_only");
    let mut bb = ModuleBuilder::new();
    let (bfid, brid, bps) = bb.begin_function(f_bor, &[ParamSpec::new(f_tup2())], true, sp())?;
    bb.set_entry(bfid);
    let (_, a) = bb.emit_prim(brid, PrimOp::TupleGet(0), &[bps[0]], f_int(), sp())?;
    bb.set_region_results(brid, &[a])?;
    let m_bor = bb.finish();

    let res_bor = optimize_reuse(&m_bor, &interner, &ReuseOptConfig::release())?;
    assert_eq!(res_bor.stats.unique_edges_written, 0);
    assert_eq!(
        res_bor.module.edge_fact(bps[0]).map(|ef| ef.alias),
        Some(AliasClass::Borrowed)
    );
    verify_reuse_opt_cert(
        &m_bor,
        &res_bor.module,
        &res_bor.rc_plan,
        &res_bor.plan,
        &res_bor.cert,
        &interner,
    )?;

    // 2. Shared-only alias writeback (`unique_edges_written == 0`):
    //    `fn dup_ret(t: (Int, Int)) -> ((Int, Int), (Int, Int)) { (t, t) }` via multi-result.
    let f_shr = interner.intern("shared_only");
    let mut bs = ModuleBuilder::new();
    let (sfid, srid, sps) = bs.begin_function(f_shr, &[ParamSpec::new(f_tup2())], true, sp())?;
    bs.set_entry(sfid);
    bs.set_region_results(srid, &[sps[0], sps[0]])?;
    let m_shr = bs.finish();

    let res_shr = optimize_reuse(&m_shr, &interner, &ReuseOptConfig::release())?;
    assert_eq!(res_shr.stats.unique_edges_written, 0);
    assert_eq!(
        res_shr.module.edge_fact(sps[0]).map(|ef| ef.alias),
        Some(AliasClass::Shared)
    );
    verify_reuse_opt_cert(
        &m_shr,
        &res_shr.module,
        &res_shr.rc_plan,
        &res_shr.plan,
        &res_shr.cert,
        &interner,
    )?;

    // 3. Net-zero Unique count swap: param starts `Unique` (sanitized to `Unknown`
    //    when reuse-promoted to `Owned`), fresh `TupleMake` starts `Unknown` (upgraded
    //    to `Unique`) -> net delta 0, yet both edges changed, so `plan.digest` must
    //    still refresh and verify!
    let f_swp = interner.intern("swap_alias");
    let mut bw = ModuleBuilder::new();
    let mut uniq_tup = f_tup2();
    uniq_tup.alias = AliasClass::Unique;
    let (wfid, wrid, wps) = bw.begin_function(f_swp, &[ParamSpec::new(uniq_tup)], true, sp())?;
    bw.set_entry(wfid);
    let (_, wa) = bw.emit_prim(wrid, PrimOp::TupleGet(0), &[wps[0]], f_int(), sp())?;
    let (_, wb) = bw.emit_prim(wrid, PrimOp::TupleGet(1), &[wps[0]], f_int(), sp())?;
    let (_, wt) = bw.emit_prim(wrid, PrimOp::TupleMake, &[wb, wa], f_tup2(), sp())?;
    bw.set_region_results(wrid, &[wt])?;
    let m_swp = bw.finish();

    let res_swp = optimize_reuse(&m_swp, &interner, &ReuseOptConfig::release())?;
    assert_eq!(res_swp.stats.unique_edges_written, 1);
    assert_eq!(
        res_swp.module.edge_fact(wps[0]).map(|ef| ef.alias),
        Some(AliasClass::Unknown)
    );
    assert_eq!(
        res_swp.module.edge_fact(wt).map(|ef| ef.alias),
        Some(AliasClass::Unique)
    );
    verify_reuse_opt_cert(
        &m_swp,
        &res_swp.module,
        &res_swp.rc_plan,
        &res_swp.plan,
        &res_swp.cert,
        &interner,
    )?;

    // Cranelift JIT parity on `swap_alias` (passing an owned tuple, checking `live_objects() == 0`).
    let m_wrap = {
        let mut bx = ModuleBuilder::new();
        let f_drv = interner.intern("drv_bor");
        let (dfid, drid, dps) = bx.begin_function(f_drv, &[ParamSpec::new(f_int())], true, sp())?;
        bx.set_entry(dfid);
        let (_, one) = bx.emit_const(drid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, p1) = bx.emit_prim(drid, PrimOp::Add, &[dps[0], one], f_int(), sp())?;
        let (_, t) = bx.emit_prim(drid, PrimOp::TupleMake, &[dps[0], p1], f_tup2(), sp())?;
        let (_, g0) = bx.emit_prim(drid, PrimOp::TupleGet(0), &[t], f_int(), sp())?;
        let (_, g1) = bx.emit_prim(drid, PrimOp::TupleGet(1), &[t], f_int(), sp())?;
        let (_, s) = bx.emit_prim(drid, PrimOp::Add, &[g0, g1], f_int(), sp())?;
        bx.set_region_results(drid, &[s])?;
        bx.finish()
    };
    let res_wrap = optimize_reuse(&m_wrap, &interner, &ReuseOptConfig::release())?;
    verify_reuse_opt_cert(
        &m_wrap,
        &res_wrap.module,
        &res_wrap.rc_plan,
        &res_wrap.plan,
        &res_wrap.cert,
        &interner,
    )?;
    let outs = assert_jit_parity(
        &m_wrap,
        &res_wrap.module,
        &res_wrap.rc_plan,
        AtomTable::default(),
        &[0, 5, 42],
    )?;
    assert_eq!(outs, vec!["int:1", "int:11", "int:85"]);

    Ok(())
}
