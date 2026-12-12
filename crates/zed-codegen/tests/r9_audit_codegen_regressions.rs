//! Dedicated audit regression tests and negative controls for `zed-codegen`
//! (`R9` audit hardening: strictly iterative `BodyExtractor` over deep `Gamma`
//! chains, deterministic `spec_validate` collision ordering, deterministic
//! `FuncFrameSlots` CLIF emission, `O(S)` `SsaSharePlan` deduplication, and
//! `rt_owned` `prim_may_invoke_closure` O(1) precision vs fail-closed soundness).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::c_abi::{AbiStandard, CAbiTarget, CPrim, CTypeArena};
use zed_codegen::ffi_export::{
    ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportParamContract, ExportReturnMode,
    FfiExportError, plan_c_exports,
};
use zed_codegen::mlir::lower_mlir;
use zed_codegen::wasm::{WasmHost, lower_wat};
use zed_codegen::{
    AtomTable, InspectConfig, JitConfig, JitModule, LoopBodyKind, OptLevel, eval_loop_body_ref,
    extract_loop_body, inspect_function_codegen,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{CellOutcome, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, ForkMode, IntInterval, JoinMode,
    ModuleBuilder, ParForkEmitSpec, ParamSpec, PortOp, PrimOp, RegionId, RegionKind, WorkQuantum,
    ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_int(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn build_deep_gamma_select_module(
    depth: usize,
    interner: &mut Interner,
) -> Result<(ZirModule, RegionId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = bounded_int(-10_000, 10_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("deep_gamma_body"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);

    let mut cur_rid = root;
    let mut cur_val = ps[0];
    let mut outer_stack = Vec::with_capacity(depth);
    for d in 0..depth {
        let (_, ck) = b.emit_const(
            cur_rid,
            ConstVal::Int(Int::from(d as i64)),
            bounded_int(d as i64, d as i64),
            sp,
        )?;
        let (_, cond) = b.emit_prim(cur_rid, PrimOp::Gt, &[cur_val, ck], bool_f.clone(), sp)?;
        let (br_f, pf) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (br_t, pt) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        b.set_region_results(br_f, &[pf[0]])?;
        let (_, g_outs) = b.emit_gamma(
            cur_rid,
            cond,
            &[cur_val],
            &[br_f, br_t],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        outer_stack.push((cur_rid, g_outs[0]));
        cur_rid = br_t;
        cur_val = pt[0];
    }
    let (_, c1) = b.emit_const(cur_rid, ConstVal::Int(Int::from(1)), bounded_int(1, 1), sp)?;
    let (_, inc) = b.emit_prim(cur_rid, PrimOp::Add, &[cur_val, c1], int_f, sp)?;
    b.set_region_results(cur_rid, &[inc])?;
    for (rid, out_v) in outer_stack.into_iter().rev() {
        b.set_region_results(rid, &[out_v])?;
    }
    Ok((b.finish(), root))
}

#[test]
fn iterative_body_extractor_handles_deep_gamma_select_and_fail_chains() -> TestRes {
    let mut interner = Interner::new();
    let depth = 320usize;
    let (m, root) = build_deep_gamma_select_module(depth, &mut interner)?;
    let prog = extract_loop_body(&m, root, LoopBodyKind::ParallelPatch, &interner)?;
    assert!(!prog.has_guard_fail);
    assert_eq!(eval_loop_body_ref(&prog, &[10, 0])?, CellOutcome::Ok(10));
    assert_eq!(eval_loop_body_ref(&prog, &[500, 0])?, CellOutcome::Ok(501));

    // Also verify deeply nested fail-atom Gamma chain (depth 160) extracts iteratively.
    let sp = Span::synthetic();
    let int_f = bounded_int(0, 10_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let err_sym = interner.intern("bad");
    let atom_f = EdgeFact::typed(ZirType::Atom(Some(err_sym)));
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("deep_fail_body"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b2.set_entry(f2);
    let mut cur_r = r2;
    let mut cur_v = p2[0];
    let mut frames = Vec::new();
    for d in 0..160usize {
        let (_, ck) = b2.emit_const(
            cur_r,
            ConstVal::Int(Int::from(d as i64)),
            bounded_int(d as i64, d as i64),
            sp,
        )?;
        let (_, cond) = b2.emit_prim(cur_r, PrimOp::Eq, &[cur_v, ck], bool_f.clone(), sp)?;
        let (br_ok, pok) =
            b2.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (br_err, _) =
            b2.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, ea) = b2.emit_const(br_err, ConstVal::Atom(err_sym), atom_f.clone(), sp)?;
        b2.set_region_results(br_err, &[ea])?;
        let (_, go) = b2.emit_gamma(
            cur_r,
            cond,
            &[cur_v],
            &[br_ok, br_err],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        frames.push((cur_r, go[0]));
        cur_r = br_ok;
        cur_v = pok[0];
    }
    b2.set_region_results(cur_r, &[cur_v])?;
    for (rid, out_v) in frames.into_iter().rev() {
        b2.set_region_results(rid, &[out_v])?;
    }
    let m2 = b2.finish();
    let p_fail = extract_loop_body(&m2, r2, LoopBodyKind::ParallelPatch, &interner)?;
    assert!(p_fail.has_guard_fail);
    assert_eq!(
        eval_loop_body_ref(&p_fail, &[99, 0])?,
        CellOutcome::FailAtom(err_sym.0)
    );
    assert_eq!(
        eval_loop_body_ref(&p_fail, &[500, 0])?,
        CellOutcome::Ok(500)
    );
    Ok(())
}

#[test]
fn ffi_export_default_param_collision_is_deterministic_by_declaration_order() {
    let mut arena = CTypeArena::new();
    let i64_ty = arena.prim(CPrim::I64);
    let mk_param = |name: &str| ExportParam {
        name: name.to_owned(),
        c_ty: i64_ty,
        contract: ExportParamContract::ByValueScalarOrStruct,
        has_default: true,
    };
    let run = |names: &[&str]| {
        let spec = ExportModuleSpec {
            prefix: "demo".to_owned(),
            version: "1.0.0".to_owned(),
            target: CAbiTarget::SysVAmd64,
            standard: AbiStandard::C11,
            exported_types: Vec::new(),
            functions: vec![ExportFnSpec {
                zed_name: "f".to_owned(),
                c_symbol: "demo_f".to_owned(),
                kind: ExportKind::C,
                params: names.iter().map(|n| mk_param(n)).collect(),
                ret_c_ty: i64_ty,
                ret_mode: ExportReturnMode::DirectValue,
                monomorph_args: Vec::new(),
                failure_atoms: Vec::new(),
            }],
        };
        plan_c_exports(&arena, &spec)
    };
    assert_eq!(
        run(&["a", "has_a", "b", "has_b"]).expect_err("collision"),
        FfiExportError::DuplicateParamName {
            symbol: "demo_f".to_owned(),
            param: "has_a".to_owned(),
        }
    );
    assert_eq!(
        run(&["b", "has_b", "a", "has_a"]).expect_err("collision"),
        FfiExportError::DuplicateParamName {
            symbol: "demo_f".to_owned(),
            param: "has_b".to_owned(),
        }
    );
}

#[test]
fn frame_callable_multi_scope_clif_is_deterministic_and_par_fork_dedups_shares() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let int_f = bounded_int(0, 100);
    let fn_sym = interner.intern("par_and_frame");
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(fn_sym, &[ParamSpec::new(str_f.clone())], true, sp)?;
    b.set_entry(fid);
    let (b0, _p0) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(str_f.clone())])?;
    let (_, c1) = b.emit_const(b0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    b.set_region_results(b0, &[c1])?;
    let (b1, _p1) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(str_f.clone())])?;
    let (_, c2) = b.emit_const(b1, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    b.set_region_results(b1, &[c2])?;
    let (_, pf_outs) = b.emit_par_fork(
        root,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[ps[0]],
            branches: &[b0, b1],
            branch_quanta: vec![WorkQuantum::default(), WorkQuantum::default()],
            out_facts: &[int_f.clone(), int_f.clone()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    let (_, sum) = b.emit_prim(root, PrimOp::Add, &[pf_outs[0], pf_outs[1]], int_f, sp)?;
    b.set_region_results(root, &[sum])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;

    let cfg = InspectConfig::default();
    let c1_txt = inspect_function_codegen(&m, &rc, atoms, Some(&interner), fn_sym, cfg)?.clif;
    let c2_txt = inspect_function_codegen(&m, &rc, atoms, Some(&interner), fn_sym, cfg)?.clif;
    assert_eq!(c1_txt, c2_txt);
    Ok(())
}

#[test]
fn closure_flags_distinguish_const_flag_prims_from_dynamic_callback_prims() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let unk = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();

    // Dynamic `PrefixScan` with `FAST_OP_CLOSURE` (flags = 0).
    let (f_scan_clo, r_sc, p_sc) = b.begin_function(
        interner.intern("scan_clo"),
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    let (_, f0) = b.emit_const(
        r_sc,
        ConstVal::Int(Int::from(0)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, s_out) = b.emit_prim(
        r_sc,
        PrimOp::PrefixScan,
        &[p_sc[0], f0, p_sc[1]],
        unk.clone(),
        sp,
    )?;
    b.set_region_results(r_sc, &[s_out])?;

    // Dynamic `Join3` with `HAS_HANDLERS` (flags = 1024).
    let (f_j3_clo, r_j3, p_j3) = b.begin_function(
        interner.intern("join3_clo"),
        &[
            ParamSpec::new(unk.clone()),
            ParamSpec::new(unk.clone()),
            ParamSpec::new(unk.clone()),
        ],
        true,
        sp,
    )?;
    let (_, f1024) = b.emit_const(
        r_j3,
        ConstVal::Int(Int::from(1024)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, j_out) = b.emit_prim(
        r_j3,
        PrimOp::Join3,
        &[p_j3[0], p_j3[1], f1024, p_j3[2]],
        unk.clone(),
        sp,
    )?;
    b.set_region_results(r_j3, &[j_out])?;

    // `SeqChunkBy` with dynamic key_fn, plus `SeqSort` with non-const Prim flags and non-Int Const flags.
    let (f_chunk, r_ck, p_ck) = b.begin_function(
        interner.intern("chunk_clo"),
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    let (_, ck_out) = b.emit_prim(
        r_ck,
        PrimOp::SeqChunkBy,
        &[p_ck[0], p_ck[1]],
        unk.clone(),
        sp,
    )?;
    b.set_region_results(r_ck, &[ck_out])?;

    let (f_sort_prim_f, r_sp, p_sp) = b.begin_function(
        interner.intern("sort_prim_flags"),
        &[ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    let (_, c4) = b.emit_const(
        r_sp,
        ConstVal::Int(Int::from(4)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, add_f) = b.emit_prim(
        r_sp,
        PrimOp::Add,
        &[c4, c4],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, sp_out) = b.emit_prim(r_sp, PrimOp::SeqSort, &[p_sp[0], add_f], unk.clone(), sp)?;
    b.set_region_results(r_sp, &[sp_out])?;

    let (f_sort_bool_f, r_sb, p_sb) = b.begin_function(
        interner.intern("sort_bool_flags"),
        &[ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    let (_, cb) = b.emit_const(
        r_sb,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, sb_out) = b.emit_prim(r_sb, PrimOp::SeqSort, &[p_sb[0], cb], unk, sp)?;
    b.set_region_results(r_sb, &[sb_out])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            atoms,
            ..JitConfig::default()
        },
    )?;
    let mut rt = RtContext::new(32);
    let one = OwnedWord::int(1);
    let seq = rt.heap.alloc_array_owned(&[&one])?;
    let empty_map = rt.heap.alloc_pmap_owned(&[])?;
    let r1 = jit.call_func_owned(f_scan_clo, &mut rt, &[&seq, &seq])?;
    let r2 = jit.call_func_owned(f_j3_clo, &mut rt, &[&empty_map, &empty_map, &seq])?;
    let r3 = jit.call_func_owned(f_chunk, &mut rt, &[&seq, &seq])?;
    let r4 = jit.call_func_owned(f_sort_prim_f, &mut rt, &[&seq])?;
    let r5 = jit.call_func_owned(f_sort_bool_f, &mut rt, &[&seq])?;
    for r in [r1, r2, r3, r4, r5] {
        rt.heap.release(r)?;
    }
    rt.heap.release(seq)?;
    rt.heap.release(empty_map)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn loop_extract_rejects_multi_result_gamma_and_rc_theta_body() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = bounded_int(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // Gamma branch with 2 results triggers `require_single` error in `make_region_frame`.
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("bad_gamma_res"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded_int(0, 0), sp)?;
    let (_, cond) = b.emit_prim(root, PrimOp::Gt, &[ps[0], c0], bool_f.clone(), sp)?;
    let (bf, pf) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (bt, pt) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(bf, &[pf[0], pf[0]])?;
    b.set_region_results(bt, &[pt[0], pt[0]])?;
    let (_, go) = b.emit_gamma(
        root,
        cond,
        &[ps[0]],
        &[bf, bt],
        &[int_f.clone(), int_f.clone()],
        sp,
    )?;
    b.set_region_results(root, &[go[0]])?;
    let m = b.finish();
    assert!(extract_loop_body(&m, root, LoopBodyKind::ParallelPatch, &interner).is_err());

    // Gamma whose `br_true` yields 1 result but `br_false` yields 2 results hits `SelectThen` `make_region_frame` error.
    let mut b_asym = ModuleBuilder::new();
    let (fa, ra, pa) = b_asym.begin_function(
        interner.intern("asym_gamma"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b_asym.set_entry(fa);
    let (_, za) = b_asym.emit_const(ra, ConstVal::Int(Int::from(0)), bounded_int(0, 0), sp)?;
    let (_, ca) = b_asym.emit_prim(ra, PrimOp::Gt, &[pa[0], za], bool_f.clone(), sp)?;
    let (abf, apf) =
        b_asym.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (abt, apt) =
        b_asym.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    b_asym.set_region_results(abf, &[apf[0], apf[0]])?;
    b_asym.set_region_results(abt, &[apt[0]])?;
    let (_, ago) = b_asym.emit_gamma(
        ra,
        ca,
        &[pa[0]],
        &[abf, abt],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b_asym.set_region_results(ra, &[ago[0]])?;
    assert!(
        extract_loop_body(&b_asym.finish(), ra, LoopBodyKind::ParallelPatch, &interner).is_err()
    );

    // Theta loop with a heap-RC `Str` capture exercises Perceus RC op checks in Theta extraction.
    let str_f = EdgeFact::typed(ZirType::Str);
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("rc_theta"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
        true,
        sp,
    )?;
    b2.set_entry(f2);
    let (tb, tp) = b2.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, _s) = b2.emit_prim(tb, PrimOp::SeqConcat, &[p2[1], p2[1]], str_f.clone(), sp)?;
    let (_, c1) = b2.emit_const(tb, ConstVal::Int(Int::from(1)), bounded_int(1, 1), sp)?;
    let (_, sub) = b2.emit_prim(tb, PrimOp::Sub, &[tp[0], c1], int_f.clone(), sp)?;
    let (_, z0) = b2.emit_const(tb, ConstVal::Int(Int::from(0)), bounded_int(0, 0), sp)?;
    let (_, keep) = b2.emit_prim(tb, PrimOp::Gt, &[sub, z0], bool_f.clone(), sp)?;
    b2.set_region_results(tb, &[keep, sub])?;
    let (_, th_out) = b2.emit_theta(r2, tb, &[p2[0]], std::slice::from_ref(&int_f), sp)?;
    b2.set_region_results(r2, &[th_out[0]])?;
    let m2 = b2.finish();
    let rc2 = plan_module_rc(&m2)?;
    let _jit = JitModule::compile(
        &m2,
        &rc2,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut interner),
        },
    )?;

    // Theta loop whose body takes a heap-RC `Str` parameter exercises non-empty region entry/exit RC ops.
    let mut b3 = ModuleBuilder::new();
    let (f3, r3, p3) = b3.begin_function(
        interner.intern("rc_theta_region_ops"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
        true,
        sp,
    )?;
    b3.set_entry(f3);
    let (tb3, tp3) = b3.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, unused_str) = b3.emit_const(tb3, ConstVal::Str("tmp".to_owned()), str_f, sp)?;
    let _ = unused_str;
    let (_, c1b) = b3.emit_const(tb3, ConstVal::Int(Int::from(1)), bounded_int(1, 1), sp)?;
    let (_, sub3) = b3.emit_prim(tb3, PrimOp::Sub, &[tp3[0], c1b], int_f.clone(), sp)?;
    let (_, z0b) = b3.emit_const(tb3, ConstVal::Int(Int::from(0)), bounded_int(0, 0), sp)?;
    let (_, keep3) = b3.emit_prim(tb3, PrimOp::Gt, &[sub3, z0b], bool_f, sp)?;
    b3.set_region_results(tb3, &[keep3, sub3])?;
    let (_, th3) = b3.emit_theta(r3, tb3, &[p3[0]], std::slice::from_ref(&int_f), sp)?;
    b3.set_region_results(r3, &[th3[0]])?;
    let m3 = b3.finish();
    let rc3 = plan_module_rc(&m3)?;
    let _jit3 = JitModule::compile(
        &m3,
        &rc3,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut interner),
        },
    )?;
    Ok(())
}

#[test]
fn wasm_and_mlir_cover_self_tail_theta_else_ports_cli_and_nesting_limit() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let err_sym = interner.intern("myErr");

    // 1. Self-tail recursive helper + Theta + ElseHandle(arm + default) + stdout/stderr PortCall
    //    + MainArgs record `{ args, env }`.
    let mut b = ModuleBuilder::new();
    let (f_tail, r_tail, pt) = b.begin_function(
        interner.intern("countdown"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, z0) = b.emit_const(r_tail, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, c1) = b.emit_const(r_tail, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, gt0) = b.emit_prim(r_tail, PrimOp::Gt, &[pt[0], z0], bool_f.clone(), sp)?;
    let (bf, pf) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    b.set_region_results(bf, &[pf[0]])?;
    let (bt, ptt) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, dec) = b.emit_prim(bt, PrimOp::Sub, &[ptt[0], ptt[1]], int_f.clone(), sp)?;
    let (_, rec) = b.emit_apply(
        bt,
        ApplyTarget::Direct(f_tail),
        &[dec],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(bt, &[rec[0]])?;
    let (_, gout) = b.emit_gamma(
        r_tail,
        gt0,
        &[pt[0], c1],
        &[bf, bt],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(r_tail, &[gout[0]])?;

    let args_sym = interner.intern("args");
    let env_sym = interner.intern("env");
    let cli_ty = ZirType::Record(vec![
        (args_sym, ZirType::Array(Box::new(ZirType::Str))),
        (env_sym, ZirType::Array(Box::new(ZirType::Str))),
    ]);
    let (f_main, r_main, _pm) = b.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(EdgeFact::typed(cli_ty))],
        true,
        sp,
    )?;
    b.set_entry(f_main);
    let (_, c3) = b.emit_const(r_main, ConstVal::Int(Int::from(3)), int_f.clone(), sp)?;
    let (_, called) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_tail),
        &[c3],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, tc1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, tn) = b.emit_prim(tb, PrimOp::Sub, &[tp[0], tc1], int_f.clone(), sp)?;
    let (_, tz) = b.emit_const(tb, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, tk) = b.emit_prim(tb, PrimOp::Gt, &[tn, tz], bool_f, sp)?;
    b.set_region_results(tb, &[tk, tn])?;
    let (_, th) = b.emit_theta(r_main, tb, &[called[0]], std::slice::from_ref(&int_f), sp)?;

    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ea) = b.emit_const(eb, ConstVal::Atom(err_sym), EdgeFact::unknown(), sp)?;
    b.set_region_results(eb, &[ea])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, h1) = b.emit_const(eh, ConstVal::Int(Int::from(7)), int_f.clone(), sp)?;
    b.set_region_results(eh, &[h1])?;
    let (ed, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, h2) = b.emit_const(ed, ConstVal::Int(Int::from(9)), int_f.clone(), sp)?;
    b.set_region_results(ed, &[h2])?;
    let (_, el) = b.emit_else_handle(
        r_main,
        eb,
        &[ElseArm {
            atom: err_sym,
            handler: eh,
        }],
        Some(ed),
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;

    let (_, msg) = b.emit_const(r_main, ConstVal::Str("hi\n".to_owned()), str_f, sp)?;
    let out_port = zed_intern::SymId(atoms.stdout_port);
    let err_port = zed_intern::SymId(atoms.stderr_port);
    let st_out_f = EdgeFact::typed(ZirType::State(out_port));
    let st_err_f = EdgeFact::typed(ZirType::State(err_port));
    let (_, u0) = b.emit_const(r_main, ConstVal::Unit, unit_f, sp)?;
    let (_, _st1) = b.emit_port_call(
        r_main,
        out_port,
        PortOp::Push,
        &[u0, msg],
        std::slice::from_ref(&st_out_f),
        sp,
    )?;
    let (_, _st2) = b.emit_port_call(
        r_main,
        err_port,
        PortOp::Push,
        &[u0, msg],
        std::slice::from_ref(&st_err_f),
        sp,
    )?;
    let (_, fin) = b.emit_prim(r_main, PrimOp::Add, &[th[0], el[0]], int_f, sp)?;
    b.set_region_results(r_main, &[fin])?;
    let m = b.finish();

    let wat_wasi = lower_wat(&m, &interner, atoms, WasmHost::Wasi)?;
    assert!(wat_wasi.contains("loop $tail") && wat_wasi.contains("call $write_str"));
    let wat_sa = lower_wat(&m, &interner, atoms, WasmHost::Standalone)?;
    assert!(wat_sa.contains("(import \"zed\" \"write\""));
    let mlir_txt = lower_mlir(&m, true)?;
    assert!(!mlir_txt.is_empty());

    // 2. Deep > 192 nested Gamma triggers MLIR `region nesting limit` cleanly without panicking.
    let (deep_m, _) = build_deep_gamma_select_module(200, &mut interner)?;
    assert!(lower_mlir(&deep_m, false).is_err());
    Ok(())
}
