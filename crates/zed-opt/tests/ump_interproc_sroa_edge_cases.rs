//! Edge-case coverage tests for UMP-3A (`interproc_sroa` & `interproc_sroa_check`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, rt_owned};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::{InterprocSroaConfig, sroa_interproc_aggregates};
use zed_rt::RtContext;
use zed_span::Span;
use zed_verify::{
    InterprocSroaCertError, InterprocSroaEntry, InterprocSroaEntryKind, SroaAggShape,
    build_interproc_sroa_cert, extract_const_scalar_key, extract_shape_from_make,
    verify_interproc_sroa_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType, plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_atom(sym: SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Atom(Some(sym)))
}
fn f_rec(fields: &[(SymId, ZirType)]) -> EdgeFact {
    EdgeFact::typed(ZirType::Record(fields.to_vec()))
}
fn f_tup(elems: &[ZirType]) -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(elems.to_vec()))
}

fn eval_jit(module: &ZirModule, atoms: AtomTable) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    verify_rc_balance(module, &rc)?;
    let jit = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut ctx = RtContext::default();
    let entry = module.entry.ok_or("missing entry")?;
    let out = jit.call_func_owned(entry, &mut ctx, &[])?;
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(text)
}

#[test]
fn default_config_and_noop_uncertified() -> TestRes {
    assert_eq!(
        InterprocSroaConfig::default(),
        InterprocSroaConfig::release()
    );
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(1_i64)), f_int(), sp())?;
    b.set_region_results(mr, &[c1])?;
    let main_id = b.add_function(f_main, mr, true, sp())?;
    b.set_entry(main_id);
    let mut m = b.finish();
    let mut cfg = InterprocSroaConfig::release();
    cfg.certify = false;
    let res = sroa_interproc_aggregates(&mut m, &interner, &cfg)?;
    assert!(!res.stats.changed());
    assert!(res.cert.is_none());
    Ok(())
}

#[test]
fn multi_result_return_sroa_and_forged_return_cert_errors() -> TestRes {
    let mut interner = Interner::new();
    let f_mk = interner.intern("mk_multi");
    let f_main = interner.intern("main");
    let tup_fact = f_tup(&[ZirType::Int, ZirType::Int]);

    let mut b = ModuleBuilder::new();
    let (kr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, c1) = b.emit_const(kr, ConstVal::Int(Int::from(10_i64)), f_int(), sp())?;
    let (_, c2) = b.emit_const(kr, ConstVal::Int(Int::from(20_i64)), f_int(), sp())?;
    let (_, c3) = b.emit_const(kr, ConstVal::Int(Int::from(5_i64)), f_int(), sp())?;
    let (_, tup) = b.emit_prim(kr, PrimOp::TupleMake, &[c1, c2], tup_fact.clone(), sp())?;
    // Two results: result 0 is scalarized tuple, result 1 is plain int (shifted!)
    b.set_region_results(kr, &[tup, c3])?;
    let mk_id = b.add_function(f_mk, kr, false, sp())?;

    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, out) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(mk_id),
        },
        &[],
        &[tup_fact, f_int()],
        sp(),
    )?;
    let (_, t0) = b.emit_prim(mr, PrimOp::TupleGet(0), &[out[0]], f_int(), sp())?;
    let (_, t1) = b.emit_prim(mr, PrimOp::TupleGet(1), &[out[0]], f_int(), sp())?;
    let (_, s1) = b.emit_prim(mr, PrimOp::Add, &[t0, t1], f_int(), sp())?;
    let (_, s2) = b.emit_prim(mr, PrimOp::Add, &[s1, out[1]], f_int(), sp())?;
    b.set_region_results(mr, &[s2])?;
    let main_id = b.add_function(f_main, mr, true, sp())?;
    b.set_entry(main_id);

    let before = b.finish();
    let mut after = before.clone();
    let res = sroa_interproc_aggregates(&mut after, &interner, &InterprocSroaConfig::release())?;
    assert_eq!(res.stats.returns_scalarized, 1);

    let atoms = AtomTable::from_interner(&mut interner);
    assert_eq!(eval_jit(&before, atoms)?, "int:35");
    assert_eq!(eval_jit(&after, atoms)?, "int:35");

    // Forged cert with OOB result_index
    let bad_res = vec![InterprocSroaEntry {
        func: FuncId(0),
        kind: InterprocSroaEntryKind::Return {
            result_index: 9,
            shape: SroaAggShape::Tuple(2),
        },
    }];
    let c = build_interproc_sroa_cert(&before, &after, &interner, bad_res)?;
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after, &interner, &c),
        Err(InterprocSroaCertError::InvalidEntry { .. })
    ));

    // Forged cert with empty entries -> results arity mismatch
    let c2 = build_interproc_sroa_cert(&before, &after, &interner, Vec::new())?;
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after, &interner, &c2),
        Err(InterprocSroaCertError::ArityMismatch { .. })
    ));
    Ok(())
}

#[test]
fn chain_pruning_and_shape_limit_rejections() -> TestRes {
    let mut interner = Interner::new();
    let f_prod = interner.intern("prod");
    let f_cons = interner.intern("cons");
    let f_main = interner.intern("main");
    let tup2 = f_tup(&[ZirType::Int, ZirType::Int]);
    let tup3 = f_tup(&[ZirType::Int, ZirType::Int, ZirType::Int]);

    let mut b = ModuleBuilder::new();
    // prod returns a 2-tuple
    let (pr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, c1) = b.emit_const(pr, ConstVal::Int(Int::from(1_i64)), f_int(), sp())?;
    let (_, c2) = b.emit_const(pr, ConstVal::Int(Int::from(2_i64)), f_int(), sp())?;
    let (_, t2) = b.emit_prim(pr, PrimOp::TupleMake, &[c1, c2], tup2.clone(), sp())?;
    b.set_region_results(pr, &[t2])?;
    let prod_id = b.add_function(f_prod, pr, false, sp())?;

    // cons takes tuple, projects 0, called with BOTH prod() (2-tuple) and a 3-tuple -> chain pruned!
    let (cr, cp) = b.create_region(RegionKind::Function, &[ParamSpec::new(EdgeFact::unknown())])?;
    let (_, v0) = b.emit_prim(cr, PrimOp::TupleGet(0), &[cp[0]], f_int(), sp())?;
    b.set_region_results(cr, &[v0])?;
    let cons_id = b.add_function(f_cons, cr, false, sp())?;

    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, p_out) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(prod_id),
        },
        &[],
        &[tup2],
        sp(),
    )?;
    let (_, o1) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(cons_id),
        },
        &[p_out[0]],
        &[f_int()],
        sp(),
    )?;
    let (_, a) = b.emit_const(mr, ConstVal::Int(Int::from(3_i64)), f_int(), sp())?;
    let (_, t3) = b.emit_prim(mr, PrimOp::TupleMake, &[a, a, a], tup3, sp())?;
    let (_, o2) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(cons_id),
        },
        &[t3],
        &[f_int()],
        sp(),
    )?;
    let (_, sum) = b.emit_prim(mr, PrimOp::Add, &[o1[0], o2[0]], f_int(), sp())?;
    b.set_region_results(mr, &[sum])?;
    let main_id = b.add_function(f_main, mr, true, sp())?;
    b.set_entry(main_id);

    let mut m = b.finish();
    let res = sroa_interproc_aggregates(&mut m, &interner, &InterprocSroaConfig::release())?;
    assert!(
        !res.stats.changed(),
        "mismatched chained shapes must prune both sides"
    );

    // Also test max_fields = 1 refuses 2-tuple
    let mut small_cfg = InterprocSroaConfig::release();
    small_cfg.max_fields = 1;
    let res2 = sroa_interproc_aggregates(&mut m, &interner, &small_cfg)?;
    assert!(!res2.stats.changed());
    Ok(())
}

#[test]
fn load_param_remapping_and_explicit_return_node() -> TestRes {
    let mut interner = Interner::new();
    let sx = interner.intern("x");
    let sy = interner.intern("y");
    let f_helper = interner.intern("helper");
    let f_main = interner.intern("main");
    let rec_fact = f_rec(&[(sx, ZirType::Int), (sy, ZirType::Int)]);

    let mut b = ModuleBuilder::new();
    let (hr, hp) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(rec_fact.clone()), ParamSpec::new(f_int())],
    )?;
    let (_, vx) = b.emit_prim(hr, PrimOp::RecordGet(sx), &[hp[0]], f_int(), sp())?;
    let (_, lp1) = b.emit_node(hr, NodeKind::LoadParam { index: 1 }, &[], &[f_int()], sp())?;
    let (_, sum) = b.emit_prim(hr, PrimOp::Add, &[vx, lp1[0]], f_int(), sp())?;
    let (_, _) = b.emit_node(hr, NodeKind::Return, &[sum], &[], sp())?;
    b.set_region_results(hr, &[sum])?;
    let helper_id = b.add_function(f_helper, hr, false, sp())?;

    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, mkx) = b.emit_const(mr, ConstVal::Atom(sx), f_atom(sx), sp())?;
    let (_, mky) = b.emit_const(mr, ConstVal::Atom(sy), f_atom(sy), sp())?;
    let (_, c10) = b.emit_const(mr, ConstVal::Int(Int::from(10_i64)), f_int(), sp())?;
    let (_, c20) = b.emit_const(mr, ConstVal::Int(Int::from(20_i64)), f_int(), sp())?;
    let (_, c7) = b.emit_const(mr, ConstVal::Int(Int::from(7_i64)), f_int(), sp())?;
    let (_, rec) = b.emit_prim(
        mr,
        PrimOp::RecordMake,
        &[mkx, c10, mky, c20],
        rec_fact,
        sp(),
    )?;
    let (_, out) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(helper_id),
        },
        &[rec, c7],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(mr, &[out[0]])?;
    let main_id = b.add_function(f_main, mr, true, sp())?;
    b.set_entry(main_id);
    let mut module = b.finish();
    let atoms = AtomTable::from_interner(&mut interner);

    assert_eq!(eval_jit(&module, atoms)?, "int:17");
    let res = sroa_interproc_aggregates(&mut module, &interner, &InterprocSroaConfig::release())?;
    assert_eq!(res.stats.params_scalarized, 1);
    assert_eq!(eval_jit(&module, atoms)?, "int:17");
    Ok(())
}

#[test]
fn invalid_zir_and_extract_helpers_negative_paths() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("main");

    // 1. InvalidZir returned by sroa_interproc_aggregates
    let mut bad_mod = ZirModule::new();
    bad_mod.entry = Some(FuncId(99));
    assert!(
        sroa_interproc_aggregates(&mut bad_mod, &interner, &InterprocSroaConfig::release())
            .is_err()
    );

    // 2. extract_const_scalar_key & extract_shape_from_make negative paths
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b.create_region(RegionKind::Function, &[ParamSpec::new(f_int())])?;
    let (c_f64_n, c_f64) = b.emit_const(
        mr,
        ConstVal::F64(zed_num::CanonF64::new(1.5)),
        EdgeFact::typed(ZirType::F64),
        sp(),
    )?;
    let (add_n, add_v) = b.emit_prim(mr, PrimOp::Add, &[mp[0], mp[0]], f_int(), sp())?;
    let (bad_rec_n, _) = b.emit_prim(
        mr,
        PrimOp::RecordMake,
        &[mp[0], mp[0]],
        EdgeFact::unknown(),
        sp(),
    )?;
    let (empty_tup_n, _) = b.emit_prim(mr, PrimOp::TupleMake, &[], EdgeFact::unknown(), sp())?;
    let (bad_map_n, _) = b.emit_prim(
        mr,
        PrimOp::MapMake,
        &[c_f64, mp[0]],
        EdgeFact::unknown(),
        sp(),
    )?;
    b.set_region_results(mr, &[add_v])?;
    let main_id = b.add_function(f_main, mr, true, sp())?;
    b.set_entry(main_id);
    let m = b.finish();

    assert!(extract_const_scalar_key(&m, mp[0]).is_none());
    assert!(extract_const_scalar_key(&m, add_v).is_none());
    assert!(extract_const_scalar_key(&m, c_f64).is_none());
    assert!(extract_shape_from_make(&m, c_f64_n).is_none());
    assert!(extract_shape_from_make(&m, add_n).is_none());
    assert!(extract_shape_from_make(&m, bad_rec_n).is_none());
    assert!(extract_shape_from_make(&m, empty_tup_n).is_none());
    assert!(extract_shape_from_make(&m, bad_map_n).is_none());
    Ok(())
}
