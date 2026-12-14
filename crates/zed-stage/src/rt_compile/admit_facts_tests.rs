//! Unit tests for [`super::admit_facts`]:
//! - `has_transitive_secret_or_cryptosafe` (direct/transitive `@cryptosafe`,
//!   `secret_params`, `secret_values` on root/callee/nested regions, `LoadParam`
//!   vs non-`LoadParam` outputs, call cycles, and out-of-bounds `FuncId`),
//! - `validate_static_arg_facts` (every `ConstVal`/`ZirType` arm, `Atom(Some)`
//!   match/mismatch, `Union` match/mismatch, and every `DomainSummary` refinement
//!   branch: `is_bottom`, `interval` `lo`/`hi`, `congruence` `mod == 0` & `mod > 0`,
//!   and `finite_set`),
//! - `hash_pre_spec_structural` (`entry` `None` vs `Some`, `AliasClass::Region`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, Congruence, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval,
    ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType, validate_module,
};

use crate::bta::BtaSeeds;
use crate::rt_compile::admit::{RtCompileError, RtCompileRefusal};
use crate::rt_compile::admit_facts::{
    has_transitive_secret_or_cryptosafe, hash_pre_spec_structural, validate_static_arg_facts,
};
use crate::rt_compile::policy::StaticInput;
use crate::spec::SpecArg;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn transitive_secret_and_cryptosafe_audits_all_callee_and_region_paths() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);

    // Out-of-bounds root `FuncId` returns `false` cleanly.
    let empty_mod = ModuleBuilder::new().finish();
    assert!(!has_transitive_secret_or_cryptosafe(
        &empty_mod,
        FuncId(99),
        &BtaSeeds::default()
    ));

    // Build `root(cond, x)` -> calls `callee(x)` twice (diamond) and `callee` self-recurses (cycle),
    // plus a nested `GammaBranch` inside `root` with a branch parameter and a `LoadParam` node.
    let mut b = ModuleBuilder::new();
    let (f_cal, r_cal, p_cal) = b.begin_function(
        interner.intern("callee"),
        &[ParamSpec::new(fi.clone())],
        false,
        syn,
    )?;
    let (_, cal_lp) = b.emit_load_param(r_cal, 0, fi.clone(), syn)?;
    let (_, cal_rec) = b.emit_apply(
        r_cal,
        ApplyTarget::Direct(f_cal),
        &[cal_lp],
        std::slice::from_ref(&fi),
        syn,
    )?;
    b.set_region_results(r_cal, &cal_rec)?;

    let (f_root, r_root, p_root) = b.begin_function(
        interner.intern("root"),
        &[ParamSpec::new(fb), ParamSpec::new(fi.clone())],
        true,
        syn,
    )?;
    let (_, root_lp) = b.emit_load_param(r_root, 1, fi.clone(), syn)?;
    let (_, c1) = b.emit_apply(
        r_root,
        ApplyTarget::Direct(f_cal),
        &[root_lp],
        std::slice::from_ref(&fi),
        syn,
    )?;
    let (_, c2) = b.emit_apply(
        r_root,
        ApplyTarget::Direct(f_cal),
        &c1,
        std::slice::from_ref(&fi),
        syn,
    )?;
    let (gb0, gp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi.clone())])?;
    b.set_region_results(gb0, &gp0)?;
    let (gb1, gp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi.clone())])?;
    b.set_region_results(gb1, &gp1)?;
    let (_, g_out) = b.emit_gamma(
        r_root,
        p_root[0],
        &c2,
        &[gb0, gb1],
        std::slice::from_ref(&fi),
        syn,
    )?;
    b.set_region_results(r_root, &g_out)?;

    let m = b.finish();
    validate_module(&m)?;

    // Clean seeds traverse diamond + cycle and return `false`.
    assert!(!has_transitive_secret_or_cryptosafe(
        &m,
        f_root,
        &BtaSeeds::default()
    ));

    // Root body `secret_params`, root param `secret_values`, and root `LoadParam` output
    // do not spuriously trigger when caller's own top-level inputs are inspected separately.
    let mut root_only_param = BtaSeeds::default();
    root_only_param.secret_params.insert((f_root, 1));
    root_only_param.secret_values.insert(p_root[1]);
    root_only_param.secret_values.insert(root_lp);
    assert!(!has_transitive_secret_or_cryptosafe(
        &m,
        f_root,
        &root_only_param
    ));

    // Direct and transitive `@cryptosafe` functions return `true`.
    let mut cs_root = BtaSeeds::default();
    cs_root.cryptosafe_funcs.insert(f_root);
    assert!(has_transitive_secret_or_cryptosafe(&m, f_root, &cs_root));

    let mut cs_cal = BtaSeeds::default();
    cs_cal.cryptosafe_funcs.insert(f_cal);
    assert!(has_transitive_secret_or_cryptosafe(&m, f_root, &cs_cal));

    // Callee `secret_params` returns `true`.
    let mut sec_cal_param = BtaSeeds::default();
    sec_cal_param.secret_params.insert((f_cal, 0));
    assert!(has_transitive_secret_or_cryptosafe(
        &m,
        f_root,
        &sec_cal_param
    ));

    // Callee param `ValueId` in `secret_values` returns `true`.
    let mut sec_cal_pval = BtaSeeds::default();
    sec_cal_pval.secret_values.insert(p_cal[0]);
    assert!(has_transitive_secret_or_cryptosafe(
        &m,
        f_root,
        &sec_cal_pval
    ));

    // Callee `LoadParam` output `ValueId` in `secret_values` returns `true` (`is_callee == true`).
    let mut sec_cal_lp = BtaSeeds::default();
    sec_cal_lp.secret_values.insert(cal_lp);
    assert!(has_transitive_secret_or_cryptosafe(&m, f_root, &sec_cal_lp));

    // Nested child region (`rid != body`) param in `secret_values` on root returns `true`.
    let mut sec_nested_param = BtaSeeds::default();
    sec_nested_param.secret_values.insert(gp0[0]);
    assert!(has_transitive_secret_or_cryptosafe(
        &m,
        f_root,
        &sec_nested_param
    ));

    // Non-`LoadParam` node output in root body in `secret_values` returns `true`.
    let mut sec_root_out = BtaSeeds::default();
    sec_root_out.secret_values.insert(c1[0]);
    assert!(has_transitive_secret_or_cryptosafe(
        &m,
        f_root,
        &sec_root_out
    ));
    Ok(())
}

#[test]
fn validate_static_arg_facts_covers_all_zir_types_unions_and_domains() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let sym_ok = interner.intern("ok");
    let sym_err = interner.intern("err");

    // Out-of-bounds `FuncId` returns `Ok(())`.
    let empty_mod = ModuleBuilder::new().finish();
    validate_static_arg_facts(
        &empty_mod,
        FuncId(77),
        &[StaticInput::clean(SpecArg::Const(ConstVal::Unit))],
    )?;

    let mut b = ModuleBuilder::new();
    let params = [
        ParamSpec::new(EdgeFact::typed(ZirType::Unknown)),
        ParamSpec::new(EdgeFact::typed(ZirType::Unit)),
        ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
        ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ParamSpec::new(EdgeFact::typed(ZirType::Rat)),
        ParamSpec::new(EdgeFact::typed(ZirType::F64)),
        ParamSpec::new(EdgeFact::typed(ZirType::F32)),
        ParamSpec::new(EdgeFact::typed(ZirType::Str)),
        ParamSpec::new(EdgeFact::typed(ZirType::Bytes)),
        ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
        ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(sym_ok)))),
        ParamSpec::new(EdgeFact::typed(ZirType::Union(vec![
            ZirType::Str,
            ZirType::Int,
        ]))),
    ];
    let (fid, body, ps) = b.begin_function(interner.intern("all_types"), &params, true, syn)?;
    b.set_region_results(body, &[ps[3]])?;
    let m = b.finish();
    validate_module(&m)?;

    let rat_val = Rat::new(Int::from(3), Int::from(2))?;
    let valid_inputs = [
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(1)))),
        StaticInput::clean(SpecArg::Const(ConstVal::Unit)),
        StaticInput::clean(SpecArg::Const(ConstVal::Bool(true))),
        StaticInput::clean(SpecArg::Dynamic),
        StaticInput::clean(SpecArg::Const(ConstVal::Rat(rat_val))),
        StaticInput::clean(SpecArg::Const(ConstVal::F64(CanonF64::new(2.5)))),
        StaticInput::clean(SpecArg::Const(ConstVal::F32(CanonF32::new(1.25)))),
        StaticInput::clean(SpecArg::Const(ConstVal::Str("hello".to_owned()))),
        StaticInput::clean(SpecArg::Const(ConstVal::Bytes(vec![0xAA, 0xBB]))),
        StaticInput::clean(SpecArg::Const(ConstVal::Atom(sym_err))),
        StaticInput::clean(SpecArg::Const(ConstVal::Atom(sym_ok))),
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(42)))),
        // Trailing arg past `reg.params.len()` hits the `None` parameter guard cleanly.
        StaticInput::clean(SpecArg::Const(ConstVal::Unit)),
    ];
    validate_static_arg_facts(&m, fid, &valid_inputs)?;

    // Scalar mismatch (`Int` supplied for `Bool` at index 2).
    let mut bad_scalar = valid_inputs.clone();
    bad_scalar[2] = StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(0))));
    assert!(matches!(
        validate_static_arg_facts(&m, fid, &bad_scalar),
        Err(RtCompileError::Refused(
            RtCompileRefusal::InvalidTarget { .. }
        ))
    ));

    // Specific atom mismatch (`#err` supplied for `#ok` at index 10).
    let mut bad_atom = valid_inputs.clone();
    bad_atom[10] = StaticInput::clean(SpecArg::Const(ConstVal::Atom(sym_err)));
    assert!(validate_static_arg_facts(&m, fid, &bad_atom).is_err());

    // Union mismatch (`Bool` supplied for `Str | Int` at index 11).
    let mut bad_union = valid_inputs;
    bad_union[11] = StaticInput::clean(SpecArg::Const(ConstVal::Bool(false)));
    assert!(validate_static_arg_facts(&m, fid, &bad_union).is_err());

    // Exhaustive `DomainSummary` checks on an `Int` parameter.
    let check_dom = |dom: DomainSummary, val: i64| -> Result<(), RtCompileError> {
        let mut db = ModuleBuilder::new();
        let fact = EdgeFact::typed(ZirType::Int).with_domain(dom);
        let (dfid, dbody, dps) = db
            .begin_function(sym_ok, &[ParamSpec::new(fact)], true, syn)
            .map_err(|e| RtCompileRefusal::InvalidTarget {
                reason: e.to_string(),
            })?;
        db.set_region_results(dbody, &dps)
            .map_err(|e| RtCompileRefusal::InvalidTarget {
                reason: e.to_string(),
            })?;
        let dm = db.finish();
        validate_static_arg_facts(
            &dm,
            dfid,
            &[StaticInput::clean(SpecArg::Const(ConstVal::Int(
                Int::from(val),
            )))],
        )
    };

    // 1. `is_bottom == true` rejects every integer.
    assert!(check_dom(DomainSummary::bottom(), 0).is_err());

    // 2. Closed interval `[0..=10]` and unbounded interval `[..]`.
    let iv_dom = DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(10)));
    check_dom(iv_dom.clone(), 0)?;
    check_dom(iv_dom.clone(), 10)?;
    assert!(check_dom(iv_dom.clone(), -1).is_err());
    assert!(check_dom(iv_dom, 11).is_err());
    check_dom(DomainSummary::from_interval(IntInterval::default()), 999)?;

    // 3. Congruence with `modulus == 0` (exact singleton) and `modulus > 0`.
    let cong_zero = DomainSummary {
        interval: None,
        congruence: Congruence::new(Int::from(7), Int::zero()),
        finite_set: None,
        is_bottom: false,
    };
    check_dom(cong_zero.clone(), 7)?;
    assert!(check_dom(cong_zero, 8).is_err());

    let cong_mod3 = DomainSummary {
        interval: None,
        congruence: Congruence::new(Int::from(1), Int::from(3)),
        finite_set: None,
        is_bottom: false,
    };
    check_dom(cong_mod3.clone(), 7)?;
    assert!(check_dom(cong_mod3, 8).is_err());

    // 4. `finite_set: Some(...)` membership pass and fail.
    let fset_dom = DomainSummary {
        interval: None,
        congruence: None,
        finite_set: Some(vec![Int::from(2), Int::from(4), Int::from(6)]),
        is_bottom: false,
    };
    check_dom(fset_dom.clone(), 4)?;
    assert!(check_dom(fset_dom, 5).is_err());
    Ok(())
}

#[test]
fn hash_pre_spec_structural_distinguishes_entry_and_region_alias() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);

    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("h_fn"),
        &[ParamSpec::new(fi.clone()), ParamSpec::new(fi.clone())],
        true,
        syn,
    )?;
    let (_, sum) = b.emit_prim(body, PrimOp::Add, &[ps[0], ps[1]], fi, syn)?;
    b.set_region_results(body, &[sum])?;
    let mut m_no_entry = b.finish();
    validate_module(&m_no_entry)?;

    let (alpha_a, struct_a) = hash_pre_spec_structural(&m_no_entry, &interner)?;
    let mut m_with_entry = m_no_entry.clone();
    m_with_entry.entry = Some(fid);
    let (alpha_b, struct_b) = hash_pre_spec_structural(&m_with_entry, &interner)?;
    assert_ne!(alpha_a, alpha_b);
    assert_ne!(struct_a, struct_b);

    m_no_entry.edge_facts[ps[0].0 as usize].alias = AliasClass::Region(body);
    let (alpha_alias, struct_alias) = hash_pre_spec_structural(&m_no_entry, &interner)?;
    assert_eq!(alpha_a, alpha_alias);
    assert_ne!(struct_a, struct_alias);
    Ok(())
}
