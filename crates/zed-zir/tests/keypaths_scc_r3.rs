//! Regression tests for Round 1 verifier findings in `zed-zir` keypaths:
//! - Mutually-recursive 2-function SCC `build_zir_lineage` & `value_fact_addr` α-invariance
//!   when `FuncId`s and binder names are swapped
//! - `RegionParam` forward-reference scoping violation.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, KeyPath, KeyStep, LineageTransform, ModuleBuilder,
    OriginDescriptor, ParamSpec, PrimOp, RegionKind, ValueId, ValueKeyPath, ZirError, ZirModule,
    ZirType, alpha_hash_module, build_zir_lineage, validate_module, value_fact_addr,
};

type TestRes = Result<(), Box<dyn Error>>;

/// Builds an asymmetric mutually-recursive 2-function SCC `(even_fn, odd_fn)`.
/// When `swap_order` is `true`, `odd_fn` is registered as `f0` and `even_fn` as `f1`.
/// Returns `(module, even_out_val, odd_out_val)`.
fn build_mutual_scc_module(
    interner: &mut Interner,
    swap_order: bool,
) -> Result<(ZirModule, ValueId, ValueId), Box<dyn Error>> {
    let f_even = interner.intern(if swap_order { "e_renamed" } else { "even_fn" });
    let f_odd = interner.intern(if swap_order { "o_renamed" } else { "odd_fn" });
    let fld = interner.intern("acc");
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let mut b = ModuleBuilder::new();
    // Create both function regions first so direct Apply targets can point at both FuncIds.
    let (r_first, p_first) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    let (r_second, p_second) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(bool_f), ParamSpec::new(int_f.clone())],
    )?;
    let (f0, f1) = if swap_order {
        let f_o = b.add_function(f_odd, r_first, true, sp)?;
        let f_e = b.add_function(f_even, r_second, true, sp)?;
        b.set_entry(f_e);
        (f_o, f_e)
    } else {
        let f_e = b.add_function(f_even, r_first, true, sp)?;
        let f_o = b.add_function(f_odd, r_second, true, sp)?;
        b.set_entry(f_e);
        (f_e, f_o)
    };

    let populate = |b: &mut ModuleBuilder,
                    rid: zed_zir::RegionId,
                    params: &[ValueId],
                    peer: FuncId,
                    delta: i64|
     -> Result<ValueId, ZirError> {
        let (br_base, bp_base) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, c_delta) =
            b.emit_const(br_base, ConstVal::Int(Int::from(delta)), int_f.clone(), sp)?;
        let (_, base_sum) = b.emit_prim(
            br_base,
            PrimOp::Add,
            &[bp_base[0], c_delta],
            int_f.clone(),
            sp,
        )?;
        b.set_region_results(br_base, &[base_sum])?;

        let (br_rec, bp_rec) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, c_false) = b.emit_const(
            br_rec,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, call_outs) = b.emit_apply(
            br_rec,
            ApplyTarget::Direct(peer),
            &[c_false, bp_rec[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(br_rec, &[call_outs[0]])?;

        let (_, gam) = b.emit_gamma(
            rid,
            params[0],
            &[params[1]],
            &[br_base, br_rec],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(rid, &[gam[0]])?;
        b.attach_keypath(ValueKeyPath::root(
            params[1],
            KeyPath::from_steps(vec![KeyStep::Field(fld)]),
            OriginDescriptor::synthetic(),
        ))?;
        b.attach_keypath(ValueKeyPath::derived(
            gam[0],
            params[1],
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::Field(fld), KeyStep::Rank(0)]),
            OriginDescriptor::synthetic(),
        ))?;
        Ok(gam[0])
    };

    let (even_out, odd_out) = if swap_order {
        let odd_o = populate(&mut b, r_first, &p_first, f1, 20)?;
        let even_o = populate(&mut b, r_second, &p_second, f0, 10)?;
        (even_o, odd_o)
    } else {
        let even_o = populate(&mut b, r_first, &p_first, f1, 10)?;
        let odd_o = populate(&mut b, r_second, &p_second, f0, 20)?;
        (even_o, odd_o)
    };
    Ok((b.finish(), even_out, odd_out))
}

#[test]
fn mutual_recursive_scc_lineage_and_fact_addr_are_alpha_invariant() -> TestRes {
    let mut i1 = Interner::new();
    let (m1, even1, odd1) = build_mutual_scc_module(&mut i1, false)?;

    let mut i2 = Interner::new();
    let _pad = i2.intern("shift_syms");
    let (m2, even2, odd2) = build_mutual_scc_module(&mut i2, true)?;

    validate_module(&m1)?;
    validate_module(&m2)?;
    assert_eq!(alpha_hash_module(&m1, &i1)?, alpha_hash_module(&m2, &i2)?);

    let lin1 = build_zir_lineage(&m1, &i1)?;
    let lin2 = build_zir_lineage(&m2, &i2)?;
    assert_eq!(lin1.len(), 4);
    assert_eq!(lin2.len(), 4);

    // Converged SCC value_digests must match across swapped FuncIds!
    assert_eq!(
        lin1.fact_addr_of(even1).ok_or("even1")?.static_node_addr,
        lin2.fact_addr_of(even2).ok_or("even2")?.static_node_addr
    );
    assert_eq!(
        lin1.fact_addr_of(odd1).ok_or("odd1")?.static_node_addr,
        lin2.fact_addr_of(odd2).ok_or("odd2")?.static_node_addr
    );
    assert_ne!(
        lin1.fact_addr_of(even1).ok_or("even1")?.static_node_addr,
        lin1.fact_addr_of(odd1).ok_or("odd1")?.static_node_addr
    );
    assert_eq!(
        value_fact_addr(&m1, even1, &i1)?.static_node_addr,
        value_fact_addr(&m2, even2, &i2)?.static_node_addr
    );
    assert_eq!(
        value_fact_addr(&m1, odd1, &i1)?.static_node_addr,
        value_fact_addr(&m2, odd2, &i2)?.static_node_addr
    );

    // Forward RegionParam reference (param 0 -> param 1) rejected as ScopeViolation.
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (fid, rid, ps) = b.begin_function(
        i1.intern("fwd_param"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f)],
        true,
        Span::synthetic(),
    )?;
    b.set_entry(fid);
    b.set_region_results(rid, &[ps[0]])?;
    b.attach_keypath(ValueKeyPath::derived(
        ps[0],
        ps[1],
        LineageTransform::Preserve,
        KeyPath::root(),
        OriginDescriptor::synthetic(),
    ))?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ScopeViolation { .. })
    ));
    Ok(())
}
