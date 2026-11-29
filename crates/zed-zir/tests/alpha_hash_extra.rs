//! α-invariance for mutual recursion, effect order sensitivity, and deep shared diamond DAGs.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, CostHint, EdgeFact, FuncId, ModuleBuilder, ParamSpec,
    PortOp, PrimOp, Purity, RegionId, RegionKind, ZirError, ZirModule, ZirType, alpha_hash_func,
    alpha_hash_module, alpha_hash_region, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_mutual_scc(interner: &mut Interner, swap: bool) -> Result<ZirModule, Box<dyn Error>> {
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let n1 = interner.intern(if swap { "m_even" } else { "even" });
    let n2 = interner.intern(if swap { "m_odd" } else { "odd" });

    let mut b = ModuleBuilder::new();
    let (r_e, pe) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (r_o, po) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (fe, fo) = if swap {
        let fo = b.add_function(n2, r_o, true, span)?;
        let fe = b.add_function(n1, r_e, true, span)?;
        (fe, fo)
    } else {
        let fe = b.add_function(n1, r_e, true, span)?;
        let fo = b.add_function(n2, r_o, true, span)?;
        (fe, fo)
    };

    let (_, ce) = b.emit_const(r_e, ConstVal::Int(Int::from(1)), int_f.clone(), span)?;
    let (_, se) = b.emit_prim(r_e, PrimOp::Sub, &[pe[0], ce], int_f.clone(), span)?;
    let (_, re) = b.emit_apply(
        r_e,
        ApplyTarget::Direct(fo),
        &[se],
        std::slice::from_ref(&bool_f),
        span,
    )?;
    b.set_region_results(r_e, &[re[0]])?;

    let (_, co) = b.emit_const(r_o, ConstVal::Int(Int::from(2)), int_f.clone(), span)?;
    let (_, so) = b.emit_prim(r_o, PrimOp::Sub, &[po[0], co], int_f, span)?;
    let (_, ro) = b.emit_apply(r_o, ApplyTarget::Direct(fe), &[so], &[bool_f], span)?;
    b.set_region_results(r_o, &[ro[0]])?;
    b.set_entry(fe);

    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn alpha_hash_invariant_for_mutual_recursion() -> TestRes {
    let mut interner = Interner::new();
    let mr1 = build_mutual_scc(&mut interner, false)?;
    let mr2 = build_mutual_scc(&mut interner, true)?;
    assert_eq!(
        alpha_hash_module(&mr1, &interner)?,
        alpha_hash_module(&mr2, &interner)?
    );
    Ok(())
}

fn build_effect_pair(
    interner: &mut Interner,
    swap_ports: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let p_a = interner.intern("port_a");
    let p_b = interner.intern("port_b");
    let f_name = interner.intern("eff");
    let span = Span::synthetic();

    let mut b = ModuleBuilder::new();
    let (fid, r0, params) = b.begin_function(
        f_name,
        &[
            ParamSpec::typed(None, ZirType::State(p_a)),
            ParamSpec::typed(None, ZirType::State(p_b)),
        ],
        true,
        span,
    )?;
    b.set_entry(fid);
    let fa = [
        EdgeFact::typed(ZirType::Str),
        EdgeFact::typed(ZirType::State(p_a)),
    ];
    let fb = [
        EdgeFact::typed(ZirType::Str),
        EdgeFact::typed(ZirType::State(p_b)),
    ];
    let (s1, s2) = if swap_ports {
        let (_, o2) = b.emit_port_call(r0, p_b, PortOp::Read, &[params[1]], &fb, span)?;
        let (_, o1) = b.emit_port_call(r0, p_a, PortOp::Read, &[params[0]], &fa, span)?;
        (o1[1], o2[1])
    } else {
        let (_, o1) = b.emit_port_call(r0, p_a, PortOp::Read, &[params[0]], &fa, span)?;
        let (_, o2) = b.emit_port_call(r0, p_b, PortOp::Read, &[params[1]], &fb, span)?;
        (o1[1], o2[1])
    };
    b.set_region_results(r0, &[s1, s2])?;
    Ok(b.finish())
}

fn single_const_module(
    interner: &mut Interner,
    c: ConstVal,
    fact: EdgeFact,
) -> Result<ZirModule, Box<dyn Error>> {
    let f_name = interner.intern("c");
    let span = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, r0, _) = b.begin_function(f_name, &[], true, span)?;
    b.set_entry(fid);
    let (_, v) = b.emit_const(r0, c, fact, span)?;
    b.set_region_results(r0, &[v])?;
    Ok(b.finish())
}

#[test]
fn alpha_hash_distinguishes_effects_facts_signs_and_memoizes_deep_dag() -> TestRes {
    let mut interner = Interner::new();
    let e1 = build_effect_pair(&mut interner, false)?;
    let e2 = build_effect_pair(&mut interner, true)?;
    assert_ne!(
        alpha_hash_module(&e1, &interner)?,
        alpha_hash_module(&e2, &interner)?
    );

    let m_pos0 = single_const_module(
        &mut interner,
        ConstVal::F64(CanonF64::new(0.0)),
        EdgeFact::typed(ZirType::F64),
    )?;
    let m_neg0 = single_const_module(
        &mut interner,
        ConstVal::F64(CanonF64::new(-0.0)),
        EdgeFact::typed(ZirType::F64),
    )?;
    let m_f32 = single_const_module(
        &mut interner,
        ConstVal::F32(CanonF32::new(0.0)),
        EdgeFact::typed(ZirType::F32),
    )?;
    let m_alias = single_const_module(
        &mut interner,
        ConstVal::F64(CanonF64::new(0.0)),
        EdgeFact::typed(ZirType::F64)
            .with_alias(AliasClass::Region(RegionId(0)))
            .with_purity(Purity::ReadOnly)
            .with_cost(CostHint::Linear),
    )?;
    let h_pos0 = alpha_hash_module(&m_pos0, &interner)?;
    assert_ne!(h_pos0, alpha_hash_module(&m_neg0, &interner)?);
    assert_ne!(h_pos0, alpha_hash_module(&m_f32, &interner)?);
    assert_ne!(h_pos0, alpha_hash_module(&m_alias, &interner)?);

    // Deep shared diamond DAG (2^2000 paths!) hashes in O(V + E).
    let f_name = interner.intern("diamond");
    let span = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) =
        b.begin_function(f_name, &[ParamSpec::typed(None, ZirType::Int)], true, span)?;
    b.set_entry(fid);
    let mut cur = p0[0];
    for _ in 0..2_000 {
        let (_, next) = b.emit_prim(
            r0,
            PrimOp::Add,
            &[cur, cur],
            EdgeFact::typed(ZirType::Int),
            span,
        )?;
        cur = next;
    }
    b.set_region_results(r0, &[cur])?;
    let diamond = b.finish();
    validate_module(&diamond)?;
    assert_eq!(
        alpha_hash_module(&diamond, &interner)?,
        alpha_hash_module(&diamond, &interner)?
    );

    let _ = alpha_hash_module(&ZirModule::new(), &interner)?;
    assert!(matches!(
        alpha_hash_func(&ZirModule::new(), FuncId(0), &interner),
        Err(ZirError::FuncOutOfBounds { .. })
    ));
    assert!(matches!(
        alpha_hash_region(&ZirModule::new(), RegionId(0), &interner),
        Err(ZirError::RegionOutOfBounds { .. })
    ));
    Ok(())
}
