//! Core IR layout, handle, edge-fact, pretty-printer, and legacy `ZirGraph` tests.

use std::error::Error;
use std::mem::size_of;

use zed_ds::Id;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    AliasClass, Congruence, ConstId, ConstVal, CostHint, DomainSummary, EdgeFact, FactAddress,
    FuncId, IdSpan, IntInterval, ModuleBuilder, Node, NodeId, OwnershipMode, ParamSpec, PrimArity,
    PrimOp, Purity, RegionId, ValueId, ZirError, ZirGraph, ZirModule, ZirNode, ZirOp, ZirRegion,
    ZirType, alpha_hash_module, format_module, format_summary, parse_module, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn compact_handle_and_node_memory_layout() {
    assert_eq!(size_of::<RegionId>(), 4);
    assert_eq!(size_of::<NodeId>(), 4);
    assert_eq!(size_of::<ValueId>(), 4);
    assert_eq!(size_of::<FuncId>(), 4);
    assert_eq!(size_of::<ConstId>(), 4);
    assert!(
        size_of::<Node>() <= 48,
        "RVSDG Node must stay compact (got {} bytes)",
        size_of::<Node>()
    );

    assert_eq!(RegionId::from_u32(3).to_u32(), 3);
    assert_eq!(NodeId::from_u32(4).to_u32(), 4);
    assert_eq!(ValueId::from_u32(5).to_u32(), 5);
    assert_eq!(FuncId::from_u32(6).to_u32(), 6);
    assert_eq!(ConstId::from_u32(7).to_u32(), 7);
    assert_eq!(format!("{}", RegionId(1)), "r1");
    assert_eq!(format!("{}", NodeId(2)), "n2");
    assert_eq!(format!("{}", ValueId(3)), "v3");
    assert_eq!(format!("{}", FuncId(4)), "f4");
    assert_eq!(format!("{}", ConstId(5)), "c5");

    let empty = IdSpan::EMPTY;
    assert!(empty.is_empty());
    assert_eq!(empty.len(), 0);
    assert_eq!(empty.checked_range(0), Some(0..0));
    assert_eq!(IdSpan::new(u32::MAX, 2).checked_range(10), None);
    assert_eq!(IdSpan::new(5, 6).checked_range(10), None);
    assert_eq!(IdSpan::new(4, 6).checked_range(10), Some(4..10));
}

#[test]
fn edge_facts_domains_and_prim_arity_helpers() -> TestRes {
    let iv_closed = IntInterval::closed(Int::from(0), Int::from(10));
    assert!(!iv_closed.is_inverted());
    assert!(IntInterval::closed(Int::from(10), Int::from(0)).is_inverted());
    assert!(!IntInterval::at_least(Int::from(5)).is_inverted());
    assert!(!IntInterval::at_most(Int::from(5)).is_inverted());

    assert_eq!(Congruence::new(Int::from(1), Int::from(-3)), None);
    let c_const = Congruence::new(Int::from(7), Int::from(0)).ok_or("const cong")?;
    assert!(c_const.is_valid());
    let c_mod = Congruence::new(Int::from(-1), Int::from(4)).ok_or("mod cong")?;
    assert_eq!(c_mod.rem, Int::from(3));
    assert!(c_mod.is_valid());

    assert!(
        !Congruence {
            rem: Int::from(5),
            modulus: Int::from(4),
        }
        .is_valid()
    );
    assert!(
        !Congruence {
            rem: Int::from(0),
            modulus: Int::from(-1),
        }
        .is_valid()
    );

    let dom = DomainSummary::from_interval(iv_closed);
    assert!(!dom.is_bottom);
    assert!(DomainSummary::bottom().is_bottom);

    let d = Hasher::hash_str(Domain::Cert, "proof");
    let fact = EdgeFact::typed(ZirType::Int)
        .with_domain(dom)
        .with_alias(AliasClass::Unique)
        .with_purity(Purity::ReadOnly)
        .with_cost(CostHint::Constant(3))
        .with_fact_addr(FactAddress(d));
    assert_eq!(fact.ty, ZirType::Int);
    assert_eq!(fact.alias, AliasClass::Unique);
    assert_eq!(fact.purity, Purity::ReadOnly);
    assert_eq!(fact.cost, CostHint::Constant(3));
    assert_eq!(fact.fact_addr, Some(FactAddress(d)));
    assert_eq!(EdgeFact::unknown().ty, ZirType::Unknown);

    assert_eq!(PrimOp::Add.arity(), PrimArity::Exact(2));
    assert_eq!(PrimOp::Neg.arity(), PrimArity::Exact(1));
    assert_eq!(PrimOp::ArraySlice.arity(), PrimArity::Exact(3));
    assert_eq!(PrimOp::TupleMake.arity(), PrimArity::AtLeast(0));
    assert_eq!(PrimArity::Exact(2).expected_count(), 2);
    assert_eq!(PrimArity::AtLeast(1).expected_count(), 1);
    assert!(PrimArity::AtLeast(1).matches(3));
    assert!(!PrimArity::AtLeast(1).matches(0));
    Ok(())
}

#[test]
fn builder_accessors_pretty_and_summary() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let f_helper = interner.intern("helper");
    let p_x = interner.intern("x");
    let span = Span::new(FileId(0), BytePos(4), BytePos(18));

    let mut b = ModuleBuilder::new();
    let (fid0, r0, params0) = b.begin_function(
        f_main,
        &[ParamSpec::named(p_x, EdgeFact::typed(ZirType::Int))],
        true,
        span,
    )?;
    b.set_entry(fid0);
    let (n_c, v_c) = b.emit_const(
        r0,
        ConstVal::Int(Int::from(7)),
        EdgeFact::typed(ZirType::Int),
        span,
    )?;
    let (n_add, v_add) = b.emit_prim(
        r0,
        PrimOp::Add,
        &[params0[0], v_c],
        EdgeFact::typed(ZirType::Int),
        span,
    )?;
    b.set_fact(
        v_add,
        EdgeFact::typed(ZirType::Int).with_cost(CostHint::Constant(1)),
    )?;
    b.set_region_results(r0, &[v_add])?;

    let (_, r1, _) = b.begin_function(
        f_helper,
        &[ParamSpec::typed(None, ZirType::Unit)],
        false,
        Span::synthetic(),
    )?;
    let (_, v_u) = b.emit_const(
        r1,
        ConstVal::Unit,
        EdgeFact::typed(ZirType::Unit),
        Span::synthetic(),
    )?;
    b.set_region_results(r1, &[v_u])?;

    assert!(b.set_region_results(RegionId(99), &[]).is_err());
    assert!(b.set_fact(ValueId(999), EdgeFact::unknown()).is_err());
    assert!(
        b.emit_const(RegionId(99), ConstVal::Unit, EdgeFact::unknown(), span)
            .is_err()
    );

    let mut module = b.finish();
    assert_eq!(validate_module(&module), Ok(()));
    assert_eq!(module.node_span(n_c), Some(span));
    assert_eq!(module.node_inputs(n_add), Some(&[params0[0], v_c][..]));
    assert_eq!(module.node_outputs(n_add), Some(&[v_add][..]));
    assert_eq!(
        module.const_val(ConstId(0)),
        Some(&ConstVal::Int(Int::from(7)))
    );
    assert!(module.edge_fact_mut(v_add).is_some());
    assert_eq!(module.edge_fact(ValueId(999)), None);
    assert_eq!(ZirModule::default().regions.len(), 0);

    let text = format_module(&module, &interner)?;
    let parsed = parse_module(&text, &mut interner)?;
    assert_eq!(parsed, module);

    let summary = format_summary(&module, &interner)?;
    assert!(summary.contains("zir-module digest="));
    assert!(summary.contains("export `main`"));
    assert!(summary.contains("[entry]"));
    assert!(summary.contains("local `helper`"));
    assert_eq!(
        alpha_hash_module(&module, &interner)?,
        alpha_hash_module(&parsed, &interner)?
    );
    Ok(())
}

#[test]
fn legacy_zir_graph_validates_hashes_plans_and_lifts_to_module() -> TestRes {
    assert_eq!(ZirGraph::default().validate(), Err(ZirError::EmptyGraph));

    let bad_arity = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![ZirNode {
                op: ZirOp::AddI64,
                inputs: vec![],
            }],
            result: None,
        }],
    };
    assert!(matches!(
        bad_arity.validate(),
        Err(ZirError::ArityMismatch {
            expected: 2,
            got: 0,
            ..
        })
    ));

    let bad_result = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![ZirNode {
                op: ZirOp::ConstBool(true),
                inputs: vec![],
            }],
            result: Some(NodeId(5)),
        }],
    };
    assert!(matches!(
        bad_result.validate(),
        Err(ZirError::InvalidResult { .. })
    ));

    let bad_order = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![ZirNode {
                op: ZirOp::AddI64,
                inputs: vec![NodeId(0), NodeId(0)],
            }],
            result: Some(NodeId(0)),
        }],
    };
    assert!(matches!(
        bad_order.validate(),
        Err(ZirError::NonTopologicalInput { .. })
    ));

    let rich = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![
                ZirNode {
                    op: ZirOp::ConstBool(true),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::ConstI64(10),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::ConstI64(3),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::AddI64,
                    inputs: vec![NodeId(1), NodeId(2)],
                },
                ZirNode {
                    op: ZirOp::SubI64,
                    inputs: vec![NodeId(1), NodeId(2)],
                },
                ZirNode {
                    op: ZirOp::MulI64,
                    inputs: vec![NodeId(3), NodeId(4)],
                },
                ZirNode {
                    op: ZirOp::Select,
                    inputs: vec![NodeId(0), NodeId(4), NodeId(5)],
                },
                ZirNode {
                    op: ZirOp::MakeTuple,
                    inputs: vec![NodeId(6), NodeId(1)],
                },
            ],
            result: Some(NodeId(7)),
        }],
    };
    assert_eq!(rich.validate(), Ok(()));
    assert_eq!(rich.content_address(), rich.content_address());
    assert_ne!(rich.content_address(), Digest::ZERO);

    let plan = rich.plan_memory();
    assert_eq!(plan.input_modes[0][3][0], OwnershipMode::Borrowed);
    assert_eq!(plan.input_modes[0][7][1], OwnershipMode::Owned);

    let mut interner = Interner::new();
    let lifted = rich.to_module(&mut interner)?;
    validate_module(&lifted)?;
    let _ = alpha_hash_module(&lifted, &interner)?;
    Ok(())
}
