//! Unit tests for [`super`] port sync op-code predicates and atom-bubble guard detection.

use super::*;
use crate::builder::{ModuleBuilder, ParamSpec};
use crate::{EdgeFact, RegionKind, ZirType};
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;

#[test]
fn sync_op_predicates_and_atom_bubble_guarded_val_paths() -> Result<(), Box<dyn std::error::Error>>
{
    assert!(is_store_txn_consumer(OP_STORE_COMMIT));
    assert!(is_store_txn_consumer(OP_STORE_ROLLBACK));
    assert!(!is_store_txn_consumer(OP_STORE_GET));
    assert!(is_store_txn_borrower(OP_STORE_GET));
    assert!(is_store_txn_borrower(OP_STORE_PUT));
    assert!(is_store_txn_borrower(OP_STORE_DELETE));
    assert!(!is_store_txn_borrower(OP_STORE_COMMIT));

    let mut b = ModuleBuilder::new();
    let (root, params) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    let p0 = params[0];
    let (_, c_ok) = b.emit_const(
        root,
        ConstVal::Int(Int::from(OP_FS_READ as i64)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, c_neg) = b.emit_const(
        root,
        ConstVal::Int(Int::from(-1i64)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, c_bool) = b.emit_const(
        root,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    let (_, is_a) = b.emit_prim(
        root,
        PrimOp::AtomIs(SymId(1)),
        &[p0],
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    let (_, is_any) = b.emit_prim(
        root,
        PrimOp::IsAnyAtom,
        &[p0],
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    let (_, or_v) = b.emit_prim(
        root,
        PrimOp::Or,
        &[is_a, is_any],
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    let (_, and_v) = b.emit_prim(
        root,
        PrimOp::And,
        &[is_a, is_any],
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    let (_, not_v) = b.emit_prim(
        root,
        PrimOp::Not,
        &[and_v],
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    let mut deep_not = or_v;
    for _ in 0..70 {
        let (_, next) = b.emit_prim(
            root,
            PrimOp::Not,
            &[deep_not],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?;
        deep_not = next;
    }
    let (_, wrong_a) = b.emit_prim(
        root,
        PrimOp::AtomIs(SymId(1)),
        &[c_ok],
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;

    let (ok_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ok_br, &[c_ok])?;
    let (err_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(err_br, &[p0])?;
    let (empty_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (nonempty_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ne_c) = b.emit_const(
        nonempty_br,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    b.set_region_results(nonempty_br, &[ne_c])?;

    let (g_good, _) = b.emit_gamma(
        root,
        or_v,
        &[],
        &[ok_br, err_br],
        &[EdgeFact::unknown()],
        Span::synthetic(),
    )?;
    let (g_neg, _) = b.emit_gamma(
        root,
        not_v,
        &[],
        &[ok_br, err_br],
        &[EdgeFact::unknown()],
        Span::synthetic(),
    )?;
    let (g_deep, _) = b.emit_gamma(
        root,
        deep_not,
        &[],
        &[ok_br, err_br],
        &[EdgeFact::unknown()],
        Span::synthetic(),
    )?;
    let (g_wrong, _) = b.emit_gamma(
        root,
        wrong_a,
        &[],
        &[ok_br, err_br],
        &[EdgeFact::unknown()],
        Span::synthetic(),
    )?;
    let (g_non_atom, _) = b.emit_gamma(
        root,
        c_bool,
        &[],
        &[ok_br, err_br],
        &[EdgeFact::unknown()],
        Span::synthetic(),
    )?;
    let (g_param, _) = b.emit_gamma(
        root,
        p0,
        &[],
        &[ok_br, err_br],
        &[EdgeFact::unknown()],
        Span::synthetic(),
    )?;
    let m = b.finish();

    assert_eq!(port_sync_op_code(&m, &[p0, c_ok]), Some(OP_FS_READ));
    assert_eq!(port_sync_op_code(&m, &[p0]), None);
    assert_eq!(port_sync_op_code(&m, &[p0, p0]), None);
    assert_eq!(port_sync_op_code(&m, &[p0, is_a]), None);
    assert_eq!(port_sync_op_code(&m, &[p0, c_bool]), None);
    assert_eq!(port_sync_op_code(&m, &[p0, c_neg]), None);
    assert_eq!(
        atom_bubble_guarded_val(&m, g_good, &[ok_br, err_br]),
        Some(p0)
    );
    assert_eq!(atom_bubble_guarded_val(&m, g_neg, &[ok_br, err_br]), None);
    assert_eq!(atom_bubble_guarded_val(&m, g_deep, &[ok_br, err_br]), None);
    assert_eq!(atom_bubble_guarded_val(&m, g_good, &[ok_br]), None);
    assert_eq!(
        atom_bubble_guarded_val(&m, g_good, &[ok_br, empty_br]),
        None
    );
    assert_eq!(
        atom_bubble_guarded_val(&m, g_good, &[ok_br, nonempty_br]),
        None
    );
    assert_eq!(atom_bubble_guarded_val(&m, g_wrong, &[ok_br, err_br]), None);
    assert_eq!(
        atom_bubble_guarded_val(&m, g_non_atom, &[ok_br, err_br]),
        None
    );
    assert_eq!(atom_bubble_guarded_val(&m, g_param, &[ok_br, err_br]), None);
    Ok(())
}
