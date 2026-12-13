//! Unit tests sealing `>= 95.0%` R/F/L coverage on `bounds_prop_ext.rs`.

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Expr};
use zed_zir::{DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, ZirType};

use super::{
    MAX_RUNTIME_COLL_LEN, is_runtime_coll_len_op, step_var_const_offset, tighten_prim_int_fact,
    tighten_runtime_len_bounds,
};
use crate::coll_ops::CollectionOp;
use crate::env::TypedUnit;

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn bounds_prop_ext_covers_len_ops_step_offsets_and_prim_tightening() {
    for op in [
        CollectionOp::ArrayLen,
        CollectionOp::BytesLen,
        CollectionOp::StrLen,
        CollectionOp::StrByteLen,
        CollectionOp::SetLen,
        CollectionOp::MapLen,
        CollectionOp::IntervalSetLen,
    ] {
        assert!(is_runtime_coll_len_op(op));
    }
    assert!(!is_runtime_coll_len_op(CollectionOp::ArrayGet));

    let mut it = Interner::new();
    let mut ast = AstArena::default();
    let sv = it.intern("i");
    let other = it.intern("j");
    let e_sv = ast.alloc_expr(Expr::Name(sv), sp());
    let e_other = ast.alloc_expr(Expr::Name(other), sp());
    let e_k = ast.alloc_expr(Expr::Int(it.intern("3")), sp());
    let e_add = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_sv,
            rhs: e_k,
        },
        sp(),
    );
    let e_sub = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Sub,
            lhs: e_sv,
            rhs: e_k,
        },
        sp(),
    );
    let e_comm = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_k,
            rhs: e_sv,
        },
        sp(),
    );
    let e_bad = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Sub,
            lhs: e_k,
            rhs: e_sv,
        },
        sp(),
    );
    let e_nonconst = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_sv,
            rhs: e_other,
        },
        sp(),
    );
    assert_eq!(step_var_const_offset(&ast, &it, e_sv, sv), Some(0));
    assert_eq!(step_var_const_offset(&ast, &it, e_add, sv), Some(3));
    assert_eq!(step_var_const_offset(&ast, &it, e_sub, sv), Some(-3));
    assert_eq!(step_var_const_offset(&ast, &it, e_comm, sv), Some(3));
    assert_eq!(step_var_const_offset(&ast, &it, e_bad, sv), None);
    assert_eq!(step_var_const_offset(&ast, &it, e_nonconst, sv), None);
    assert_eq!(step_var_const_offset(&ast, &it, e_other, sv), None);

    let (_, _, mut typed) =
        crate::check_module_source(zed_span::FileId(0), "main() -> int = 0;", &mut it);
    typed.coll_ops.insert(e_sv, CollectionOp::ArrayLen);
    assert_eq!(
        tighten_runtime_len_bounds(&typed, e_sv, None),
        Some((Some(Int::zero()), Some(Int::from(MAX_RUNTIME_COLL_LEN))))
    );
    assert_eq!(
        tighten_runtime_len_bounds(&typed, e_sv, Some((None, None))),
        Some((Some(Int::zero()), Some(Int::from(MAX_RUNTIME_COLL_LEN))))
    );
    assert_eq!(tighten_runtime_len_bounds(&typed, e_other, None), None);

    // tighten_prim_int_fact: ArrayLen, Add (interval + finite_set), Sub, existing bounds, non-int, already closed
    let mut b = ModuleBuilder::new();
    let f_iv = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(10)),
    ));
    let f_fs = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: None,
        congruence: None,
        finite_set: Some(vec![Int::from(1), Int::from(5)]),
        is_bottom: false,
    });
    let f_half = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::at_least(Int::from(0)),
    ));
    let f_unb = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let (_, rid, ps) = b
        .begin_function(
            it.intern("f"),
            &[
                ParamSpec {
                    name: Some(sv),
                    fact: f_iv.clone(),
                },
                ParamSpec {
                    name: Some(other),
                    fact: f_fs,
                },
                ParamSpec {
                    name: None,
                    fact: f_unb.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: f_bool.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: f_half,
                },
            ],
            true,
            sp(),
        )
        .expect("fn");
    b.set_region_results(rid, &[ps[0]]).expect("res");
    let m = b.finish();

    assert_eq!(
        tighten_prim_int_fact(&m, PrimOp::Add, &[ps[0], ps[1]], f_bool.clone()),
        f_bool
    );
    assert_eq!(
        tighten_prim_int_fact(&m, PrimOp::Add, &[ps[0], ps[1]], f_iv.clone()),
        f_iv
    );
    let len_f = tighten_prim_int_fact(&m, PrimOp::ArrayLen, &[ps[0]], f_unb.clone());
    assert!(len_f.domain.is_some());
    let add_f = tighten_prim_int_fact(&m, PrimOp::Add, &[ps[0], ps[1]], f_unb.clone());
    assert_eq!(
        add_f.domain.and_then(|d| d.interval),
        Some(IntInterval::closed(Int::from(1), Int::from(15)))
    );
    let sub_base = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::at_least(Int::from(0)),
    ));
    let sub_f = tighten_prim_int_fact(&m, PrimOp::Sub, &[ps[0], ps[1]], sub_base);
    assert_eq!(
        sub_f.domain.and_then(|d| d.interval),
        Some(IntInterval::closed(Int::from(0), Int::from(9)))
    );
    let hi_base = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::at_most(Int::from(5)),
    ));
    let hi_f = tighten_prim_int_fact(&m, PrimOp::Add, &[ps[0], ps[1]], hi_base);
    assert_eq!(
        hi_f.domain.and_then(|d| d.interval),
        Some(IntInterval::closed(Int::from(1), Int::from(5)))
    );
    // Impossible intersection (lo > hi) leaves fact untouched
    let bad_base = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::at_least(Int::from(100)),
    ));
    assert_eq!(
        tighten_prim_int_fact(&m, PrimOp::Sub, &[ps[0], ps[1]], bad_base.clone()),
        bad_base
    );
    assert_eq!(
        tighten_prim_int_fact(&m, PrimOp::Add, &[ps[0], ps[2]], f_unb.clone()),
        f_unb
    );
    assert_eq!(
        tighten_prim_int_fact(&m, PrimOp::Sub, &[ps[0], ps[3]], f_unb.clone()),
        f_unb
    );
    assert_eq!(
        tighten_prim_int_fact(&m, PrimOp::Add, &[ps[0], ps[4]], f_unb.clone()),
        f_unb
    );
    assert_eq!(
        tighten_prim_int_fact(&m, PrimOp::Mul, &[ps[0], ps[1]], f_unb.clone()),
        f_unb
    );
}
