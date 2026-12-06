//! Standard algebraic theory builders (`Semigroup`, `Monoid`, `Group`,
//! `NonCommRing`, `CommRing`, `Field`, `OrderedSet`) constructed purely through
//! the generic [`TheoryDecl`] API (`design/04-01 §8.1`, zero hardcoded
//! predicates inside the checker per `design/04-06 §4.3(4)`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::TypeId;

use super::expr::TheoryExpr;
use super::model::{
    ArrowRequirement, TheoryDecl, TheoryId, TheoryImport, TheoryLaw, TheoryLawKind, TheoryOpSpec,
};

fn simple_op(
    name: SymId,
    arity: u16,
    carrier_ty: TypeId,
    ret_type: TypeId,
    span: Span,
) -> TheoryOpSpec {
    TheoryOpSpec {
        name,
        arity,
        arrows: vec![ArrowRequirement {
            param_types: vec![carrier_ty; usize::from(arity)],
            guard: None,
            ret_type,
            is_failure_arrow: false,
        }],
        referenced_ops: Vec::new(),
        span,
    }
}

fn bin(op: SymId, lhs: TheoryExpr, rhs: TheoryExpr) -> TheoryExpr {
    TheoryExpr::call(op, vec![lhs, rhs])
}

fn assoc_law(law_name: SymId, op: SymId, interner: &mut Interner, span: Span) -> TheoryLaw {
    let (a, b, c) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("c"),
    );
    let (va, vb, vc) = (TheoryExpr::var(a), TheoryExpr::var(b), TheoryExpr::var(c));
    let lhs = bin(op, bin(op, va.clone(), vb.clone()), vc.clone());
    let rhs = bin(op, va, bin(op, vb, vc));
    TheoryLaw {
        name: law_name,
        kind: TheoryLawKind::Associative(op),
        binders: vec![a, b, c],
        premises: Vec::new(),
        conclusion: TheoryExpr::eq(lhs, rhs),
        span,
    }
}

fn comm_law(law_name: SymId, op: SymId, interner: &mut Interner, span: Span) -> TheoryLaw {
    let (a, b) = (interner.intern("a"), interner.intern("b"));
    let (va, vb) = (TheoryExpr::var(a), TheoryExpr::var(b));
    TheoryLaw {
        name: law_name,
        kind: TheoryLawKind::Commutative(op),
        binders: vec![a, b],
        premises: Vec::new(),
        conclusion: TheoryExpr::eq(bin(op, va.clone(), vb.clone()), bin(op, vb, va)),
        span,
    }
}

fn id_law(
    law_name: SymId,
    op: SymId,
    id: SymId,
    left: bool,
    interner: &mut Interner,
    span: Span,
) -> TheoryLaw {
    let a = interner.intern("a");
    let id_c = TheoryExpr::call(id, Vec::new());
    let args = if left {
        vec![id_c, TheoryExpr::var(a)]
    } else {
        vec![TheoryExpr::var(a), id_c]
    };
    TheoryLaw {
        name: law_name,
        kind: TheoryLawKind::Identity { op, identity: id },
        binders: vec![a],
        premises: Vec::new(),
        conclusion: TheoryExpr::eq(TheoryExpr::call(op, args), TheoryExpr::var(a)),
        span,
    }
}

fn left_inv_law(
    law_name: SymId,
    op: SymId,
    inv: SymId,
    id: SymId,
    interner: &mut Interner,
    span: Span,
) -> TheoryLaw {
    let a = interner.intern("a");
    let lhs = TheoryExpr::call(
        op,
        vec![
            TheoryExpr::call(inv, vec![TheoryExpr::var(a)]),
            TheoryExpr::var(a),
        ],
    );
    TheoryLaw {
        name: law_name,
        kind: TheoryLawKind::Inverse {
            op,
            inv,
            identity: id,
        },
        binders: vec![a],
        premises: Vec::new(),
        conclusion: TheoryExpr::eq(lhs, TheoryExpr::call(id, Vec::new())),
        span,
    }
}

fn distrib_law(
    law_name: SymId,
    outer: SymId,
    inner: SymId,
    left: bool,
    interner: &mut Interner,
    span: Span,
) -> TheoryLaw {
    let (a, b, c) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("c"),
    );
    let (va, vb, vc) = (TheoryExpr::var(a), TheoryExpr::var(b), TheoryExpr::var(c));
    let (lhs, rhs) = if left {
        (
            bin(outer, va.clone(), bin(inner, vb.clone(), vc.clone())),
            bin(inner, bin(outer, va.clone(), vb), bin(outer, va, vc)),
        )
    } else {
        (
            bin(outer, bin(inner, va.clone(), vb.clone()), vc.clone()),
            bin(inner, bin(outer, va, vc.clone()), bin(outer, vb, vc)),
        )
    };
    TheoryLaw {
        name: law_name,
        kind: TheoryLawKind::Distributive { outer, inner },
        binders: vec![a, b, c],
        premises: Vec::new(),
        conclusion: TheoryExpr::eq(lhs, rhs),
        span,
    }
}

/// Builds a `Semigroup(T)` theory with `combine` and associativity.
#[must_use]
pub fn semigroup_theory(carrier_ty: TypeId, interner: &mut Interner, span: Span) -> TheoryDecl {
    let name = interner.intern("Semigroup");
    let t = interner.intern("T");
    let op = interner.intern("combine");
    let law_name = interner.intern("combine_assoc");
    TheoryDecl {
        name,
        type_params: vec![t],
        imports: Vec::new(),
        ops: vec![simple_op(op, 2, carrier_ty, carrier_ty, span)],
        erased_predicates: Vec::new(),
        laws: vec![assoc_law(law_name, op, interner, span)],
        span,
    }
}

/// Builds a `Monoid(T)` theory importing `semigroup` with `empty` and identity laws.
#[must_use]
pub fn monoid_theory(
    semigroup: TheoryId,
    carrier_ty: TypeId,
    interner: &mut Interner,
    span: Span,
) -> TheoryDecl {
    let name = interner.intern("Monoid");
    let t = interner.intern("T");
    let op = interner.intern("combine");
    let id = interner.intern("empty");
    let l_id = interner.intern("left_identity");
    let r_id = interner.intern("right_identity");
    TheoryDecl {
        name,
        type_params: vec![t],
        imports: vec![TheoryImport::plain(semigroup, span)],
        ops: vec![simple_op(id, 0, carrier_ty, carrier_ty, span)],
        erased_predicates: Vec::new(),
        laws: vec![
            id_law(l_id, op, id, true, interner, span),
            id_law(r_id, op, id, false, interner, span),
        ],
        span,
    }
}

/// Builds a `Group(T)` theory importing `monoid` with `invert` and inverse laws.
#[must_use]
pub fn group_theory(
    monoid: TheoryId,
    carrier_ty: TypeId,
    interner: &mut Interner,
    span: Span,
) -> TheoryDecl {
    let name = interner.intern("Group");
    let t = interner.intern("T");
    let op = interner.intern("combine");
    let id = interner.intern("empty");
    let inv = interner.intern("invert");
    let l_inv = interner.intern("left_inverse");
    TheoryDecl {
        name,
        type_params: vec![t],
        imports: vec![TheoryImport::plain(monoid, span)],
        ops: vec![simple_op(inv, 1, carrier_ty, carrier_ty, span)],
        erased_predicates: Vec::new(),
        laws: vec![left_inv_law(l_inv, op, inv, id, interner, span)],
        span,
    }
}

/// Builds a `NonCommRing(T)` theory with full standard ring axioms (abelian `add`
/// with `zero`/`neg`, monoid `mul` with `one`, and left/right distributivity).
#[must_use]
pub fn non_comm_ring_theory(carrier_ty: TypeId, interner: &mut Interner, span: Span) -> TheoryDecl {
    let name = interner.intern("NonCommRing");
    let t = interner.intern("T");
    let (add, neg, mul, zero, one) = (
        interner.intern("add"),
        interner.intern("neg"),
        interner.intern("mul"),
        interner.intern("zero"),
        interner.intern("one"),
    );
    let laws = vec![
        assoc_law(interner.intern("add_assoc"), add, interner, span),
        comm_law(interner.intern("add_comm"), add, interner, span),
        id_law(interner.intern("add_zero"), add, zero, true, interner, span),
        id_law(
            interner.intern("add_zero_right"),
            add,
            zero,
            false,
            interner,
            span,
        ),
        left_inv_law(interner.intern("add_inv"), add, neg, zero, interner, span),
        assoc_law(interner.intern("mul_assoc"), mul, interner, span),
        id_law(interner.intern("mul_one"), mul, one, true, interner, span),
        id_law(
            interner.intern("mul_one_right"),
            mul,
            one,
            false,
            interner,
            span,
        ),
        distrib_law(
            interner.intern("distrib_left"),
            mul,
            add,
            true,
            interner,
            span,
        ),
        distrib_law(
            interner.intern("distrib_right"),
            mul,
            add,
            false,
            interner,
            span,
        ),
    ];
    TheoryDecl {
        name,
        type_params: vec![t],
        imports: Vec::new(),
        ops: vec![
            simple_op(zero, 0, carrier_ty, carrier_ty, span),
            simple_op(one, 0, carrier_ty, carrier_ty, span),
            simple_op(add, 2, carrier_ty, carrier_ty, span),
            simple_op(neg, 1, carrier_ty, carrier_ty, span),
            simple_op(mul, 2, carrier_ty, carrier_ty, span),
        ],
        erased_predicates: Vec::new(),
        laws,
        span,
    }
}

/// Builds a `CommRing(T)` theory importing `non_comm_ring` and adding `mul_comm`.
#[must_use]
pub fn comm_ring_theory(
    non_comm_ring: TheoryId,
    interner: &mut Interner,
    span: Span,
) -> TheoryDecl {
    let name = interner.intern("CommRing");
    let t = interner.intern("T");
    let mul = interner.intern("mul");
    let l_mul_c = interner.intern("mul_comm");
    TheoryDecl {
        name,
        type_params: vec![t],
        imports: vec![TheoryImport::plain(non_comm_ring, span)],
        ops: Vec::new(),
        erased_predicates: Vec::new(),
        laws: vec![comm_law(l_mul_c, mul, interner, span)],
        span,
    }
}

/// Builds a `Field(T)` theory importing `comm_ring` and adding partial
/// `inv : ((a: T where a != zero) -> T) & ((a: T where a == zero) -> #divByZero)`.
#[must_use]
pub fn field_theory(
    comm_ring: TheoryId,
    carrier_ty: TypeId,
    div_by_zero_ty: TypeId,
    interner: &mut Interner,
    span: Span,
) -> TheoryDecl {
    let name = interner.intern("Field");
    let t = interner.intern("T");
    let (zero, one, mul, inv, a) = (
        interner.intern("zero"),
        interner.intern("one"),
        interner.intern("mul"),
        interner.intern("inv"),
        interner.intern("a"),
    );
    let zero_call = TheoryExpr::call(zero, Vec::new());
    let nz_guard = TheoryExpr::ne(TheoryExpr::var(a), zero_call.clone());
    let z_guard = TheoryExpr::eq(TheoryExpr::var(a), zero_call);
    let inv_op = field_inv_op(
        inv,
        zero,
        carrier_ty,
        div_by_zero_ty,
        nz_guard.clone(),
        z_guard,
        span,
    );
    let inv_law = TheoryLaw {
        name: interner.intern("mul_inv"),
        kind: TheoryLawKind::Inverse {
            op: mul,
            inv,
            identity: one,
        },
        binders: vec![a],
        premises: vec![nz_guard],
        conclusion: TheoryExpr::eq(
            TheoryExpr::call(
                mul,
                vec![
                    TheoryExpr::var(a),
                    TheoryExpr::call(inv, vec![TheoryExpr::var(a)]),
                ],
            ),
            TheoryExpr::call(one, Vec::new()),
        ),
        span,
    };
    let non_triv = TheoryLaw {
        name: interner.intern("non_trivial"),
        kind: TheoryLawKind::Custom,
        binders: Vec::new(),
        premises: Vec::new(),
        conclusion: TheoryExpr::ne(
            TheoryExpr::call(one, Vec::new()),
            TheoryExpr::call(zero, Vec::new()),
        ),
        span,
    };
    TheoryDecl {
        name,
        type_params: vec![t],
        imports: vec![TheoryImport::plain(comm_ring, span)],
        ops: vec![inv_op],
        erased_predicates: Vec::new(),
        laws: vec![inv_law, non_triv],
        span,
    }
}

fn field_inv_op(
    inv: SymId,
    zero: SymId,
    carrier_ty: TypeId,
    div_by_zero_ty: TypeId,
    nz_guard: TheoryExpr,
    z_guard: TheoryExpr,
    span: Span,
) -> TheoryOpSpec {
    TheoryOpSpec {
        name: inv,
        arity: 1,
        arrows: vec![
            ArrowRequirement {
                param_types: vec![carrier_ty],
                guard: Some(nz_guard),
                ret_type: carrier_ty,
                is_failure_arrow: false,
            },
            ArrowRequirement {
                param_types: vec![carrier_ty],
                guard: Some(z_guard),
                ret_type: div_by_zero_ty,
                is_failure_arrow: true,
            },
        ],
        referenced_ops: vec![zero],
        span,
    }
}

/// Builds an `OrderedSet(T)` theory with `le` and reflexive/transitive laws.
#[must_use]
pub fn ordered_set_theory(
    carrier_ty: TypeId,
    bool_ty: TypeId,
    interner: &mut Interner,
    span: Span,
) -> TheoryDecl {
    let name = interner.intern("OrderedSet");
    let t = interner.intern("T");
    let le = interner.intern("le");
    let (a, b, c) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("c"),
    );
    let le_op = simple_op(le, 2, carrier_ty, bool_ty, span);
    let refl = TheoryLaw {
        name: interner.intern("le_refl"),
        kind: TheoryLawKind::Reflexive(le),
        binders: vec![a],
        premises: Vec::new(),
        conclusion: TheoryExpr::call(le, vec![TheoryExpr::var(a), TheoryExpr::var(a)]),
        span,
    };
    let trans = TheoryLaw {
        name: interner.intern("le_trans"),
        kind: TheoryLawKind::Transitive(le),
        binders: vec![a, b, c],
        premises: vec![
            TheoryExpr::call(le, vec![TheoryExpr::var(a), TheoryExpr::var(b)]),
            TheoryExpr::call(le, vec![TheoryExpr::var(b), TheoryExpr::var(c)]),
        ],
        conclusion: TheoryExpr::call(le, vec![TheoryExpr::var(a), TheoryExpr::var(c)]),
        span,
    };
    TheoryDecl {
        name,
        type_params: vec![t],
        imports: Vec::new(),
        ops: vec![le_op],
        erased_predicates: Vec::new(),
        laws: vec![refl, trans],
        span,
    }
}
