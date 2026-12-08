//! Universal named/positional call argument resolution and orthogonal
//! [`ArrowNameShape`] name-overlap disambiguation (`R9-04c` Bucket `A7`).
//!
//! Keeps `zed-types` `TypeNode::Fn` subtyping purely structural and transitive
//! while enforcing `E_PARAM_NAME_OVERLAP_MISMATCH` at every binding, return,
//! argument, default, struct/record field, and overload-value selection site.

#![forbid(unsafe_code)]

pub(crate) mod builtin;
pub(crate) mod dispatch;
pub(crate) mod expr_shapes;
pub(crate) mod extract;
pub(crate) mod sites;
pub mod slots;

pub(crate) use extract::extract_ast_type_shape;
pub use extract::{
    finish_staged_bind_arrow_shape, propagate_staged_if_shape, seed_staged_decl_shapes,
    set_expected_bind_ast_shape, verify_staged_fn_ret_shape,
};
pub use sites::{
    bind_param_shape, check_param_default_shape, record_callable_shapes, record_def_ast_shape,
    set_expected_fn_ret_shape, set_expected_param_default_shape,
};

use zed_diag::{DiagDoc, Label};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{ExprId, TypeId as AstTypeId};

use crate::env::{FnSig, TypeEnv};

/// Positional argument appears after a named or punned argument in a call.
pub const E_POSITIONAL_AFTER_NAMED: &str = "E_POSITIONAL_AFTER_NAMED";
/// Same parameter supplied more than once (duplicate label or pos/receiver collision).
pub const E_DUPLICATE_ARG: &str = "E_DUPLICATE_ARG";
/// Named argument label matches no parameter on the callee (or callee arrow is unnamed).
pub const E_UNKNOWN_ARG: &str = "E_UNKNOWN_ARG";
/// Arrow type mixes named (`a: T`) and unnamed (`U`) parameters.
pub const E_HALF_NAMED_ARROW: &str = "E_HALF_NAMED_ARROW";
/// Positional/mixed call matches multiple overloads with distinct parameter name sets.
pub const E_AMBIGUOUS_OVERLOAD: &str = "E_AMBIGUOUS_OVERLOAD";
/// Overlapping parameter names between actual and expected arrow types do not align by slot.
pub const E_PARAM_NAME_OVERLAP_MISMATCH: &str = "E_PARAM_NAME_OVERLAP_MISMATCH";

/// Companion parameter-name tree stored orthogonally to `zed-types` `TypeId`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum ArrowNameShape {
    /// Non-arrow or unknown parameter-name metadata.
    #[default]
    None,
    /// Arrow type shape with either all-named (`Some(names)`) or unnamed (`None`) params.
    Arrow {
        /// `Some(names)` iff all params are named; `_` wildcards use `wild_sym`.
        param_names: Option<Box<[SymId]>>,
        /// Nested shapes for higher-order parameter types (same length as arity).
        param_shapes: Box<[ArrowNameShape]>,
        /// Nested shape for the return type.
        ret_shape: Box<ArrowNameShape>,
    },
    /// Tuple element shapes.
    Tuple(Box<[ArrowNameShape]>),
    /// Record/struct field shapes sorted by [`SymId`].
    Record(Box<[(SymId, ArrowNameShape)]>),
}

impl ArrowNameShape {
    /// Returns `true` when this shape carries no arrow-parameter metadata anywhere.
    #[must_use]
    pub fn is_none(&self) -> bool {
        matches!(self, Self::None)
    }

    /// Returns top-level arrow parameter names if this is a named arrow shape.
    #[must_use]
    pub fn arrow_param_names(&self) -> Option<&[SymId]> {
        match self {
            Self::Arrow {
                param_names: Some(names),
                ..
            } => Some(names),
            _ => None,
        }
    }

    /// Returns the return shape if this is an arrow shape.
    #[must_use]
    pub fn arrow_ret_shape(&self) -> Option<&Self> {
        match self {
            Self::Arrow { ret_shape, .. } => Some(ret_shape),
            _ => None,
        }
    }

    /// Looks up a record field shape by sorted binary search.
    #[must_use]
    pub fn record_field(&self, field: SymId) -> Option<&Self> {
        let Self::Record(fields) = self else {
            return None;
        };
        fields
            .binary_search_by_key(&field, |(k, _)| *k)
            .ok()
            .map(|idx| &fields[idx].1)
    }
}

/// Orthogonal parameter-name side-tables owned by [`TypeEnv`].
#[derive(Clone, Debug)]
pub(crate) struct ArrowShapeTable {
    pub(crate) ast_type_shapes: FastHashMap<AstTypeId, ArrowNameShape>,
    pub(crate) alias_shapes: FastHashMap<DefId, ArrowNameShape>,
    pub(crate) def_shapes: FastHashMap<DefId, ArrowNameShape>,
    pub(crate) fn_ret_shapes: FastHashMap<DefId, ArrowNameShape>,
    pub(crate) fn_param_shapes: FastHashMap<(DefId, usize), ArrowNameShape>,
    pub(crate) struct_field_shapes: FastHashMap<(DefId, SymId), ArrowNameShape>,
    pub(crate) bind_shapes: FastHashMap<Span, ArrowNameShape>,
    pub(crate) expr_shapes: FastHashMap<ExprId, ArrowNameShape>,
    pub(crate) expected_expr_shapes: FastHashMap<ExprId, ArrowNameShape>,
    pub(crate) indirect_call_arg_order: FastHashMap<ExprId, Vec<usize>>,
    pub(crate) wild_sym: SymId,
}

impl ArrowShapeTable {
    pub(crate) fn new(wild_sym: SymId) -> Self {
        Self {
            ast_type_shapes: FastHashMap::default(),
            alias_shapes: FastHashMap::default(),
            def_shapes: FastHashMap::default(),
            fn_ret_shapes: FastHashMap::default(),
            fn_param_shapes: FastHashMap::default(),
            struct_field_shapes: FastHashMap::default(),
            bind_shapes: FastHashMap::default(),
            expr_shapes: FastHashMap::default(),
            expected_expr_shapes: FastHashMap::default(),
            indirect_call_arg_order: FastHashMap::default(),
            wild_sym,
        }
    }

    pub(crate) fn set_expected_expr_shape(&mut self, id: ExprId, shape: ArrowNameShape) {
        if !shape.is_none() {
            self.expected_expr_shapes.insert(id, shape);
        }
    }

    pub(crate) fn expected_expr_shape(&self, id: ExprId) -> Option<&ArrowNameShape> {
        self.expected_expr_shapes.get(&id)
    }
}

/// Structured mismatch returned by [`check_arrow_name_compat`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArrowNameMismatch {
    /// Overlapping parameter names in expected order.
    pub overlap: Vec<SymId>,
    /// Actual callable parameter names.
    pub actual: Vec<SymId>,
    /// Expected arrow parameter names.
    pub expected: Vec<SymId>,
}

/// Iteratively checks compatibility between `actual` and `expected` [`ArrowNameShape`]s
/// in `O(|actual| + |expected|)` time (zero recursion, contravariant on parameter shapes,
/// covariant on return shapes).
pub fn check_arrow_name_compat(
    actual: &ArrowNameShape,
    expected: &ArrowNameShape,
    wild_sym: SymId,
) -> Result<(), ArrowNameMismatch> {
    let mut work: Vec<(&ArrowNameShape, &ArrowNameShape)> = vec![(actual, expected)];
    while let Some((act, exp)) = work.pop() {
        match (act, exp) {
            (
                ArrowNameShape::Arrow {
                    param_names: ap,
                    param_shapes: aps,
                    ret_shape: ar,
                },
                ArrowNameShape::Arrow {
                    param_names: ep,
                    param_shapes: eps,
                    ret_shape: er,
                },
            ) => {
                if let (Some(p_names), Some(e_names)) = (ap.as_deref(), ep.as_deref())
                    && p_names.len() == e_names.len()
                {
                    check_flat_param_names(p_names, e_names, wild_sym)?;
                }
                work.push((ar.as_ref(), er.as_ref()));
                for (a_sub, e_sub) in aps.iter().zip(eps.iter()) {
                    // Contravariant: swap actual and expected for parameter arrow shapes.
                    work.push((e_sub, a_sub));
                }
            }
            (ArrowNameShape::Tuple(as_), ArrowNameShape::Tuple(es)) if as_.len() == es.len() => {
                for (a_sub, e_sub) in as_.iter().zip(es.iter()) {
                    work.push((a_sub, e_sub));
                }
            }
            (ArrowNameShape::Record(af), ArrowNameShape::Record(ef)) => {
                for (sym, e_sub) in ef {
                    if let Ok(idx) = af.binary_search_by_key(sym, |(k, _)| *k) {
                        work.push((&af[idx].1, e_sub));
                    }
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn check_flat_param_names(
    p_names: &[SymId],
    e_names: &[SymId],
    wild_sym: SymId,
) -> Result<(), ArrowNameMismatch> {
    let mut overlap = Vec::new();
    let mut overlap_misaligned = false;
    if p_names.len() <= 16 {
        for (i, &e) in e_names.iter().enumerate() {
            if e != wild_sym && p_names.contains(&e) {
                if !overlap.contains(&e) {
                    overlap.push(e);
                }
                if p_names[i] != e {
                    overlap_misaligned = true;
                }
            }
        }
    } else {
        let p_set: FastHashSet<SymId> =
            p_names.iter().copied().filter(|&s| s != wild_sym).collect();
        let mut seen: FastHashSet<SymId> = FastHashSet::default();
        for (i, &e) in e_names.iter().enumerate() {
            if e != wild_sym && p_set.contains(&e) {
                if seen.insert(e) {
                    overlap.push(e);
                }
                if p_names[i] != e {
                    overlap_misaligned = true;
                }
            }
        }
    }
    if overlap.is_empty() {
        return Ok(());
    }
    let aligned = !overlap_misaligned
        && p_names
            .iter()
            .zip(e_names.iter())
            .all(|(&p, &e)| p == e || p == wild_sym || e == wild_sym);
    if aligned {
        Ok(())
    } else {
        Err(ArrowNameMismatch {
            overlap,
            actual: p_names.to_vec(),
            expected: e_names.to_vec(),
        })
    }
}

/// Formats an `E_PARAM_NAME_OVERLAP_MISMATCH` diagnostic for `mismatch`.
#[must_use]
pub fn arrow_name_mismatch_diag(
    interner: &Interner,
    mismatch: &ArrowNameMismatch,
    span: Span,
    annot_span: Option<Span>,
) -> DiagDoc {
    let fmt_list = |syms: &[SymId]| -> String {
        syms.iter()
            .map(|&s| interner.resolve(s).unwrap_or("?"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let ov = fmt_list(&mismatch.overlap);
    let act = fmt_list(&mismatch.actual);
    let exp = fmt_list(&mismatch.expected);
    let mut doc = DiagDoc::error(
        E_PARAM_NAME_OVERLAP_MISMATCH,
        span,
        format!(
            "parameter names overlap (`{ov}`), making binding intent ambiguous: found `({act})`, expected `({exp})`"
        ),
    );
    if let Some(asp) = annot_span {
        doc.labels.push(Label::secondary(
            asp,
            format!("expected parameter order `({exp})`"),
        ));
    }
    doc.notes.push(format!(
        "either match all parameter names in exact order `({exp})`, use completely disjoint names for positional alignment, or target an unnamed arrow type"
    ));
    doc
}

enum JoinStep<'a> {
    Enter(&'a ArrowNameShape, &'a ArrowNameShape),
    FinishArrow {
        param_names: Option<Box<[SymId]>>,
        arity: usize,
    },
    FinishTuple(usize),
    FinishRecord(Vec<SymId>),
}

/// Iteratively joins two branch [`ArrowNameShape`] values (e.g. `if`/`match` arms):
/// keeps top-level parameter names iff both arms agree exactly; otherwise drops
/// names to unnamed while joining nested shapes in `O(N)` with zero recursion.
#[must_use]
pub fn join_arrow_shapes(a: &ArrowNameShape, b: &ArrowNameShape) -> ArrowNameShape {
    let mut work = vec![JoinStep::Enter(a, b)];
    let mut out: Vec<ArrowNameShape> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            JoinStep::Enter(x, y) => step_join_enter(x, y, &mut work, &mut out),
            JoinStep::FinishArrow { param_names, arity } => {
                let ret_shape = Box::new(out.pop().unwrap_or(ArrowNameShape::None));
                let start = out.len().saturating_sub(arity);
                let param_shapes: Box<[ArrowNameShape]> = out.drain(start..).collect();
                out.push(ArrowNameShape::Arrow {
                    param_names,
                    param_shapes,
                    ret_shape,
                });
            }
            JoinStep::FinishTuple(n) => {
                let start = out.len().saturating_sub(n);
                let elems: Box<[ArrowNameShape]> = out.drain(start..).collect();
                out.push(if elems.iter().all(ArrowNameShape::is_none) {
                    ArrowNameShape::None
                } else {
                    ArrowNameShape::Tuple(elems)
                });
            }
            JoinStep::FinishRecord(names) => {
                let start = out.len().saturating_sub(names.len());
                let vals: Vec<ArrowNameShape> = out.drain(start..).collect();
                let pairs: Vec<(SymId, ArrowNameShape)> = names
                    .into_iter()
                    .zip(vals)
                    .filter(|(_, s)| !s.is_none())
                    .collect();
                out.push(if pairs.is_empty() {
                    ArrowNameShape::None
                } else {
                    ArrowNameShape::Record(pairs.into_boxed_slice())
                });
            }
        }
    }
    out.pop().unwrap_or(ArrowNameShape::None)
}

fn step_join_enter<'a>(
    x: &'a ArrowNameShape,
    y: &'a ArrowNameShape,
    work: &mut Vec<JoinStep<'a>>,
    out: &mut Vec<ArrowNameShape>,
) {
    match (x, y) {
        (
            ArrowNameShape::Arrow {
                param_names: ap,
                param_shapes: aps,
                ret_shape: ar,
            },
            ArrowNameShape::Arrow {
                param_names: bp,
                param_shapes: bps,
                ret_shape: br,
            },
        ) if aps.len() == bps.len() => {
            let param_names = if ap == bp { ap.clone() } else { None };
            work.push(JoinStep::FinishArrow {
                param_names,
                arity: aps.len(),
            });
            work.push(JoinStep::Enter(ar.as_ref(), br.as_ref()));
            for (xs, ys) in aps.iter().zip(bps.iter()).rev() {
                work.push(JoinStep::Enter(xs, ys));
            }
        }
        (ArrowNameShape::Tuple(as_), ArrowNameShape::Tuple(bs)) if as_.len() == bs.len() => {
            work.push(JoinStep::FinishTuple(as_.len()));
            for (xs, ys) in as_.iter().zip(bs.iter()).rev() {
                work.push(JoinStep::Enter(xs, ys));
            }
        }
        (ArrowNameShape::Record(af), ArrowNameShape::Record(bf)) => {
            let mut pairs: Vec<(SymId, &'a ArrowNameShape, &'a ArrowNameShape)> = Vec::new();
            for (sym, a_sub) in af {
                if let Ok(idx) = bf.binary_search_by_key(sym, |(k, _)| *k) {
                    pairs.push((*sym, a_sub, &bf[idx].1));
                }
            }
            let names: Vec<SymId> = pairs.iter().map(|(s, _, _)| *s).collect();
            work.push(JoinStep::FinishRecord(names));
            for (_, xs, ys) in pairs.into_iter().rev() {
                work.push(JoinStep::Enter(xs, ys));
            }
        }
        _ => out.push(ArrowNameShape::None),
    }
}

/// Builds an [`ArrowNameShape`] from a callable [`FnSig`] and any recorded
/// higher-order parameter/return shapes on `env`.
#[must_use]
pub(crate) fn shape_from_fn_sig(sig: &FnSig, env: &TypeEnv) -> ArrowNameShape {
    let names: Box<[SymId]> = sig.params.iter().map(|p| p.name).collect();
    let param_shapes: Box<[ArrowNameShape]> = (0..sig.params.len())
        .map(|i| {
            env.arrow_shapes
                .fn_param_shapes
                .get(&(sig.def_id, i))
                .cloned()
                .unwrap_or(ArrowNameShape::None)
        })
        .collect();
    let ret_shape = Box::new(
        env.arrow_shapes
            .fn_ret_shapes
            .get(&sig.def_id)
            .cloned()
            .unwrap_or(ArrowNameShape::None),
    );
    ArrowNameShape::Arrow {
        param_names: Some(names),
        param_shapes,
        ret_shape,
    }
}
