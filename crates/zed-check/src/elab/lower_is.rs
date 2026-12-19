//! Iterative lowering of dynamic non-atom `x is [not] T` expressions and
//! `match` `is` patterns into canonical [`zed_zir::TypeTestSpec`] descriptors
//! (`ZEDTY\x01\x00\x00`, `R1-07b/lower-expr`).

#![forbid(unsafe_code)]

use zed_domains::{Bound, CanonFloat, IntDomain};
use zed_kernel::{Prim, Term, TermId, Value};
use zed_span::Span;
use zed_syntax::ast::{ExprId, PatId};
use zed_types::{FloatDomain, TypeArena, TypeId, TypeNode, is_subtype};
use zed_zir::{
    ConstVal, EdgeFact, PrimOp, TypeTestCarrier, TypeTestNode, TypeTestSpec, ValueId, ZirType,
};

use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::lower_expr_step::{ZirLowerer, pop_val};
use crate::env::TypedUnit;

/// Finishes ZIR lowering of an `expr is [not] T` test and pushes the `bool` result.
pub(crate) fn finish_is(
    ctx: &mut ZirLowerer<'_>,
    negated: bool,
    kind: crate::interval_set::IsTestKind,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let target = pop_val(vals);
    let out = match kind {
        crate::interval_set::IsTestKind::Atom(tag) => {
            let mut tested = ctx.emit_prim(
                ctx.cur_region,
                PrimOp::AtomIs(tag),
                &[target],
                EdgeFact::typed(ZirType::Bool),
                span,
            );
            if negated {
                tested = ctx.emit_prim(ctx.cur_region, PrimOp::Not, &[tested], fact, span);
            }
            tested
        }
        crate::interval_set::IsTestKind::AnyAtom { invert } => {
            crate::elab::corpus_helpers::emit_zir_is_any_atom(
                ctx,
                target,
                invert ^ negated,
                fact,
                span,
            )
        }
        crate::interval_set::IsTestKind::Const(b) => {
            ctx.emit_const(ctx.cur_region, ConstVal::Bool(b), fact, span)
        }
        crate::interval_set::IsTestKind::IntervalSet(spec) => {
            crate::interval_set::emit_zir_test_interval_set(ctx, &spec, target, span)
        }
        crate::interval_set::IsTestKind::TypeTest(spec) => {
            emit_zir_type_test(ctx, &spec, target, span)
        }
    };
    vals.push(out);
    Ok(())
}

/// Compiles a dynamic `Expr::Is` expression's lowered test type into a
/// canonical [`TypeTestSpec`], returning `None` for non-runtime-decidable tests
/// (such as recursive `Mu` or refined higher-order function subtypes).
pub(crate) fn classify_dynamic_is_expr(
    typed: &TypedUnit,
    eid: ExprId,
    negated: bool,
) -> Option<TypeTestSpec> {
    let test_ty = typed.is_test_type(eid)?;
    build_type_test_spec(&typed.arena, test_ty, negated)
}

/// Compiles a `Pat::Is` pattern's lowered test type into a canonical [`TypeTestSpec`].
pub(crate) fn classify_dynamic_is_pat(typed: &TypedUnit, pid: PatId) -> Option<TypeTestSpec> {
    let test_ty = typed.pat_is_type(pid)?;
    build_type_test_spec(&typed.arena, test_ty, false)
}

/// Iteratively translates a semantic [`TypeId`] into a self-contained flat
/// [`TypeTestSpec`] without native recursion.
pub(crate) fn build_type_test_spec(
    arena: &TypeArena,
    root_ty: TypeId,
    negated: bool,
) -> Option<TypeTestSpec> {
    let mut b = SpecBuilder {
        arena,
        nodes: Vec::new(),
    };
    let root = b.lower_iter(root_ty)?;
    Some(TypeTestSpec {
        negated,
        root,
        nodes: b.nodes,
    })
}

/// Emits a ZIR dynamic type-test node (`PrimOp::RangeContains` with `Unit`-typed
/// `ZEDTY\x01\x00\x00` bytes -> zero RC on the descriptor constant).
pub(crate) fn emit_zir_type_test(
    ctx: &mut ZirLowerer<'_>,
    spec: &TypeTestSpec,
    target: ValueId,
    span: Span,
) -> ValueId {
    let spec_val = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Bytes(spec.encode()),
        EdgeFact::typed(ZirType::Unit),
        span,
    );
    ctx.emit_prim(
        ctx.cur_region,
        PrimOp::RangeContains,
        &[spec_val, target],
        EdgeFact::typed(ZirType::Bool),
        span,
    )
}

/// Emits a `zed-kernel` dynamic `Pat::Is` predicate if runtime-decidable, or
/// returns `UnsupportedExpr { kind: err_kind, span }` fail-closed.
pub(crate) fn emit_kdynamic_is_pat_or_err(
    ctx: &mut KernelLowerer<'_>,
    pid: PatId,
    val: TermId,
    err_kind: &'static str,
    span: Span,
) -> Result<TermId, ElabError> {
    if let Some(spec) = classify_dynamic_is_pat(ctx.typed, pid) {
        return Ok(emit_kernel_type_test(ctx, &spec, val, span));
    }
    Err(ElabError::UnsupportedExpr {
        kind: err_kind,
        span,
    })
}

/// Emits a `zed-kernel` dynamic type-test term sharing the exact `ZEDTY\x01\x00\x00` wire format.
pub(crate) fn emit_kernel_type_test(
    ctx: &mut KernelLowerer<'_>,
    spec: &TypeTestSpec,
    target: TermId,
    span: Span,
) -> TermId {
    let spec_term = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Bytes(spec.encode())), span);
    ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::TestIntervalSet,
            args: vec![spec_term, target],
        },
        span,
    )
}

enum BuildStep {
    Enter(TypeId),
    FinishAtomPayload(u32),
    FinishTuple(usize),
    FinishRecord { field_syms: Vec<u32>, open: bool },
    FinishArray,
    FinishUnion(usize),
    FinishInter(usize),
    FinishNot,
    FinishDiff,
}

struct SpecBuilder<'a> {
    arena: &'a TypeArena,
    nodes: Vec<TypeTestNode>,
}

impl SpecBuilder<'_> {
    fn push_node(nodes: &mut Vec<TypeTestNode>, node: TypeTestNode) -> u32 {
        let id = u32::try_from(nodes.len()).unwrap_or(u32::MAX);
        nodes.push(node);
        id
    }

    fn push_carrier(nodes: &mut Vec<TypeTestNode>, c: TypeTestCarrier) -> u32 {
        Self::push_node(nodes, TypeTestNode::Carrier(c))
    }

    fn lower_iter(&mut self, root_ty: TypeId) -> Option<u32> {
        let mut work = vec![BuildStep::Enter(root_ty)];
        let mut out: Vec<u32> = Vec::new();
        while let Some(step) = work.pop() {
            match step {
                BuildStep::Enter(tid) => self.enter_type(tid, &mut work, &mut out)?,
                BuildStep::FinishAtomPayload(tag) => {
                    let payload = out.pop()?;
                    out.push(Self::push_node(
                        &mut self.nodes,
                        TypeTestNode::AtomPayload { tag, payload },
                    ));
                }
                BuildStep::FinishTuple(n) => {
                    let elems = drain_ids(&mut out, n);
                    out.push(Self::push_node(&mut self.nodes, TypeTestNode::Tuple(elems)));
                }
                BuildStep::FinishRecord { field_syms, open } => {
                    let vals = drain_ids(&mut out, field_syms.len());
                    let fields = field_syms.into_iter().zip(vals).collect();
                    out.push(Self::push_node(
                        &mut self.nodes,
                        TypeTestNode::Record { fields, open },
                    ));
                }
                BuildStep::FinishArray => {
                    let elem = out.pop()?;
                    out.push(Self::push_node(&mut self.nodes, TypeTestNode::Array(elem)));
                }
                BuildStep::FinishUnion(n) => {
                    let items = drain_ids(&mut out, n);
                    out.push(Self::push_node(&mut self.nodes, TypeTestNode::Union(items)));
                }
                BuildStep::FinishInter(n) => {
                    let items = drain_ids(&mut out, n);
                    out.push(Self::push_node(&mut self.nodes, TypeTestNode::Inter(items)));
                }
                BuildStep::FinishNot => {
                    let inner = out.pop()?;
                    out.push(Self::push_node(&mut self.nodes, TypeTestNode::Not(inner)));
                }
                BuildStep::FinishDiff => {
                    let rhs = out.pop()?;
                    let lhs = out.pop()?;
                    let not_rhs = Self::push_node(&mut self.nodes, TypeTestNode::Not(rhs));
                    out.push(Self::push_node(
                        &mut self.nodes,
                        TypeTestNode::Inter(vec![lhs, not_rhs]),
                    ));
                }
            }
        }
        out.pop()
    }

    fn enter_type(
        &mut self,
        tid: TypeId,
        work: &mut Vec<BuildStep>,
        out: &mut Vec<u32>,
    ) -> Option<()> {
        let Self { arena, nodes } = self;
        match arena.get(tid)? {
            TypeNode::Never => out.push(Self::push_carrier(nodes, TypeTestCarrier::Never)),
            TypeNode::Any => out.push(Self::push_carrier(nodes, TypeTestCarrier::Any)),
            TypeNode::Unit => out.push(Self::push_carrier(nodes, TypeTestCarrier::Unit)),
            TypeNode::Bool => out.push(Self::push_carrier(nodes, TypeTestCarrier::Bool)),
            TypeNode::BoolLit(b) => out.push(Self::push_node(nodes, TypeTestNode::BoolLit(*b))),
            TypeNode::Int(dom) => out.push(Self::lower_int_domain(nodes, dom)?),
            TypeNode::Rat => out.push(Self::push_carrier(nodes, TypeTestCarrier::Rat)),
            TypeNode::Float(fd) => out.push(Self::lower_float_domain(nodes, *fd)),
            TypeNode::Utf8String => {
                out.push(Self::push_carrier(nodes, TypeTestCarrier::Utf8String))
            }
            TypeNode::Bytes => out.push(Self::push_carrier(nodes, TypeTestCarrier::Bytes)),
            TypeNode::AnyAtom => out.push(Self::push_carrier(nodes, TypeTestCarrier::AnyAtom)),
            TypeNode::Atom(sym) => out.push(Self::push_node(nodes, TypeTestNode::AtomBare(sym.0))),
            other => return Self::enter_compound_type(arena, nodes, other, work, out),
        }
        Some(())
    }

    fn enter_compound_type(
        arena: &TypeArena,
        nodes: &mut Vec<TypeTestNode>,
        node: &TypeNode,
        work: &mut Vec<BuildStep>,
        out: &mut Vec<u32>,
    ) -> Option<()> {
        match node {
            TypeNode::AtomPayload { tag, payload } => {
                work.push(BuildStep::FinishAtomPayload(tag.0));
                work.push(BuildStep::Enter(*payload));
            }
            TypeNode::Tuple(elems) => {
                work.push(BuildStep::FinishTuple(elems.len()));
                for &e in elems.iter().rev() {
                    work.push(BuildStep::Enter(e));
                }
            }
            TypeNode::Record(rec) => {
                if rec.open && rec.fields.is_empty() {
                    out.push(Self::push_carrier(nodes, TypeTestCarrier::Record));
                } else {
                    let field_syms: Vec<u32> = rec.fields.iter().map(|f| f.name.0).collect();
                    work.push(BuildStep::FinishRecord {
                        field_syms,
                        open: rec.open,
                    });
                    for f in rec.fields.iter().rev() {
                        work.push(BuildStep::Enter(f.ty));
                    }
                }
            }
            TypeNode::Array { elem, len } => {
                if len.is_some() {
                    return None;
                }
                if *elem == arena.any {
                    out.push(Self::push_carrier(nodes, TypeTestCarrier::Array));
                } else {
                    work.push(BuildStep::FinishArray);
                    work.push(BuildStep::Enter(*elem));
                }
            }
            TypeNode::Range { elem, .. } => {
                if !is_subtype(arena, arena.int_ty, *elem).unwrap_or(false) && *elem != arena.any {
                    return None;
                }
                out.push(Self::push_carrier(nodes, TypeTestCarrier::Range));
            }
            TypeNode::Set(_) => out.push(Self::push_carrier(nodes, TypeTestCarrier::Set)),
            TypeNode::Morphism { finite, .. } => {
                let c = if *finite {
                    TypeTestCarrier::Map
                } else {
                    TypeTestCarrier::Fn
                };
                out.push(Self::push_carrier(nodes, c));
            }
            TypeNode::BiMap { .. } => out.push(Self::push_carrier(nodes, TypeTestCarrier::Map)),
            TypeNode::Fn { .. } => out.push(Self::push_carrier(nodes, TypeTestCarrier::Fn)),
            other => return Self::enter_set_comb_type(other, work),
        }
        Some(())
    }

    fn enter_set_comb_type(node: &TypeNode, work: &mut Vec<BuildStep>) -> Option<()> {
        match node {
            TypeNode::Union(items) => {
                work.push(BuildStep::FinishUnion(items.len()));
                for &it in items.iter().rev() {
                    work.push(BuildStep::Enter(it));
                }
            }
            TypeNode::Inter(items) => {
                work.push(BuildStep::FinishInter(items.len()));
                for &it in items.iter().rev() {
                    work.push(BuildStep::Enter(it));
                }
            }
            TypeNode::Neg(inner) => {
                work.push(BuildStep::FinishNot);
                work.push(BuildStep::Enter(*inner));
            }
            TypeNode::Diff(lhs, rhs) => {
                work.push(BuildStep::FinishDiff);
                work.push(BuildStep::Enter(*rhs));
                work.push(BuildStep::Enter(*lhs));
            }
            _ => return None,
        }
        Some(())
    }

    fn lower_int_domain(nodes: &mut Vec<TypeTestNode>, dom: &IntDomain) -> Option<u32> {
        if let Some(fs) = dom.finite_set() {
            let mut ivs: Vec<(i64, i64)> = Vec::new();
            for v in fs.iter() {
                let x = v.to_i64()?;
                if let Some(last) = ivs.last_mut()
                    && i128::from(last.1) + 1 == i128::from(x)
                {
                    last.1 = x;
                } else {
                    ivs.push((x, x));
                }
            }
            return Some(Self::push_node(nodes, TypeTestNode::IntSet(ivs)));
        }
        let iv = dom.interval();
        let cong = dom.congruence();
        if iv.is_top() && cong.is_top() {
            return Some(Self::push_carrier(nodes, TypeTestCarrier::Int));
        }
        let mut parts = Vec::new();
        if !iv.is_top() {
            let lo = match iv.lo() {
                Some(Bound::Finite(n)) => Some(n.to_i64()?),
                _ => None,
            };
            let hi = match iv.hi() {
                Some(Bound::Finite(n)) => Some(n.to_i64()?),
                _ => None,
            };
            parts.push(Self::push_node(nodes, TypeTestNode::IntBound { lo, hi }));
        }
        if !cong.is_top() {
            let m = cong.modulus.to_i64()?;
            let r = cong.residue.to_i64().unwrap_or(0);
            parts.push(Self::push_node(
                nodes,
                TypeTestNode::IntMod { modulus: m, rem: r },
            ));
        }
        if parts.len() == 1 {
            Some(parts[0])
        } else {
            Some(Self::push_node(nodes, TypeTestNode::Inter(parts)))
        }
    }

    fn lower_float_domain(nodes: &mut Vec<TypeTestNode>, fd: FloatDomain) -> u32 {
        let (bounds, may_nan) = match fd {
            FloatDomain::F16(iv) => (
                iv.bounds().map(|(a, b)| (a.to_f64(), b.to_f64())),
                iv.may_nan(),
            ),
            FloatDomain::Bf16(iv) => (
                iv.bounds().map(|(a, b)| (a.to_f64(), b.to_f64())),
                iv.may_nan(),
            ),
            FloatDomain::F32(iv) => (
                iv.bounds().map(|(a, b)| (a.to_f64(), b.to_f64())),
                iv.may_nan(),
            ),
            FloatDomain::F64(iv) => (
                iv.bounds().map(|(a, b)| (a.to_f64(), b.to_f64())),
                iv.may_nan(),
            ),
        };
        match bounds {
            None => Self::push_node(
                nodes,
                TypeTestNode::FloatBound {
                    lo_bits: Some(f64::INFINITY.to_bits()),
                    hi_bits: Some(f64::NEG_INFINITY.to_bits()),
                    may_nan,
                },
            ),
            Some((lo_f, hi_f)) => {
                if lo_f == f64::NEG_INFINITY && hi_f == f64::INFINITY && may_nan {
                    Self::push_carrier(nodes, TypeTestCarrier::Float)
                } else {
                    Self::push_node(
                        nodes,
                        TypeTestNode::FloatBound {
                            lo_bits: Some(lo_f.to_bits()),
                            hi_bits: Some(hi_f.to_bits()),
                            may_nan,
                        },
                    )
                }
            }
        }
    }
}

fn drain_ids(out: &mut Vec<u32>, n: usize) -> Vec<u32> {
    let start = out.len().saturating_sub(n);
    out.drain(start..).collect()
}

#[cfg(test)]
#[path = "lower_is_tests.rs"]
mod tests;
