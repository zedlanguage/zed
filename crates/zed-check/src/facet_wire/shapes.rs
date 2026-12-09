//! Call-site tensor shape checking (`design/04-04 §8.4`): every argument that
//! names a sized-array parameter `[T; d1, ..., dk]` must unify exactly, axis by
//! axis, with the callee's declared shape.
//!
//! The type checker already rejects such calls as a morphism type mismatch;
//! this pass adds an `E_TENSOR_SHAPE_MISMATCH` diagnostic that states both
//! shapes. One unifier spans the whole call: the callee's parameters share one
//! size-variable scope, so `f(a: [f64; n, m], b: [f64; m, k])` forces both
//! arguments to agree on `m`, and the arguments get one scope per declaring
//! function. Arguments bind to parameters by label or position, and a punned
//! `name:` argument resolves through the resolver's pun table.
//!
//! The verdict for a call depends only on the callee and on the declared type
//! node of each shaped argument, so it is cached under that key. Repeating a
//! call costs `O(args)` instead of `O(rank)`.

#![forbid(unsafe_code)]

use zed_diag::{DiagBag, DiagDoc};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefInfo, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Decl, DeclId, Expr, ExprId, Param, TypeId};

use crate::tensor::{
    ShapeAxis, ShapeUnifier, SizeVarScope, TensorShape, lower_shape_dims, shape_error_to_diag,
    unify_exact_shapes,
};

/// Per parameter slot: the shaped argument's declared type node and owner.
type Actual = Option<(TypeId, DeclId)>;

/// A cached mismatch: the failing parameter slot and its diagnostic, whose
/// primary label sits at `span` (re-pointed at each repeated call).
#[derive(Clone)]
struct Cached {
    slot: usize,
    span: Span,
    diag: DiagDoc,
}

/// Reports every call whose sized-array arguments cannot unify with the
/// callee's declared parameter shapes.
pub fn check_call_shapes(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    diags: &mut DiagBag,
) {
    let mut fns: FastHashMap<SymId, Option<&[Param]>> = FastHashMap::default();
    let mut shaped: FastHashMap<(SymId, Span), (TypeId, DeclId)> = FastHashMap::default();
    for &top in top_decls {
        let mut did = top;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
            did = *decl;
        }
        let Some(Decl::Function { name, params, .. }) = ast.decl(did) else {
            continue;
        };
        fns.entry(*name)
            .and_modify(|slot| *slot = None)
            .or_insert(Some(params));
        for p in params {
            if let Some(ty) = p.ty.filter(|&t| ast.array_type_dims(t).is_some()) {
                shaped.insert((p.name, p.span), (ty, did));
            }
        }
    }
    if shaped.is_empty() {
        return;
    }
    let mut cx = ShapeCx {
        ast,
        resolved,
        interner,
        fns: &fns,
        shaped: &shaped,
        cache: FastHashMap::default(),
    };
    for i in 0..ast.expr_count() {
        let call = ExprId(i as u32);
        if let Some(Expr::Call { callee, args }) = ast.expr(call) {
            cx.check_call(call, *callee, args, diags);
        }
    }
}

struct ShapeCx<'a> {
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    interner: &'a Interner,
    fns: &'a FastHashMap<SymId, Option<&'a [Param]>>,
    shaped: &'a FastHashMap<(SymId, Span), (TypeId, DeclId)>,
    cache: FastHashMap<(SymId, Box<[Actual]>), Option<Cached>>,
}

impl ShapeCx<'_> {
    fn def_info(&self, res: Option<&Resolution>) -> Option<&DefInfo> {
        let Resolution::Single(def) = res? else {
            return None;
        };
        self.resolved.defs.get(*def)
    }

    fn check_call(&mut self, call: ExprId, callee: ExprId, args: &[CallArg], diags: &mut DiagBag) {
        let Some(info) = self
            .def_info(self.resolved.expr_resolution(callee))
            .filter(|i| i.is_top)
        else {
            return;
        };
        let callee_name = info.name;
        let Some(Some(params)) = self.fns.get(&callee_name).copied() else {
            return;
        };
        let (actuals, spans) = self.bind_actuals(call, params, args);
        if actuals.iter().all(Option::is_none) {
            return;
        }
        let key = (callee_name, actuals);
        let cached = match self.cache.get(&key) {
            Some(hit) => hit.clone(),
            None => {
                let verdict = self.verdict(callee_name, params, &key.1, &spans);
                self.cache.insert(key, verdict.clone());
                verdict
            }
        };
        if let Some(c) = cached {
            diags.push(respan(c.diag, c.span, spans[c.slot]));
        }
    }

    /// Binds each argument to its parameter slot (by label, else by position)
    /// and keeps the slots whose argument and parameter are both sized arrays.
    fn bind_actuals(
        &self,
        call: ExprId,
        params: &[Param],
        args: &[CallArg],
    ) -> (Box<[Actual]>, Vec<Span>) {
        let mut actuals: Vec<Actual> = vec![None; params.len()];
        let mut spans = vec![Span::synthetic(); params.len()];
        // Positional arguments precede named ones (`E_POSITIONAL_AFTER_NAMED`),
        // so the k-th positional argument fills parameter k.
        let mut next = 0usize;
        for (idx, arg) in args.iter().enumerate() {
            let slot = match arg.label {
                Some(label) => params.iter().position(|p| p.name == label),
                None => {
                    next += 1;
                    (next <= params.len()).then_some(next - 1)
                }
            };
            let Some(slot) = slot else {
                continue;
            };
            let res = match arg.value {
                Some(v) => self.resolved.expr_resolution(v),
                None => self.resolved.call_arg_pun_resolution(call, idx),
            };
            let shaped = self
                .def_info(res)
                .and_then(|d| self.shaped.get(&(d.name, d.span)).copied());
            if params[slot]
                .ty
                .is_some_and(|t| self.ast.array_type_dims(t).is_some())
            {
                actuals[slot] = shaped;
            }
            spans[slot] = arg
                .value
                .and_then(|v| self.ast.expr_span(v))
                .unwrap_or(arg.span);
        }
        (actuals.into_boxed_slice(), spans)
    }

    /// Unifies every shaped argument in one unifier, stopping at the first
    /// argument that makes the call-wide constraints unsatisfiable.
    fn verdict(
        &self,
        callee: SymId,
        params: &[Param],
        actuals: &[Actual],
        spans: &[Span],
    ) -> Option<Cached> {
        let mut unifier = ShapeUnifier::new();
        let mut callee_scope = SizeVarScope::new();
        let mut owner_scopes: FastHashMap<DeclId, SizeVarScope> = FastHashMap::default();
        for (slot, actual) in actuals.iter().enumerate() {
            let (Some((arg_ty, owner)), Some(param_ty)) = (*actual, params[slot].ty) else {
                continue;
            };
            let Some(expected) = self.lower(param_ty, &mut unifier, &mut callee_scope) else {
                continue;
            };
            let scope = owner_scopes.entry(owner).or_default();
            let Some(found) = self.lower(arg_ty, &mut unifier, scope) else {
                continue;
            };
            // `unify_size` only defers equalities that mention a size variable, so
            // `[n, n]` against `[2, 3]` is refuted by `solve`, not by unification.
            let Err(err) = unify_exact_shapes(&mut unifier, &expected, &found, "call argument")
                .and_then(|_| unifier.solve())
            else {
                continue;
            };
            let name = |s: SymId| self.interner.resolve(s).unwrap_or("?");
            let diag = shape_error_to_diag(err, spans[slot]).with_note(format!(
                "parameter `{}` of `{}` expects shape {}, but the argument has shape {}",
                name(params[slot].name),
                name(callee),
                fmt_shape(&expected),
                fmt_shape(&found),
            ));
            return Some(Cached {
                slot,
                span: spans[slot],
                diag,
            });
        }
        None
    }

    fn lower(
        &self,
        ty: TypeId,
        unifier: &mut ShapeUnifier,
        scope: &mut SizeVarScope,
    ) -> Option<TensorShape> {
        let dims = self.ast.array_type_dims(ty)?;
        lower_shape_dims(dims, self.ast, self.interner, unifier, scope).ok()
    }
}

/// Moves every label at `from` to `to`, so a cached diagnostic points at the
/// argument of the call being reported.
fn respan(mut diag: DiagDoc, from: Span, to: Span) -> DiagDoc {
    for label in &mut diag.labels {
        if label.span == from {
            label.span = to;
        }
    }
    diag
}

/// Axes printed at each end of a long shape.
const SHAPE_EDGE: usize = 4;

/// `[d1, ..., dk]`; a shape with more than `2 * SHAPE_EDGE` axes prints its
/// first and last `SHAPE_EDGE` axes and its rank, so each diagnostic stays
/// `O(1)` in size however many calls repeat it.
fn fmt_shape(shape: &TensorShape) -> String {
    let join = |axes: &[ShapeAxis]| {
        let dims: Vec<String> = axes.iter().map(|a| a.extent.to_string()).collect();
        dims.join(", ")
    };
    let axes = shape.axes.as_slice();
    if axes.len() <= 2 * SHAPE_EDGE {
        return format!("[{}]", join(axes));
    }
    let (head, tail) = (&axes[..SHAPE_EDGE], &axes[axes.len() - SHAPE_EDGE..]);
    format!(
        "[{}, ..., {}] (rank {})",
        join(head),
        join(tail),
        axes.len()
    )
}
