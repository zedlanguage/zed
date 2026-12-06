//! `T::shape` / `T::fields` / `T::members` / `T::values` introspective generic
//! trigger discovery, compile-time hint facet scanning, and `SpecMask`/`SpecKey`
//! integration (`design/04-06 §8.1–§8.3`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, FastHashMap};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId};

use crate::ast_walk::{push_expr_children, unwrap_decl_id};
use crate::{SpecArg, SpecKey, SpecMask, compute_spec_key};

/// Kind of introspective type-structure read triggering per-instantiation `mix`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ShapeReadKind {
    /// `T::shape` or `x::shape`.
    Shape,
    /// `T::fields`.
    Fields,
    /// `T::members`.
    Members,
    /// `T::values`.
    Values,
}

impl ShapeReadKind {
    /// Classifies an interned facet name into a [`ShapeReadKind`], if any.
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "shape" => Some(Self::Shape),
            "fields" => Some(Self::Fields),
            "members" => Some(Self::Members),
            "values" => Some(Self::Values),
            _ => None,
        }
    }

    /// Canonical tag byte for deterministic hashing.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Shape => 1,
            Self::Fields => 2,
            Self::Members => 3,
            Self::Values => 4,
        }
    }
}

/// Compile-time-only hint or evidence facet category subject to the Hint Ceiling
/// (`design/05-02 §3.7(1)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HintFacetKind {
    /// `::cost` or `::costWithMultipliers`.
    Cost,
    /// `::depth` or `::depthWithMultipliers`.
    Depth,
    /// `::plan`.
    Plan,
    /// `::zir`.
    Zir,
    /// `::residual`.
    Residual,
}

impl HintFacetKind {
    /// Classifies an interned facet name into a [`HintFacetKind`], if any.
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "cost" | "costWithMultipliers" => Some(Self::Cost),
            "depth" | "depthWithMultipliers" => Some(Self::Depth),
            "plan" => Some(Self::Plan),
            "zir" => Some(Self::Zir),
            "residual" => Some(Self::Residual),
            _ => None,
        }
    }
}

/// Single introspective `T::shape`/`T::fields`/`T::members`/`T::values` trigger
/// discovered inside a function or method body.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ShapeTrigger {
    /// Owning callable definition.
    pub func_def: DefId,
    /// Expression handle of the `Expr::ReadFacet` node.
    pub expr_id: ExprId,
    /// Specific introspection read kind.
    pub kind: ShapeReadKind,
    /// Surface identifier of the receiver when `Expr::Name(sym)`.
    pub target_sym: Option<SymId>,
    /// Zero-based parameter slot when the receiver resolves to a function parameter
    /// (for `Decl::Method`, slot `0` is `this`).
    pub param_slot: Option<usize>,
    /// Source span of the introspection read.
    pub span: Span,
}

/// Compile-time hint facet read (`::cost`, `::depth`, `::plan`, `::zir`, `::residual`)
/// recorded during AST trigger scanning.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HintFacetRead {
    /// Owning callable definition.
    pub func_def: DefId,
    /// Expression handle of the `Expr::ReadFacet` node.
    pub expr_id: ExprId,
    /// Hint facet category.
    pub kind: HintFacetKind,
    /// Source span of the hint read.
    pub span: Span,
}

/// Indexed unit-wide table of discovered [`ShapeTrigger`]s and [`HintFacetRead`]s.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ShapeTriggerTable {
    /// All discovered shape triggers in deterministic declaration/expression order.
    pub triggers: Vec<ShapeTrigger>,
    /// Per-definition slice indices into `triggers` for `O(1)` membership queries.
    by_def: FastHashMap<DefId, Vec<usize>>,
    /// All discovered compile-time hint facet reads.
    pub hint_reads: Vec<HintFacetRead>,
}

impl ShapeTriggerTable {
    /// Returns `true` in `O(1)` iff `def` has at least one `T::shape`/`T::fields`/
    /// `T::members`/`T::values` trigger.
    #[inline]
    #[must_use]
    pub fn has_triggers(&self, def: DefId) -> bool {
        self.by_def.contains_key(&def)
    }

    /// Returns the discovered [`ShapeTrigger`] indices for `def`.
    #[must_use]
    pub fn trigger_indices_for(&self, def: DefId) -> &[usize] {
        self.by_def.get(&def).map_or(&[], Vec::as_slice)
    }

    /// Returns all [`ShapeTrigger`]s belonging to `def`.
    #[must_use]
    pub fn triggers_for(&self, def: DefId) -> Vec<ShapeTrigger> {
        self.trigger_indices_for(def)
            .iter()
            .filter_map(|&idx| self.triggers.get(idx).copied())
            .collect()
    }

    /// Inserts one [`ShapeTrigger`] directly.
    pub fn push_trigger(&mut self, trigger: ShapeTrigger) {
        let idx = self.triggers.len();
        self.by_def.entry(trigger.func_def).or_default().push(idx);
        self.triggers.push(trigger);
    }
}

/// Strictly iterative `O(|AST|)` scan discovering all `T::shape`, `T::fields`,
/// `T::members`, `T::values` triggers and compile-time hint reads across `top_decls`.
#[must_use]
pub fn scan_shape_triggers(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) -> ShapeTriggerTable {
    let mut table = ShapeTriggerTable::default();
    let mut binders: FastHashMap<(SymId, Span), DefId> = FastHashMap::default();
    for (did, info) in resolved.defs.iter_enumerated() {
        binders.insert((info.name, info.span), did);
    }

    let mut stack: Vec<ExprId> = Vec::new();
    for &raw_id in top_decls {
        let inner = unwrap_decl_id(ast, raw_id);
        let Some(func_def) = resolved.decl_def(inner) else {
            continue;
        };
        let (is_method, params, body) = match ast.decl(inner) {
            Some(Decl::Function { params, body, .. }) => (false, params.as_slice(), *body),
            Some(Decl::Method { params, body, .. }) => (true, params.as_slice(), *body),
            _ => continue,
        };
        let mut param_slots: FastHashMap<DefId, usize> = FastHashMap::default();
        let offset = usize::from(is_method);
        for (i, p) in params.iter().enumerate() {
            if let Some(&pdef) = binders.get(&(p.name, p.span)) {
                param_slots.insert(pdef, i + offset);
            }
        }
        scan_body_triggers(
            ast,
            resolved,
            interner,
            func_def,
            is_method,
            &param_slots,
            body,
            &mut stack,
            &mut table,
        );
    }
    table
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative body trigger scan threads AST, resolved map, interner, owner def, param slots, worklist, and output table"
)]
fn scan_body_triggers(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    func_def: DefId,
    is_method: bool,
    param_slots: &FastHashMap<DefId, usize>,
    body: ExprId,
    stack: &mut Vec<ExprId>,
    table: &mut ShapeTriggerTable,
) {
    stack.clear();
    stack.push(body);
    while let Some(eid) = stack.pop() {
        if let Some(Expr::ReadFacet { receiver, facet }) = ast.expr(eid) {
            let fname = interner.resolve(*facet).unwrap_or("");
            let span = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
            if let Some(kind) = ShapeReadKind::from_name(fname) {
                let target_sym = match ast.expr(*receiver) {
                    Some(Expr::Name(s)) => Some(*s),
                    _ => None,
                };
                let param_slot = match ast.expr(*receiver) {
                    Some(Expr::This) if is_method => Some(0),
                    _ => match resolved.expr_resolution(*receiver) {
                        Some(Resolution::Single(d)) => param_slots.get(d).copied(),
                        _ => None,
                    },
                };
                table.push_trigger(ShapeTrigger {
                    func_def,
                    expr_id: eid,
                    kind,
                    target_sym,
                    param_slot,
                    span,
                });
            } else if let Some(hkind) = HintFacetKind::from_name(fname) {
                table.hint_reads.push(HintFacetRead {
                    func_def,
                    expr_id: eid,
                    kind: hkind,
                    span,
                });
            }
        }
        push_expr_children(ast, eid, stack);
    }
}

/// Extends `base_mask` with every parameter slot referenced by a `T::shape` /
/// `T::fields` / `T::members` / `T::values` trigger in `def`.
#[must_use]
pub fn augment_spec_mask_with_shape_triggers(
    def: DefId,
    base_mask: &SpecMask,
    table: &ShapeTriggerTable,
) -> SpecMask {
    let mut indices = base_mask.params.clone();
    for idx in table.trigger_indices_for(def) {
        if let Some(slot) = table.triggers.get(*idx).and_then(|t| t.param_slot)
            && slot < base_mask.arity
        {
            indices.push(slot);
        }
    }
    SpecMask::from_indices(base_mask.arity, indices)
}

/// Computes a deterministic [`SpecKey`] combining an instantiated type-shape
/// digest with existing call-site [`SpecArg`]s for `mix` specialization.
#[must_use]
pub fn compute_shape_spec_key(
    def: DefId,
    type_arg_digest: Digest,
    base_args: &[SpecArg],
    interner: &Interner,
) -> SpecKey {
    let mut full = Vec::with_capacity(base_args.len() + 1);
    full.push(SpecArg::Refined(type_arg_digest));
    full.extend_from_slice(base_args);
    compute_spec_key(def, &full, interner)
}
