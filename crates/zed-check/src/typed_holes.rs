//! Bidirectional typed `?` hole analysis, `O(n log n)` in-scope subtype
//! candidate collection, and verified surface repair generation
//! (`R9-04c`, `design/04-01 §1.1`, `design/04-07 §6.3`).

#![forbid(unsafe_code)]

mod repairs;
mod scan;

pub use scan::{finalize_unrecorded_type_holes, record_bind_hole_targets, record_staged_ret_hole};
pub(crate) use scan::{resolve_callable_ret_ann, resolve_top_bind_ann};

use std::collections::BTreeMap;

use zed_diag::{DerivationStep, DiagDoc, Label, RepairOption, RepairSafety, Severity};
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Type as AstType, TypeId as AstTypeId};
use zed_types::{CARRIER_COUNT, CarrierMask, TypeId, format_type, is_subtype};

use crate::env::TypeEnv;
use crate::infer::{CheckInputs, CheckMode};

use self::repairs::{
    build_expr_hole_repairs, span_editable, to_surface_type, widened_carrier_name,
};

/// Stable diagnostic code: typed `?` hole in expression or type position.
pub const E_TYPED_HOLE: &str = "E_TYPED_HOLE";

/// Deterministic upper bound on in-scope candidates stored per typed hole
/// (`O(n log n)` worst-case scaling across large scopes).
pub const MAX_HOLE_CANDIDATES: usize = 16;

/// Distinguishes expression-position `?` holes from type-annotation `?` holes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TypedHoleKind {
    /// Expression hole `?` (`syntax.peg:266`).
    Expr,
    /// Type-annotation hole `?` (`syntax.peg:417`).
    Type,
}

impl TypedHoleKind {
    /// Returns the canonical lowercase string tag (`"expr"` or `"type"`).
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Expr => "expr",
            Self::Type => "type",
        }
    }
}

/// One subtype-compatible in-scope binding suggested for an expression `?` hole.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HoleCandidate {
    /// Surface symbol name (`x` for variables/params, `f()` for zero-arg calls).
    pub name: String,
    /// Canonical printed type from `zed-types`.
    pub ty: String,
    /// Exact surface Zed replacement expression for `?`.
    pub replacement: String,
}

/// Structured typed-hole record stored on [`crate::TypedUnit`] for diagnostics,
/// IDE hover, and `zedc query --holes --json`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedHoleRecord {
    /// Source span of the `?` token.
    pub span: Span,
    /// Whether this hole appeared in expression or type position.
    pub kind: TypedHoleKind,
    /// Enclosing function, method, or binding declaration name (empty when unnamed).
    pub enclosing_fn: String,
    /// Canonical printed expected (or inferred, for type holes) surface type.
    pub expected_type: String,
    /// Sorted subtype-compatible in-scope candidates, capped at [`MAX_HOLE_CANDIDATES`].
    pub in_scope_candidates: Vec<HoleCandidate>,
    /// Machine-applicable verified surface repairs replacing `?`.
    pub repairs: Vec<RepairOption>,
}

#[derive(Clone, Debug)]
struct TopCandidateEntry {
    name: String,
    def: DefId,
    is_zero_arg_fn: bool,
    ty: TypeId,
}

/// Lazy carrier-bucketed index of top-level non-prelude value bindings and
/// zero-arg functions, built at most once per unit in `O(N log N)` so every
/// expression hole queries matching top-level candidates in `O(MAX_HOLE_CANDIDATES)`.
#[derive(Clone, Debug, Default)]
pub(crate) struct TopHoleIndex {
    built: bool,
    by_carrier: Vec<Vec<TopCandidateEntry>>,
    multi_carrier: Vec<TopCandidateEntry>,
}

impl TopHoleIndex {
    fn ensure_built(&mut self, env: &TypeEnv, inputs: &CheckInputs<'_>) {
        if self.built {
            return;
        }
        self.built = true;
        self.by_carrier = vec![Vec::new(); CARRIER_COUNT];
        let prel_start = env.intrinsic_config.trusted_prelude_start;
        let mut entries = Vec::new();
        for (def_id, info) in inputs.resolved.defs.iter_enumerated() {
            if matches!(info.kind, DefKind::Prelude { .. })
                || prel_start
                    .is_some_and(|off| !info.span.is_synthetic() && info.span.start.0 >= off)
            {
                continue;
            }
            let Some(name) = inputs.interner.resolve(info.name) else {
                continue;
            };
            if name.starts_with("__zed_") || name == "main" {
                continue;
            }
            if let Some(entry) = make_top_entry(env, def_id, info.kind, name) {
                entries.push(entry);
            }
        }
        entries.sort_by(|a, b| a.name.cmp(&b.name).then_with(|| a.def.0.cmp(&b.def.0)));
        for entry in entries {
            let mask = env.arena.carriers(entry.ty);
            if let Some(single) = mask.single() {
                self.by_carrier[single as usize].push(entry);
            } else if !mask.is_empty() {
                self.multi_carrier.push(entry);
            }
        }
    }
}

fn make_top_entry(
    env: &TypeEnv,
    def_id: DefId,
    kind: DefKind,
    name: &str,
) -> Option<TopCandidateEntry> {
    match kind {
        DefKind::Value => env.effective_type(def_id).map(|ty| TopCandidateEntry {
            name: name.to_owned(),
            def: def_id,
            is_zero_arg_fn: false,
            ty,
        }),
        DefKind::Func => {
            let sig = env.fn_sigs.get(&def_id)?;
            (!sig.is_method && !sig.is_prelude && sig.params.is_empty()).then(|| {
                TopCandidateEntry {
                    name: name.to_owned(),
                    def: def_id,
                    is_zero_arg_fn: true,
                    ty: sig.ret_ty,
                }
            })
        }
        _ => None,
    }
}

/// Mutable typed-hole tracking state embedded inside [`TypeEnv`].
#[derive(Clone, Debug, Default)]
pub(crate) struct HoleEnvState {
    pub(crate) active_decl_name: Option<SymId>,
    pub(crate) local_scope_stack: Vec<(SymId, DefId)>,
    pub(crate) top_hole_index: TopHoleIndex,
    pub(crate) bind_hole_types: zed_hash::FastHashMap<Span, AstTypeId>,
    pub(crate) records: Vec<TypedHoleRecord>,
}

/// Returns `true` when `ast_ty` is `Some(tid)` pointing directly to `AstType::Hole`.
#[must_use]
pub(crate) fn is_ast_type_hole(ast: &AstArena, ast_ty: Option<AstTypeId>) -> bool {
    ast_ty.is_some_and(|tid| matches!(ast.ty(tid), Some(AstType::Hole)))
}

/// Returns `Some(tid)` when `ast_ty` is a direct `AstType::Hole`.
#[must_use]
pub fn ast_type_hole_id(ast: &AstArena, ast_ty: Option<AstTypeId>) -> Option<AstTypeId> {
    ast_ty.filter(|&tid| matches!(ast.ty(tid), Some(AstType::Hole)))
}

/// Records `ty` as a block-local binding type hole (returning `None` for `ann`
/// so the RHS synthesizes its narrowest type); otherwise lowers `ty` normally.
pub(crate) fn lower_bind_ann_or_hole(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ty: Option<AstTypeId>,
    value: zed_syntax::ast::ExprId,
    span: Span,
    record_meta: bool,
) -> Option<(TypeId, Span)> {
    let tid = ty?;
    if is_ast_type_hole(inputs.ast, Some(tid)) {
        env.holes.bind_hole_types.insert(span, tid);
        return None;
    }
    let lowered =
        crate::ty_lower::lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid);
    if record_meta {
        crate::where_refine::record_bind_refinement(env, tid, span);
        crate::arrow_names::sites::record_bind_shape(env, tid, span, value);
    }
    Some((lowered, inputs.ast.type_span(tid).unwrap_or(span)))
}

/// If `stmt_span` had a binding type hole (`x: ? = rhs`), records the inferred
/// narrowest type `val_ty` and emits `E_TYPED_HOLE` with a verified repair.
pub(crate) fn finish_bind_hole_if_any(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    stmt_span: Span,
    val_ty: TypeId,
) {
    if let Some(hole_tid) = env.holes.bind_hole_types.remove(&stmt_span) {
        record_type_hole(env, inputs, hole_tid, val_ty, None);
    }
}

/// Checks an expression-position `?` hole against bidirectional `mode`,
/// records a [`TypedHoleRecord`], emits `E_TYPED_HOLE` with verified repairs,
/// and returns `expected` (or `any` under `Synth`) to prevent cascading errors.
pub(crate) fn check_expr_hole(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    mode: CheckMode,
    span: Span,
) -> TypeId {
    let expected = match mode {
        CheckMode::Check(t) => t,
        CheckMode::Synth => env.arena.any,
    };
    let surface_exp = to_surface_type(&mut env.arena, expected);
    let expected_str = format_type(&env.arena, inputs.interner, surface_exp);
    let enclosing = current_enclosing_name(env, inputs.interner);

    let mut top_idx = std::mem::take(&mut env.holes.top_hole_index);
    top_idx.ensure_built(env, inputs);
    let candidates = collect_in_scope_candidates(env, &top_idx, inputs, expected);
    env.holes.top_hole_index = top_idx;

    let repairs = build_expr_hole_repairs(env, inputs, expected, span, &candidates);
    let diag = build_expr_hole_diag(span, &expected_str, &candidates, repairs.clone());
    env.push_diag(diag);
    env.holes.records.push(TypedHoleRecord {
        span,
        kind: TypedHoleKind::Expr,
        enclosing_fn: enclosing,
        expected_type: expected_str,
        in_scope_candidates: candidates,
        repairs,
    });
    expected
}

/// Records a type-annotation `?` hole (`f(x: int) -> ? = ...` or `x: ? = ...`),
/// emits `E_TYPED_HOLE` with a verified repair replacing `?` with the canonical
/// inferred surface type, and stores a [`TypedHoleRecord`] (`TypedHoleKind::Type`).
pub(crate) fn record_type_hole(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ty_ast: AstTypeId,
    inferred: TypeId,
    enclosing_override: Option<SymId>,
) {
    let span = inputs.ast.type_span(ty_ast).unwrap_or_else(Span::synthetic);
    let surface_ty = to_surface_type(&mut env.arena, inferred);
    let canonical = format_type(&env.arena, inputs.interner, surface_ty);
    let enclosing = enclosing_override
        .and_then(|s| inputs.interner.resolve(s).map(str::to_owned))
        .unwrap_or_else(|| current_enclosing_name(env, inputs.interner));

    let mut repairs = Vec::new();
    if span_editable(span, inputs.source) {
        repairs.push(
            RepairOption::single(
                span,
                canonical.clone(),
                format!("replace `?` with `{canonical}`"),
            )
            .with_safety(RepairSafety::BehaviorPreserving),
        );
        if let Some(widened) = widened_carrier_name(&env.arena, surface_ty, &canonical) {
            repairs.push(
                RepairOption::single(
                    span,
                    widened.to_owned(),
                    format!("replace `?` with `{widened}`"),
                )
                .with_safety(RepairSafety::BehaviorPreserving),
            );
        }
    }

    let diag = DiagDoc {
        code: E_TYPED_HOLE.into(),
        severity: Severity::Error,
        headline: format!("typed hole `?` has inferred type `{canonical}`"),
        labels: vec![Label::primary(
            span,
            format!("replace `?` with inferred type `{canonical}`"),
        )],
        derivation: vec![DerivationStep::new(
            Some(span),
            format!("narrowest derived type is `{canonical}`"),
        )],
        notes: vec![format!(
            "fill the type annotation hole `?` with `{canonical}`"
        )],
        active_constraints: Vec::new(),
        target_blocker: None,
        repairs: repairs.clone(),
    };
    env.push_diag(diag);
    env.holes.records.push(TypedHoleRecord {
        span,
        kind: TypedHoleKind::Type,
        enclosing_fn: enclosing,
        expected_type: canonical,
        in_scope_candidates: Vec::new(),
        repairs,
    });
}

fn current_enclosing_name(env: &TypeEnv, interner: &Interner) -> String {
    env.holes
        .active_decl_name
        .or_else(|| {
            env.active_fn_def
                .and_then(|d| env.def_names.get(d).copied())
        })
        .and_then(|sym| interner.resolve(sym))
        .unwrap_or("")
        .to_owned()
}

fn collect_in_scope_candidates(
    env: &TypeEnv,
    top_idx: &TopHoleIndex,
    inputs: &CheckInputs<'_>,
    expected: TypeId,
) -> Vec<HoleCandidate> {
    let exp_mask = env.arena.carriers(expected);
    let mut chosen: BTreeMap<String, HoleCandidate> = BTreeMap::new();
    collect_local_candidates(env, inputs, expected, exp_mask, &mut chosen);
    if chosen.len() < MAX_HOLE_CANDIDATES {
        collect_top_candidates(env, top_idx, inputs, expected, exp_mask, &mut chosen);
    }
    chosen.into_values().collect()
}

fn collect_local_candidates(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    expected: TypeId,
    exp_mask: CarrierMask,
    chosen: &mut BTreeMap<String, HoleCandidate>,
) {
    let mut seen_names: FastHashSet<SymId> = FastHashSet::default();
    let mut local_raw: Vec<(&str, TypeId)> = Vec::new();
    for &(sym, def_id) in env.holes.local_scope_stack.iter().rev() {
        if !seen_names.insert(sym) {
            continue;
        }
        let Some(name) = inputs.interner.resolve(sym) else {
            continue;
        };
        if name == "_" || name.starts_with("__zed_") {
            continue;
        }
        if let Some(cand_ty) = env.effective_type(def_id)
            && carrier_subset(env.arena.carriers(cand_ty), exp_mask)
        {
            local_raw.push((name, cand_ty));
        }
    }
    local_raw.sort_unstable_by(|a, b| a.0.cmp(b.0));
    for (name, cand_ty) in local_raw {
        if chosen.len() >= MAX_HOLE_CANDIDATES {
            break;
        }
        if is_subtype(&env.arena, cand_ty, expected).unwrap_or(false) {
            let ty_str = format_type(&env.arena, inputs.interner, cand_ty);
            chosen.insert(
                name.to_owned(),
                HoleCandidate {
                    name: name.to_owned(),
                    ty: ty_str,
                    replacement: name.to_owned(),
                },
            );
        }
    }
}

fn collect_top_candidates(
    env: &TypeEnv,
    top_idx: &TopHoleIndex,
    inputs: &CheckInputs<'_>,
    expected: TypeId,
    exp_mask: CarrierMask,
    chosen: &mut BTreeMap<String, HoleCandidate>,
) {
    let mut try_bucket = |bucket: &[TopCandidateEntry]| {
        for entry in bucket {
            if chosen.len() >= MAX_HOLE_CANDIDATES {
                break;
            }
            if env.active_fn_def == Some(entry.def) {
                continue;
            }
            let display = if entry.is_zero_arg_fn {
                format!("{}()", entry.name)
            } else {
                entry.name.clone()
            };
            if chosen.contains_key(&display) {
                continue;
            }
            if carrier_subset(env.arena.carriers(entry.ty), exp_mask)
                && is_subtype(&env.arena, entry.ty, expected).unwrap_or(false)
            {
                let ty_str = format_type(&env.arena, inputs.interner, entry.ty);
                chosen.insert(
                    display.clone(),
                    HoleCandidate {
                        name: display.clone(),
                        ty: ty_str,
                        replacement: display,
                    },
                );
            }
        }
    };
    for c in exp_mask.iter() {
        if let Some(bucket) = top_idx.by_carrier.get(c as usize) {
            try_bucket(bucket);
        }
    }
    try_bucket(&top_idx.multi_carrier);
}

const fn carrier_subset(cand: CarrierMask, expected: CarrierMask) -> bool {
    !cand.is_empty() && (cand.bits() & !expected.bits()) == 0
}

fn build_expr_hole_diag(
    span: Span,
    expected_str: &str,
    candidates: &[HoleCandidate],
    repairs: Vec<RepairOption>,
) -> DiagDoc {
    let note = if !candidates.is_empty() {
        let listed: Vec<String> = candidates
            .iter()
            .map(|c| format!("`{}: {}`", c.name, c.ty))
            .collect();
        format!("compatible in-scope bindings: {}", listed.join(", "))
    } else {
        format!("no in-scope binding matches expected type `{expected_str}`")
    };
    DiagDoc {
        code: E_TYPED_HOLE.into(),
        severity: Severity::Error,
        headline: format!("typed hole `?` expects `{expected_str}`"),
        labels: vec![Label::primary(
            span,
            format!("expected `{expected_str}` here"),
        )],
        derivation: vec![DerivationStep::new(
            Some(span),
            format!("hole `?` has narrowest expected type `{expected_str}`"),
        )],
        notes: vec![note],
        active_constraints: Vec::new(),
        target_blocker: None,
        repairs,
    }
}
