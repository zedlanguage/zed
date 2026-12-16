//! Per-operator binary/unary transfer rules, exactness proof dispatch, argument-slot
//! mapping, callee resolution, and map/comparison warning helpers for `zed-check::inexact`.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, UnaryOp};
use zed_types::FloatKind;

use crate::env::TypedUnit;

use super::ast_parse::{
    expr_exact_const_rat, expr_finite_rat_bounds, expr_float_kind, expr_int_interval,
};
use super::diag::{diag_inexact_eq_warning, diag_inexact_map_key_warning};
use super::lattice::{
    ExactIntBinOp, is_exact_pow2_rat, is_int_op_proved_exact, is_pow2_scale_proved_exact,
    is_sterbenz_exact,
};
use super::{PrecisionLevel, PrecisionOriginKind, PrecisionTable};

pub(super) use super::transfer_call::{transfer_call, transfer_infix_call, transfer_method_call};

/// Evaluated precision state of a single expression during iterative flow analysis.
#[derive(Clone, Debug)]
pub(super) struct ValInfo {
    pub(super) level: PrecisionLevel,
    pub(super) origin: Option<super::OriginId>,
    pub(super) rounded_from_inexact: bool,
    pub(super) is_float: bool,
    pub(super) param_mask: u64,
}

impl ValInfo {
    pub(super) const fn exact(is_float: bool) -> Self {
        Self {
            level: PrecisionLevel::Exact,
            origin: None,
            rounded_from_inexact: false,
            is_float,
            param_mask: 0,
        }
    }

    pub(super) fn join_with(&self, other: &Self, table: &mut PrecisionTable) -> Self {
        let level = self.level.join(&other.level);
        let origin = table.origins.join(self.origin, other.origin);
        Self {
            level,
            origin,
            rounded_from_inexact: self.rounded_from_inexact || other.rounded_from_inexact,
            is_float: self.is_float || other.is_float,
            param_mask: self.param_mask | other.param_mask,
        }
    }
}

/// Evaluated call argument preserving its optional label and original expression handle.
#[derive(Clone, Debug)]
pub(super) struct CallArgEval {
    pub(super) label: Option<SymId>,
    pub(super) expr_id: Option<ExprId>,
    pub(super) val: ValInfo,
}

/// Shared read-only context passed into transfer and evaluation helpers.
pub(super) struct TransferCtx<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) resolved: &'a ResolvedUnit,
    pub(super) typed: &'a TypedUnit,
    pub(super) interner: &'a Interner,
    pub(super) quant_aliases: &'a FastHashSet<SymId>,
    pub(super) fn_by_name: &'a FastHashMap<SymId, Vec<DefId>>,
    pub(super) def_by_name: &'a FastHashMap<SymId, DefId>,
    pub(super) emit_diags: bool,
}

/// Maps each call argument (labeled or positional) to its formal parameter slot index.
///
/// Labeled arguments claim their matching formal slot first; unlabeled positional
/// arguments then fill the remaining unused formal slots in order.
#[must_use]
pub(crate) fn map_args_to_param_slots(
    param_names: &[Option<SymId>],
    arg_labels: &[Option<SymId>],
) -> Vec<Option<usize>> {
    let mut mapping = vec![None; arg_labels.len()];
    let mut used = vec![false; param_names.len()];
    if param_names.len() > 16 {
        // `zed-resolve` guarantees unique formal parameter names per callable; track rare
        // direct-caller duplicates in an auxiliary vec so the >16 path stays 100% equivalent
        // to the <=16 linear scan with zero extra allocation on distinct names.
        let mut by_name: FastHashMap<SymId, usize> = FastHashMap::default();
        let mut dup_slots: Vec<(SymId, usize)> = Vec::new();
        for (idx, p) in param_names.iter().enumerate() {
            if let Some(sym) = p {
                if by_name.contains_key(sym) {
                    dup_slots.push((*sym, idx));
                } else {
                    by_name.insert(*sym, idx);
                }
            }
        }
        for (i, lbl) in arg_labels.iter().enumerate() {
            if let Some(sym) = lbl
                && let Some(&first_slot) = by_name.get(sym)
            {
                let chosen = if !used[first_slot] {
                    Some(first_slot)
                } else {
                    dup_slots
                        .iter()
                        .find_map(|&(s, j)| (s == *sym && !used[j]).then_some(j))
                };
                if let Some(slot) = chosen {
                    used[slot] = true;
                    mapping[i] = Some(slot);
                }
            }
        }
    } else {
        for (i, lbl) in arg_labels.iter().enumerate() {
            if let Some(sym) = lbl
                && let Some(slot) = param_names
                    .iter()
                    .enumerate()
                    .find_map(|(j, p)| (!used[j] && *p == Some(*sym)).then_some(j))
            {
                used[slot] = true;
                mapping[i] = Some(slot);
            }
        }
    }
    let mut next_slot = 0usize;
    for (i, lbl) in arg_labels.iter().enumerate() {
        if lbl.is_some() {
            continue;
        }
        while next_slot < used.len() && used[next_slot] {
            next_slot += 1;
        }
        if next_slot < used.len() {
            used[next_slot] = true;
            mapping[i] = Some(next_slot);
            next_slot += 1;
        }
    }
    mapping
}

/// Resolves a direct `Expr::Call` target using `typed.selected_call` first (overloads/UFCS),
/// falling back to `Resolution::Single` and unique unit function name.
pub(super) fn resolve_call_def(
    ctx: &TransferCtx<'_>,
    expr_id: ExprId,
    callee_id: ExprId,
) -> Option<DefId> {
    if let Some(did) = ctx.typed.selected_call(expr_id) {
        return Some(did);
    }
    if let Some(Resolution::Single(did)) = ctx.resolved.expr_resolution(callee_id) {
        return Some(*did);
    }
    if let Some(Expr::Name(sym)) = ctx.ast.expr(callee_id)
        && let Some(cands) = ctx.fn_by_name.get(sym)
        && cands.len() == 1
    {
        return Some(cands[0]);
    }
    None
}

/// Resolves a `MethodCall`, `MutMethodCall`, or `InfixCall` target via `typed.selected_call`,
/// falling back to a unique unit function/method matching `name`.
pub(super) fn resolve_named_call_def(
    ctx: &TransferCtx<'_>,
    expr_id: ExprId,
    name: SymId,
) -> Option<DefId> {
    if let Some(did) = ctx.typed.selected_call(expr_id) {
        return Some(did);
    }
    if let Some(cands) = ctx.fn_by_name.get(&name)
        && cands.len() == 1
    {
        return Some(cands[0]);
    }
    None
}

/// Evaluates unary `-` (exact, §3.1.2) and `!` (non-numeric boundary -> `#exact`).
pub(super) fn transfer_unary(op: UnaryOp, val: ValInfo) -> ValInfo {
    match op {
        UnaryOp::Neg => val,
        UnaryOp::Not => ValInfo::exact(false),
    }
}

/// Evaluates binary operations, exactness proofs (§3.1.2), non-numeric stripping (§3.1.4),
/// and unconditional `==`/`!=` warnings (§3.2).
#[expect(
    clippy::too_many_arguments,
    reason = "binary precision transfer inspects AST operand IDs alongside evaluated operand states"
)]
pub(super) fn transfer_binary(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    expr_id: ExprId,
    op: BinOp,
    lhs_id: ExprId,
    rhs_id: ExprId,
    lhs: ValInfo,
    rhs: ValInfo,
) -> ValInfo {
    let span = ctx.ast.expr_span(expr_id).unwrap_or_else(Span::synthetic);
    match op {
        BinOp::Eq | BinOp::Ne => {
            if ctx.emit_diags && (lhs.level.is_inexact() || rhs.level.is_inexact()) {
                let joined_lvl = lhs.level.join(&rhs.level);
                let joined_orig = table.origins.join(lhs.origin, rhs.origin);
                let rounded = lhs.rounded_from_inexact || rhs.rounded_from_inexact;
                let doc = diag_inexact_eq_warning(
                    span,
                    op.as_str(),
                    &joined_lvl,
                    rounded,
                    &table.origins,
                    joined_orig,
                );
                table.warning_count += 1;
                table.diagnostics.push(doc);
            }
            ValInfo::exact(false)
        }
        BinOp::Lt
        | BinOp::Le
        | BinOp::Gt
        | BinOp::Ge
        | BinOp::In
        | BinOp::NotIn
        | BinOp::And
        | BinOp::Or
        | BinOp::ParAnd
        | BinOp::ParOr => ValInfo::exact(false),
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Pow => {
            let mut joined = lhs.join_with(&rhs, table);
            joined.rounded_from_inexact = false;
            let float_kind = expr_float_kind(ctx.ast, ctx.typed, expr_id, ctx.interner)
                .or_else(|| expr_float_kind(ctx.ast, ctx.typed, lhs_id, ctx.interner))
                .or_else(|| expr_float_kind(ctx.ast, ctx.typed, rhs_id, ctx.interner));
            if let Some(kind) = float_kind {
                joined.is_float = true;
                if !is_float_binop_proved_exact(ctx, op, lhs_id, rhs_id, kind) {
                    raise_to_ieee(
                        &mut joined,
                        table,
                        PrecisionOriginKind::RoundingOp,
                        span,
                        op.as_str(),
                    );
                }
            }
            joined
        }
        BinOp::IntDiv | BinOp::Mod | BinOp::Concat | BinOp::Reduce => {
            let mut joined = lhs.join_with(&rhs, table);
            joined.rounded_from_inexact = false;
            joined
        }
    }
}

/// Checks collection/map key expressions and emits `W_INEXACT_MAP_KEY` when an
/// inexact/`#approx`/`#quantized` float is used as a key (`§3.2`).
pub(super) fn check_map_key_warning(
    ctx: &TransferCtx<'_>,
    table: &mut PrecisionTable,
    key: &ValInfo,
    span: Span,
) {
    if ctx.emit_diags && key.is_float && key.level.is_inexact() {
        let doc = diag_inexact_map_key_warning(span, &key.level, &table.origins, key.origin);
        table.warning_count += 1;
        table.diagnostics.push(doc);
    }
}

pub(super) fn raise_to_ieee(
    val: &mut ValInfo,
    table: &mut PrecisionTable,
    kind: PrecisionOriginKind,
    span: Span,
    detail: &str,
) {
    if !val.level.is_inexact() {
        val.level = PrecisionLevel::Ieee;
    }
    let orig = table
        .origins
        .push_site(kind, span, val.level.clone(), detail, val.origin);
    val.origin = Some(orig);
}

pub(super) fn join_all_call_args(args: &[CallArgEval], table: &mut PrecisionTable) -> ValInfo {
    let mut acc = ValInfo::exact(false);
    for a in args {
        acc = acc.join_with(&a.val, table);
    }
    acc
}

fn is_float_binop_proved_exact(
    ctx: &TransferCtx<'_>,
    op: BinOp,
    lhs_id: ExprId,
    rhs_id: ExprId,
    kind: FloatKind,
) -> bool {
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul => {
            check_int_or_sterbenz_exact(ctx, op, lhs_id, rhs_id, kind)
                || (op == BinOp::Mul && check_pow2_mul_exact(ctx, lhs_id, rhs_id, kind))
        }
        BinOp::Div => expr_exact_const_rat(ctx.ast, rhs_id, ctx.interner)
            .and_then(|r| is_exact_pow2_rat(&r))
            .is_some_and(|k| {
                expr_finite_rat_bounds(ctx.ast, ctx.typed, lhs_id, ctx.interner)
                    .is_some_and(|(al, ah)| is_pow2_scale_proved_exact(&al, &ah, k, true, kind))
            }),
        _ => false,
    }
}

fn check_int_or_sterbenz_exact(
    ctx: &TransferCtx<'_>,
    op: BinOp,
    lhs_id: ExprId,
    rhs_id: ExprId,
    kind: FloatKind,
) -> bool {
    if let (Some(l_iv), Some(r_iv)) = (
        expr_int_interval(ctx.ast, ctx.typed, lhs_id, ctx.interner),
        expr_int_interval(ctx.ast, ctx.typed, rhs_id, ctx.interner),
    ) {
        let iop = match op {
            BinOp::Add => ExactIntBinOp::Add,
            BinOp::Sub => ExactIntBinOp::Sub,
            _ => ExactIntBinOp::Mul,
        };
        if is_int_op_proved_exact(iop, &l_iv, &r_iv, kind) {
            return true;
        }
    }
    op == BinOp::Sub
        && expr_finite_rat_bounds(ctx.ast, ctx.typed, lhs_id, ctx.interner)
            .zip(expr_finite_rat_bounds(
                ctx.ast,
                ctx.typed,
                rhs_id,
                ctx.interner,
            ))
            .is_some_and(|((al, ah), (bl, bh))| is_sterbenz_exact(&al, &ah, &bl, &bh))
}

fn check_pow2_mul_exact(
    ctx: &TransferCtx<'_>,
    lhs_id: ExprId,
    rhs_id: ExprId,
    kind: FloatKind,
) -> bool {
    let rhs_pow2 = expr_exact_const_rat(ctx.ast, rhs_id, ctx.interner)
        .and_then(|r| is_exact_pow2_rat(&r))
        .is_some_and(|k| {
            expr_finite_rat_bounds(ctx.ast, ctx.typed, lhs_id, ctx.interner)
                .is_some_and(|(al, ah)| is_pow2_scale_proved_exact(&al, &ah, k, false, kind))
        });
    rhs_pow2
        || expr_exact_const_rat(ctx.ast, lhs_id, ctx.interner)
            .and_then(|r| is_exact_pow2_rat(&r))
            .is_some_and(|k| {
                expr_finite_rat_bounds(ctx.ast, ctx.typed, rhs_id, ctx.interner)
                    .is_some_and(|(bl, bh)| is_pow2_scale_proved_exact(&bl, &bh, k, false, kind))
            })
}

#[cfg(test)]
mod tests {
    use zed_hash::{FastHashMap, FastHashSet};
    use zed_intern::Interner;
    use zed_resolve::{DefId, resolve_unit};
    use zed_span::{FileId, Span};
    use zed_syntax::{
        ast::{BinOp, Expr},
        parse_module,
    };
    use zed_types::FloatKind;

    use crate::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};

    use super::{
        TransferCtx, is_float_binop_proved_exact, map_args_to_param_slots, resolve_call_def,
    };

    #[test]
    fn wide_param_mapping_handles_duplicate_labels_and_positionals() {
        let mut interner = Interner::new();
        let dup = interner.intern("dup");
        let p0 = interner.intern("p0");
        let mut params: Vec<Option<_>> = (0..18)
            .map(|i| Some(interner.intern(&format!("p{i}"))))
            .collect();
        params[2] = Some(dup);
        params[5] = None;
        params[15] = Some(dup);
        let labels = vec![Some(p0), Some(dup), Some(dup), Some(dup), None];
        let mapped = map_args_to_param_slots(&params, &labels);
        assert_eq!(mapped, vec![Some(0), Some(2), Some(15), None, Some(1)]);
        // Excess positional arguments past parameter count map to None.
        let excess = map_args_to_param_slots(&[Some(p0)], &[None, None]);
        assert_eq!(excess, vec![Some(0), None]);
    }

    #[test]
    fn exact_int_float_ops_and_unique_name_call_fallback() {
        let mut interner = Interner::new();
        let mut parsed = parse_module(FileId(0), "", &mut interner);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let typed = check_unit_with_config(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            None,
            CheckConfig::default(),
        );
        let s = Span::synthetic();
        let s10 = interner.intern("10");
        let s20 = interner.intern("20");
        let s4096 = interner.intern("4096");
        let suniq = interner.intern("uniq");
        let e10 = parsed.arena.alloc_expr(Expr::Int(s10), s);
        let e20 = parsed.arena.alloc_expr(Expr::Int(s20), s);
        let e4096 = parsed.arena.alloc_expr(Expr::Int(s4096), s);
        let e_uniq = parsed.arena.alloc_expr(Expr::Name(suniq), s);

        let quant_aliases = FastHashSet::default();
        let mut fn_by_name = FastHashMap::default();
        fn_by_name.insert(suniq, vec![DefId(99)]);
        let def_by_name = FastHashMap::default();
        let ctx = TransferCtx {
            ast: &parsed.arena,
            resolved: &resolved,
            typed: &typed,
            interner: &interner,
            quant_aliases: &quant_aliases,
            fn_by_name: &fn_by_name,
            def_by_name: &def_by_name,
            emit_diags: true,
        };
        assert!(is_float_binop_proved_exact(
            &ctx,
            BinOp::Add,
            e10,
            e20,
            FloatKind::F64
        ));
        assert!(is_float_binop_proved_exact(
            &ctx,
            BinOp::Sub,
            e20,
            e10,
            FloatKind::F64
        ));
        assert!(is_float_binop_proved_exact(
            &ctx,
            BinOp::Mul,
            e10,
            e20,
            FloatKind::F64
        ));
        assert!(!is_float_binop_proved_exact(
            &ctx,
            BinOp::Mul,
            e4096,
            e4096,
            FloatKind::F16
        ));
        assert_eq!(resolve_call_def(&ctx, e_uniq, e_uniq), Some(DefId(99)));
    }
}
