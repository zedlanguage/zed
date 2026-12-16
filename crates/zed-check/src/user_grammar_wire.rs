//! End-to-end surface typechecking and `ZUG1` dispatch for embedded PEG user
//! grammars (`R7-03b/user-grammar`, `design/02-02 §7`).

#![forbid(unsafe_code)]

mod register;

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_syntax::user_grammar::{GrammarMode, RuleKind};
use zed_types::{TypeId, extract_atoms, is_subtype, without_atoms};

use crate::calls::ResolvedCallArg;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

pub(crate) use self::register::register_unit_grammars;

/// Permanent diagnostic code emitted when an embedded `grammar { ... }`
/// declaration fails parse, nullability, guarded LR, binary layout, or
/// bijective emission-disjointness verification.
pub const E_USER_GRAMMAR_INVALID: &str = "E_USER_GRAMMAR_INVALID";

/// Kind of lowered runtime grammar operation on an expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GrammarOpKind {
    /// `Rule.parseText(str)` or `Rule.parseBytes(bytes)`.
    Parse,
    /// `doc.serializeText` / `doc.serializeText()` / `Rule.serializeText(doc)` / `serializeBytes`.
    Serialize,
    /// `Rule.parseTextRecovering(str[, delim])`.
    ParseRecover,
}

/// Checked call-site lowering descriptor stored on [`crate::TypedUnit`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GrammarOpCall {
    /// Operation kind.
    pub kind: GrammarOpKind,
    /// Zero-based rule index inside [`UnitGrammarTable::zug1_blob`].
    pub rule_idx: u32,
    /// `true` when invoked via static `TypeName.method(...)` rather than instance receiver.
    pub is_static: bool,
    /// `true` when invoked as 0-arg property `doc.serializeText` / `doc.serializeBytes`.
    pub is_field_prop: bool,
}

/// Verified per-rule semantic metadata registered on [`TypeEnv`] / [`crate::TypedUnit`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedGrammarRule {
    /// Zero-based index inside the unit's compiled `ZUG1` blob.
    pub rule_idx: u32,
    /// Unit symbol of the rule (`struct` or `type` name).
    pub name: SymId,
    /// Associated resolver `DefId`, if present.
    pub def_id: Option<DefId>,
    /// Verified rule kind.
    pub kind: RuleKind,
    /// Strict grammar mode (`Text` or `Binary`).
    pub mode: GrammarMode,
    /// Semantic Zed type of parsed values produced by this rule.
    pub value_ty: TypeId,
    /// Source declaration span.
    pub span: Span,
}

/// Compiled unit-wide embedded PEG grammar table stored on [`TypeEnv`] / [`crate::TypedUnit`].
#[derive(Clone, Debug, Default)]
pub struct UnitGrammarTable {
    /// Encoded `ZUG1` bytecode blob shared by all grammar ops in this unit.
    pub zug1_blob: Vec<u8>,
    /// Verified rules in declaration order.
    pub rules: Vec<CheckedGrammarRule>,
    /// `O(1)` lookup by interned rule name symbol.
    pub by_name: FastHashMap<SymId, u32>,
    /// `O(1)` lookup by nominal struct/type `DefId`.
    pub by_def: FastHashMap<DefId, u32>,
    /// `O(1)` lookup by semantic value [`TypeId`].
    pub by_ty: FastHashMap<TypeId, u32>,
    /// Pre-constructed `#syntaxError({ pos: int, expected: Utf8String })` atom type.
    pub syntax_error_ty: Option<TypeId>,
}

impl UnitGrammarTable {
    /// Returns `true` iff this unit declared zero verified grammar rules.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.rules.is_empty()
    }

    /// Looks up a rule by interned name symbol.
    #[must_use]
    pub fn rule_by_name(&self, sym: SymId) -> Option<&CheckedGrammarRule> {
        self.by_name
            .get(&sym)
            .and_then(|&idx| self.rules.get(idx as usize))
    }

    /// Looks up a rule by nominal struct/type [`DefId`].
    #[must_use]
    pub fn rule_by_def(&self, def_id: DefId) -> Option<&CheckedGrammarRule> {
        self.by_def
            .get(&def_id)
            .and_then(|&idx| self.rules.get(idx as usize))
    }

    /// Resolves the grammar rule for an instance value of type `ty`.
    #[must_use]
    pub fn rule_for_value_ty(&self, ty: TypeId) -> Option<&CheckedGrammarRule> {
        self.by_ty
            .get(&ty)
            .and_then(|&idx| self.rules.get(idx as usize))
    }
}

/// Returns `true` when `receiver.method(...)` is a static grammar method call.
pub(crate) fn is_grammar_static_method(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    receiver: ExprId,
    method: SymId,
) -> bool {
    if env.r7.user_grammars.is_empty() {
        return false;
    }
    let Some(Expr::Name(sym)) = inputs.ast.expr(receiver) else {
        return false;
    };
    env.r7.user_grammars.rule_by_name(*sym).is_some()
        && matches!(
            inputs.interner.resolve(method),
            Some(
                "parseText"
                    | "parseTextRecovering"
                    | "parseBytes"
                    | "serializeText"
                    | "serializeBytes"
            )
        )
}

/// Typechecks a static grammar method call (`TypeName.parseText(...)`, etc.).
pub(crate) fn try_check_grammar_static_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    receiver: ExprId,
    method: SymId,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let Expr::Name(type_sym) = inputs.ast.expr(receiver)? else {
        return None;
    };
    let rule = env.r7.user_grammars.rule_by_name(*type_sym)?.clone();
    let mname = inputs.interner.resolve(method)?;
    let recv_span = inputs.ast.expr_span(receiver).unwrap_or(span);
    env.resolved_builtin_spans.insert(recv_span);
    env.resolved_builtin_spans.insert(span);
    match mname {
        "parseText" => Some(check_parse_call(
            env,
            inputs,
            call_id,
            &rule,
            GrammarMode::Text,
            args,
            span,
        )),
        "parseBytes" => Some(check_parse_call(
            env,
            inputs,
            call_id,
            &rule,
            GrammarMode::Binary,
            args,
            span,
        )),
        "parseTextRecovering" => Some(check_parse_recover_call(env, call_id, &rule, args, span)),
        "serializeText" => Some(check_static_serialize(
            env,
            call_id,
            &rule,
            GrammarMode::Text,
            env.arena.str_ty,
            args,
            span,
        )),
        "serializeBytes" => Some(check_static_serialize(
            env,
            call_id,
            &rule,
            GrammarMode::Binary,
            env.arena.bytes_ty,
            args,
            span,
        )),
        _ => None,
    }
}

fn check_parse_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    rule: &CheckedGrammarRule,
    mode: GrammarMode,
    args: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    let input_ty = match mode {
        GrammarMode::Text => env.arena.str_ty,
        GrammarMode::Binary => env.arena.bytes_ty,
    };
    let syntax_err = env
        .r7
        .user_grammars
        .syntax_error_ty
        .unwrap_or(env.arena.any_atom);
    if rule.mode != mode
        || args.len() != 1
        || !is_subtype(&env.arena, args[0].ty, input_ty).unwrap_or(false)
    {
        env.push_diag(DiagDoc::error(
            E_USER_GRAMMAR_INVALID,
            span,
            "grammar parse call mode or argument type mismatch",
        ));
        return env.arena.never;
    }
    env.r7.grammar_ops.insert(
        call_id,
        GrammarOpCall {
            kind: GrammarOpKind::Parse,
            rule_idx: rule.rule_idx,
            is_static: true,
            is_field_prop: false,
        },
    );
    if let Some(def_id) = rule.def_id {
        crate::member_res::record_ctor_origin(env, inputs, call_id, def_id);
    }
    env.arena.union([rule.value_ty, syntax_err])
}

fn check_parse_recover_call(
    env: &mut TypeEnv,
    call_id: ExprId,
    rule: &CheckedGrammarRule,
    args: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    let syntax_err = env
        .r7
        .user_grammars
        .syntax_error_ty
        .unwrap_or(env.arena.any_atom);
    let ok = rule.mode == GrammarMode::Text
        && (args.len() == 1 || args.len() == 2)
        && args
            .iter()
            .all(|a| is_subtype(&env.arena, a.ty, env.arena.str_ty).unwrap_or(false));
    if !ok {
        env.push_diag(DiagDoc::error(
            E_USER_GRAMMAR_INVALID,
            span,
            "`parseTextRecovering` requires a text grammar rule and 1 or 2 `Utf8String` arguments",
        ));
        return env.arena.never;
    }
    env.r7.grammar_ops.insert(
        call_id,
        GrammarOpCall {
            kind: GrammarOpKind::ParseRecover,
            rule_idx: rule.rule_idx,
            is_static: true,
            is_field_prop: false,
        },
    );
    let elem = env.arena.union([rule.value_ty, syntax_err]);
    env.arena.array(elem)
}

fn check_static_serialize(
    env: &mut TypeEnv,
    call_id: ExprId,
    rule: &CheckedGrammarRule,
    mode: GrammarMode,
    ret_ty: TypeId,
    args: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    let pure_arg = args.first().map(|a| without_atoms(&mut env.arena, a.ty));
    if rule.mode != mode
        || args.len() != 1
        || !pure_arg.is_some_and(|p| is_subtype(&env.arena, p, rule.value_ty).unwrap_or(false))
    {
        env.push_diag(DiagDoc::error(
            E_USER_GRAMMAR_INVALID,
            span,
            "grammar serialize call mode, arity, or argument type mismatch",
        ));
        return env.arena.never;
    }
    env.r7.grammar_ops.insert(
        call_id,
        GrammarOpCall {
            kind: GrammarOpKind::Serialize,
            rule_idx: rule.rule_idx,
            is_static: true,
            is_field_prop: false,
        },
    );
    let atoms = extract_atoms(&mut env.arena, args[0].ty);
    if atoms == env.arena.never {
        ret_ty
    } else {
        env.arena.union([ret_ty, atoms])
    }
}

/// Convenience field-property entrypoint for `doc.serializeText` / `doc.serializeBytes`.
pub(crate) fn try_check_grammar_field(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    field: SymId,
    recv_ty: TypeId,
    span: Span,
) -> Option<TypeId> {
    let recv_expr = match inputs.ast.expr(id) {
        Some(Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. }) => Some(*receiver),
        _ => None,
    };
    try_check_grammar_instance_serialize(env, inputs, id, field, recv_expr, recv_ty, true, span)
}

/// Typechecks a zero-argument instance `doc.serializeText` / `doc.serializeText()` /
/// `doc.serializeBytes` / `doc.serializeBytes()` property or method call.
#[expect(
    clippy::too_many_arguments,
    reason = "instance grammar serialize threads check context, receiver expr/type, and call-site metadata"
)]
pub(crate) fn try_check_grammar_instance_serialize(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    expr_id: ExprId,
    method: SymId,
    recv_expr: Option<ExprId>,
    recv_ty: TypeId,
    is_field_prop: bool,
    span: Span,
) -> Option<TypeId> {
    if env.r7.user_grammars.is_empty() {
        return None;
    }
    let want_mode = match inputs.interner.resolve(method)? {
        "serializeText" => GrammarMode::Text,
        "serializeBytes" => GrammarMode::Binary,
        _ => return None,
    };
    let pure = without_atoms(&mut env.arena, recv_ty);
    let nominal_rule = recv_expr
        .and_then(|re| crate::member_res::resolve_expr_struct_origin(env, inputs, re, Some(pure)))
        .and_then(|sdef| env.r7.user_grammars.rule_by_def(sdef))
        .filter(|r| r.mode == want_mode);
    let rule = nominal_rule
        .or_else(|| {
            env.r7
                .user_grammars
                .rule_for_value_ty(pure)
                .filter(|r| r.mode == want_mode)
        })
        .or_else(|| {
            env.r7.user_grammars.rules.iter().rev().find(|r| {
                r.mode == want_mode && is_subtype(&env.arena, pure, r.value_ty).unwrap_or(false)
            })
        })?
        .clone();
    env.resolved_builtin_spans.insert(span);
    env.r7.grammar_ops.insert(
        expr_id,
        GrammarOpCall {
            kind: GrammarOpKind::Serialize,
            rule_idx: rule.rule_idx,
            is_static: false,
            is_field_prop,
        },
    );
    let base_ret = if want_mode == GrammarMode::Text {
        env.arena.str_ty
    } else {
        env.arena.bytes_ty
    };
    let atoms = extract_atoms(&mut env.arena, recv_ty);
    Some(if atoms == env.arena.never {
        base_ret
    } else {
        env.arena.union([base_ret, atoms])
    })
}
