//! Carrier detection, operation-family scanning, and `prefer:` / `strategy:` /
//! declared-target compatibility rules for `@approx` sites (`design/04-05 §4.2`,
//! `§5`, `§6`, `§7`, `§8.4`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Rat;
use zed_syntax::ast::{
    AstArena, BinOp, Decl, DeclId, Expr, ExprId, Type as AstType, TypeId as AstTypeId,
};
use zed_types::quant::{FixedSpec, QuantSpec};
use zed_types::{FloatKind, TypeNode};

use crate::effects::{EffectTable, push_non_block_children, push_stmt_body_exprs};
use crate::env::TypedUnit;
use crate::error_bounds::NumericCarrier;
use crate::inexact::{ApproxBounds, PrecisionLevel};
use crate::quant::{QuantCarrierType, parse_ast_quant_or_fixed_type};

use super::spec::{ToleranceValue, classify_tolerance};
use super::{ApproxAnnotSpec, ApproxPreferHint, ApproxStrategy};

/// Resolved top-level `Fixed(m, n)` and `Quant(...)` type aliases.
#[derive(Default)]
pub(super) struct TargetAliases {
    fixed: FastHashMap<SymId, FixedSpec>,
    quant: FastHashMap<SymId, QuantSpec>,
}

/// Collects direct and chained top-level `Fixed`/`Quant` type aliases iteratively.
pub(super) fn collect_target_aliases(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> TargetAliases {
    let mut pending = Vec::new();
    for &raw in top_decls {
        let mut did = raw;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
            did = *decl;
        }
        if let Some(Decl::TypeAlias { name, ty, .. }) = ast.decl(did) {
            pending.push((*name, *ty));
        }
    }
    let mut out = TargetAliases::default();
    let mut done = vec![false; pending.len()];
    loop {
        let mut changed = false;
        for (i, &(name, tid)) in pending.iter().enumerate() {
            if done[i] {
                continue;
            }
            if let Ok(Some(kind)) =
                parse_ast_quant_or_fixed_type(ast, tid, interner, &out.fixed, &out.quant)
            {
                match kind {
                    QuantCarrierType::Fixed(fs) => {
                        out.fixed.insert(name, fs);
                    }
                    QuantCarrierType::Quant(qs) | QuantCarrierType::QuantTensor(qs) => {
                        out.quant.insert(name, qs);
                    }
                }
                done[i] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    out
}

/// Operation families present in an annotated expression.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct OpFamilies {
    pub(super) matmul: bool,
    pub(super) transcendental: bool,
    pub(super) div_sqrt: bool,
}

/// Declared `Fixed(m, n)` / `Quant(...)` result target of the enclosing function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum DeclaredTarget {
    None,
    Fixed,
    Quant,
}

/// Numeric (scalar or tensor-element) carrier of `eid` from the checked type
/// (`None` when non-numeric or unknown). Unwraps arrays and morphisms iteratively.
pub(super) fn site_carrier(typed: &TypedUnit, eid: ExprId) -> Option<NumericCarrier> {
    carrier_of_type(typed, typed.expr_type(eid)?)
}

/// Numeric carrier of a callable definition's declared return type.
pub(super) fn def_ret_carrier(
    typed: &TypedUnit,
    def: zed_resolve::DefId,
) -> Option<NumericCarrier> {
    match typed.arena.get(typed.def_type(def)?)? {
        TypeNode::Fn { ret, .. } => carrier_of_type(typed, *ret),
        _ => None,
    }
}

fn carrier_of_type(typed: &TypedUnit, mut tid: zed_types::TypeId) -> Option<NumericCarrier> {
    for _ in 0..16 {
        match typed.arena.get(tid)? {
            TypeNode::Float(fd) => {
                return Some(match fd.kind() {
                    FloatKind::F16 => NumericCarrier::F16,
                    FloatKind::Bf16 => NumericCarrier::Bf16,
                    FloatKind::F32 => NumericCarrier::F32,
                    FloatKind::F64 => NumericCarrier::F64,
                });
            }
            TypeNode::Int(_) | TypeNode::Rat => return Some(NumericCarrier::Exact),
            TypeNode::Array { elem, .. } => tid = *elem,
            TypeNode::Morphism { val, .. } => tid = *val,
            TypeNode::Union(members) => {
                tid = *members.iter().find(|m| {
                    !matches!(
                        typed.arena.get(**m),
                        Some(TypeNode::Atom(_) | TypeNode::AtomPayload { .. } | TypeNode::AnyAtom)
                    )
                })?;
            }
            _ => return None,
        }
    }
    None
}

fn is_non_numeric_leaf(node: &TypeNode) -> bool {
    matches!(
        node,
        TypeNode::Bool
            | TypeNode::BoolLit(_)
            | TypeNode::Utf8String
            | TypeNode::Bytes
            | TypeNode::Atom(_)
            | TypeNode::AtomPayload { .. }
            | TypeNode::AnyAtom
            | TypeNode::Unit
            | TypeNode::Fn { .. }
            | TypeNode::Record(_)
            | TypeNode::Tuple(_)
            | TypeNode::Set(_)
    )
}

/// `true` when the checked type of `eid` is definitely non-numeric (including
/// strings, atom payloads, non-numeric unions, and non-numeric arrays/morphisms).
pub(super) fn is_clearly_non_numeric(typed: &TypedUnit, eid: ExprId) -> bool {
    let Some(mut tid) = typed.expr_type(eid) else {
        return false;
    };
    for _ in 0..16 {
        let Some(node) = typed.arena.get(tid) else {
            return false;
        };
        match node {
            TypeNode::Array { elem, .. } => tid = *elem,
            TypeNode::Morphism { val, .. } => tid = *val,
            TypeNode::Union(members) => {
                return !members.is_empty()
                    && members
                        .iter()
                        .all(|m| typed.arena.get(*m).is_some_and(is_non_numeric_leaf));
            }
            other => return is_non_numeric_leaf(other),
        }
    }
    false
}

fn is_transcendental(name: &str) -> bool {
    matches!(
        name,
        "exp"
            | "exp2"
            | "expm1"
            | "log"
            | "log2"
            | "log10"
            | "log1p"
            | "sin"
            | "cos"
            | "tan"
            | "atan"
            | "atan2"
            | "asin"
            | "acos"
            | "pow"
            | "tanh"
            | "sigmoid"
            | "gelu"
            | "silu"
            | "erf"
            | "softmax"
            | "layernorm"
            | "rmsnorm"
            | "sinh"
            | "cosh"
    )
}

fn is_div_sqrt(name: &str) -> bool {
    matches!(name, "sqrt" | "rsqrt" | "recip" | "norm" | "hypot" | "inv")
}

fn classify_name(name: &str, out: &mut OpFamilies) {
    if matches!(name, "matmul" | "dot" | "solve") {
        out.matmul = true;
    } else if is_transcendental(name) {
        out.transcendental = true;
    } else if is_div_sqrt(name) {
        out.div_sqrt = true;
    }
}

/// Iteratively scans live operations in the annotated expression subtree (`O(|subtree|)`).
pub(super) fn scan_op_families(
    ast: &AstArena,
    effects: &EffectTable,
    interner: &Interner,
    root: ExprId,
) -> OpFamilies {
    let mut out = OpFamilies::default();
    let mut stack = vec![root];
    let mut kids = Vec::new();
    while let Some(eid) = stack.pop() {
        if effects.is_branch_dead(eid) {
            continue;
        }
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Call { callee, .. } => {
                if let Some(Expr::Name(s)) = ast.expr(*callee)
                    && let Some(n) = interner.resolve(*s)
                {
                    classify_name(n, &mut out);
                }
            }
            Expr::MethodCall { method, .. }
            | Expr::MutMethodCall { method, .. }
            | Expr::InfixCall { op: method, .. } => {
                if let Some(n) = interner.resolve(*method) {
                    classify_name(n, &mut out);
                }
            }
            Expr::Binary { op: BinOp::Div, .. } => out.div_sqrt = true,
            _ => {}
        }
        push_expr_children(ast, expr, &mut stack, &mut kids);
    }
    out
}

/// Pushes every child expression of `expr`, including block statements and lambda bodies.
pub(super) fn push_expr_children(
    ast: &AstArena,
    expr: &Expr,
    stack: &mut Vec<ExprId>,
    scratch: &mut Vec<ExprId>,
) {
    match expr {
        Expr::Block { stmts, tail } => {
            stack.extend(*tail);
            for &sid in stmts.iter().rev() {
                push_stmt_body_exprs(ast, sid, stack);
            }
        }
        Expr::Lambda { params, body } => {
            stack.push(*body);
            stack.extend(params.iter().filter_map(|p| p.default));
        }
        Expr::Loop { body, .. } => stack.push(*body),
        _ => {
            scratch.clear();
            push_non_block_children(expr, scratch);
            stack.extend(scratch.iter().rev().copied());
        }
    }
}

/// Returns a reason when `strategy` names an inapplicable lowering family.
pub(super) fn strategy_mismatch(
    strategy: ApproxStrategy,
    ops: OpFamilies,
    carrier: Option<NumericCarrier>,
    prefer: Option<ApproxPreferHint>,
    target: DeclaredTarget,
) -> Option<&'static str> {
    let float = matches!(
        carrier,
        Some(
            NumericCarrier::F16
                | NumericCarrier::Bf16
                | NumericCarrier::F32
                | NumericCarrier::F64
                | NumericCarrier::ExtFloat(_)
        )
    );
    let elementary = ops.transcendental || ops.div_sqrt;
    match strategy {
        ApproxStrategy::Auto => None,
        ApproxStrategy::Strassen if !(ops.matmul && float) => {
            Some("`#strassen` applies only to float `matmul`/`dot`/`solve` calls")
        }
        ApproxStrategy::Ozaki2
            if !(ops.matmul
                && carrier == Some(NumericCarrier::F64)
                && prefer != Some(ApproxPreferHint::Fixed)) =>
        {
            Some("`#ozaki2` emulates `f64` matrix products and requires an `f64` `matmul`")
        }
        ApproxStrategy::Tf32
            if !(ops.matmul
                && carrier == Some(NumericCarrier::F32)
                && prefer != Some(ApproxPreferHint::Fixed)) =>
        {
            Some("`#tf32` applies only to `f32` `matmul` calls")
        }
        ApproxStrategy::Cordic | ApproxStrategy::Schraudolph if !ops.transcendental => {
            Some("this strategy lowers transcendental functions only")
        }
        ApproxStrategy::Newton if !ops.div_sqrt => {
            Some("`#newton` refines reciprocal, division, and square-root estimates only")
        }
        ApproxStrategy::Poly | ApproxStrategy::Lut | ApproxStrategy::Pwl if !elementary => {
            Some("polynomial/table/piecewise lowerings require an elementary function or division")
        }
        ApproxStrategy::Quantize
            if !(prefer.is_some_and(ApproxPreferHint::is_quantized)
                || target == DeclaredTarget::Quant) =>
        {
            Some("`#quantize` requires a quantized `prefer:` format or a `Quant(...)` result")
        }
        _ => None,
    }
}

/// Returns a reason when `prefer:` cannot satisfy a relative-only budget.
pub(super) fn prefer_unsatisfiable(spec: &ApproxAnnotSpec) -> Option<String> {
    let prefer = spec.prefer?;
    let bits = prefer.format_precision_bits()?;
    let rel = spec.rel_err.as_ref()?;
    if spec.abs_err.is_some() {
        return None;
    }
    let step = crate::error_bounds::rat_inv_pow2(bits);
    (*rel < step).then(|| {
        format!("preferred format resolves only 2^-{bits} ({step}) relative steps; relErr {rel} falls back to the strict carrier")
    })
}

/// Classifies the declared AST return type of the enclosing function, resolving aliases.
pub(super) fn declared_target(
    ast: &AstArena,
    interner: &Interner,
    ret_ty: Option<AstTypeId>,
    aliases: &TargetAliases,
) -> DeclaredTarget {
    let Some(tid) = ret_ty else {
        return DeclaredTarget::None;
    };
    match parse_ast_quant_or_fixed_type(ast, tid, interner, &aliases.fixed, &aliases.quant) {
        Ok(Some(QuantCarrierType::Fixed(_))) => DeclaredTarget::Fixed,
        Ok(Some(QuantCarrierType::Quant(_) | QuantCarrierType::QuantTensor(_))) => {
            DeclaredTarget::Quant
        }
        _ => DeclaredTarget::None,
    }
}

/// Returns a reason when `prefer:` conflicts with the declared result target.
pub(super) fn target_conflict(
    prefer: Option<ApproxPreferHint>,
    target: DeclaredTarget,
) -> Option<&'static str> {
    let p = prefer?;
    match target {
        DeclaredTarget::Fixed if p.is_float_format() || p.is_quantized() => Some(
            "a `Fixed(m, n)` result is an exact integer carrier and cannot prefer a float or quantized format",
        ),
        DeclaredTarget::Quant if p == ApproxPreferHint::Fixed => {
            Some("a `Quant(...)` result cannot be auto-integerized with `prefer: #fixed`")
        }
        _ => None,
    }
}

/// `true` when the declared return type demands a stricter precision upper bound
/// (`inexact(false)`, `precision(#exact|#ieee)`, or tighter `#approx(...)`) than `spec`.
pub(super) fn return_precision_conflict(
    ast: &AstArena,
    interner: &Interner,
    ret_ty: Option<AstTypeId>,
    spec: &ApproxAnnotSpec,
) -> bool {
    let Some(root) = ret_ty else {
        return false;
    };
    let actual = spec.precision();
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if let Some(facets) = ast.type_facets(tid) {
            for f in facets {
                if let Some(upper) = parse_return_upper_bound(ast, interner, f)
                    && !actual.le(&upper)
                {
                    return true;
                }
            }
        }
        if let Some(AstType::Array(inner) | AstType::Range { base: inner, .. }) = ast.ty(tid) {
            stack.push(*inner);
        }
    }
    false
}

fn parse_return_upper_bound(
    ast: &AstArena,
    interner: &Interner,
    f: &zed_syntax::ast::TypeFacet,
) -> Option<PrecisionLevel> {
    let first = f.args.first().and_then(|a| a.value)?;
    match interner.resolve(f.facet)? {
        "inexact" => {
            matches!(ast.expr(first), Some(Expr::Bool(false))).then_some(PrecisionLevel::Exact)
        }
        "precision" => match ast.expr(first) {
            Some(Expr::Atom(s) | Expr::Name(s)) => {
                match interner.resolve(*s)?.trim_start_matches('#') {
                    "exact" => Some(PrecisionLevel::Exact),
                    "ieee" => Some(PrecisionLevel::Ieee),
                    _ => None,
                }
            }
            Some(Expr::Call { callee, args }) => {
                let Some(Expr::Atom(s) | Expr::Name(s)) = ast.expr(*callee) else {
                    return None;
                };
                if interner.resolve(*s)?.trim_start_matches('#') != "approx" {
                    return None;
                }
                let mut rel = None;
                let mut abs = None;
                for arg in args {
                    let lbl = arg.label.and_then(|l| interner.resolve(l));
                    let Some(v) = arg.value else { continue };
                    let ToleranceValue::Finite(r) = classify_tolerance(ast, interner, v) else {
                        continue;
                    };
                    if lbl == Some("relErr") {
                        rel = Some(r);
                    } else if lbl == Some("absErr") {
                        abs = Some(r);
                    }
                }
                Some(PrecisionLevel::Approx(ApproxBounds::new(rel, abs)))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Unit roundoff and underflow floor violations for `spec` on `carrier`.
pub(super) fn below_roundoff(spec: &ApproxAnnotSpec, carrier: NumericCarrier) -> Option<String> {
    if let Some(rel) = &spec.rel_err {
        let u = carrier.unit_roundoff();
        if *rel < u {
            return Some(format!(
                "relErr {rel} is below the `{}` unit roundoff {u}",
                carrier.label()
            ));
        }
    }
    if let Some(abs) = &spec.abs_err {
        let floor: Rat = carrier.abs_floor();
        if *abs < floor {
            return Some(format!(
                "absErr {abs} is below the `{}` underflow floor {floor}",
                carrier.label()
            ));
        }
    }
    None
}
