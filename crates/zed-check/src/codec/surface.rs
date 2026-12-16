//! Type the materialized wire and value of calls to compiler-linked codec constructors.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Expr, ExprId};
use zed_types::{TypeId, extract_atoms, without_atoms};

use super::{
    CodecClass, CodecErrorMask, CodecProofRoute, CodecSpec, E_CODEC_CONTRACT, compose_codec_then,
};
use crate::calls::ResolvedCallArg;
use crate::{CheckInputs, TypeEnv};

#[derive(Default, Debug)]
pub(crate) struct CodecFacts {
    exprs: FastHashMap<ExprId, CodecSpec>,
    pub(crate) via: FastHashMap<ExprId, (zed_intern::SymId, TypeId, CodecSpec)>,
    defs: FastHashMap<DefId, CodecSpec>,
}

fn lookup<'a>(env: &'a TypeEnv, inputs: &CheckInputs<'_>, expr: ExprId) -> Option<&'a CodecSpec> {
    env.codec_facts.exprs.get(&expr).or_else(|| {
        let Resolution::Single(def) = inputs.resolved.expr_resolution(expr)? else {
            return None;
        };
        env.codec_facts.defs.get(def)
    })
}

pub(crate) fn bind(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    targets: &[BindTarget],
    val: ExprId,
    span: Span,
) {
    if let [BindTarget::Name(sym)] = targets
        && let Some(def) = env.binder_def(*sym, span)
        && let Some(spec) = lookup(env, inputs, val).cloned()
    {
        env.codec_facts.defs.insert(def, spec);
    }
}

fn constructor(
    env: &mut TypeEnv,
    name: &str,
    sym: zed_intern::SymId,
    span: Span,
) -> Option<CodecSpec> {
    use CodecClass::{CanonicalCodec as Canon, Codec as Lossless, LossyCodec as Lossy};
    let a = &mut env.arena;
    let (b, i, f, s) = (a.bytes_ty, a.int_ty, a.f64_ty, a.str_ty);
    let (wire, val, class) = match name {
        "bin_u8" | "bin_i8" | "bin_u16" | "bin_i16" | "bin_u32" | "bin_i32" | "bin_u64"
        | "bin_i64" | "bin_uleb128" | "bin_sleb128" => (b, i, Canon),
        "bin_f32" | "bin_f64" => (b, f, Lossless),
        "bin_fixed_size" | "bin_length_prefixed" | "bin_delimited" | "bin_hex" | "bin_base64" => {
            (b, b, Canon)
        }
        "utf8Text" => (b, s, Canon),
        "utf8TextReplace" => (b, s, Lossy),
        "utf16Text" | "utf32Text" => (b, s, Lossless),
        "utf16Units" => (a.array(i), s, Canon),
        "escaped" => (s, s, Canon),
        "lines" | "linesCrlf" | "rawLines" | "textDelimited" => (s, a.array(s), Lossless),
        "textLines" => (b, a.array(s), Lossless),
        "csv" | "tsv" => {
            let row = a.array(s);
            (s, a.array(row), Lossless)
        }
        "gzip" | "bzip2" | "xz" => (b, b, Lossless),
        "tar" | "zipArchive" | "rar" | "rarArchive" | "rarCompressed" => {
            let entry = a.tuple([s, i, b]);
            (b, a.array(entry), Lossless)
        }
        _ => return None,
    };
    let payload = a.tuple([i, s, s]);
    let bad = a.atom_payload(env.bad_encoding_sym, payload);
    Some(
        CodecSpec::new(
            sym,
            class,
            CodecProofRoute::PreludeLibraryProof,
            wire,
            val,
            a,
            span,
        )
        .with_errors(bad, CodecErrorMask::BAD_ENCODING),
    )
}

pub(crate) fn check_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    args: &[ResolvedCallArg],
    fallback: TypeId,
) -> Option<TypeId> {
    let start = inputs.ast.linked_prelude_start()?;
    let def = *env.selected_calls.get(id.0)?;
    let (Some(info), Some(span)) = (inputs.resolved.def(def), inputs.ast.expr_span(id)) else {
        return None;
    };
    if info.span.start.0 < start || span.start.0 >= start {
        return None;
    }
    let name = inputs.interner.resolve(info.name)?;
    if let Some(spec) = constructor(env, name, info.name, span) {
        env.codec_facts.exprs.insert(id, spec);
        return Some(fallback);
    }
    if !matches!(name, "then" | "via" | "decode" | "encode") {
        return None;
    }
    let slots = env
        .fn_sigs
        .get(&def)
        .and_then(|sig| crate::arrow_names::slots::assign_sig_slots(sig, args).ok())?;
    let [Some(a), Some(b)] = slots.as_slice() else {
        return None;
    };
    let expr_at = |pos: usize| match inputs.ast.expr(id) {
        Some(Expr::Call { args, .. }) => args.get(pos).and_then(|arg| arg.value),
        Some(Expr::MethodCall { receiver, args, .. }) => {
            if pos == 0 {
                Some(*receiver)
            } else {
                args.get(pos - 1).and_then(|arg| arg.value)
            }
        }
        Some(Expr::InfixCall { lhs, rhs, .. }) => Some(if pos == 0 { *lhs } else { *rhs }),
        _ => None,
    };
    let (layer, input) = if name == "via" { (*b, *a) } else { (*a, *b) };
    let first = expr_at(layer).and_then(|e| lookup(env, inputs, e)).cloned();
    let Some(first) = first else {
        return Some(missing_contract(env, span));
    };
    if name == "then" {
        let second = expr_at(input).and_then(|e| lookup(env, inputs, e)).cloned();
        let Some(second) = second else {
            return Some(missing_contract(env, span));
        };
        match compose_codec_then(&first, &second, &mut env.arena, inputs.interner, span) {
            Ok(joined) => {
                env.codec_facts.exprs.insert(id, joined);
            }
            Err(diag) => env.push_diag(*diag),
        }
        return Some(fallback);
    }
    let ty = args.get(input)?.ty;
    if name == "via"
        && let Some(Expr::Name(sym)) = expr_at(input).and_then(|e| inputs.ast.expr(e))
    {
        let wire = without_atoms(&mut env.arena, ty);
        env.codec_facts.via.insert(id, (*sym, wire, first.clone()));
    }
    Some(check_operand(env, inputs, name, span, ty, &first))
}

fn check_operand(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    name: &str,
    span: Span,
    ty: TypeId,
    first: &CodecSpec,
) -> TypeId {
    let pure = without_atoms(&mut env.arena, ty);
    let (expected, out) = if name == "encode" {
        (first.value_ty, first.wire_ty)
    } else {
        (first.wire_ty, first.value_ty)
    };
    if !zed_types::is_subtype(&env.arena, pure, expected).unwrap_or(false) {
        env.push_diag(DiagDoc::error(
            E_CODEC_CONTRACT,
            span,
            format!(
                "{name} operand does not match the codec's {} type",
                if name == "encode" { "value" } else { "wire" }
            ),
        ));
    }
    let bubbles = extract_atoms(&mut env.arena, ty);
    let invalid = inputs
        .interner
        .get("invalid")
        .map_or(env.arena.never, |sym| env.arena.atom(sym));
    env.arena.union([out, first.error_ty, invalid, bubbles])
}

fn missing_contract(env: &mut TypeEnv, span: Span) -> TypeId {
    env.push_diag(DiagDoc::error(
        E_CODEC_CONTRACT,
        span,
        "cannot establish wire and value types for this codec layer",
    ));
    env.arena.never
}
