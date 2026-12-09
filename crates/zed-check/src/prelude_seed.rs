//! Standard prelude collection seeding for [`TypeEnv`] resolution and checking.

#![forbid(unsafe_code)]

use zed_domains::Interval;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::{DefId, DefKind, PreludeConfig, ResolvedUnit};
use zed_span::Span;
use zed_types::{TypeArena, TypeId};

use crate::env::{FnSig, ParamSig, TypeEnv};

/// Builds the canonical structural record type for prelude `MainArgs`
/// (`design/03-06 §6.4`) and pre-interns its five capability field names.
#[must_use]
pub fn make_main_args_type(arena: &mut TypeArena, interner: &mut Interner) -> TypeId {
    let str_ty = arena.str_ty;
    let str_arr = arena.array(str_ty);
    let env_map = arena.map(str_ty, str_ty);
    arena.record([
        (interner.intern("args"), str_arr),
        (interner.intern("env"), env_map),
        (interner.intern("stderr"), str_arr),
        (interner.intern("stdin"), str_arr),
        (interner.intern("stdout"), str_arr),
    ])
}

/// Lowers prelude named types (`IntervalSet`, `MainArgs`, `Fixed`, `UFixed`,
/// `Quant`) when not shadowed by a user `struct` or `type` declaration.
pub(crate) fn lower_prelude_named_type(
    env: &mut TypeEnv,
    name: &str,
    is_user_def: bool,
    span: Span,
) -> Option<TypeId> {
    if let Some(ty) = crate::interval_set::lower_interval_set_named_type(env, name, span) {
        return Some(ty);
    }
    if is_user_def {
        return None;
    }
    // `Fixed(m, n)`/`UFixed(m, n)` values are dyadic rationals and lower to
    // `rat`; a `Quant(...)` value lowers to its dequantized `f32`. The `quant`
    // checker enforces the descriptor rules (`design/04-05 §5-§6`).
    let ty = match name {
        "MainArgs" => env.main_args_ty,
        "Fixed" | "UFixed" => env.arena.rat_ty,
        "Quant" => env.arena.f32_ty,
        // A user facet declaration is a compile-time value (`design/04-04 §2.2`).
        "Facet" => env.arena.unit,
        _ => return None,
    };
    env.resolved_builtin_spans.insert(span);
    Some(ty)
}

/// Builds the standard prelude augmented with built-in collection type names
/// (`Map`, `Set`, `Range`, `Vec`), the `Fixed`/`UFixed`/`Quant` descriptors,
/// constructors (`Map`, `Set`, `Bytes`), and calculus-register remap/partition
/// built-ins (`classes`, `reindex`, `discard`, `discardTopDown`).
#[must_use]
pub fn standard_prelude_with_collections(interner: &mut Interner) -> PreludeConfig {
    let mut prelude = PreludeConfig::standard(interner);
    for name in [
        "Map",
        "Set",
        "Range",
        "Vec",
        "Seq",
        "NaN",
        "IntervalSet",
        "Fixed",
        "UFixed",
        "Quant",
        "Facet",
    ] {
        prelude.types.push(interner.intern(name));
    }
    for name in [
        "Map",
        "Set",
        "Bytes",
        "Seq",
        "IntervalSet",
        "classes",
        "reindex",
        "discard",
        "discardTopDown",
        "joinN",
        "zipN",
        "intervalJoin",
        "rangeUnion",
        "rangeIntersect",
        "rangeDiff",
        "join3",
        "diff",
        "bitXor",
        "bitAnd",
        "bitOr",
        "shl",
        "shr",
        "Facet",
        "flat",
    ] {
        prelude.funcs.push(interner.intern(name));
    }
    prelude
}

pub(crate) fn index_resolved_defs(env: &mut TypeEnv, resolved: &ResolvedUnit, interner: &Interner) {
    for (id, info) in resolved.defs.iter_enumerated() {
        let _ = env.def_names.insert(id, info.name);
        if matches!(info.kind, DefKind::Param | DefKind::Local | DefKind::Value) {
            env.binder_defs.insert((info.name, info.span), id);
        } else if matches!(info.kind, DefKind::Prelude { is_func: true })
            && let Some(n) = interner.resolve(info.name)
        {
            seed_prelude_func(env, id, info.name, n, info.span);
        }
    }
}

pub(crate) fn seed_prelude_func(
    env: &mut TypeEnv,
    def_id: DefId,
    sym: SymId,
    name: &str,
    span: Span,
) {
    let a = &mut env.arena;
    let (int_ty, f64_ty, f32_ty, str_ty, any_ty, unit_ty) =
        (a.int_ty, a.f64_ty, a.f32_ty, a.str_ty, a.any, a.unit);
    let non_neg_int = a.int_interval(Interval::at_least(Int::zero()));
    let low_scalar = a.int_interval(Interval::from_i64(0, 0xD7FF));
    let high_scalar = a.int_interval(Interval::from_i64(0xE000, 0x10_FFFF));
    let unicode_scalar_ty = a.union([low_scalar, high_scalar]);
    let str_or_bad_enc = a.union([str_ty, env.bad_encoding_ty]);
    let int_or_not_finite = a.union([int_ty, env.not_finite_ty]);
    let num_ty = a.union([int_ty, a.rat_ty, f64_ty, f32_ty]);
    let str_cast_arg = a.union([int_ty, a.rat_ty, f64_ty, f32_ty, a.bool_ty, str_ty]);
    let (arr_any, set_any, map_any, rng_any) = (
        a.array(any_ty),
        a.set(any_ty),
        a.map(any_ty, any_ty),
        a.range(any_ty),
    );
    let len_arg = a.union([
        arr_any,
        set_any,
        map_any,
        rng_any,
        str_ty,
        a.bytes_ty,
        env.interval_set_ty,
    ]);

    let (param_tys, ret_ty): (Vec<TypeId>, TypeId) = match name {
        "abs" => (vec![int_ty], non_neg_int),
        "min" | "max" | "bitXor" | "bitAnd" | "bitOr" => (vec![int_ty, int_ty], int_ty),
        "shl" | "shr" => (vec![int_ty, non_neg_int], int_ty),
        "len" => (vec![len_arg], non_neg_int),
        "round" | "floor" | "ceil" | "trunc" => (vec![f64_ty], int_ty),
        "show" => (vec![any_ty], str_ty),
        "print" => (vec![any_ty], unit_ty),
        "int" => (vec![num_ty], int_or_not_finite),
        "f64" => (vec![num_ty], f64_ty),
        "f32" => (vec![num_ty], f32_ty),
        "Utf8String" => (vec![str_cast_arg], str_ty),
        "from_codepoint" => (vec![unicode_scalar_ty], str_ty),
        "codec_apply" => (vec![int_ty, int_ty, any_ty], any_ty),
        "str_from_bytes" => (vec![a.bytes_ty], str_or_bad_enc),
        _ => return,
    };
    let fn_ty = env.arena.func(param_tys.iter().copied(), ret_ty);
    let params: Vec<ParamSig> = param_tys
        .into_iter()
        .map(|ty| ParamSig {
            name: sym,
            ty,
            has_default: false,
            span,
        })
        .collect();
    let _ = env.def_types.insert(def_id, fn_ty);
    env.fn_sigs.insert(
        def_id,
        FnSig {
            def_id,
            name: sym,
            params,
            ret_ty,
            is_method: false,
            is_prelude: true,
            span,
            ret_span: None,
        },
    );
}

pub(crate) struct EnvBuiltins {
    pub(crate) arena: TypeArena,
    pub(crate) remaps: crate::remap::RemapTable,
    pub(crate) gen_plans: crate::GenTable,
    pub(crate) interval_set_ty: TypeId,
    pub(crate) main_args_ty: TypeId,
    pub(crate) atoms: [(SymId, TypeId); 6],
    pub(crate) errs_sym: SymId,
}

pub(crate) fn init_env_builtins(interner: &mut Interner) -> EnvBuiltins {
    let mut arena = TypeArena::new();
    let names = [
        "divByZero",
        "outOfBounds",
        "notFound",
        "empty",
        "badEncoding",
        "notFinite",
    ];
    let atoms = names.map(|n| {
        let s = interner.intern(n);
        (s, arena.atom(s))
    });
    let errs_sym = interner.intern("errs");
    for tag in ["exact", "ieee", "approx", "quantized"] {
        let _ = interner.intern(tag);
    }
    let interval_set_ty = crate::interval_set::make_interval_set_type(&mut arena, interner);
    let main_args_ty = make_main_args_type(&mut arena, interner);
    let remaps = crate::remap::RemapTable::new(&mut arena, interner);
    let gen_plans = crate::GenTable::new(&mut arena, interner);
    EnvBuiltins {
        arena,
        remaps,
        gen_plans,
        interval_set_ty,
        main_args_ty,
        atoms,
        errs_sym,
    }
}
