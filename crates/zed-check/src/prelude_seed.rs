//! Standard prelude collection seeding for [`TypeEnv`] resolution and checking.

#![forbid(unsafe_code)]

use zed_domains::Interval;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::{DefId, DefKind, PreludeConfig, Resolution, ResolvedUnit};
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
    if let Some(ty) = crate::prelude_corpus::lower_corpus_prelude_type(env, name, span) {
        return Some(ty);
    }
    // `Fixed(m, n)`/`UFixed(m, n)` values are dyadic rationals and lower to
    // `rat`; a `Quant(...)` value lowers to its dequantized `f32`. The `quant`
    // checker enforces the descriptor rules (`design/04-05 §5-§6`).
    let ty = match name {
        "MainArgs" => env.main_args_ty,
        "Origin" => env.remaps.wire.origin_ty,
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
        "Stream",
        "ZSet",
        "NaN",
        "IntervalSet",
        "Fixed",
        "UFixed",
        "Quant",
        "Facet",
        "Origin",
        "char32",
        "Lines",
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
        "jvp",
        "vjp",
        "grad",
        "gradient",
        "hvp",
        "derivative",
        "integral",
        "simplify",
        "expand",
        "nnf",
        "anf",
        "dnf",
        "cnf",
        "collect",
        "bitXor",
        "bitAnd",
        "bitOr",
        "shl",
        "shr",
        "Facet",
        "flat",
        "pmu_open",
        "pmu_start",
        "pmu_stop_read",
        "pmu_close",
        "heap_alloc_bytes",
        "heap_live_objects",
        "keypaths",
        "keypath_shard",
        "char32",
        "mix",
        "lemma",
    ]
    .into_iter()
    .chain(crate::stream_ops::STREAM_PRELUDE_FUNCS.iter().copied())
    {
        prelude.funcs.push(interner.intern(name));
    }
    for &name in crate::prelude_seed_ports::PORT_PRELUDE_FUNCS {
        prelude.funcs.push(interner.intern(name));
    }
    for &name in crate::numeric_family::EXTENDED_FLOAT_CAST_FUNCS {
        prelude.funcs.push(interner.intern(name));
    }
    prelude
}

pub(crate) fn index_resolved_defs(env: &mut TypeEnv, resolved: &ResolvedUnit, interner: &Interner) {
    let mut used = vec![false; resolved.defs.len()];
    let mut seen_chain_prefix: zed_hash::FastHashMap<u32, usize> = zed_hash::FastHashMap::default();
    let mut mark_chain = |used: &mut [bool], chain_id: u32, slice: &[DefId]| {
        let entry = seen_chain_prefix.entry(chain_id).or_insert(0);
        if *entry < slice.len() {
            for &d in &slice[*entry..] {
                if let Some(slot) = used.get_mut(d.0 as usize) {
                    *slot = true;
                }
            }
            *entry = slice.len();
        }
    };
    for (_, res) in resolved.expr_resolutions() {
        match *res {
            Resolution::Single(d) => {
                if let Some(slot) = used.get_mut(d.0 as usize) {
                    *slot = true;
                }
            }
            Resolution::Overload(os) | Resolution::Ufcs { candidates: os, .. } => {
                if let Some((first, second)) = resolved.overload_chains(os) {
                    mark_chain(&mut used, first.0, first.1);
                    if let Some((sid, sslice)) = second {
                        mark_chain(&mut used, sid, sslice);
                    }
                }
            }
            Resolution::UnitQual(_) | Resolution::Error => {}
        }
    }
    for (id, info) in resolved.defs.iter_enumerated() {
        let _ = env.def_names.insert(id, info.name);
        if matches!(info.kind, DefKind::Param | DefKind::Local | DefKind::Value) {
            env.binder_defs.insert((info.name, info.span), id);
        } else if matches!(info.kind, DefKind::Prelude { is_func: true })
            && let Some(n) = interner.resolve(info.name)
        {
            let referenced = used.get(id.0 as usize).copied().unwrap_or(false);
            seed_prelude_func(env, interner, id, info.name, n, info.span, referenced);
        }
    }
}

pub(crate) fn seed_prelude_func(
    env: &mut TypeEnv,
    interner: &Interner,
    def_id: DefId,
    sym: SymId,
    name: &str,
    span: Span,
    referenced: bool,
) {
    if crate::prelude_corpus::seed_corpus_prelude_func(env, def_id, sym, name, span) {
        return;
    }
    let a = &mut env.arena;
    let (int_ty, f64_ty, f32_ty, str_ty, any_ty, unit_ty) =
        (a.int_ty, a.f64_ty, a.f32_ty, a.str_ty, a.any, a.unit);
    let non_neg = |a: &mut TypeArena| a.int_interval(Interval::at_least(Int::zero()));
    let pmu_atom =
        |a: &mut TypeArena, tag: &str| interner.get(tag).map_or(a.any_atom, |s| a.atom(s));

    let (param_tys, ret_ty): (Vec<TypeId>, TypeId) = match name {
        "abs" => (vec![int_ty], non_neg(a)),
        "min" | "max" | "bitXor" | "bitAnd" | "bitOr" => (vec![int_ty, int_ty], int_ty),
        "shl" | "shr" => (vec![int_ty, non_neg(a)], int_ty),
        "len" => {
            let (ar, st, mp, rn) = (
                a.array(any_ty),
                a.set(any_ty),
                a.map(any_ty, any_ty),
                a.range(any_ty),
            );
            let arg = a.union([ar, st, mp, rn, str_ty, a.bytes_ty, env.interval_set_ty]);
            (vec![arg], non_neg(a))
        }
        "round" | "floor" | "ceil" | "trunc" => (vec![f64_ty], int_ty),
        "show" => (vec![any_ty], str_ty),
        "print" => (vec![any_ty], unit_ty),
        "int" => {
            let num = a.union([
                int_ty, a.rat_ty, a.f16_ty, a.bf16_ty, f64_ty, f32_ty, str_ty,
            ]);
            let ret = a.union([int_ty, env.not_finite_ty, env.remaps.invalid_ty]);
            (vec![num], ret)
        }
        "f64" => {
            let num = a.union([
                int_ty, a.rat_ty, a.f16_ty, a.bf16_ty, f64_ty, f32_ty, str_ty,
            ]);
            let ret = a.union([f64_ty, env.remaps.invalid_ty]);
            (vec![num], ret)
        }
        "f32" => (
            vec![a.union([int_ty, a.rat_ty, a.f16_ty, a.bf16_ty, f64_ty, f32_ty])],
            f32_ty,
        ),
        "Utf8String" => (
            vec![a.union([
                int_ty, a.rat_ty, a.f16_ty, a.bf16_ty, f64_ty, f32_ty, a.bool_ty, str_ty,
            ])],
            str_ty,
        ),
        "from_codepoint" => {
            let lo = a.int_interval(Interval::from_i64(0, 0xD7FF));
            let hi = a.int_interval(Interval::from_i64(0xE000, 0x10_FFFF));
            (vec![a.union([lo, hi])], str_ty)
        }
        "codec_apply" => (vec![int_ty, int_ty, any_ty], any_ty),
        "str_from_bytes" => (vec![a.bytes_ty], a.union([str_ty, env.bad_encoding_ty])),
        "pmu_open" => {
            let pos = a.int_interval(Interval::at_least(Int::from(1)));
            let unavail = pmu_atom(a, "pmuUnavailable");
            (vec![], a.union([pos, unavail]))
        }
        "pmu_start" | "pmu_close" => {
            let unavail = pmu_atom(a, "pmuUnavailable");
            (vec![int_ty], a.union([unit_ty, unavail]))
        }
        "pmu_stop_read" => {
            let nn = non_neg(a);
            let u = pmu_atom(a, "pmuUnavailable");
            let m = pmu_atom(a, "pmuMultiplexed");
            (vec![int_ty], a.union([nn, u, m]))
        }
        "heap_alloc_bytes" | "heap_live_objects" => {
            let nn = non_neg(a);
            let u = pmu_atom(a, "pmuUnavailable");
            (vec![], a.union([nn, u]))
        }
        "keypath_shard" => (vec![any_ty, int_ty, int_ty], int_ty),
        "keypaths" => {
            let (ar, st, mp, rn) = (
                a.array(any_ty),
                a.set(any_ty),
                a.map(any_ty, any_ty),
                a.range(any_ty),
            );
            let coll = a.union([ar, st, mp, rn]);
            (vec![coll], a.array(str_ty))
        }
        _ => {
            if let Some(sig) = crate::numeric_family::seed_extended_float_cast_sig(env, name) {
                sig
            } else if !referenced {
                return;
            } else {
                match crate::prelude_seed_ports::seed_port_prelude_sig(env, interner, name) {
                    Some(sig) => sig,
                    None => return,
                }
            }
        }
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
    pub(crate) streams: crate::stream_ops::StreamTable,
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
    for tag in [
        "exact",
        "ieee",
        "approx",
        "quantized",
        "pmuUnavailable",
        "pmuMultiplexed",
        "notDifferentiable",
        "dimensionMismatch",
        "singularMatrix",
        "reals",
        "strictIeee",
        "zero",
        "atom",
    ] {
        let _ = interner.intern(tag);
    }
    crate::prelude_seed_ports::intern_port_builtins(interner);
    let interval_set_ty = crate::interval_set::make_interval_set_type(&mut arena, interner);
    let main_args_ty = make_main_args_type(&mut arena, interner);
    let remaps = crate::remap::RemapTable::new(&mut arena, interner);
    let streams = crate::stream_ops::StreamTable::new(&mut arena, interner);
    let gen_plans = crate::GenTable::new(&mut arena, interner);
    EnvBuiltins {
        arena,
        remaps,
        streams,
        gen_plans,
        interval_set_ty,
        main_args_ty,
        atoms,
        errs_sym,
    }
}
