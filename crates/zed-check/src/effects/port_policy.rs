//! Order-independence and commutation policy classification for external ports,
//! built-in capabilities, and `@foreign` declarations (`design/03-06 §6.1`).
//!
//! Clocks (`now`, `wallTime`, `systemZone`, `clock`, `monoTime`, `instant`) are
//! explicitly excluded from `orderIndependentRead` even when annotated.

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    Annot, AstArena, CallArg, Expr, ExprId, PushTarget, Type, TypeFacet, TypeId as AstTypeId,
};

use super::ExternalEffects;

/// Refined external-effect classification distinguishing order-dependent reads
/// from order-independent reads and `#keypath` stream writes from general
/// non-commuting writes (`design/03-06 §6.1`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct DirectEffectDetail {
    /// Coarse two-bit `readsExternal` / `writesExternal` lattice value.
    pub(crate) effects: ExternalEffects,
    /// `true` iff this read depends on evaluation order (`m.stdin`, clocks,
    /// mutable files/store, sockets, unannotated `@foreign`).
    pub(crate) reads_order_dep: bool,
    /// `true` iff this write does not commute by deterministic `#keypath` alone.
    pub(crate) writes_non_keypath: bool,
}

impl DirectEffectDetail {
    pub(crate) const PURE: Self = Self {
        effects: ExternalEffects::PURE,
        reads_order_dep: false,
        writes_non_keypath: false,
    };

    pub(crate) const READS_ORDER_INDEP: Self = Self {
        effects: ExternalEffects::READS,
        reads_order_dep: false,
        writes_non_keypath: false,
    };

    pub(crate) const READS_ORDER_DEP: Self = Self {
        effects: ExternalEffects::READS,
        reads_order_dep: true,
        writes_non_keypath: false,
    };

    pub(crate) const WRITES_KEYPATH: Self = Self {
        effects: ExternalEffects::WRITES,
        reads_order_dep: false,
        writes_non_keypath: false,
    };

    pub(crate) const WRITES_NON_KEYPATH: Self = Self {
        effects: ExternalEffects::WRITES,
        reads_order_dep: false,
        writes_non_keypath: true,
    };

    pub(crate) const READ_WRITE: Self = Self {
        effects: ExternalEffects::READ_WRITE,
        reads_order_dep: true,
        writes_non_keypath: true,
    };
}

/// Static commutation policy attached to a port or `@foreign` declaration
/// (`design/03-06 §6.6`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(crate) enum PortCommuteFacet {
    #[default]
    None,
    All,
    Interchangeable,
    Keypath,
    DistinctKeys,
}

/// Returns `true` when `name` refers to a clock/time source, which is ALWAYS
/// order-dependent (`readsOrderDependentExternal`) even if annotated.
pub(crate) fn is_clock_name(name: &str) -> bool {
    matches!(
        name,
        "now" | "wallTime" | "systemZone" | "clock" | "monoTime" | "instant" | "Clock"
    )
}

/// Returns `true` when `name` is a `#keypath`-commuting stdout/stderr/log sink.
pub(crate) fn is_keypath_builtin_write_name(name: &str) -> bool {
    matches!(name, "print" | "println" | "eprint" | "eprintln")
}

/// Returns `true` when `target` pushes to a built-in `#keypath` stream (`m.stdout`,
/// `m.stderr`, `stdout`, `stderr`, `log`).
pub(crate) fn is_builtin_keypath_push_target(target: &PushTarget, interner: &Interner) -> bool {
    let leaf = target.port.or_else(|| target.path.last().copied());
    leaf.and_then(|s| interner.resolve(s))
        .is_some_and(|n| matches!(n, "stdout" | "stderr" | "log"))
}

/// Extracts `(order_independent_declared, commutes_facet, is_clock)` from an
/// expression's outer `Expr::WithFacet` chain.
pub(crate) fn extract_expr_port_policy(
    ast: &AstArena,
    mut cur: ExprId,
    interner: &Interner,
) -> (bool, PortCommuteFacet, bool) {
    let mut order_indep = false;
    let mut commute = PortCommuteFacet::None;
    let mut clock = false;
    while let Some(Expr::WithFacet { base, facet, args }) = ast.expr(cur) {
        apply_facet_policy(
            ast,
            *facet,
            args,
            interner,
            &mut order_indep,
            &mut commute,
            &mut clock,
        );
        cur = *base;
    }
    if let Some(Expr::Name(s)) = ast.expr(cur)
        && interner.resolve(*s).is_some_and(is_clock_name)
    {
        clock = true;
    }
    (order_indep && !clock, commute, clock)
}

/// Extracts `(order_independent_declared, commutes_facet, is_clock)` from an
/// AST type's attached `with ...` facets and base type name.
pub(crate) fn extract_type_port_policy(
    ast: &AstArena,
    ty_id: AstTypeId,
    interner: &Interner,
) -> (bool, PortCommuteFacet, bool) {
    let mut order_indep = false;
    let mut commute = PortCommuteFacet::None;
    let mut clock = false;
    if let Some(Type::Name(path) | Type::Apply { path, .. }) = ast.ty(ty_id)
        && path
            .last()
            .and_then(|&s| interner.resolve(s))
            .is_some_and(is_clock_name)
    {
        clock = true;
    }
    if let Some(facets) = ast.type_facets(ty_id) {
        for f in facets {
            apply_type_facet_policy(ast, f, interner, &mut order_indep, &mut commute, &mut clock);
        }
    }
    (order_indep && !clock, commute, clock)
}

fn apply_type_facet_policy(
    ast: &AstArena,
    facet: &TypeFacet,
    interner: &Interner,
    order_indep: &mut bool,
    commute: &mut PortCommuteFacet,
    clock: &mut bool,
) {
    apply_facet_policy(
        ast,
        facet.facet,
        &facet.args,
        interner,
        order_indep,
        commute,
        clock,
    );
}

fn apply_facet_policy(
    ast: &AstArena,
    facet: SymId,
    args: &[CallArg],
    interner: &Interner,
    order_indep: &mut bool,
    commute: &mut PortCommuteFacet,
    clock: &mut bool,
) {
    match interner.resolve(facet) {
        Some("orderIndependent") => *order_indep = true,
        Some("clock") => *clock = true,
        Some("commutes") => {
            if let Some(c) = parse_commute_arg(ast, args, interner) {
                *commute = c;
                if matches!(c, PortCommuteFacet::All | PortCommuteFacet::Interchangeable) {
                    *order_indep = true;
                }
            }
        }
        _ => {}
    }
}

/// Parses a `#all` / `#interchangeable` / `#keypath` / `#distinctKeys` / `#none`
/// argument from `with commutes(...)` or `@commutes(...)`.
pub(crate) fn parse_commute_arg(
    ast: &AstArena,
    args: &[CallArg],
    interner: &Interner,
) -> Option<PortCommuteFacet> {
    parse_commute_expr(ast, args.first()?.value?, interner)
}

fn parse_commute_expr(
    ast: &AstArena,
    expr_id: ExprId,
    interner: &Interner,
) -> Option<PortCommuteFacet> {
    let sym = match ast.expr(expr_id) {
        Some(Expr::Atom(s) | Expr::Name(s)) => *s,
        _ => return None,
    };
    match interner.resolve(sym) {
        Some("all") => Some(PortCommuteFacet::All),
        Some("interchangeable") => Some(PortCommuteFacet::Interchangeable),
        Some("keypath") => Some(PortCommuteFacet::Keypath),
        Some("distinctKeys") => Some(PortCommuteFacet::DistinctKeys),
        Some("none") => Some(PortCommuteFacet::None),
        _ => None,
    }
}

#[derive(Default)]
struct ForeignFlags {
    is_foreign: bool,
    is_pure: bool,
    reads_explicit: bool,
    writes_explicit: bool,
    writes_false: bool,
    order_indep: bool,
    commute: PortCommuteFacet,
}

fn apply_foreign_args(
    ast: &AstArena,
    args: &[CallArg],
    interner: &Interner,
    flags: &mut ForeignFlags,
) {
    for arg in args {
        let lbl = arg.label.and_then(|s| interner.resolve(s));
        let is_true = arg
            .value
            .is_some_and(|v| matches!(ast.expr(v), Some(Expr::Bool(true))));
        let is_false = arg
            .value
            .is_some_and(|v| matches!(ast.expr(v), Some(Expr::Bool(false))));
        match lbl {
            Some("pure") if is_true => flags.is_pure = true,
            Some("readOnly" | "readsExternal") if is_true => flags.reads_explicit = true,
            Some("writesExternal") if is_false => flags.writes_false = true,
            Some("writesExternal") if is_true => flags.writes_explicit = true,
            Some("orderIndependent") if is_true => flags.order_indep = true,
            Some("commutes") => {
                if let Some(c) = arg.value.and_then(|v| parse_commute_expr(ast, v, interner)) {
                    flags.commute = c;
                    if matches!(c, PortCommuteFacet::All | PortCommuteFacet::Interchangeable) {
                        flags.order_indep = true;
                    }
                }
            }
            _ => {}
        }
    }
}

/// Classifies `@foreign` declaration annotations into a [`DirectEffectDetail`]
/// and [`PortCommuteFacet`], respecting `@pure`, `readsExternal`/`readOnly`,
/// `orderIndependent`, `@commutes(...)`, and excluding clock names.
pub(crate) fn classify_foreign_annots(
    ast: &AstArena,
    annots: &[Annot],
    decl_name: Option<SymId>,
    interner: &Interner,
) -> (DirectEffectDetail, PortCommuteFacet) {
    let mut flags = ForeignFlags::default();
    let clock = decl_name
        .and_then(|s| interner.resolve(s))
        .is_some_and(is_clock_name);

    for annot in annots {
        match interner.resolve(annot.name) {
            Some("foreign") => {
                flags.is_foreign = true;
                apply_foreign_args(ast, &annot.args, interner, &mut flags);
            }
            Some("pure") => flags.is_pure = true,
            Some("orderIndependent") => flags.order_indep = true,
            Some("commutes") => {
                if let Some(c) = parse_commute_arg(ast, &annot.args, interner) {
                    flags.commute = c;
                    if matches!(c, PortCommuteFacet::All | PortCommuteFacet::Interchangeable) {
                        flags.order_indep = true;
                    }
                }
            }
            _ => {}
        }
    }
    if !flags.is_foreign || flags.is_pure {
        return (DirectEffectDetail::PURE, flags.commute);
    }
    if (flags.reads_explicit || flags.writes_false) && !flags.writes_explicit {
        let detail = if flags.order_indep && !clock {
            DirectEffectDetail::READS_ORDER_INDEP
        } else {
            DirectEffectDetail::READS_ORDER_DEP
        };
        return (detail, flags.commute);
    }
    let writes_non_keypath = !matches!(
        flags.commute,
        PortCommuteFacet::All | PortCommuteFacet::Keypath
    );
    if flags.writes_explicit && !flags.reads_explicit {
        return (
            DirectEffectDetail {
                effects: ExternalEffects::WRITES,
                reads_order_dep: false,
                writes_non_keypath,
            },
            flags.commute,
        );
    }
    (
        DirectEffectDetail {
            effects: ExternalEffects::READ_WRITE,
            reads_order_dep: clock || !flags.order_indep,
            writes_non_keypath,
        },
        flags.commute,
    )
}
