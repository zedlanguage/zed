//! Structural API/ABI type, refinement-domain, port-capability, and layout
//! data model for `zedc diff --compat` (`O(n log n)`, zero online SMT).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use zed_intern::Interner;
use zed_syntax::ast::{AstArena, Expr, ExprId, RangeKind, Type as AstType, TypeId, UnaryOp};

/// Compatibility verdict assigned to a single semantic API/ABI delta.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CompatClass {
    /// Change preserves backwards compatibility for existing callers and ABI consumers.
    Compatible,
    /// Change breaks existing callers, proof obligations, port grants, or C ABI layout.
    Breaking,
}

impl CompatClass {
    /// Canonical lowercase label used in JSON and plain-text diagnostics.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Compatible => "compatible",
            Self::Breaking => "breaking",
        }
    }
}

/// One classified semantic API/ABI change between `<old>` and `<new>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompatChange {
    /// Relative unit/file label where the change occurred.
    pub unit: String,
    /// Exported symbol name (`f`, `Point.dist`, `Point`, `T`).
    pub name: String,
    /// Declaration category (`fn`, `method`, `foreign`, `struct`, `type`, `interface`, `value`).
    pub kind: &'static str,
    /// Deterministic compatibility classification (`Compatible` vs `Breaking`).
    pub class: CompatClass,
    /// Machine-readable reason slug (`param-domain-widened`, `abi-layout-drift`, ...).
    pub reason: &'static str,
    /// Human-readable explanation of the semantic or ABI difference.
    pub detail: String,
    /// Canonical formatted old signature or layout summary (empty if newly added).
    pub old_sig: String,
    /// Canonical formatted new signature or layout summary (empty if removed).
    pub new_sig: String,
}

/// Complete structured report produced by `zedc diff --compat`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompatDiffReport {
    /// Display label for the base (`<old>`) target.
    pub old_label: String,
    /// Display label for the revised (`<new>`) target.
    pub new_label: String,
    /// `true` iff `breaking_count == 0`.
    pub compatible: bool,
    /// Count of breaking changes detected.
    pub breaking_count: usize,
    /// Count of backwards-compatible changes detected.
    pub compatible_count: usize,
    /// Deterministically sorted compatibility deltas.
    pub changes: Vec<CompatChange>,
}

/// Canonical structural type and refinement-domain representation (`O(1)` interval compare).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CompatType {
    /// Bounded or unbounded integer domain `[lo..=hi]` (`None` = infinity).
    IntRange {
        /// Inclusive lower bound (`None` = `-inf`).
        lo: Option<i128>,
        /// Inclusive upper bound (`None` = `+inf`).
        hi: Option<i128>,
        /// Optional fixed C integer width tag (`i8`, `u8`, `i32`, `u32`, `i64`, `u64`, ...).
        c_width: Option<String>,
    },
    /// Primitive scalar or named nominal type (`bool`, `f64`, `Utf8String`, `Point`, ...).
    Named(String),
    /// Unit `()`.
    Unit,
    /// Pointer type `Ptr(T)`.
    Ptr(Box<CompatType>),
    /// Array `[T]` or fixed-length `[T; N]`.
    Array {
        /// Element type.
        elem: Box<CompatType>,
        /// Optional compile-time constant length.
        len: Option<u64>,
    },
    /// Tuple `(T1, T2, ...)`.
    Tuple(Vec<CompatType>),
    /// Closed record `{ f1: T1, ... }`.
    Record(BTreeMap<String, CompatType>),
    /// Function arrow `(P1, ...) -> R`.
    Fn {
        /// Parameter types.
        params: Vec<CompatType>,
        /// Return type.
        ret: Box<CompatType>,
    },
    /// Canonical union splitting non-atom value branches from failure atoms (`#atom`).
    Union {
        /// Sorted deduplicated non-atom payload types.
        values: Vec<CompatType>,
        /// Sorted failure/tag atom names (`"divByZero"`, `"lost"`, ...).
        atoms: BTreeSet<String>,
    },
}

impl CompatType {
    /// Splits any type into `(non_atom_values, failure_atoms)`.
    #[must_use]
    pub fn split_union(&self) -> (Vec<Self>, BTreeSet<String>) {
        match self {
            Self::Union { values, atoms } => (values.clone(), atoms.clone()),
            other => (vec![other.clone()], BTreeSet::new()),
        }
    }

    /// Formats a deterministic, readable signature string for diagnostics.
    #[must_use]
    pub fn display_str(&self) -> String {
        match self {
            Self::IntRange { lo, hi, c_width } => fmt_int_range(*lo, *hi, c_width.as_deref()),
            Self::Named(n) => n.clone(),
            Self::Unit => "()".to_owned(),
            Self::Ptr(inner) => format!("Ptr({})", inner.display_str()),
            Self::Array { elem, len: Some(n) } => format!("[{}; {n}]", elem.display_str()),
            Self::Array { elem, len: None } => format!("[{}]", elem.display_str()),
            Self::Tuple(xs) => {
                let parts: Vec<String> = xs.iter().map(Self::display_str).collect();
                format!("({})", parts.join(", "))
            }
            Self::Record(fs) => {
                let parts: Vec<String> = fs
                    .iter()
                    .map(|(k, v)| format!("{k}: {}", v.display_str()))
                    .collect();
                format!("{{{}}}", parts.join(", "))
            }
            Self::Fn { params, ret } => {
                let ps: Vec<String> = params.iter().map(Self::display_str).collect();
                format!("({}) -> {}", ps.join(", "), ret.display_str())
            }
            Self::Union { values, atoms } => {
                let mut parts: Vec<String> = values.iter().map(Self::display_str).collect();
                for a in atoms {
                    parts.push(format!("#{a}"));
                }
                parts.join(" | ")
            }
        }
    }

    /// Returns fixed C ABI `(size, align)` on SysV AMD64/AAPCS64 when representable.
    #[must_use]
    pub fn c_abi_layout(
        &self,
        struct_layouts: &BTreeMap<String, (u64, u64)>,
    ) -> Option<(u64, u64)> {
        match self {
            Self::Unit => Some((0, 1)),
            Self::Ptr(_) => Some((8, 8)),
            Self::IntRange { c_width, .. } => match c_width.as_deref() {
                Some("i8" | "u8") => Some((1, 1)),
                Some("i16" | "u16") => Some((2, 2)),
                Some("i32" | "u32" | "Fd") => Some((4, 4)),
                Some("i64" | "u64" | "isize" | "usize") | None => Some((8, 8)),
                _ => Some((8, 8)),
            },
            Self::Named(n) => match n.as_str() {
                "bool" => Some((1, 1)),
                "f16" | "bf16" => Some((2, 2)),
                "f32" => Some((4, 4)),
                "f64" => Some((8, 8)),
                "Unit" => Some((0, 1)),
                other => struct_layouts.get(other).copied(),
            },
            Self::Array { elem, len: Some(n) } => {
                let (sz, al) = elem.c_abi_layout(struct_layouts)?;
                Some((sz.checked_mul(*n)?, al))
            }
            Self::Union { values, atoms } if values.len() == 1 && atoms.is_empty() => {
                values[0].c_abi_layout(struct_layouts)
            }
            Self::Union { values, atoms } if values.is_empty() && !atoms.is_empty() => Some((4, 4)),
            _ => None,
        }
    }
}

fn fmt_int_range(lo: Option<i128>, hi: Option<i128>, c_width: Option<&str>) -> String {
    if let Some(w) = c_width {
        let base = fixed_int_bounds(w);
        if base == Some((lo, hi)) {
            return w.to_owned();
        }
    }
    let head = c_width.unwrap_or("int");
    match (lo, hi) {
        (None, None) => head.to_owned(),
        (Some(a), Some(b)) => format!("{head}[{a}..={b}]"),
        (Some(a), None) => format!("{head}[{a}..]"),
        (None, Some(b)) => format!("{head}[..={b}]"),
    }
}

/// Maps built-in fixed-width integer names to exact mathematical intervals.
#[must_use]
pub fn fixed_int_bounds(name: &str) -> Option<(Option<i128>, Option<i128>)> {
    match name {
        "int" => Some((None, None)),
        "i8" => Some((Some(i128::from(i8::MIN)), Some(i128::from(i8::MAX)))),
        "u8" => Some((Some(0), Some(i128::from(u8::MAX)))),
        "i16" => Some((Some(i128::from(i16::MIN)), Some(i128::from(i16::MAX)))),
        "u16" => Some((Some(0), Some(i128::from(u16::MAX)))),
        "i32" | "Fd" => Some((Some(i128::from(i32::MIN)), Some(i128::from(i32::MAX)))),
        "u32" => Some((Some(0), Some(i128::from(u32::MAX)))),
        "i64" | "isize" => Some((Some(i128::from(i64::MIN)), Some(i128::from(i64::MAX)))),
        "u64" | "usize" => Some((Some(0), Some(i128::from(u64::MAX)))),
        _ => None,
    }
}

/// Deterministic structural subtype check `sub <: sup` (zero SMT, `O(|ty|)`).
#[must_use]
pub fn compat_is_subtype(sub: &CompatType, sup: &CompatType) -> bool {
    if sub == sup {
        return true;
    }
    if matches!(sup, CompatType::Named(n) if n == "Any")
        || matches!(sub, CompatType::Named(n) if n == "Never")
    {
        return true;
    }
    match (sub, sup) {
        (
            CompatType::IntRange { lo: l1, hi: h1, .. },
            CompatType::IntRange { lo: l2, hi: h2, .. },
        ) => bound_lo_ge(*l1, *l2) && bound_hi_le(*h1, *h2),
        (CompatType::Union { .. }, _) | (_, CompatType::Union { .. }) => {
            let (v1, a1) = sub.split_union();
            let (v2, a2) = sup.split_union();
            a1.is_subset(&a2)
                && v1
                    .iter()
                    .all(|m1| v2.iter().any(|m2| compat_is_subtype(m1, m2)))
        }
        (CompatType::Ptr(a), CompatType::Ptr(b)) => compat_is_subtype(a, b),
        (CompatType::Array { elem: e1, len: l1 }, CompatType::Array { elem: e2, len: l2 }) => {
            (l2.is_none() || l1 == l2) && compat_is_subtype(e1, e2)
        }
        (CompatType::Tuple(xs), CompatType::Tuple(ys)) if xs.len() == ys.len() => xs
            .iter()
            .zip(ys.iter())
            .all(|(x, y)| compat_is_subtype(x, y)),
        (CompatType::Record(r1), CompatType::Record(r2)) => r2
            .iter()
            .all(|(k, t2)| r1.get(k).is_some_and(|t1| compat_is_subtype(t1, t2))),
        (
            CompatType::Fn {
                params: p1,
                ret: r1,
            },
            CompatType::Fn {
                params: p2,
                ret: r2,
            },
        ) if p1.len() == p2.len() => {
            p1.iter()
                .zip(p2.iter())
                .all(|(a, b)| compat_is_subtype(b, a))
                && compat_is_subtype(r1, r2)
        }
        _ => false,
    }
}

/// Returns `true` iff lower bound `a >= b` (where `None` is `-inf`).
const fn bound_lo_ge(a: Option<i128>, b: Option<i128>) -> bool {
    match (a, b) {
        (_, None) => true,
        (None, Some(_)) => false,
        (Some(x), Some(y)) => x >= y,
    }
}

/// Returns `true` iff upper bound `a <= b` (where `None` is `+inf`).
const fn bound_hi_le(a: Option<i128>, b: Option<i128>) -> bool {
    match (a, b) {
        (_, None) => true,
        (None, Some(_)) => false,
        (Some(x), Some(y)) => x <= y,
    }
}

/// Lowers an AST [`TypeId`] into a canonical [`CompatType`].
#[must_use]
pub fn lower_ast_compat_type(ast: &AstArena, tid: TypeId, interner: &Interner) -> CompatType {
    match ast.ty(tid) {
        Some(AstType::Name(path)) => {
            let name = path
                .iter()
                .map(|&s| interner.resolve_or_empty(s))
                .collect::<Vec<_>>()
                .join(".");
            if let Some((lo, hi)) = fixed_int_bounds(&name) {
                CompatType::IntRange {
                    lo,
                    hi,
                    c_width: (name != "int").then_some(name),
                }
            } else {
                CompatType::Named(name)
            }
        }
        Some(AstType::Range {
            base,
            low,
            kind,
            high,
        }) => lower_range_compat(ast, tid, *base, *low, *kind, *high, interner),
        Some(AstType::Atom(sym)) => CompatType::Union {
            values: Vec::new(),
            atoms: BTreeSet::from([interner.resolve_or_empty(*sym).to_owned()]),
        },
        Some(AstType::AtomApply { name, .. }) => CompatType::Union {
            values: Vec::new(),
            atoms: BTreeSet::from([interner.resolve_or_empty(*name).to_owned()]),
        },
        Some(AstType::Or(arms)) => lower_or_compat(ast, arms, interner),
        Some(AstType::Tuple(xs)) if xs.is_empty() => CompatType::Unit,
        Some(AstType::Tuple(xs)) => CompatType::Tuple(
            xs.iter()
                .map(|&t| lower_ast_compat_type(ast, t, interner))
                .collect(),
        ),
        Some(AstType::Array(elem)) => {
            let len = ast
                .array_type_dims(tid)
                .and_then(|dims| dims.first())
                .and_then(|d| d.extent)
                .and_then(|e| eval_ast_i128(ast, e, interner))
                .and_then(|v| u64::try_from(v).ok());
            CompatType::Array {
                elem: Box::new(lower_ast_compat_type(ast, *elem, interner)),
                len,
            }
        }
        Some(AstType::Apply { path, args }) => lower_apply_compat(ast, path, args, interner),
        Some(AstType::Record(fields)) => CompatType::Record(
            fields
                .iter()
                .map(|f| {
                    (
                        interner.resolve_or_empty(f.name).to_owned(),
                        lower_ast_compat_type(ast, f.ty, interner),
                    )
                })
                .collect(),
        ),
        Some(AstType::Arrow { params, ret, .. }) => CompatType::Fn {
            params: params
                .iter()
                .map(|p| lower_ast_compat_type(ast, p.ty, interner))
                .collect(),
            ret: Box::new(lower_ast_compat_type(ast, *ret, interner)),
        },
        _ => CompatType::Named("_".to_owned()),
    }
}

fn lower_apply_compat(
    ast: &AstArena,
    path: &[zed_intern::SymId],
    args: &[zed_syntax::ast::TypeArg],
    interner: &Interner,
) -> CompatType {
    let head = path.last().map_or("", |&s| interner.resolve_or_empty(s));
    if head == "Ptr" && args.len() == 1 {
        return CompatType::Ptr(Box::new(lower_ast_compat_type(ast, args[0].ty, interner)));
    }
    let mut rendered = head.to_owned();
    let _ = write!(rendered, "(");
    for (i, a) in args.iter().enumerate() {
        if i > 0 {
            rendered.push_str(", ");
        }
        rendered.push_str(&lower_ast_compat_type(ast, a.ty, interner).display_str());
    }
    rendered.push(')');
    CompatType::Named(rendered)
}

fn lower_range_compat(
    ast: &AstArena,
    tid: TypeId,
    base: TypeId,
    low: Option<ExprId>,
    kind: RangeKind,
    high: Option<ExprId>,
    interner: &Interner,
) -> CompatType {
    let base_ty = lower_ast_compat_type(ast, base, interner);
    let (base_lo, base_hi, c_width) = match base_ty {
        CompatType::IntRange { lo, hi, c_width } => (lo, hi, c_width),
        other => return other,
    };
    let lo = match low {
        None => base_lo,
        Some(e) => match eval_ast_i128(ast, e, interner) {
            Some(v) => Some(base_lo.map_or(v, |b| b.max(v))),
            None => return CompatType::Named(zed_syntax::format_type(ast, interner, tid)),
        },
    };
    let hi = match high {
        None => base_hi,
        Some(e) => match eval_ast_i128(ast, e, interner).and_then(|v| {
            if kind == RangeKind::Below {
                v.checked_sub(1)
            } else {
                Some(v)
            }
        }) {
            Some(v) => Some(base_hi.map_or(v, |b| b.min(v))),
            None => return CompatType::Named(zed_syntax::format_type(ast, interner, tid)),
        },
    };
    CompatType::IntRange { lo, hi, c_width }
}

fn lower_or_compat(ast: &AstArena, arms: &[TypeId], interner: &Interner) -> CompatType {
    let mut values = Vec::new();
    let mut atoms = BTreeSet::new();
    let mut stack: Vec<TypeId> = arms.iter().rev().copied().collect();
    while let Some(id) = stack.pop() {
        match ast.ty(id) {
            Some(AstType::Or(nested)) => stack.extend(nested.iter().rev().copied()),
            Some(AstType::Atom(s)) | Some(AstType::AtomApply { name: s, .. }) => {
                atoms.insert(interner.resolve_or_empty(*s).to_owned());
            }
            _ => {
                let lowered = lower_ast_compat_type(ast, id, interner);
                let (vs, ats) = lowered.split_union();
                values.extend(vs);
                atoms.extend(ats);
            }
        }
    }
    values.sort();
    values.dedup();
    if atoms.is_empty() && values.len() == 1 {
        return values.into_iter().next().unwrap_or(CompatType::Unit);
    }
    CompatType::Union { values, atoms }
}

fn eval_ast_i128(ast: &AstArena, eid: ExprId, interner: &Interner) -> Option<i128> {
    match ast.expr(eid)? {
        Expr::Int(sym) => interner
            .resolve(*sym)?
            .replace('_', "")
            .parse::<i128>()
            .ok(),
        Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        } => {
            let Expr::Int(sym) = ast.expr(*operand)? else {
                return None;
            };
            let raw = interner.resolve(*sym)?.replace('_', "");
            format!("-{raw}").parse::<i128>().ok()
        }
        _ => None,
    }
}
