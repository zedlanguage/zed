//! Struct-field and function-parameter default effect indexing, declaration-site
//! capture snapshots, omitted-default call queries, and shared name predicates
//! (`design/04-06 §1.1(6)`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{AstArena, CallArg, DeclId, Expr, ExprId, Param, TypeId};

pub(in super::super) const CALL_LOCATION_IDENT: &str = "callLocation";

pub(in super::super) fn sym_str(interner: &Interner, sym: SymId) -> &str {
    interner.resolve(sym).unwrap_or("_")
}

/// Returns `true` iff `name` is a higher-order collection combinator whose
/// callback argument executes inside the call.
pub(in super::super) fn is_hof_combinator_name(name: &str) -> bool {
    matches!(
        name,
        "map"
            | "where"
            | "filter"
            | "fold"
            | "foldl"
            | "foldr"
            | "reduce"
            | "scan"
            | "flatMap"
            | "forEach"
            | "each"
            | "any"
            | "all"
            | "find"
            | "sortBy"
            | "group"
            | "groupBy"
            | "keyBy"
            | "rekey"
            | "reindex"
            | "remap"
            | "discard"
            | "discardTopDown"
            | "zipWith"
    )
}

/// Returns `true` iff `name` is a known pure built-in helper safe to erase
/// inside a discarded diagnostic argument.
pub(in super::super) fn is_known_pure_builtin_name(name: &str) -> bool {
    matches!(
        name,
        "min"
            | "max"
            | "abs"
            | "len"
            | "count"
            | "isEmpty"
            | "toString"
            | "implies"
            | "clamp"
            | "sqrt"
            | "floor"
            | "ceil"
            | "round"
    )
}

/// Returns `true` iff `root` directly or transitively projects `callLocation`
/// or a symbol currently in `tainted`.
pub(in super::super) fn expr_is_tainted(
    ast: &AstArena,
    root: ExprId,
    interner: &Interner,
    tainted: &FastHashSet<SymId>,
) -> bool {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match ast.expr(id) {
            Some(Expr::Name(s))
                if sym_str(interner, *s) == CALL_LOCATION_IDENT || tainted.contains(s) =>
            {
                return true;
            }
            Some(
                Expr::Field { receiver, .. }
                | Expr::SafeField { receiver, .. }
                | Expr::Annotated { expr: receiver, .. },
            ) => stack.push(*receiver),
            Some(Expr::Tuple(es) | Expr::Array(es)) => stack.extend(es.iter().copied()),
            Some(Expr::Record(fs)) => {
                for f in fs {
                    if let Some(v) = f.value {
                        stack.push(v);
                    } else if sym_str(interner, f.name) == CALL_LOCATION_IDENT
                        || tainted.contains(&f.name)
                    {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

/// Flattened struct field metadata collected during [`super::scan`].
#[derive(Clone, Copy, Debug)]
pub(super) struct FlatStructFieldInfo {
    pub(super) name: SymId,
    pub(super) ty: TypeId,
    pub(super) default: Option<ExprId>,
    pub(super) is_own: bool,
}

/// Parameter ordering and default presence for a function or method with at
/// least one defaulted parameter.
#[derive(Clone, Debug)]
pub(super) struct FnDefaultMeta {
    pub(super) param_order: Vec<SymId>,
    pub(super) defaulted_params: Vec<SymId>,
    pub(super) is_method: bool,
}

impl FnDefaultMeta {
    pub(super) fn from_params(params: &[Param], is_method: bool) -> Option<Self> {
        let defaulted_params: Vec<SymId> = params
            .iter()
            .filter(|p| p.default.is_some())
            .map(|p| p.name)
            .collect();
        if defaulted_params.is_empty() {
            return None;
        }
        Some(Self {
            param_order: params.iter().map(|p| p.name).collect(),
            defaulted_params,
            is_method,
        })
    }
}

/// Returns the set of parameter or field names explicitly supplied by `args`,
/// honoring named-before-positional assignment with `extra_positional` leading
/// positional arguments (e.g. `1` for a UFCS method receiver).
pub(super) fn supplied_params(
    order: &[SymId],
    args: &[CallArg],
    extra_positional: usize,
) -> FastHashSet<SymId> {
    let mut supplied = FastHashSet::default();
    let mut positional_count = extra_positional;
    for a in args {
        if let Some(lbl) = a.label {
            supplied.insert(lbl);
        } else {
            positional_count += 1;
        }
    }
    if positional_count > 0 {
        for &pname in order {
            if positional_count == 0 {
                break;
            }
            if !supplied.contains(&pname) {
                supplied.insert(pname);
                positional_count -= 1;
            }
        }
    }
    supplied
}

fn any_omitted_in(
    impure: &FastHashSet<SymId>,
    order: &[SymId],
    args: &[CallArg],
    extra_positional: usize,
) -> bool {
    let supplied = supplied_params(order, args, extra_positional);
    impure.iter().any(|sym| !supplied.contains(sym))
}

/// Precomputed unit-wide struct-default and parameter-default effect tables
/// embedded inside [`super::env::DiagFnIndex`].
#[derive(Default)]
pub(in super::super) struct DefaultIndex {
    pub(super) struct_field_order: FastHashMap<DeclId, Vec<SymId>>,
    pub(super) impure_struct_defaults: FastHashMap<DeclId, FastHashSet<SymId>>,
    pub(super) struct_default_captured_vars: FastHashMap<DeclId, Vec<(SymId, SymId)>>,
    pub(super) struct_default_deps: FastHashMap<DeclId, Vec<(SymId, DeclId, SymId)>>,
    pub(super) fn_default_meta: FastHashMap<DeclId, FnDefaultMeta>,
    pub(super) top_fn_decls_with_defaults: FastHashMap<SymId, Vec<DeclId>>,
    pub(super) impure_param_defaults: FastHashMap<DeclId, FastHashSet<SymId>>,
    pub(super) param_default_captured_vars: FastHashMap<DeclId, Vec<(SymId, SymId)>>,
    pub(super) param_default_struct_deps: FastHashMap<DeclId, Vec<(SymId, DeclId, SymId)>>,
    pub(super) nested_struct_defaults: FastHashMap<DeclId, Vec<(DeclId, SymId)>>,
    pub(super) nested_param_defaults: FastHashMap<DeclId, Vec<(DeclId, SymId)>>,
}

impl DefaultIndex {
    pub(super) fn has_static_omitted_ctor_impure_default(
        &self,
        struct_decl: DeclId,
        args: &[CallArg],
    ) -> bool {
        let Some(impure_fields) = self.impure_struct_defaults.get(&struct_decl) else {
            return false;
        };
        let order = self
            .struct_field_order
            .get(&struct_decl)
            .map_or(&[][..], Vec::as_slice);
        any_omitted_in(impure_fields, order, args, 0)
    }

    pub(super) fn has_omitted_top_fn_impure_default(
        &self,
        sym: SymId,
        args: &[CallArg],
        is_method_call: bool,
    ) -> bool {
        self.top_fn_decls_with_defaults
            .get(&sym)
            .is_some_and(|decls| {
                decls
                    .iter()
                    .any(|&d| self.has_static_omitted_fn_impure_default(d, args, is_method_call))
            })
    }

    pub(super) fn has_static_omitted_fn_impure_default(
        &self,
        decl_id: DeclId,
        args: &[CallArg],
        is_method_call: bool,
    ) -> bool {
        let (Some(impure_params), Some(meta)) = (
            self.impure_param_defaults.get(&decl_id),
            self.fn_default_meta.get(&decl_id),
        ) else {
            return false;
        };
        let extra_pos = usize::from(is_method_call && !meta.is_method);
        any_omitted_in(impure_params, &meta.param_order, args, extra_pos)
    }

    pub(in super::super) fn decl_has_static_impure_param_default(&self, decl_id: DeclId) -> bool {
        self.impure_param_defaults
            .get(&decl_id)
            .is_some_and(|s| !s.is_empty())
    }

    pub(super) fn top_fn_has_any_impure_param_default(&self, sym: SymId) -> bool {
        self.top_fn_decls_with_defaults
            .get(&sym)
            .is_some_and(|decls| {
                decls
                    .iter()
                    .any(|&d| self.decl_has_static_impure_param_default(d))
            })
    }
}

/// Undo-logged declaration-site snapshots of dynamically impure local struct
/// and nested-function defaults so inner lexical shadowing cannot bypass
/// captured outer impure callables.
#[derive(Default)]
pub(super) struct ScopedDefaultSnapshots {
    local_impure_struct_defaults: FastHashMap<DeclId, FastHashSet<SymId>>,
    struct_undo: Vec<DeclId>,
    struct_marks: Vec<usize>,
    local_impure_param_defaults: FastHashMap<DeclId, FastHashSet<SymId>>,
    param_undo: Vec<DeclId>,
    param_marks: Vec<usize>,
}

impl ScopedDefaultSnapshots {
    pub(super) fn push_scope(&mut self) {
        self.struct_marks.push(self.struct_undo.len());
        self.param_marks.push(self.param_undo.len());
    }

    pub(super) fn pop_scope(&mut self) -> bool {
        let mut changed = false;
        if let Some(mark) = self.struct_marks.pop() {
            for did in self.struct_undo.drain(mark..).rev() {
                changed = true;
                self.local_impure_struct_defaults.remove(&did);
            }
        }
        if let Some(mark) = self.param_marks.pop() {
            for did in self.param_undo.drain(mark..).rev() {
                changed = true;
                self.local_impure_param_defaults.remove(&did);
            }
        }
        changed
    }

    pub(super) fn collect_impure_defaults(
        &self,
        caps: Option<&Vec<(SymId, SymId)>>,
        deps: Option<&Vec<(SymId, DeclId, SymId)>>,
        is_impure_sym: impl Fn(SymId) -> bool,
    ) -> FastHashSet<SymId> {
        let mut impure = FastHashSet::default();
        if let Some(caps) = caps {
            for &(name, cap_sym) in caps {
                if is_impure_sym(cap_sym) {
                    impure.insert(name);
                }
            }
        }
        if let Some(deps) = deps {
            for &(name, dep_decl, dep_field) in deps {
                if self.is_local_struct_default_impure(dep_decl, dep_field) {
                    impure.insert(name);
                }
            }
        }
        impure
    }

    pub(super) fn record_struct_impure(&mut self, decl_id: DeclId, impure: FastHashSet<SymId>) {
        if !impure.is_empty()
            && self
                .local_impure_struct_defaults
                .insert(decl_id, impure)
                .is_none()
        {
            self.struct_undo.push(decl_id);
        }
    }

    pub(super) fn record_param_impure(&mut self, decl_id: DeclId, impure: FastHashSet<SymId>) {
        if !impure.is_empty()
            && self
                .local_impure_param_defaults
                .insert(decl_id, impure)
                .is_none()
        {
            self.param_undo.push(decl_id);
        }
    }

    pub(super) fn is_local_struct_default_impure(&self, decl_id: DeclId, field: SymId) -> bool {
        self.local_impure_struct_defaults
            .get(&decl_id)
            .is_some_and(|fs| fs.contains(&field))
    }

    pub(super) fn is_local_param_default_impure(&self, decl_id: DeclId, param: SymId) -> bool {
        self.local_impure_param_defaults
            .get(&decl_id)
            .is_some_and(|ps| ps.contains(&param))
    }

    pub(super) fn has_omitted_ctor_impure_default(
        &self,
        index: &DefaultIndex,
        struct_decl: DeclId,
        args: &[CallArg],
    ) -> bool {
        if index.has_static_omitted_ctor_impure_default(struct_decl, args) {
            return true;
        }
        let Some(local_impure) = self.local_impure_struct_defaults.get(&struct_decl) else {
            return false;
        };
        let order = index
            .struct_field_order
            .get(&struct_decl)
            .map_or(&[][..], Vec::as_slice);
        any_omitted_in(local_impure, order, args, 0)
    }

    pub(super) fn has_omitted_fn_impure_default(
        &self,
        index: &DefaultIndex,
        decl_id: DeclId,
        args: &[CallArg],
        is_method_call: bool,
    ) -> bool {
        if index.has_static_omitted_fn_impure_default(decl_id, args, is_method_call) {
            return true;
        }
        let (Some(local_impure), Some(meta)) = (
            self.local_impure_param_defaults.get(&decl_id),
            index.fn_default_meta.get(&decl_id),
        ) else {
            return false;
        };
        let extra_pos = usize::from(is_method_call && !meta.is_method);
        any_omitted_in(local_impure, &meta.param_order, args, extra_pos)
    }

    pub(super) fn decl_has_any_impure_param_default(
        &self,
        index: &DefaultIndex,
        decl_id: DeclId,
    ) -> bool {
        index.decl_has_static_impure_param_default(decl_id)
            || self
                .local_impure_param_defaults
                .get(&decl_id)
                .is_some_and(|ps| !ps.is_empty())
    }

    pub(super) fn nested_fn_uses_local_impure_default(
        &self,
        index: &DefaultIndex,
        decl_id: DeclId,
    ) -> bool {
        index
            .nested_struct_defaults
            .get(&decl_id)
            .is_some_and(|sdefs| {
                sdefs
                    .iter()
                    .any(|&(sd, f)| self.is_local_struct_default_impure(sd, f))
            })
            || index
                .nested_param_defaults
                .get(&decl_id)
                .is_some_and(|pdefs| {
                    pdefs
                        .iter()
                        .any(|&(fd, p)| self.is_local_param_default_impure(fd, p))
                })
    }
}
