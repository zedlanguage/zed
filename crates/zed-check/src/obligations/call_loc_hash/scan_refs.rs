//! Symbol-reference edge recording, default-expression dependency edges, outer
//! capture tracking, index assembly, and fixed-point propagation for
//! [`super::scan`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_syntax::ast::{Annot, BoundaryItem, CallArg, DeclId, ExprId, IndexKey};

use crate::erased::is_builtin_impure_name;

use super::super::call_loc_hash_ast::is_diagnostic_name;
use super::defaults::{CALL_LOCATION_IDENT, DefaultIndex, FnDefaultMeta, supplied_params, sym_str};
use super::env::DiagFnIndex;
use super::scan::{FnOwner, LocalEntry, LocalKind, UnitScan};
use super::scan_step::{ScanTask, run_scan};

impl UnitScan<'_> {
    pub(super) fn record_struct_ctor_call(&mut self, struct_decl: DeclId, args: &[CallArg]) {
        let Some(top_frame) = self.frames.last() else {
            return;
        };
        let owner = top_frame.owner;
        if let Some(order) = self.top.struct_field_order.get(&struct_decl) {
            let supplied = supplied_params(order, args, 0);
            for &fname in order {
                if !supplied.contains(&fname) {
                    self.all_callers_of
                        .entry(FnOwner::StructDefault(struct_decl, fname))
                        .or_default()
                        .push(owner);
                    match owner {
                        FnOwner::StructDefault(cs, cf) => {
                            self.struct_default_deps.entry(cs).or_default().push((
                                cf,
                                struct_decl,
                                fname,
                            ));
                        }
                        FnOwner::ParamDefault(cf, cp) => {
                            self.param_default_struct_deps.entry(cf).or_default().push((
                                cp,
                                struct_decl,
                                fname,
                            ));
                        }
                        FnOwner::Nested(cf) => {
                            self.nested_struct_defaults
                                .entry(cf)
                                .or_default()
                                .push((struct_decl, fname));
                        }
                        FnOwner::Top(_) => {}
                    }
                }
            }
        }
    }

    pub(super) fn record_sym_ref(&mut self, sym: SymId, allow_local_var: bool) {
        self.record_sym_use(sym, None, allow_local_var);
    }

    pub(super) fn record_call_callee(
        &mut self,
        sym: SymId,
        args: &[CallArg],
        allow_local_var: bool,
        is_method_call: bool,
    ) {
        self.record_sym_use(sym, Some((args, is_method_call)), allow_local_var);
    }

    fn record_capture(&mut self, depth: usize, sym: SymId, is_nested_fn: bool) {
        for frame in &self.frames {
            if depth >= frame.bind_depth {
                continue;
            }
            match frame.owner {
                FnOwner::Nested(cur_did) => {
                    let dst = if is_nested_fn {
                        &mut self.nested_local_callees
                    } else {
                        &mut self.nested_captured_vars
                    };
                    dst.entry(cur_did).or_default().push(sym);
                }
                FnOwner::StructDefault(sdecl, fname) => {
                    self.struct_default_captured_vars
                        .entry(sdecl)
                        .or_default()
                        .push((fname, sym));
                }
                FnOwner::ParamDefault(fdecl, pname) => {
                    self.param_default_captured_vars
                        .entry(fdecl)
                        .or_default()
                        .push((pname, sym));
                }
                FnOwner::Top(_) => {}
            }
        }
    }

    fn record_local_sym_use(
        &mut self,
        sym: SymId,
        owner: FnOwner,
        can_obs: bool,
        call_args: Option<(&[CallArg], bool)>,
        allow_local_var: bool,
    ) -> bool {
        let Some(&LocalEntry { depth, kind }) = self.local_depth.get(&sym) else {
            return false;
        };
        if let LocalKind::NestedFn(target_did) = kind {
            let target = FnOwner::Nested(target_did);
            self.all_callers_of.entry(target).or_default().push(owner);
            if can_obs {
                self.loc_callers_of.entry(target).or_default().push(owner);
            }
            self.record_capture(depth, sym, true);
            record_fn_param_default_edges(
                owner,
                target_did,
                call_args,
                &self.top.fn_default_meta,
                &mut self.all_callers_of,
                &mut self.nested_param_defaults,
            );
            return true;
        }
        self.record_capture(depth, sym, false);
        allow_local_var
    }

    fn record_sym_use(
        &mut self,
        sym: SymId,
        call_args: Option<(&[CallArg], bool)>,
        allow_local_var: bool,
    ) {
        let Some(top_frame) = self.frames.last() else {
            return;
        };
        let owner = top_frame.owner;
        let can_obs = top_frame.can_observe_loc;
        if self.record_local_sym_use(sym, owner, can_obs, call_args, allow_local_var) {
            return;
        }
        if sym_str(self.interner, sym) == CALL_LOCATION_IDENT {
            if can_obs {
                self.loc_owners.insert(owner);
            }
            return;
        }
        if !self.top.user_top_free_names.contains(&sym)
            && is_builtin_impure_name(self.interner, sym)
            && !is_diagnostic_name(self.interner, sym)
        {
            self.mark_current_effectful();
        }
        if self.top.all_top_callables.contains(&sym) {
            let target = FnOwner::Top(sym);
            self.all_callers_of.entry(target).or_default().push(owner);
            if can_obs && self.top.top_can_observe_loc.contains(&sym) {
                self.loc_callers_of.entry(target).or_default().push(owner);
            }
            if let Some(decls) = self.top.top_fn_decls_with_defaults.get(&sym) {
                for &fn_did in decls {
                    record_fn_param_default_edges(
                        owner,
                        fn_did,
                        call_args,
                        &self.top.fn_default_meta,
                        &mut self.all_callers_of,
                        &mut self.nested_param_defaults,
                    );
                }
            }
        }
    }
}

fn record_fn_param_default_edges(
    owner: FnOwner,
    fn_did: DeclId,
    call_args: Option<(&[CallArg], bool)>,
    fn_default_meta: &FastHashMap<DeclId, FnDefaultMeta>,
    all_callers_of: &mut FastHashMap<FnOwner, Vec<FnOwner>>,
    nested_param_defaults: &mut FastHashMap<DeclId, Vec<(DeclId, SymId)>>,
) {
    let Some(meta) = fn_default_meta.get(&fn_did) else {
        return;
    };
    let supplied = call_args.map(|(args, is_m)| {
        supplied_params(
            &meta.param_order,
            args,
            usize::from(is_m && !meta.is_method),
        )
    });
    for &pname in &meta.defaulted_params {
        if supplied.as_ref().is_none_or(|s| !s.contains(&pname)) {
            all_callers_of
                .entry(FnOwner::ParamDefault(fn_did, pname))
                .or_default()
                .push(owner);
            if let FnOwner::Nested(caller_did) = owner {
                nested_param_defaults
                    .entry(caller_did)
                    .or_default()
                    .push((fn_did, pname));
            }
        }
    }
}

pub(super) fn build_index(scanner: UnitScan<'_>) -> DiagFnIndex {
    let top = scanner.top;
    let mut effectful_fns = FastHashSet::default();
    let mut nested_effectful = FastHashSet::default();
    let mut impure_struct_defaults: FastHashMap<DeclId, FastHashSet<SymId>> =
        FastHashMap::default();
    let mut impure_param_defaults: FastHashMap<DeclId, FastHashSet<SymId>> = FastHashMap::default();
    for owner in scanner.effectful_owners {
        match owner {
            FnOwner::Top(s) => {
                effectful_fns.insert(s);
            }
            FnOwner::Nested(d) => {
                nested_effectful.insert(d);
            }
            FnOwner::StructDefault(d, f) => {
                impure_struct_defaults.entry(d).or_default().insert(f);
            }
            FnOwner::ParamDefault(d, p) => {
                impure_param_defaults.entry(d).or_default().insert(p);
            }
        }
    }
    let (mut diag_observes_call_loc, mut nested_observes_call_loc) =
        (FastHashSet::default(), FastHashSet::default());
    for owner in scanner.loc_owners {
        match owner {
            FnOwner::Top(s) => {
                diag_observes_call_loc.insert(s);
            }
            FnOwner::Nested(d) => {
                nested_observes_call_loc.insert(d);
            }
            FnOwner::StructDefault(_, _) | FnOwner::ParamDefault(_, _) => {}
        }
    }
    let impure_diag_fns = top
        .diag_fns
        .iter()
        .copied()
        .filter(|s| effectful_fns.contains(s))
        .collect();
    let defaults = DefaultIndex {
        struct_field_order: top.struct_field_order,
        impure_struct_defaults,
        struct_default_captured_vars: scanner.struct_default_captured_vars,
        struct_default_deps: scanner.struct_default_deps,
        fn_default_meta: top.fn_default_meta,
        top_fn_decls_with_defaults: top.top_fn_decls_with_defaults,
        impure_param_defaults,
        param_default_captured_vars: scanner.param_default_captured_vars,
        param_default_struct_deps: scanner.param_default_struct_deps,
        nested_struct_defaults: scanner.nested_struct_defaults,
        nested_param_defaults: scanner.nested_param_defaults,
    };
    DiagFnIndex {
        diag_fns: top.diag_fns,
        non_diag_top: top.non_diag_top,
        plain_top: top.plain_top,
        all_top_fns: top.all_top_fns,
        user_top_free_names: top.user_top_free_names,
        top_structs: top.top_structs,
        defaults,
        effectful_fns,
        impure_diag_fns,
        diag_observes_call_loc,
        nested_effectful,
        nested_observes_call_loc,
        nested_captured_vars: scanner.nested_captured_vars,
        nested_local_callees: scanner.nested_local_callees,
    }
}

pub(super) fn push_annot_arg_tasks(stack: &mut Vec<ScanTask>, annots: &[Annot]) {
    for arg in annots.iter().flat_map(|a| &a.args) {
        if let Some(v) = arg.value {
            stack.push(ScanTask::Expr(v));
        }
    }
}

pub(super) fn push_indexed_tasks(
    stack: &mut Vec<ScanTask>,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
) {
    for b in boundaries {
        push_keys(stack, &b.keys);
        stack.push(ScanTask::Expr(b.value));
    }
    push_keys(stack, keys);
    stack.push(ScanTask::Expr(value));
}

pub(super) fn push_keys(stack: &mut Vec<ScanTask>, keys: &[IndexKey]) {
    for k in keys {
        match *k {
            IndexKey::Bound { iter, .. } => stack.push(ScanTask::Expr(iter)),
            IndexKey::Expr { expr, .. } => stack.push(ScanTask::Expr(expr)),
        }
    }
}

pub(super) fn scan_owned_expr(
    sc: &mut UnitScan<'_>,
    owner: FnOwner,
    can_obs: bool,
    annots: &[Annot],
    expr: ExprId,
    stack: &mut Vec<ScanTask>,
    kids: &mut Vec<ExprId>,
) {
    stack.clear();
    sc.frames.clear();
    sc.push_owner(owner, can_obs);
    push_annot_arg_tasks(stack, annots);
    stack.push(ScanTask::Expr(expr));
    run_scan(sc, stack, kids);
    sc.frames.clear();
}

pub(super) fn propagate_owner_set(
    set: &mut FastHashSet<FnOwner>,
    callers_of: &FastHashMap<FnOwner, Vec<FnOwner>>,
) {
    let mut work: Vec<FnOwner> = set.iter().copied().collect();
    while let Some(callee) = work.pop() {
        if let Some(callers) = callers_of.get(&callee) {
            for &caller in callers {
                if set.insert(caller) {
                    work.push(caller);
                }
            }
        }
    }
}
