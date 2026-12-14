//! Static checker metadata and runtime value-trace query layer per [`DefId`] / [`ExprId`].

#![forbid(unsafe_code)]

use zed_check::inexact::{PrecisionLevel, PrecisionTable, analyze_unit_precision};
use zed_check::taint::{TaintSummary, TaintTable, check_typed_unit_taint};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_kernel::{EvalValueTrace, Value, VarValueTrace};
use zed_resolve::{DefId, DefKind};
use zed_span::Span;
use zed_stage::StagedUnit;
use zed_syntax::ast::{Decl, ExprId};
use zed_types::{TypeNode, format_type};

use crate::inspect_ast::{
    collect_ast_def_facts, collect_loop_defs, collect_perceus_facts, map_trace_to_defs,
    push_unique, unwrap_annot,
};
use crate::json::format_surface;

/// One rendered row of a multi-stage value table (`Stage | Value`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StageRow {
    pub step: usize,
    pub value: String,
}

/// Precomputed static checker + runtime trace metadata index over a [`StagedUnit`].
pub struct InspectorMeta<'a> {
    pub staged: &'a StagedUnit,
    pub interner: &'a Interner,
    pub taint: TaintTable,
    pub precision: PrecisionTable,
    pub loop_defs: FastHashSet<DefId>,
    pub def_annots: FastHashMap<DefId, Vec<String>>,
    pub def_ast_taints: FastHashMap<DefId, Vec<String>>,
    pub def_ast_traits: FastHashMap<DefId, Vec<String>>,
    pub def_ports: FastHashMap<DefId, Vec<String>>,
    pub reuse_names: FastHashSet<SymId>,
    pub borrowed_params: FastHashSet<(SymId, usize)>,
    pub runtime_defs: FastHashMap<DefId, VarValueTrace>,
}

impl<'a> InspectorMeta<'a> {
    #[must_use]
    pub fn build(
        staged: &'a StagedUnit,
        interner: &'a Interner,
        effective_src: &'a str,
        trace: Option<&EvalValueTrace>,
    ) -> Self {
        let ast = &staged.parsed.arena;
        let top = &staged.parsed.top_decls;
        let taint = check_typed_unit_taint(ast, top, &staged.resolved, &staged.typed, interner);
        let precision = analyze_unit_precision(ast, top, &staged.resolved, &staged.typed, interner);
        let loop_defs = collect_loop_defs(staged, interner);
        let (def_annots, def_ast_taints, def_ast_traits, def_ports) =
            collect_ast_def_facts(staged, interner, effective_src);
        let (reuse_names, borrowed_params) = collect_perceus_facts(staged.elaborated.as_ref());
        let runtime_defs = match trace {
            Some(tr) => map_trace_to_defs(staged, tr),
            None => FastHashMap::default(),
        };
        Self {
            staged,
            interner,
            taint,
            precision,
            loop_defs,
            def_annots,
            def_ast_taints,
            def_ast_traits,
            def_ports,
            reuse_names,
            borrowed_params,
            runtime_defs,
        }
    }

    #[must_use]
    pub fn def_kind_str(&self, def_id: DefId) -> &'static str {
        if self.loop_defs.contains(&def_id) {
            return "loopVar";
        }
        match self.staged.resolved.def(def_id).map(|d| d.kind) {
            Some(DefKind::Func | DefKind::Method { .. } | DefKind::Prelude { is_func: true }) => {
                "fn"
            }
            Some(DefKind::Param) => "param",
            Some(DefKind::Field { .. }) => "field",
            _ => "binding",
        }
    }

    #[must_use]
    pub fn format_def_type(&self, def_id: DefId) -> String {
        self.staged.typed.def_type(def_id).map_or_else(
            || "_".to_owned(),
            |t| format_type(&self.staged.typed.arena, self.interner, t),
        )
    }

    #[must_use]
    pub fn format_expr_or_def_type(&self, eid: ExprId, def_id: Option<DefId>) -> String {
        self.staged
            .typed
            .expr_type(eid)
            .or_else(|| def_id.and_then(|d| self.staged.typed.def_type(d)))
            .map_or_else(
                || "_".to_owned(),
                |t| format_type(&self.staged.typed.arena, self.interner, t),
            )
    }

    #[must_use]
    pub fn def_units(&self, def_id: DefId) -> Option<String> {
        self.staged.typed.def_unit(def_id).map(str::to_owned)
    }

    #[must_use]
    pub fn expr_or_def_units(&self, eid: ExprId, def_id: Option<DefId>) -> Option<String> {
        self.staged
            .typed
            .expr_unit(eid)
            .map(str::to_owned)
            .or_else(|| def_id.and_then(|d| self.def_units(d)))
    }

    #[must_use]
    pub fn def_taints(&self, def_id: DefId) -> Vec<String> {
        let mut out = Vec::new();
        self.push_taint_summary(self.taint.def_summary(def_id), &mut out);
        for sym in &self.staged.typed.def_fact_summary(def_id).taints {
            let nm = self.interner.resolve_or_empty(*sym);
            if !nm.is_empty() && nm != "clean" {
                push_unique(&mut out, format!("#{nm}"));
            }
        }
        if let Some(extra) = self.def_ast_taints.get(&def_id) {
            for item in extra {
                push_unique(&mut out, item.clone());
            }
        }
        out
    }

    #[must_use]
    pub fn expr_or_def_taints(&self, eid: ExprId, def_id: Option<DefId>) -> Vec<String> {
        let mut out = def_id.map_or_else(Vec::new, |d| self.def_taints(d));
        self.push_taint_summary(self.taint.expr_summary(eid), &mut out);
        out
    }

    fn push_taint_summary(&self, sum: &TaintSummary, out: &mut Vec<String>) {
        let joined = sum.effective_taint().join(sum.secret_taint);
        for name in self.taint.lattice.minimal_upper_names(joined) {
            if name != "clean" {
                push_unique(out, format!("#{name}"));
            }
        }
        if sum.in_cryptosafe {
            push_unique(out, "@cryptosafe".to_owned());
        }
        if sum.is_sanitizer {
            push_unique(out, "@sanitizer".to_owned());
        }
    }

    #[must_use]
    pub fn def_annotations(&self, def_id: DefId) -> Vec<String> {
        self.def_annots.get(&def_id).cloned().unwrap_or_default()
    }

    #[must_use]
    pub fn def_effects(&self, def_id: DefId) -> Vec<String> {
        let fx = self.staged.typed.def_effects(def_id);
        let mut out = Vec::new();
        if !fx.reads_external && !fx.writes_external {
            out.push("pure".to_owned());
        } else {
            if fx.reads_external {
                out.push("readsExternal".to_owned());
            }
            if fx.writes_external {
                out.push("writesExternal".to_owned());
            }
        }
        if let Some(ports) = self.def_ports.get(&def_id) {
            for p in ports {
                push_unique(&mut out, p.clone());
            }
        }
        out
    }

    #[must_use]
    pub fn expr_effects(&self, eid: ExprId, def_id: Option<DefId>) -> Vec<String> {
        if let Some(d) = def_id {
            return self.def_effects(d);
        }
        let fx = self.staged.typed.expr_effects(eid);
        if !fx.reads_external && !fx.writes_external {
            vec!["pure".to_owned()]
        } else {
            let mut out = Vec::new();
            if fx.reads_external {
                out.push("readsExternal".to_owned());
            }
            if fx.writes_external {
                out.push("writesExternal".to_owned());
            }
            out
        }
    }

    #[must_use]
    pub fn def_traits(&self, def_id: DefId) -> Vec<String> {
        let mut out = self
            .def_ast_traits
            .get(&def_id)
            .cloned()
            .unwrap_or_default();
        if self.staged.known.const_defs.contains_key(&def_id) || self.is_singleton_top_const(def_id)
        {
            push_unique(&mut out, "S0 static constant".to_owned());
        }
        let fx = self.staged.typed.def_effects(def_id);
        if fx.writes_external && self.staged.typed.def_idempotent_write(def_id) {
            push_unique(&mut out, "idempotentWrite".to_owned());
        }
        let prec = self
            .precision
            .def_summary(def_id)
            .map(|s| &s.return_level)
            .or_else(|| self.precision.def_level_opt(def_id));
        if let Some(lvl) = prec {
            push_precision_trait(&mut out, lvl);
        }
        if let Some(info) = self.staged.resolved.def(def_id) {
            if self.reuse_names.contains(&info.name) {
                push_unique(&mut out, "Perceus reuse".to_owned());
            }
            if matches!(info.kind, DefKind::Param) && self.is_borrowed_param(info.span) {
                push_unique(&mut out, "Perceus borrowed".to_owned());
            }
        }
        out
    }

    #[must_use]
    pub fn expr_or_def_traits(&self, eid: ExprId, def_id: Option<DefId>) -> Vec<String> {
        let mut out = def_id.map_or_else(Vec::new, |d| self.def_traits(d));
        push_precision_trait(&mut out, self.precision.expr_level(eid));
        out
    }

    #[must_use]
    pub fn runtime_value_and_stages(
        &self,
        def_id: DefId,
        kind: &str,
    ) -> (Option<String>, Option<(Vec<StageRow>, usize)>) {
        let Some(vt) = self.runtime_defs.get(&def_id) else {
            return (None, None);
        };
        let Some(last) = &vt.last_value else {
            return (None, None);
        };
        if kind == "fn" && matches!(last, Value::Closure(_)) {
            return (None, None);
        }
        let val_str = format_surface(last, self.interner);
        let want_stages = kind == "loopVar" || vt.total_stages > 1;
        let stages = want_stages.then(|| {
            let rows = vt
                .stages_with_final()
                .into_iter()
                .map(|s| StageRow {
                    step: s.step,
                    value: format_surface(&s.value, self.interner),
                })
                .collect();
            (rows, vt.total_stages)
        });
        (Some(val_str), stages)
    }

    fn is_singleton_top_const(&self, def_id: DefId) -> bool {
        let Some(info) = self.staged.resolved.def(def_id) else {
            return false;
        };
        if !info.is_top || !matches!(info.kind, DefKind::Value) {
            return false;
        }
        let Some(ty) = self.staged.typed.def_type(def_id) else {
            return false;
        };
        match self.staged.typed.arena.get(ty) {
            Some(TypeNode::BoolLit(_)) => true,
            Some(TypeNode::Int(dom)) => dom.interval().as_singleton().is_some(),
            _ => false,
        }
    }

    fn is_borrowed_param(&self, span: Span) -> bool {
        let ast = &self.staged.parsed.arena;
        for &raw in &self.staged.parsed.top_decls {
            let inner = unwrap_annot(ast, raw);
            if let Some(Decl::Function { name, params, .. }) = ast.decl(inner) {
                for (idx, p) in params.iter().enumerate() {
                    if p.span == span && self.borrowed_params.contains(&(*name, idx)) {
                        return true;
                    }
                }
            }
        }
        false
    }
}

fn push_precision_trait(out: &mut Vec<String>, level: &PrecisionLevel) {
    match level {
        PrecisionLevel::Exact => {}
        PrecisionLevel::Ieee => push_unique(out, "inexact".to_owned()),
        PrecisionLevel::Approx(b) => push_unique(out, format!("inexact ({b})")),
        PrecisionLevel::Quantized => push_unique(out, "inexact (#quantized)".to_owned()),
    }
}
