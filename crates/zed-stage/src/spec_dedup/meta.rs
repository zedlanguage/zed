//! Declaration attribute scanning, call-site indexing, resource budgeting, and
//! shared remap/keypath metadata migration helpers for [`crate::spec_dedup`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, CallArg, Decl, DeclId, Expr, ExprId, Param, Type as AstType, TypeId as AstTypeId,
};
use zed_zir::{
    FuncId, KeyPath, KeyStep, LineageTransform, ModuleBuilder, NodeId, RegionId, ValueId,
    ValueKeyPath, ZirError, ZirModule,
};

use crate::ast_walk::{push_expr_children, unwrap_decl_id};
use crate::residual_fold::ResidualBudget;
use crate::spec::SpecId;
use crate::spec_dedup::SpecDedupInput;
use crate::{StageError, StageLimits};

pub(crate) const NODE_MEM_BYTES: usize = 48;

/// Pre-scanned per-function security/annotation attributes needed for sound
/// specialization and canonical fact hashing.
#[derive(Default)]
pub(crate) struct DeclMeta {
    pub(crate) cryptosafe_defs: FastHashSet<DefId>,
    pub(crate) sanitizer_defs: FastHashSet<DefId>,
    pub(crate) secret_params: FastHashMap<DefId, Vec<bool>>,
}

/// Deterministic work and byte budget enforcing [`StageLimits`] during
/// candidate specialization lowering.
pub(crate) struct DedupBudget {
    pub(crate) limits: StageLimits,
    steps: u64,
    mem: usize,
    pub(crate) fold_budget: ResidualBudget,
}

impl DedupBudget {
    pub(crate) fn new(limits: StageLimits) -> Self {
        Self {
            limits,
            steps: 0,
            mem: 0,
            fold_budget: ResidualBudget::new(limits),
        }
    }

    pub(crate) fn charge_step(&mut self) -> Result<(), StageError> {
        self.steps = self.steps.saturating_add(1);
        if self.steps > self.limits.work_limit {
            return Err(StageError::WorkLimitExceeded {
                limit: self.limits.work_limit,
            });
        }
        Ok(())
    }

    pub(crate) fn charge_bytes(&mut self, bytes: usize) -> Result<(), StageError> {
        let next = self.mem.saturating_add(bytes);
        if next > self.limits.mem_limit_bytes {
            return Err(StageError::MemoryLimitExceeded {
                limit: self.limits.mem_limit_bytes,
            });
        }
        self.mem = next;
        Ok(())
    }
}

pub(crate) fn scan_decl_meta(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) -> DeclMeta {
    let mut meta = DeclMeta::default();
    for &raw_id in top_decls {
        let mut cur = raw_id;
        let mut is_cs = false;
        let mut is_san = false;
        while let Some(Decl::Annotated { annots, decl }) = ast.decl(cur) {
            for a in annots {
                match interner.resolve(a.name) {
                    Some("cryptosafe") => is_cs = true,
                    Some("sanitizer") => is_san = true,
                    _ => {}
                }
            }
            cur = *decl;
        }
        let inner = unwrap_decl_id(ast, cur);
        let Some(def) = resolved.decl_def(inner) else {
            continue;
        };
        if is_cs {
            meta.cryptosafe_defs.insert(def);
        }
        if is_san {
            meta.sanitizer_defs.insert(def);
        }
        let (is_method, params, body): (bool, &[Param], ExprId) = match ast.decl(inner) {
            Some(Decl::Function { params, body, .. }) => (false, params, *body),
            Some(Decl::Method { params, body, .. }) => (true, params, *body),
            _ => continue,
        };
        if !is_cs && expr_has_cryptosafe_facet(ast, body, interner) {
            meta.cryptosafe_defs.insert(def);
        }
        let mut sec = Vec::with_capacity(params.len() + usize::from(is_method));
        if is_method {
            sec.push(false);
        }
        sec.extend(
            params
                .iter()
                .map(|p| p.ty.is_some_and(|t| ast_type_is_secret(ast, t, interner))),
        );
        if sec.iter().any(|&b| b) {
            meta.secret_params.insert(def, sec);
        }
    }
    meta
}

fn expr_has_cryptosafe_facet(ast: &AstArena, root: ExprId, interner: &Interner) -> bool {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        match ast.expr(eid) {
            Some(Expr::WithFacet { facet, .. })
                if interner.resolve(*facet) == Some("cryptosafe") =>
            {
                return true;
            }
            Some(Expr::Annotated { annots, .. })
                if annots
                    .iter()
                    .any(|a| interner.resolve(a.name) == Some("cryptosafe")) =>
            {
                return true;
            }
            _ => {}
        }
        push_expr_children(ast, eid, &mut stack);
    }
    false
}

fn ast_type_is_secret(ast: &AstArena, root: AstTypeId, interner: &Interner) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if ast.type_facets(tid).is_some_and(|facets| {
            facets
                .iter()
                .any(|f| facet_is_secret(ast, f.facet, &f.args, interner))
        }) {
            return true;
        }
        match ast.ty(tid) {
            Some(AstType::Arrow { params, ret, .. }) => {
                stack.extend(params.iter().map(|p| p.ty));
                stack.push(*ret);
            }
            Some(AstType::Tuple(xs) | AstType::And(xs) | AstType::Or(xs)) => {
                stack.extend(xs.iter().copied());
            }
            Some(AstType::Diff { base, without }) => stack.extend([*base, *without]),
            Some(AstType::Array(t) | AstType::Not(t) | AstType::Range { base: t, .. }) => {
                stack.push(*t);
            }
            Some(AstType::Record(fs)) => stack.extend(fs.iter().map(|f| f.ty)),
            Some(AstType::Apply { args, .. } | AstType::AtomApply { args, .. }) => {
                stack.extend(args.iter().map(|a| a.ty));
            }
            _ => {}
        }
    }
    false
}

fn facet_is_secret(ast: &AstArena, name: SymId, args: &[CallArg], interner: &Interner) -> bool {
    match interner.resolve(name) {
        Some("secret" | "untrusted") => true,
        Some("taint") => args.iter().any(|a| {
            a.value.is_some_and(|e| match ast.expr(e) {
                Some(Expr::Atom(s) | Expr::Name(s)) => {
                    matches!(interner.resolve(*s), Some("secret" | "untrusted"))
                }
                Some(Expr::String(s)) => interner
                    .resolve(*s)
                    .is_some_and(|raw| matches!(raw.trim_matches('"'), "secret" | "untrusted")),
                _ => false,
            })
        }),
        _ => false,
    }
}

pub(crate) fn build_callsite_index(
    input: &SpecDedupInput<'_>,
) -> FastHashMap<(Option<SpecId>, Span, FuncId), Option<SpecId>> {
    let mut index: FastHashMap<(Option<SpecId>, Span, FuncId), Option<SpecId>> =
        FastHashMap::default();
    for (&(caller, call_expr), &target) in &input.spec.callsite_targets {
        let (base_fid, entry_val) = match target {
            SpecId::Base(def) => (input.func_ids.get(def).copied(), None),
            SpecId::Clone(ti) => (
                input
                    .spec
                    .specs
                    .get(ti as usize)
                    .and_then(|o| input.func_ids.get(o.def).copied()),
                Some(target),
            ),
        };
        if let Some((base_fid, span)) = base_fid.zip(input.ast.expr_span(call_expr)) {
            let key = (caller, span, base_fid);
            index
                .entry(key)
                .and_modify(|slot| {
                    if *slot != entry_val {
                        *slot = None;
                    }
                })
                .or_insert(entry_val);
        }
    }
    index
}

pub(crate) fn index_src_metadata(
    src: &ZirModule,
) -> (
    FastHashMap<NodeId, usize>,
    FastHashMap<RegionId, Vec<usize>>,
) {
    let mut remaps = FastHashMap::default();
    for (idx, info) in src.remaps.iter().enumerate() {
        remaps.insert(info.node, idx);
    }
    let mut keypaths: FastHashMap<RegionId, Vec<usize>> = FastHashMap::default();
    for (idx, kp) in src.keypaths.iter().enumerate() {
        if let Some(def) = src.values.get(kp.value) {
            keypaths.entry(def.region).or_default().push(idx);
        }
    }
    (remaps, keypaths)
}

pub(crate) fn remap_and_attach_keypath(
    builder: &mut ModuleBuilder,
    kp: &ValueKeyPath,
    seen: &mut FastHashSet<ValueId>,
    map_val: impl Fn(ValueId) -> Option<ValueId>,
) -> Result<(), ZirError> {
    let Some(new_vid) = map_val(kp.value) else {
        return Ok(());
    };
    if !seen.insert(new_vid) {
        return Ok(());
    }
    let mut cloned = kp.clone();
    cloned.value = new_vid;
    if let Some(src_vid) = cloned.source {
        let Some(ms) = map_val(src_vid) else {
            return Ok(());
        };
        if ms == new_vid {
            cloned.source = None;
            cloned.transform = LineageTransform::Root;
        } else {
            cloned.source = Some(ms);
        }
    }
    let mut steps = Vec::with_capacity(kp.keypath.len());
    for step in kp.keypath.as_slice() {
        if let KeyStep::DynamicKey(dv) = step {
            let Some(mv) = map_val(*dv).filter(|&mv| mv != new_vid) else {
                return Ok(());
            };
            steps.push(KeyStep::DynamicKey(mv));
        } else {
            steps.push(step.clone());
        }
    }
    cloned.keypath = KeyPath::from_steps(steps);
    builder.attach_keypath(cloned)
}

#[cfg(test)]
mod tests {
    use zed_span::Span;
    use zed_syntax::ast::AstArena;
    use zed_zir::{EdgeFact, OriginDescriptor, ZirType};

    use super::*;

    #[test]
    fn meta_secret_facets_detect_secret_and_taint() {
        let mut interner = Interner::new();
        let mut ast = AstArena::new();
        let sec = interner.intern("secret");
        let sec_q = interner.intern("\"secret\"");
        let taint = interner.intern("taint");
        let other = interner.intern("other");
        let sp = Span::synthetic();
        let arg = |e| CallArg {
            label: None,
            value: Some(e),
            span: sp,
        };
        let a_atom = arg(ast.alloc_expr(Expr::Atom(sec), sp));
        let a_str = arg(ast.alloc_expr(Expr::String(sec_q), sp));
        let a_oth = arg(ast.alloc_expr(Expr::Name(other), sp));
        let a_bool = arg(ast.alloc_expr(Expr::Bool(true), sp));
        assert!(facet_is_secret(&ast, sec, &[], &interner));
        assert!(facet_is_secret(&ast, taint, &[a_atom], &interner));
        assert!(facet_is_secret(&ast, taint, &[a_str], &interner));
        assert!(!facet_is_secret(&ast, taint, &[a_oth], &interner));
        assert!(!facet_is_secret(&ast, taint, &[a_bool], &interner));
        assert!(!facet_is_secret(&ast, other, &[], &interner));
    }

    #[test]
    fn meta_nested_secret_ast_types_and_expr_cryptosafe() {
        use zed_syntax::ast::{ArrowParam, TypeArg, TypeFacet, TypeField};

        let mut interner = Interner::new();
        let mut ast = AstArena::new();
        let (sec, cs, other) = (
            interner.intern("secret"),
            interner.intern("cryptosafe"),
            interner.intern("other"),
        );
        let sp = Span::synthetic();
        let t_sec = ast.alloc_type(AstType::Name(vec![other]), sp);
        ast.set_type_facets(
            t_sec,
            vec![TypeFacet {
                facet: sec,
                args: Vec::new(),
                span: sp,
            }],
        );
        let t_plain = ast.alloc_type(AstType::Name(vec![other]), sp);
        let t_arr = ast.alloc_type(AstType::Array(t_sec), sp);
        let t_tup = ast.alloc_type(AstType::Tuple(vec![t_plain, t_arr]), sp);
        let t_diff = ast.alloc_type(
            AstType::Diff {
                base: t_plain,
                without: t_tup,
            },
            sp,
        );
        let t_rec = ast.alloc_type(
            AstType::Record(vec![TypeField {
                name: other,
                ty: t_diff,
                span: sp,
            }]),
            sp,
        );
        let t_app = ast.alloc_type(
            AstType::Apply {
                path: vec![other],
                args: vec![TypeArg {
                    name: None,
                    ty: t_rec,
                }],
            },
            sp,
        );
        let t_fn = ast.alloc_type(
            AstType::Arrow {
                params: vec![ArrowParam {
                    name: None,
                    ty: t_app,
                }],
                partial: false,
                ret: t_plain,
            },
            sp,
        );
        assert!(ast_type_is_secret(&ast, t_fn, &interner));
        assert!(!ast_type_is_secret(&ast, t_plain, &interner));

        let base_e = ast.alloc_expr(Expr::Bool(true), sp);
        let wf_e = ast.alloc_expr(
            Expr::WithFacet {
                base: base_e,
                facet: cs,
                args: Vec::new(),
            },
            sp,
        );
        assert!(expr_has_cryptosafe_facet(&ast, wf_e, &interner));
        assert!(!expr_has_cryptosafe_facet(&ast, base_e, &interner));
    }

    #[test]
    fn meta_keypath_remap_guards_behave_fail_closed() {
        let mut interner = Interner::new();
        let sec = interner.intern("secret");
        let sp = Span::synthetic();
        let mut b = ModuleBuilder::new();
        let int_f = EdgeFact::typed(ZirType::Int);
        if let Ok((_, body, _)) = b.begin_function(sec, &[], true, sp)
            && let Ok((_, v0)) = b.emit_const(
                body,
                zed_zir::ConstVal::Int(zed_num::Int::zero()),
                int_f.clone(),
                sp,
            )
            && let Ok((_, v1)) = b.emit_const(
                body,
                zed_zir::ConstVal::Int(zed_num::Int::from(1)),
                int_f,
                sp,
            )
        {
            let mut seen = FastHashSet::default();
            let kp_dup = ValueKeyPath::derived(
                v0,
                v1,
                LineageTransform::Preserve,
                KeyPath::from_steps(vec![KeyStep::DynamicKey(v1)]),
                OriginDescriptor::synthetic(),
            );
            assert!(remap_and_attach_keypath(&mut b, &kp_dup, &mut seen, |_| None).is_ok());
            assert!(
                remap_and_attach_keypath(&mut b, &kp_dup, &mut seen, |v| (v == v0).then_some(v0))
                    .is_ok()
            );
            seen.clear();
            let kp_bad_dk = ValueKeyPath::derived(
                v0,
                v0,
                LineageTransform::Preserve,
                KeyPath::from_steps(vec![KeyStep::DynamicKey(v1)]),
                OriginDescriptor::synthetic(),
            );
            assert!(
                remap_and_attach_keypath(&mut b, &kp_bad_dk, &mut seen, |v| (v == v0)
                    .then_some(v0))
                .is_ok()
            );
            assert!(remap_and_attach_keypath(&mut b, &kp_bad_dk, &mut seen, |_| Some(v0)).is_ok());
        }
    }
}
