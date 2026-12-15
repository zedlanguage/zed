//! Integration bridge extracting [`BtaSeeds`] from a [`StagedUnit`] and
//! running [`analyze_bta`] over its elaborated `PreSpecZir` (`design/05-02 §3`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, CallArg, Decl, DeclId, Expr, Type as AstType, TypeId as AstTypeId,
};

use crate::StagedUnit;
use crate::ast_walk::{push_expr_children, unwrap_decl_id};
use crate::bta::shape::{augment_spec_mask_with_shape_triggers, scan_shape_triggers};
use crate::bta::{BtaConfig, BtaError, BtaSeeds, BtaSummary, analyze_bta};

/// Extracts [`BtaSeeds`] from a [`StagedUnit`]: `@hash`-pinned build inputs,
/// `@cryptosafe` & `secret()` scopes, `#untrusted` taint annotations, impure
/// external effects, `SpecMask`s augmented by `T::shape` triggers, and AST
/// compile-time hint reads.
#[must_use]
pub fn extract_staged_bta_seeds(unit: &StagedUnit, interner: &Interner) -> BtaSeeds {
    let mut seeds = BtaSeeds::default();
    let ast = &unit.parsed.arena;
    seeds.shape_triggers =
        scan_shape_triggers(ast, &unit.parsed.top_decls, &unit.resolved, interner);

    let Some(elab) = unit.elaborated.as_ref() else {
        return seeds;
    };

    for &raw_id in &unit.parsed.top_decls {
        scan_decl_seeds(ast, raw_id, unit, elab, interner, &mut seeds);
    }

    for (def, &fid) in elab.func_ids.iter() {
        seeds.func_defs.insert(fid, def);
        let effects = unit.typed.effects.def_effects(def);
        if !effects.is_pure()
            || unit
                .typed
                .termination_verdict(def)
                .is_some_and(|v| v.fuel_limit.is_some())
        {
            seeds.impure_funcs.insert(fid);
        }
        let fsum = unit.typed.effects.def_fact_summary(def);
        let body_reg = elab
            .module
            .funcs
            .get(fid)
            .and_then(|f| elab.module.regions.get(f.body));
        if let Some(reg) = body_reg {
            for &sym in &fsum.taints {
                match interner.resolve(sym) {
                    Some("untrusted") => seeds.untrusted_values.extend(&reg.results),
                    Some("secret") => seeds.secret_values.extend(&reg.results),
                    _ => {}
                }
            }
        }
        let arity = body_reg.map_or(0, |r| r.params.len());
        let base_mask = unit
            .spec
            .masks
            .get(&def)
            .cloned()
            .unwrap_or_else(|| crate::SpecMask::from_indices(arity, Vec::new()));
        let aug = augment_spec_mask_with_shape_triggers(def, &base_mask, &seeds.shape_triggers);
        if !aug.is_empty() {
            seeds.spec_masks.insert(fid, aug);
        }
    }

    if !seeds.shape_triggers.hint_reads.is_empty() {
        let hint_spans: FastHashSet<_> = seeds
            .shape_triggers
            .hint_reads
            .iter()
            .map(|r| r.span)
            .collect();
        for (nid, _) in elab.module.nodes.iter_enumerated() {
            if let Some(sp) = elab.module.node_span(nid)
                && hint_spans.contains(&sp)
            {
                seeds.hint_nodes.insert(nid);
            }
        }
    }

    seeds
}

/// Runs [`analyze_bta`] directly over a [`StagedUnit`]'s elaborated `PreSpecZir`.
/// Returns `Ok(None)` when the unit had upstream errors and produced no `ZirModule`.
pub fn analyze_staged_bta(
    unit: &StagedUnit,
    interner: &Interner,
    config: BtaConfig,
) -> Result<Option<BtaSummary>, BtaError> {
    let Some(elab) = unit.elaborated.as_ref() else {
        return Ok(None);
    };
    let seeds = extract_staged_bta_seeds(unit, interner);
    let summary = analyze_bta(&elab.module, &seeds, interner, config)?;
    Ok(Some(summary))
}

fn scan_decl_seeds(
    ast: &AstArena,
    raw_id: DeclId,
    unit: &StagedUnit,
    elab: &zed_check::ElaboratedUnit,
    interner: &Interner,
    seeds: &mut BtaSeeds,
) {
    let mut cur = raw_id;
    let mut is_cs = false;
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(cur) {
        for a in annots {
            if interner.resolve(a.name) == Some("cryptosafe") {
                is_cs = true;
            }
        }
        cur = *decl;
    }
    let inner = unwrap_decl_id(ast, cur);
    if let Some(Decl::Import {
        path, pin: Some(_), ..
    }) = ast.decl(inner)
        && let Some(&last) = path.last()
        && !is_ambient_impure_port(interner.resolve(last))
    {
        seeds.pinned_ports.insert(last);
    }
    let Some(def) = unit.resolved.decl_def(inner) else {
        return;
    };
    let Some(&fid) = elab.func_ids.get(def) else {
        return;
    };
    let (is_method, params, body) = match ast.decl(inner) {
        Some(Decl::Function { params, body, .. }) => (false, params.as_slice(), *body),
        Some(Decl::Method { params, body, .. }) => (true, params.as_slice(), *body),
        _ => return,
    };
    if is_cs || expr_has_cryptosafe(ast, body, interner) {
        seeds.cryptosafe_funcs.insert(fid);
    }
    let offset = usize::from(is_method);
    for (i, p) in params.iter().enumerate() {
        let Some(tid) = p.ty else {
            continue;
        };
        let slot = u32::try_from(i + offset).unwrap_or(u32::MAX);
        if ast_type_has_taint(ast, tid, interner, "secret") {
            seeds.secret_params.insert((fid, slot));
        }
        if ast_type_has_taint(ast, tid, interner, "untrusted") {
            seeds.untrusted_params.insert((fid, slot));
        }
    }
}

fn is_ambient_impure_port(name: Option<&str>) -> bool {
    matches!(
        name,
        Some(
            "clock"
                | "now"
                | "wallTime"
                | "systemZone"
                | "rand"
                | "random"
                | "randomBytes"
                | "rng"
                | "entropy"
                | "stdin"
                | "stdout"
                | "stderr"
                | "fs"
                | "net"
                | "env"
                | "io"
                | "sys"
        )
    )
}

fn expr_has_cryptosafe(ast: &AstArena, root: zed_syntax::ast::ExprId, interner: &Interner) -> bool {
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

fn ast_type_has_taint(
    ast: &AstArena,
    root: AstTypeId,
    interner: &Interner,
    target_label: &str,
) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if ast
            .type_facets(tid)
            .unwrap_or(&[])
            .iter()
            .any(|f| facet_matches_taint(ast, f.facet, &f.args, interner, target_label))
        {
            return true;
        }
        match ast.ty(tid) {
            Some(
                AstType::Array(inner) | AstType::Not(inner) | AstType::Range { base: inner, .. },
            ) => stack.push(*inner),
            Some(AstType::Tuple(ts) | AstType::And(ts) | AstType::Or(ts)) => {
                stack.extend(ts.iter().copied());
            }
            Some(AstType::Diff { base, without }) => stack.extend([*base, *without]),
            Some(AstType::Record(fs)) => {
                for f in fs {
                    stack.push(f.ty);
                }
            }
            Some(AstType::Apply { args, .. } | AstType::AtomApply { args, .. }) => {
                for a in args {
                    stack.push(a.ty);
                }
            }
            Some(AstType::Arrow { params, ret, .. }) => {
                stack.push(*ret);
                for p in params {
                    stack.push(p.ty);
                }
            }
            _ => {}
        }
    }
    false
}

fn facet_matches_taint(
    ast: &AstArena,
    facet: SymId,
    args: &[CallArg],
    interner: &Interner,
    target_label: &str,
) -> bool {
    let name = interner.resolve(facet);
    if name == Some(target_label) {
        return true;
    }
    if name != Some("taint") {
        return false;
    }
    args.iter()
        .any(|a| match a.value.and_then(|e| ast.expr(e)) {
            Some(Expr::Atom(s) | Expr::Name(s)) => interner.resolve(*s) == Some(target_label),
            Some(Expr::String(s)) => interner
                .resolve(*s)
                .is_some_and(|raw| raw.trim_matches('"') == target_label),
            _ => false,
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{StageLimits, compile_unit_interleaved};
    use zed_span::FileId;

    #[test]
    fn stg_b_002_ambient_impure_ports_are_never_pinned() {
        assert!(is_ambient_impure_port(Some("clock")));
        assert!(is_ambient_impure_port(Some("rand")));
        assert!(!is_ambient_impure_port(Some("schema")));
        assert!(!is_ambient_impure_port(None));

        let mut interner = Interner::new();
        let src = r#"
import cfg.schema @hash("sha256:abc");
import sys.clock @hash("sha256:def");
f(x: int) -> int = { @cryptosafe (x + 1) };
"#;
        let mut base = compile_unit_interleaved(
            FileId(90),
            "f(x: int) -> int = x + 1;",
            &mut interner,
            StageLimits::default(),
        )
        .expect("base compile");
        let mut staged =
            compile_unit_interleaved(FileId(91), src, &mut interner, StageLimits::default())
                .expect("compile_unit_interleaved");
        staged.elaborated = base.elaborated.take();
        let seeds = extract_staged_bta_seeds(&staged, &interner);
        assert!(seeds.pinned_ports.contains(&interner.intern("schema")));
        assert!(!seeds.pinned_ports.contains(&interner.intern("clock")));
        let _ = analyze_staged_bta(&staged, &interner, BtaConfig::default());
    }
}
