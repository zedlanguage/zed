//! Checked end-to-end elaboration entrypoint (`elab-check`, `R1-07b`).
//!
//! Enforces the hard compiler invariant that Zed NEVER generates IR or code
//! from untypechecked inputs, and guarantees that every returned [`zed_zir::ZirModule`]
//! passes `zed_zir::validate_module`, `zed_zir::plan_module_rc`, and
//! `zed_zir::verify_rc_balance` before reaching Cranelift code generation.

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, Id};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::FileId;
use zed_syntax::ParseOutput;
use zed_syntax::ast::{AstArena, DeclId};
use zed_zir::validate::{ConsumeViolationKind, MustConsumeSpec, validate_must_consume};
use zed_zir::{
    EdgeFact, FuncId, ValueId, ZirError, ZirType, apply_alias_facts, plan_module_rc,
    validate_module, verify_rc_balance,
};

use crate::check_module_source;
use crate::elab::block_elab::count_blocking_resolve_errors;
use crate::elab::kernel_bridge::lower_unit_to_kernel;
use crate::elab::lower_expr_with::lower_unit_to_zir_with_seeds_and_roots;
use crate::elab::reach::ElabReachRoots;
use crate::elab::{ElabError, ElaboratedUnit, KernelOracle, collect_top_decls};
use crate::env::TypedUnit;
use crate::ports_consume::{MustConsumeDecl, collect_unit_must_consume_decls};

/// Elaborates a checked unit into a structurally validated, RC-verified
/// [`zed_zir::ZirModule`], its [`zed_zir::ModuleRcPlan`], and a differential
/// [`crate::elab::KernelOracle`].
///
/// Refuses immediately with [`ElabError::UntypecheckedInput`] if either
/// `resolved` or `typed` contains any errors.
pub fn elaborate_checked(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> Result<ElaboratedUnit, ElabError> {
    let top_decls = collect_top_decls(ast);
    elaborate_unit_checked(ast, &top_decls, resolved, typed, interner)
}

/// Elaborates a checked unit using an explicit `top_decls` slice, enforcing
/// zero-error typechecked input, ZIR structural validation, Perceus RC
/// planning, alias-fact refinement, static RC balance verification, and
/// `zed-kernel` oracle translation.
pub fn elaborate_unit_checked(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> Result<ElaboratedUnit, ElabError> {
    elaborate_unit_checked_with_must_consume(ast, top_decls, resolved, typed, &[], interner)
}

/// Elaborates a checked unit using an explicit `top_decls` slice and optional
/// external [`MustConsumeDecl`] resource contracts, enforcing zero-error
/// typechecked input, ZIR structural validation, linear `mustConsume` checks,
/// Perceus RC planning, alias-fact refinement, static RC balance verification,
/// and `zed-kernel` oracle translation (`F-11`).
pub fn elaborate_unit_checked_with_must_consume(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    extra_must_consume: &[MustConsumeDecl],
    interner: &Interner,
) -> Result<ElaboratedUnit, ElabError> {
    elaborate_unit_checked_with_roots(
        ast,
        top_decls,
        resolved,
        typed,
        extra_must_consume,
        &ElabReachRoots::EntryAndExported,
        interner,
    )
}

/// Elaborates a checked unit using explicit `top_decls`, optional linear
/// [`MustConsumeDecl`] resource contracts, and an explicit [`ElabReachRoots`]
/// live-reachability filter, skipping unreachable top-level callables and
/// dead-branch-only callees before ZIR generation while preserving the
/// unpruned `zed-kernel` reference oracle (`R9-04b/tree-shake-pipeline-cg`).
pub fn elaborate_unit_checked_with_roots(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    extra_must_consume: &[MustConsumeDecl],
    roots: &ElabReachRoots,
    interner: &Interner,
) -> Result<ElaboratedUnit, ElabError> {
    let type_errors = typed.diags.error_count();
    let resolve_errors = count_blocking_resolve_errors(ast, resolved, typed, interner);
    if type_errors > 0 || resolve_errors > 0 {
        return Err(ElabError::UntypecheckedInput {
            error_count: type_errors.saturating_add(resolve_errors),
        });
    }

    let (mut module, func_ids, mc_seeds) =
        lower_unit_to_zir_with_seeds_and_roots(ast, top_decls, resolved, typed, roots, interner)?;
    validate_module(&module)?;
    let mut mc_decls = collect_unit_must_consume_decls(ast, top_decls, interner);
    mc_decls.extend_from_slice(extra_must_consume);
    append_builtin_store_txn_must_consume(&mut mc_decls, &mc_seeds, interner);
    verify_module_must_consume(&mut module, &mc_decls, &mc_seeds)?;
    let rc_plan = plan_module_rc(&module)?;
    apply_alias_facts(&mut module, &rc_plan);
    verify_rc_balance(&module, &rc_plan)?;

    let kernel = if module.ad_sites.is_empty() {
        lower_unit_to_kernel(ast, top_decls, resolved, typed, interner)?
    } else {
        let mut k = crate::elab::zir_to_kernel::zir_module_to_kernel_oracle(&module, interner)?;
        remap_zir_oracle_defs(&mut k, &func_ids);
        k
    };
    Ok(ElaboratedUnit {
        module,
        rc_plan,
        kernel,
        func_ids,
    })
}

fn remap_zir_oracle_defs(kernel: &mut KernelOracle, func_ids: &DenseMap<DefId, FuncId>) {
    let mut by_fid: DenseMap<FuncId, DefId> = DenseMap::with_capacity(func_ids.len());
    for (did, &fid) in func_ids.iter() {
        by_fid.insert(fid, did);
    }
    let mut rebuilt = DenseMap::with_capacity(kernel.def_terms.len());
    for (_, did, _) in &mut kernel.functions {
        let old_did = *did;
        let target_did = by_fid
            .get(FuncId::from_u32(old_did.0))
            .copied()
            .unwrap_or(old_did);
        if let Some(&term) = kernel.def_terms.get(old_did) {
            rebuilt.insert(target_did, term);
        }
        *did = target_did;
    }
    kernel.def_terms = rebuilt;
}

fn append_builtin_store_txn_must_consume(
    mc_decls: &mut Vec<MustConsumeDecl>,
    mc_seeds: &[(ValueId, SymId)],
    interner: &Interner,
) {
    let Some(tag) = interner.get("StoreTxn") else {
        return;
    };
    if !mc_seeds.iter().any(|&(_, t)| t == tag) || mc_decls.iter().any(|d| d.resource_tag == tag) {
        return;
    }
    let mut consumers = Vec::with_capacity(2);
    if let Some(c) = interner.get("storeCommit") {
        consumers.push(c);
    }
    if let Some(r) = interner.get("storeRollback") {
        consumers.push(r);
    }
    mc_decls.push(MustConsumeDecl {
        resource_tag: tag,
        consumers,
        else_msg:
            "StoreTxn must be explicitly consumed by `storeCommit` or `storeRollback` before scope exit"
                .to_owned(),
        on_abort: interner.get("storeRollback"),
        decl_span: zed_span::Span::synthetic(),
    });
}

fn verify_module_must_consume(
    module: &mut zed_zir::ZirModule,
    mc_decls: &[MustConsumeDecl],
    mc_seeds: &[(ValueId, SymId)],
) -> Result<(), ElabError> {
    if mc_decls.is_empty() {
        return Ok(());
    }
    let mut saved = Vec::with_capacity(mc_seeds.len());
    for &(vid, tag) in mc_seeds {
        if let Some(slot) = module.edge_facts.get_mut(vid.index()) {
            let orig = std::mem::replace(slot, EdgeFact::typed(ZirType::State(tag)));
            saved.push((vid, orig));
        }
    }
    let specs: Vec<MustConsumeSpec> = mc_decls.iter().map(MustConsumeDecl::to_zir_spec).collect();
    let res = validate_must_consume(module, &specs);
    for (vid, orig) in saved.into_iter().rev() {
        if let Some(slot) = module.edge_facts.get_mut(vid.index()) {
            *slot = orig;
        }
    }
    if let Err(violations) = res
        && let Some(v) = violations
            .iter()
            .find(|v| matches!(v.kind, ConsumeViolationKind::UnauthorizedConsumer { .. }))
            .or_else(|| violations.first())
    {
        return Err(ElabError::Zir(ZirError::PortStateViolation {
            region: v.region,
            node: v.node,
            value: v.value,
            reason: must_consume_violation_reason(v.kind),
        }));
    }
    Ok(())
}

const fn must_consume_violation_reason(kind: ConsumeViolationKind) -> &'static str {
    match kind {
        ConsumeViolationKind::EmptyConsumerSet => "mustConsume contract lists no consumers",
        ConsumeViolationKind::UnconsumedAtExit => "mustConsume linear resource unconsumed at exit",
        ConsumeViolationKind::DoubleConsumed => "mustConsume linear resource consumed twice",
        ConsumeViolationKind::UnauthorizedConsumer {
            is_on_abort: true, ..
        } => "onAbort handler cannot satisfy normal mustConsume",
        ConsumeViolationKind::UnauthorizedConsumer {
            is_on_abort: false, ..
        } => "mustConsume linear resource passed to unauthorized consumer",
        ConsumeViolationKind::CapturedByLambda => "mustConsume linear resource captured by closure",
        ConsumeViolationKind::LeakedInLoop => "mustConsume linear resource leaked in loop",
        ConsumeViolationKind::BranchConsumptionMismatch => {
            "branches disagree on consuming mustConsume linear resource"
        }
        ConsumeViolationKind::PackedIntoPrimitive => {
            "mustConsume linear resource packed into primitive"
        }
    }
}

/// End-to-end pure pipeline: parses `source`, resolves names, typechecks with
/// [`crate::check_unit`], and runs [`elaborate_unit_checked`], refusing any
/// parse, resolution, or type errors before IR emission.
pub fn elaborate_module_source(
    file: FileId,
    source: &str,
    interner: &mut Interner,
) -> Result<(ParseOutput, ResolvedUnit, TypedUnit, ElaboratedUnit), ElabError> {
    let (parsed, resolved, typed) = check_module_source(file, source, interner);
    if !parsed.errors.is_empty() {
        return Err(ElabError::UntypecheckedInput {
            error_count: parsed.errors.len(),
        });
    }
    let elaborated = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        interner,
    )?;
    Ok((parsed, resolved, typed, elaborated))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verify_pipeline_checks_valid_and_rejects_errors() {
        let mut i1 = Interner::new();
        assert!(elaborate_module_source(FileId(0), "main() -> int = 1 + 2;\n", &mut i1).is_ok());

        let mut i2 = Interner::new();
        let bad_ty = elaborate_module_source(FileId(0), "f() -> bool = 1;\n", &mut i2);
        assert!(matches!(bad_ty, Err(ElabError::UntypecheckedInput { .. })));

        let mut i3_show = Interner::new();
        assert!(
            elaborate_module_source(
                FileId(0),
                "f(x: int) -> Utf8String = show(x);\n",
                &mut i3_show
            )
            .is_ok()
        );

        let mut i3 = Interner::new();
        let bad_elab =
            elaborate_module_source(FileId(0), "f(x: f64) -> int = round(x);\n", &mut i3);
        assert!(matches!(bad_elab, Err(ElabError::UnsupportedExpr { .. })));

        let mut i4 = Interner::new();
        let (p, r, t) = check_module_source(FileId(0), "g(x: int) -> int = x + 1;\n", &mut i4);
        assert!(elaborate_checked(&p.arena, &r, &t, &i4).is_ok());

        // Interleaved top-level pure functions + top-level binds calling them + downstream fns.
        let mut i5 = Interner::new();
        let inter = "\
step(v: int) -> int = v * 3 + 1;
pair(v: int) -> (int, int) = (v, v + 1);
c0 = step(4);
a, b = pair(c0);
main() -> int = a + b;
";
        let (_, _, _, elab) = elaborate_module_source(FileId(0), inter, &mut i5).unwrap();
        let val = elab.kernel.eval_entry(&mut i5).unwrap();
        assert_eq!(val, Some(zed_kernel::Value::Int(zed_num::Int::from(27))));

        // Top-level SCC ordering across match guards, nested Stmt::Decl (Function + Bind),
        // function & lambda param defaults, punned call arguments, and shadowed params.
        let mut i6 = Interner::new();
        let dep_edges = "\
c_def = 10;
with_def(x: int = c_def) -> int = x + 2;
m_def = with_def();
k_lam = ((x: int = c_def) -> x + 1)(5);

pred(v: int) -> bool = v > 0;
k_guard = match 5 { x where pred(x) -> x, _ -> 0 };

helper(v: int) -> int = v + 1;
k_decl = {
    nested(x: int = c_def) -> int = helper(x);
    _y = helper(4);
    4
};

apply_k(k_pun: int -> int) -> int = k_pun(10);
k_pun(x: int) -> int = x + 1;
m_pun = apply_k(k_pun:);
use_shadow(k_pun: int -> int) -> int = apply_k(k_pun:);

main() -> int = k_guard + k_decl + m_def + k_lam + m_pun + use_shadow(k_pun);
";
        let (_, _, _, elab6) = elaborate_module_source(FileId(0), dep_edges, &mut i6).unwrap();
        let val6 = elab6.kernel.eval_entry(&mut i6).unwrap();
        // 5 + 4 + 12 + 6 + 11 + 11 = 49
        assert_eq!(val6, Some(zed_kernel::Value::Int(zed_num::Int::from(49))));

        let mut i7 = Interner::new();
        let tag = i7.intern("Handle");
        let close_sym = i7.intern("close");
        let decl = MustConsumeDecl {
            resource_tag: tag,
            consumers: vec![close_sym],
            else_msg: "close Handle".to_owned(),
            on_abort: None,
            decl_span: zed_span::Span::synthetic(),
        };
        let (p7, r7, t7) = check_module_source(FileId(0), "main() -> int = 1;\n", &mut i7);
        assert!(
            elaborate_unit_checked_with_must_consume(
                &p7.arena,
                &p7.top_decls,
                &r7,
                &t7,
                std::slice::from_ref(&decl),
                &i7,
            )
            .is_ok()
        );
        let mut zb = zed_zir::ModuleBuilder::new();
        let sf = zed_zir::EdgeFact::typed(zed_zir::ZirType::State(tag));
        let intf = zed_zir::EdgeFact::typed(zed_zir::ZirType::Int);
        let (fid, rid, _) = zb
            .begin_function(i7.intern("leak"), &[], true, zed_span::Span::synthetic())
            .unwrap();
        zb.set_entry(fid);
        let _ = zb
            .emit_const(
                rid,
                zed_zir::ConstVal::Unit,
                sf,
                zed_span::Span::synthetic(),
            )
            .unwrap();
        let (_, z0) = zb
            .emit_const(
                rid,
                zed_zir::ConstVal::Int(0.into()),
                intf,
                zed_span::Span::synthetic(),
            )
            .unwrap();
        zb.set_region_results(rid, &[z0]).unwrap();
        let mut zm = zb.finish();
        let bad_mc = verify_module_must_consume(&mut zm, &[decl], &[]);
        assert!(matches!(
            bad_mc,
            Err(ElabError::Zir(ZirError::PortStateViolation { .. }))
        ));
    }

    #[test]
    fn must_consume_violation_reasons_are_non_empty() {
        let mut i = Interner::new();
        let close_sym = i.intern("close");
        for kind in [
            ConsumeViolationKind::EmptyConsumerSet,
            ConsumeViolationKind::UnconsumedAtExit,
            ConsumeViolationKind::DoubleConsumed,
            ConsumeViolationKind::UnauthorizedConsumer {
                called: close_sym,
                is_on_abort: true,
            },
            ConsumeViolationKind::UnauthorizedConsumer {
                called: close_sym,
                is_on_abort: false,
            },
            ConsumeViolationKind::CapturedByLambda,
            ConsumeViolationKind::LeakedInLoop,
            ConsumeViolationKind::BranchConsumptionMismatch,
            ConsumeViolationKind::PackedIntoPrimitive,
        ] {
            assert!(!must_consume_violation_reason(kind).is_empty());
        }
    }
}
