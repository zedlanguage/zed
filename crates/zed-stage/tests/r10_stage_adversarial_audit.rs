//! Adversarial regression tests for `zed-stage` PE security barriers & determinism.
#![forbid(unsafe_code)]

use std::error::Error;
use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_stage::{
    PeEvalOutcome, PureFnTable, ResidualReason, StageLimits, build_residual_zir, eval_r1_expr,
    reactive::{ReactiveAction, ReactiveReason, ReactivityProfile, WaveRootSpec, plan_reactivity},
};
use zed_syntax::ast::Decl;
use zed_syntax::parse_module;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, PrimOp, RegionKind, ZirType,
};

type Res<T = ()> = Result<T, Box<dyn Error>>;

#[test]
fn t01_eval_r1_blocks_cryptosafe_and_transitive_caller() -> Res {
    let src = r#"
@cryptosafe
secret_pick(k: int) -> int = if k == 0 { 1 } else { 2 };
caller(k: int) -> int = secret_pick(k);
leaked() -> int = secret_pick(0);
leaked2() -> int = caller(0);
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(
        resolved.errors.is_empty(),
        "resolve errors: {:?}",
        resolved.errors
    );

    let mut table = PureFnTable::default();
    for &did in &parsed.top_decls {
        table.register_decl(&parsed.arena, &resolved, did);
    }
    table.finalize_transitive_purity(&parsed.arena, &resolved, &interner);

    let mut val_exprs = Vec::new();
    for &did in &parsed.top_decls {
        if let Some(Decl::Function {
            name, body: value, ..
        }) = parsed.arena.decl(did)
            && matches!(interner.resolve(*name), Some("leaked" | "leaked2"))
        {
            val_exprs.push(*value);
        }
    }
    assert_eq!(val_exprs.len(), 2);
    let known = FastHashMap::default();
    for expr_id in val_exprs {
        let out = eval_r1_expr(
            &parsed.arena,
            &resolved,
            &interner,
            expr_id,
            &known,
            &table,
            StageLimits::default(),
        );
        assert!(
            matches!(out, PeEvalOutcome::Residualized { .. }),
            "expected @cryptosafe call (and transitive caller) to residualize, got {out:?}"
        );
    }
    Ok(())
}

#[test]
fn t02_residual_rewriter_blocks_cryptosafe_call_fold_and_gamma_prune() -> Res {
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let f_sym = names.intern("crypto_branch");
    let main_sym = names.intern("main");

    let (crypto_fid, cr, _) = b.begin_function(f_sym, &[], false, Span::synthetic())?;
    let c_true = b
        .emit_const(
            cr,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1;
    let (br_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let c1 = b
        .emit_const(
            br_f,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    b.set_region_results(br_f, &[c1])?;
    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let c2 = b
        .emit_const(
            br_t,
            ConstVal::Int(Int::from(2)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    b.set_region_results(br_t, &[c2])?;
    let (_, g_outs) = b.emit_gamma(
        cr,
        c_true,
        &[],
        &[br_f, br_t],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;
    b.set_region_results(cr, &[g_outs[0]])?;

    let (main_fid, mr, _) = b.begin_function(main_sym, &[], true, Span::synthetic())?;
    let (_, call_outs) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(crypto_fid),
        },
        &[],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;
    b.set_region_results(mr, &[call_outs[0]])?;
    b.set_entry(main_fid);

    let mut module = b.finish();
    module.cryptosafe_funcs.push(crypto_fid);

    let res = build_residual_zir(&module, &FastHashMap::default(), &names)?;
    let out_crypto = res
        .residual_module
        .funcs
        .get(FuncId(0))
        .ok_or("missing f0")?;
    let has_gamma = res
        .residual_module
        .regions
        .get(out_crypto.body)
        .ok_or("missing r0")?
        .nodes
        .iter()
        .any(|&nid| {
            matches!(
                res.residual_module
                    .nodes
                    .get(nid)
                    .map(|n| n.kind)
                    .unwrap_or(NodeKind::Return),
                NodeKind::Gamma { .. }
            )
        });
    assert!(
        has_gamma,
        "ResidualRewriter must NOT prune Gamma inside @cryptosafe function"
    );

    let out_main = res
        .residual_module
        .funcs
        .get(FuncId(1))
        .ok_or("missing f1")?;
    let has_apply = res
        .residual_module
        .regions
        .get(out_main.body)
        .ok_or("missing r1")?
        .nodes
        .iter()
        .any(|&nid| {
            matches!(
                res.residual_module
                    .nodes
                    .get(nid)
                    .map(|n| n.kind)
                    .unwrap_or(NodeKind::Return),
                NodeKind::Apply { .. }
            )
        });
    assert!(
        has_apply,
        "ResidualRewriter must NOT constant-fold call to @cryptosafe function"
    );
    Ok(())
}

#[test]
fn t03_reactive_planner_respects_module_cryptosafe_funcs() -> Res {
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let (fid, r, _) = b.begin_function(names.intern("crypto_add"), &[], true, Span::synthetic())?;
    let a = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(3)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    let c = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(4)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    let (add_nid, add_v) = b.emit_prim(
        r,
        PrimOp::Add,
        &[a, c],
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    b.set_region_results(r, &[add_v])?;
    b.set_entry(fid);
    let mut module = b.finish();
    module.cryptosafe_funcs.push(fid);

    let plan = plan_reactivity(
        &module,
        &WaveRootSpec::default(),
        &ReactivityProfile::default(),
    )?;
    let action = plan.node_actions[add_nid.index()];
    let reason = plan.remarks[add_nid.index()].reason;
    assert_eq!(
        action,
        ReactiveAction::InlineRecompute,
        "nodes inside module.cryptosafe_funcs must not be folded/memoized by reactive planner"
    );
    assert_eq!(reason, ReactiveReason::SecretOrCryptosafeCeiling);
    Ok(())
}

#[test]
fn t04_eval_r1_failure_atoms_independent_of_interner_state() -> Res {
    // Unit A does NOT intern #divByZero or #invalid; Unit B DOES.
    // Both MUST residualize with RuntimeFailure identically!
    let src_a = "x() -> rat = 1r / 0r; y() -> int = int(0.0 / 0.0);";
    let src_b =
        "t1 = #divByZero; t2 = #invalid; x() -> rat = 1r / 0r; y() -> int = int(0.0 / 0.0);";

    for (label, src) in [("without_atoms", src_a), ("with_atoms", src_b)] {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(
            parsed.errors.is_empty(),
            "{label} parse: {:?}",
            parsed.errors
        );
        let prelude = PreludeConfig::standard(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        assert!(
            resolved.errors.is_empty(),
            "{label} resolve: {:?}",
            resolved.errors
        );
        let table = PureFnTable::default();
        let known = FastHashMap::default();
        let vals: Vec<_> = parsed
            .top_decls
            .iter()
            .filter_map(|&did| match parsed.arena.decl(did) {
                Some(Decl::Function {
                    name, body: value, ..
                }) if matches!(interner.resolve(*name), Some("x" | "y")) => Some((*name, *value)),
                _ => None,
            })
            .collect();
        assert_eq!(vals.len(), 2);
        for (name, expr_id) in vals {
            let out = eval_r1_expr(
                &parsed.arena,
                &resolved,
                &interner,
                expr_id,
                &known,
                &table,
                StageLimits::default(),
            );
            assert_eq!(
                out,
                PeEvalOutcome::Residualized {
                    reason: ResidualReason::RuntimeFailure
                },
                "{label}: {:?} must residualize with RuntimeFailure regardless of interner",
                interner.resolve(name)
            );
        }
    }
    // Sanity positive control: 1r / 2r still folds cleanly to Rat(1, 2).
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), "ok() -> rat = 1r / 2r;", &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let val_expr = match parsed.arena.decl(parsed.top_decls[0]) {
        Some(Decl::Function { body: value, .. }) => *value,
        _ => return Err("expected binding decl".into()),
    };
    let out = eval_r1_expr(
        &parsed.arena,
        &resolved,
        &interner,
        val_expr,
        &FastHashMap::default(),
        &PureFnTable::default(),
        StageLimits::default(),
    );
    assert_eq!(
        out,
        PeEvalOutcome::Evaluated(ConstVal::Rat(Rat::new(Int::from(1), Int::from(2))?))
    );
    Ok(())
}

#[test]
fn t05_par_fork_cryptosafe_and_pe_kernel_edge_coverage() -> Res {
    use zed_zir::{ForkMode, JoinMode, ParForkEmitSpec, WorkQuantum};

    // 1. ParForkPlan::cryptosafe propagates into child branches in reactive/cost.rs.
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let (fid, r, _) = b.begin_function(names.intern("pf_crypto"), &[], true, Span::synthetic())?;
    let (br0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let c1 = b
        .emit_const(
            br0,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    let c2 = b
        .emit_const(
            br0,
            ConstVal::Int(Int::from(2)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    let (add_nid, add_v) = b.emit_prim(
        br0,
        PrimOp::Add,
        &[c1, c2],
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    b.set_region_results(br0, &[add_v])?;
    let (br1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let c3 = b
        .emit_const(
            br1,
            ConstVal::Int(Int::from(3)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    b.set_region_results(br1, &[c3])?;
    let (_, pf_outs) = b.emit_par_fork(
        r,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[br0, br1],
            out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
            branch_quanta: vec![
                WorkQuantum::constant(1, 1, 0),
                WorkQuantum::constant(1, 1, 0),
            ],
            spec_mem_headroom_pct: 0,
            cryptosafe: true,
        },
        Span::synthetic(),
    )?;
    b.set_region_results(r, &[pf_outs[0]])?;
    b.set_entry(fid);
    let module = b.finish();
    let plan = plan_reactivity(
        &module,
        &WaveRootSpec::default(),
        &ReactivityProfile::default(),
    )?;
    assert_eq!(
        plan.remarks[add_nid.index()].reason,
        ReactiveReason::SecretOrCryptosafeCeiling,
        "ParForkPlan::cryptosafe must propagate to branch nodes"
    );

    // 2. Exercise bitNot and #outOfBounds in eval_r1_kernel.rs
    let src = "b() -> int = bitNot(5); c() -> int = int(1.0 / 0.0); t = #notFinite;";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    for &did in &parsed.top_decls {
        if let Some(Decl::Function { body, .. }) = parsed.arena.decl(did) {
            let _ = eval_r1_expr(
                &parsed.arena,
                &resolved,
                &interner,
                *body,
                &FastHashMap::default(),
                &PureFnTable::default(),
                StageLimits::default(),
            );
        }
    }
    // 3. Cover linalg_tags & unlowered ad_sites in residual_fold.rs and
    // Gamma/non-prim nodes in reactive/cost.rs.
    let mut b2 = ModuleBuilder::new();
    let mut n2 = Interner::new();
    let (f2, r2, _) = b2.begin_function(n2.intern("f_tags"), &[], true, Span::synthetic())?;
    let (br_f, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let zf = b2
        .emit_const(
            br_f,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    b2.set_region_results(br_f, &[zf])?;
    let (br_t, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let zt = b2
        .emit_const(
            br_t,
            ConstVal::Int(Int::from(2)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    b2.set_region_results(br_t, &[zt])?;
    let bt = b2
        .emit_const(
            r2,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1;
    let (_, g_out) = b2.emit_gamma(
        r2,
        bt,
        &[],
        &[br_f, br_t],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;
    b2.set_region_results(r2, &[g_out[0]])?;
    let (main2, rm2, _) = b2.begin_function(n2.intern("main2"), &[], true, Span::synthetic())?;
    let (_, call_outs) = b2.emit_apply(
        rm2,
        zed_zir::ApplyTarget::Direct(f2),
        &[],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;
    let (_, ret_outs) = b2.emit_node(
        rm2,
        zed_zir::NodeKind::Return,
        &[call_outs[0]],
        &[],
        Span::synthetic(),
    )?;
    let _ = ret_outs;
    b2.set_region_results(rm2, &[call_outs[0]])?;
    b2.set_entry(main2);
    let mut m2 = b2.finish();
    m2.linalg_tags.push(zed_zir::ZirLinalgTag {
        func: f2,
        op: zed_zir::ZirLinalgOp::Dot { k: None },
        layout: None,
        dim_mismatch_atom: n2.intern("dimensionMismatch"),
        singular_atom: n2.intern("singularMatrix"),
    });
    let _ = build_residual_zir(&m2, &FastHashMap::default(), &n2)?;
    let _ = plan_reactivity(&m2, &WaveRootSpec::default(), &ReactivityProfile::default())?;
    Ok(())
}
