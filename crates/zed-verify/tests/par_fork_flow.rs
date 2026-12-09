//! Parameter, call and cancellation policy checks on typed boolean branches.
#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::Span;
use zed_verify::{
    ParForkVerifyError, ParForkVerifyPolicy, verify_par_fork_module,
    verify_par_fork_module_with_policy,
};
use zed_zir::{
    ApplyTarget, EdgeFact, ForkMode, FuncId, JoinMode, ModuleBuilder, NodeKind, ParForkEmitSpec,
    ParamSpec, PortOp, RegionKind, ShareRoots, ValueId, WorkQuantum, ZirError, ZirModule, ZirType,
};

struct Fixture {
    module: ZirModule,
    caller: FuncId,
    argument: ValueId,
    returned: ValueId,
    fork_param: ValueId,
    helper: FuncId,
    helper_call: zed_zir::NodeId,
}

fn fixture(mode: JoinMode, effect: Option<NodeKind>) -> Result<Fixture, ZirError> {
    let mut b = ModuleBuilder::new();
    let mut symbols = Interner::new();
    let span = Span::synthetic();
    let fact = EdgeFact::typed(ZirType::Bool);
    let params = [ParamSpec::new(fact.clone())];
    let (id, body, _) = b.begin_function(symbols.intern("identity"), &params, false, span)?;
    let (_, returned) = b.emit_load_param(body, 0, fact.clone(), span)?;
    b.set_region_results(body, &[returned])?;
    let (leaf, leaf_body, _) = b.begin_function(symbols.intern("leaf"), &params, false, span)?;
    let (_, value) = b.emit_load_param(leaf_body, 0, fact.clone(), span)?;
    b.set_region_results(leaf_body, &[value])?;
    let (helper, helper_body, args) =
        b.begin_function(symbols.intern("helper"), &params, false, span)?;
    let (helper_call, result) = b.emit_apply(
        helper_body,
        ApplyTarget::Direct(leaf),
        &args,
        std::slice::from_ref(&fact),
        span,
    )?;
    b.set_region_results(helper_body, &result)?;
    let (worker, body, wp) = b.begin_function(symbols.intern("worker"), &params, false, span)?;
    let (_, loaded) = b.emit_load_param(body, 0, fact.clone(), span)?;
    let (_, forwarded) = b.emit_apply(
        body,
        ApplyTarget::Direct(id),
        &[loaded],
        std::slice::from_ref(&fact),
        span,
    )?;
    let speculative = mode == JoinMode::SpeculativeSelect;
    let count = if speculative { 3 } else { 2 };
    let mut branches = Vec::new();
    for i in 0..count {
        let (arm, values) = b.create_region(RegionKind::ParForkBranch, &params)?;
        if let Some(kind) = effect.filter(|_| i == 0) {
            b.emit_node(arm, kind, &values, std::slice::from_ref(&fact), span)?;
        }
        let (_, first) = b.emit_apply(
            arm,
            ApplyTarget::Direct(helper),
            &values,
            std::slice::from_ref(&fact),
            span,
        )?;
        let (_, second) = b.emit_apply(
            arm,
            ApplyTarget::Direct(helper),
            &first,
            std::slice::from_ref(&fact),
            span,
        )?;
        b.set_region_results(arm, &second)?;
        branches.push(arm);
    }
    let (_, outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: mode,
            fork_mode: ForkMode::Always,
            spec_arm_mask: u32::from(speculative),
            guard: None,
            forwarded_inputs: &forwarded,
            branches: &branches,
            branch_quanta: vec![WorkQuantum::constant(40, 60, 0); count],
            out_facts: std::slice::from_ref(&fact),
            spec_mem_headroom_pct: if speculative { 25 } else { 0 },
            cryptosafe: false,
        },
        span,
    )?;
    b.set_region_results(body, &outs)?;
    let (caller, entry, args) = b.begin_function(symbols.intern("caller"), &params, true, span)?;
    let (_, result) = b.emit_apply(entry, ApplyTarget::Direct(worker), &args, &[fact], span)?;
    b.set_region_results(entry, &result)?;
    b.set_entry(caller);
    Ok(Fixture {
        module: b.finish(),
        caller,
        argument: args[0],
        returned,
        fork_param: wp[0],
        helper,
        helper_call,
    })
}

#[test]
fn secret_loads_calls_and_cryptosafe_callers_reach_the_fork()
-> Result<(), Box<dyn std::error::Error>> {
    let f = fixture(JoinMode::SpeculativeSelect, None)?;
    let roots = ShareRoots::default();
    verify_par_fork_module(&f.module, &roots)?;
    for secret in [f.fork_param, f.argument, f.returned] {
        let mut policy = ParForkVerifyPolicy::default();
        policy.secret_values.insert(secret);
        assert!(matches!(
            verify_par_fork_module_with_policy(&f.module, &roots, &policy),
            Err(ParForkVerifyError::CryptosafeViolation { .. })
        ));
    }
    let mut policy = ParForkVerifyPolicy::default();
    policy.cryptosafe_funcs.insert(f.caller);
    assert!(matches!(
        verify_par_fork_module_with_policy(&f.module, &roots, &policy),
        Err(ParForkVerifyError::CryptosafeViolation { .. })
    ));
    Ok(())
}

#[test]
fn cancellable_parallel_operands_require_effect_independence()
-> Result<(), Box<dyn std::error::Error>> {
    let port = Interner::new().intern("external");
    for join in [JoinMode::CancelOnFalse, JoinMode::CancelOnTrue] {
        verify_par_fork_module(&fixture(join, None)?.module, &ShareRoots::default())?;
        for kind in [
            NodeKind::PortCall {
                port,
                op: PortOp::Read,
            },
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            },
        ] {
            let f = fixture(join, Some(kind))?;
            assert!(matches!(
                verify_par_fork_module(&f.module, &ShareRoots::default()),
                Err(ParForkVerifyError::SpeculativeArmViolation {
                    reason: "external effect or indirect call in cancellable arm",
                    ..
                })
            ));
        }
    }
    Ok(())
}

#[test]
fn arm_policy_follows_helpers_and_rejects_unresolved_speculation()
-> Result<(), Box<dyn std::error::Error>> {
    let roots = ShareRoots::default();
    let mut cancellable = fixture(JoinMode::CancelOnTrue, None)?;
    cancellable
        .module
        .nodes
        .get_mut(cancellable.helper_call)
        .ok_or("helper call")?
        .kind = NodeKind::PortCall {
        port: Interner::new().intern("external"),
        op: PortOp::Read,
    };
    assert!(
        matches!(verify_par_fork_module(&cancellable.module, &roots), Err(ParForkVerifyError::SpeculativeArmViolation { inner, .. }) if inner == cancellable.helper_call)
    );
    let missing = FuncId(cancellable.module.funcs.len() as u32);
    cancellable
        .module
        .nodes
        .get_mut(cancellable.helper_call)
        .ok_or("helper call")?
        .kind = NodeKind::Apply {
        target: ApplyTarget::Direct(missing),
    };
    assert!(matches!(
        verify_par_fork_module(&cancellable.module, &roots),
        Err(ParForkVerifyError::InvalidZir(
            ZirError::FuncOutOfBounds { .. }
        ))
    ));
    let mut f = fixture(JoinMode::SpeculativeSelect, None)?;
    for (callee, expected) in [
        (
            f.helper,
            "recursive call cycle forbidden in speculative arm",
        ),
        (FuncId(u32::MAX), "missing direct callee in speculative arm"),
    ] {
        f.module
            .nodes
            .get_mut(f.helper_call)
            .ok_or("helper call")?
            .kind = NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        };
        assert!(
            matches!(verify_par_fork_module(&f.module, &roots), Err(ParForkVerifyError::SpeculativeArmViolation { reason, .. }) if reason == expected)
        );
    }
    Ok(())
}
