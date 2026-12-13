//! Regression tests for R3-A6: a zero-mask `DropResidual` shell may stay in
//! the reuse pool across a CoW mutator only when the dismantled aggregate is
//! statically `AliasClass::Unique`.
//!
//! The runtime take (`zed_jit_tuple_take_owned`) vacates a taken slot only on
//! a dynamically unique tuple; on a shared tuple it increments the child and
//! leaves the slot intact. A planner that defers an `Unknown` shell's release
//! past a CoW mutator of the taken child keeps that child shared and defeats
//! its in-place update, so such a shell must be evicted like any child holder.

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, EdgeFact, ModuleBuilder, ModuleRcPlan, NodeId, ParamSpec, PrimOp,
    RcOp, ValueId, ZirModule, ZirType, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

/// Where the dismantled pair comes from.
#[derive(Clone, Copy, Debug)]
enum Shell {
    /// Fresh `TupleMake` in the same region (statically `Unique`).
    Fresh,
    /// Result of a direct call (statically `Unknown`, may be shared at runtime).
    CallResult,
}

/// Built module plus the ids the assertions inspect.
struct Fixture {
    module: ZirModule,
    shell: ValueId,
    rebuild: NodeId,
}

fn arr_ty() -> ZirType {
    ZirType::Array(Box::new(ZirType::Int))
}

/// `(xs, ys) = pair; (xs.push(k), ys)`: both slots are taken (`remaining_mask == 0`),
/// `ArrayPush` is a CoW mutator of the taken child, and the rebuilt pair has the
/// same `Tuple(2)` layout as the shell.
fn build(src: Shell) -> Result<Fixture, Box<dyn Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let arr_f = EdgeFact::typed(arr_ty());
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![arr_ty(), arr_ty()]));
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();

    let (fid_mk, r_mk, p_mk) = b.begin_function(
        it.intern("mk_pair"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(arr_f.clone())],
        false,
        sp,
    )?;
    let (_, made) = b.emit_prim(
        r_mk,
        PrimOp::TupleMake,
        &[p_mk[0], p_mk[1]],
        tup_f.clone(),
        sp,
    )?;
    b.set_region_results(r_mk, &[made])?;

    let (fid, r0, ps) = b.begin_function(
        it.intern("residual_alias"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let shell = match src {
        Shell::Fresh => {
            b.emit_prim(r0, PrimOp::TupleMake, &[ps[0], ps[1]], tup_f.clone(), sp)?
                .1
        }
        Shell::CallResult => {
            let (_, outs) = b.emit_apply(
                r0,
                ApplyTarget::Direct(fid_mk),
                &[ps[0], ps[1]],
                std::slice::from_ref(&tup_f),
                sp,
            )?;
            outs[0]
        }
    };
    let (_, xs) = b.emit_prim(r0, PrimOp::TupleGet(0), &[shell], arr_f.clone(), sp)?;
    let (_, ys) = b.emit_prim(r0, PrimOp::TupleGet(1), &[shell], arr_f.clone(), sp)?;
    let (_, xs2) = b.emit_prim(r0, PrimOp::ArrayPush, &[xs, ps[2]], arr_f, sp)?;
    let (rebuild, out) = b.emit_prim(r0, PrimOp::TupleMake, &[xs2, ys], tup_f, sp)?;
    b.set_region_results(r0, &[out])?;
    Ok(Fixture {
        module: b.finish(),
        shell,
        rebuild,
    })
}

/// Every planned RC op in node pre/post lists and region entry/exit lists.
fn all_ops(plan: &ModuleRcPlan, m: &ZirModule) -> Vec<RcOp> {
    let mut ops = Vec::new();
    for (nid, _) in m.nodes.iter_enumerated() {
        if let Some(n) = plan.node(nid) {
            ops.extend(n.pre.iter().chain(n.post.iter()).copied());
        }
    }
    for (rid, _) in m.regions.iter_enumerated() {
        if let Some(r) = plan.region(rid) {
            ops.extend(r.entry_ops.iter().chain(r.exit_ops.iter()).copied());
        }
    }
    ops
}

/// Plans `src` and returns `(alias, zero-mask residual planned, shell reused by rebuild)`.
fn plan_shell(src: Shell) -> Result<(AliasClass, bool, bool), Box<dyn Error>> {
    let fx = build(src)?;
    let plan = plan_module_rc(&fx.module)?;
    verify_rc_balance(&fx.module, &plan)?;
    let ops = all_ops(&plan, &fx.module);
    let takes = ops
        .iter()
        .filter(|op| matches!(op, RcOp::DismantleTake { agg, .. } if *agg == fx.shell))
        .count();
    assert_eq!(
        takes, 2,
        "[{src:?}] both pair slots must be dismantled: {ops:?}"
    );
    let residual = ops
        .iter()
        .any(|op| matches!(op, RcOp::DropResidual { agg, remaining_mask: 0 } if *agg == fx.shell));
    let reused = plan.node(fx.rebuild).is_some_and(|n| {
        n.pre.iter().any(|op| {
            matches!(op, RcOp::TryReuse { from, target_node }
                if *from == fx.shell && *target_node == fx.rebuild)
        })
    });
    Ok((plan.alias(fx.shell), residual, reused))
}

#[test]
fn unique_zero_mask_shell_survives_cow_mutator_and_is_reused() -> TestRes {
    let (alias, residual, reused) = plan_shell(Shell::Fresh)?;
    assert_eq!(alias, AliasClass::Unique);
    // The shell's residual drop is consumed by the reuse, so none remains.
    assert!(
        !residual,
        "a reused shell must not also keep its DropResidual"
    );
    assert!(
        reused,
        "a statically unique empty shell must stay reusable across ArrayPush"
    );
    Ok(())
}

#[test]
fn unknown_alias_zero_mask_shell_is_child_holding_and_not_reused() -> TestRes {
    let (alias, residual, reused) = plan_shell(Shell::CallResult)?;
    assert_eq!(alias, AliasClass::Unknown);
    assert!(
        !reused,
        "an Unknown-alias shell may still hold the pushed child; it must not be deferred past ArrayPush"
    );
    assert!(
        residual,
        "the evicted shell keeps its zero-mask DropResidual at the take site"
    );
    Ok(())
}
