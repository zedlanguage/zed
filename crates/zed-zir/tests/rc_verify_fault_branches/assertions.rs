//! Fault-injection assertions for `rc_verify_fault_branches`.

use std::error::Error;

use zed_intern::SymId;
use zed_zir::{
    ModuleRcPlan, NodeId, OwnershipMode, RcOp, RcPlanError, RegionId, ValueId, ZirModule,
    verify_rc_balance,
};

pub struct FaultTargets {
    pub oob: SymId,
    pub nf: SymId,
    pub bad: SymId,
    pub p1: Vec<ValueId>,
    pub p2: Vec<ValueId>,
    pub p3: Vec<ValueId>,
    pub p4: Vec<ValueId>,
    pub nid_g1: NodeId,
    pub v_g1: ValueId,
    pub nid_g2: NodeId,
    pub v_g2: ValueId,
    pub nid_c2t: NodeId,
    pub g2a1: RegionId,
    pub nid_as2: NodeId,
    pub g2b1: RegionId,
    pub nid_s3b: NodeId,
    pub ha3b: RegionId,
    pub hap3b: Vec<ValueId>,
    pub nid_s3d: NodeId,
    pub eb3d: RegionId,
    pub ha3d: RegionId,
    pub def3d: RegionId,
    pub def3dp: Vec<ValueId>,
    pub eh_fwd_pairs: [(NodeId, RegionId); 4],
    pub nid_gm4: NodeId,
    pub nid_lam4: NodeId,
}

pub fn assert_all_faults_rejected(
    m: &ZirModule,
    base: &ModuleRcPlan,
    t: &FaultTargets,
) -> Result<(), Box<dyn Error>> {
    // 1. Residual shell passed to `RecordWith(f_miss)` (`rc_verify_dismantle.rs:217-222`).
    let mut bad_p = base.clone();
    bad_p
        .node_ops
        .get_mut(t.nid_g1)
        .ok_or("missing nid_g1")?
        .pre
        .push(RcOp::DismantleTake {
            agg: t.p1[0],
            field_index: 0,
            slot_mask: 1,
            dst: t.v_g1,
        });
    assert!(matches!(
        verify_rc_balance(m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 2. Residual shell passed to non-refill `ArrayPush` (`rc_verify_dismantle.rs:228-233`).
    let mut bad_p = base.clone();
    bad_p
        .node_ops
        .get_mut(t.nid_g2)
        .ok_or("missing nid_g2")?
        .pre
        .push(RcOp::DismantleTake {
            agg: t.p1[1],
            field_index: 0,
            slot_mask: 1,
            dst: t.v_g2,
        });
    assert!(matches!(
        verify_rc_balance(m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 3. Gamma Restitute on 2-tag callee (`rc_verify_restitute.rs:123-128`).
    let mut bad_p = base.clone();
    bad_p
        .regions
        .get_mut(t.g2a1)
        .ok_or("missing g2a1")?
        .entry_ops
        .insert(
            0,
            RcOp::Restitute {
                value: t.p2[0],
                source_node: t.nid_c2t,
                tag: t.nf,
            },
        );
    assert!(matches!(
        verify_rc_balance(m, &bad_p),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // 4. Outer Gamma Restitute when also live in other branch (`rc_verify_restitute.rs:242-247`).
    let mut bad_p = base.clone();
    bad_p
        .regions
        .get_mut(t.g2b1)
        .ok_or("missing g2b1")?
        .entry_ops
        .insert(
            0,
            RcOp::Restitute {
                value: t.p2[1],
                source_node: t.nid_as2,
                tag: t.oob,
            },
        );
    assert!(matches!(
        verify_rc_balance(m, &bad_p),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // 5. ElseHandle Restitute where value is NOT unique Owned input (`rc_verify_restitute.rs:414-419`).
    let mut bad_p = base.clone();
    bad_p
        .regions
        .get_mut(t.ha3b)
        .ok_or("missing ha3b")?
        .entry_ops
        .insert(
            0,
            RcOp::Restitute {
                value: t.hap3b[1],
                source_node: t.nid_s3b,
                tag: t.oob,
            },
        );
    assert!(matches!(
        verify_rc_balance(m, &bad_p),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // 6. ElseHandle default_arm Restitute when uncaught atoms are empty (`rc_verify_restitute.rs:477-482`)
    //    AND when value is used in nested Gamma after call (`rc_verify_ext.rs:460`).
    let mut bad_p = base.clone();
    bad_p
        .regions
        .get_mut(t.ha3d)
        .ok_or("missing ha3d")?
        .entry_ops
        .insert(
            0,
            RcOp::Restitute {
                value: t.p3[0],
                source_node: t.nid_s3d,
                tag: t.oob,
            },
        );
    assert!(matches!(
        verify_rc_balance(m, &bad_p),
        Err(RcPlanError::InvalidRestitution { .. })
    ));
    let mut bad_p = base.clone();
    bad_p
        .regions
        .get_mut(t.eb3d)
        .ok_or("missing eb3d")?
        .node_order
        .reverse();
    bad_p
        .regions
        .get_mut(t.def3d)
        .ok_or("missing def3d")?
        .entry_ops
        .insert(
            0,
            RcOp::Restitute {
                value: t.def3dp[1],
                source_node: t.nid_s3d,
                tag: t.bad,
            },
        );
    assert!(matches!(
        verify_rc_balance(m, &bad_p),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // 7. `rc_verify_ext.rs` lines 303, 306, 310, 313: forge Owned on forwarded ElseHandle inputs.
    for (eh_nid, b_rid) in t.eh_fwd_pairs {
        let mut bad_p = base.clone();
        bad_p
            .node_ops
            .get_mut(eh_nid)
            .ok_or("missing eh_nid")?
            .input_modes[0] = OwnershipMode::Owned;
        bad_p
            .regions
            .get_mut(b_rid)
            .ok_or("missing b_rid")?
            .param_modes[0] = OwnershipMode::Owned;
        assert!(matches!(
            verify_rc_balance(m, &bad_p),
            Err(RcPlanError::ModeMismatch { .. })
        ));
    }

    // 8. `rc_verify_modes.rs` error propagation paths on Gamma selector/fwd, default_arm handler, Lambda capture.
    let mut bad_p = base.clone();
    let gm0 = bad_p.node_ops.get_mut(t.nid_gm4).ok_or("missing nid_gm4")?;
    gm0.input_modes[0] = OwnershipMode::Owned;
    gm0.pre.push(RcOp::Dup(t.p4[0]));
    assert!(matches!(
        verify_rc_balance(m, &bad_p),
        Err(RcPlanError::ModeMismatch { .. })
    ));

    let mut bad_p = base.clone();
    let gm1 = bad_p.node_ops.get_mut(t.nid_gm4).ok_or("missing nid_gm4")?;
    gm1.input_modes[1] = OwnershipMode::Owned;
    gm1.pre.push(RcOp::Dup(t.p4[1]));
    assert!(matches!(
        verify_rc_balance(m, &bad_p),
        Err(RcPlanError::ModeMismatch { .. })
    ));

    let mut bad_p = base.clone();
    let d3 = bad_p.regions.get_mut(t.def3d).ok_or("missing def3d")?;
    d3.param_modes[1] = OwnershipMode::Owned;
    d3.exit_ops.push(RcOp::Drop(t.def3dp[1]));
    assert!(matches!(
        verify_rc_balance(m, &bad_p),
        Err(RcPlanError::ModeMismatch { .. })
    ));

    let mut bad_p = base.clone();
    let lam = bad_p
        .node_ops
        .get_mut(t.nid_lam4)
        .ok_or("missing nid_lam4")?;
    lam.input_modes[0] = OwnershipMode::Borrowed;
    lam.post.push(RcOp::Drop(t.p4[1]));
    assert!(matches!(
        verify_rc_balance(m, &bad_p),
        Err(RcPlanError::ModeMismatch { .. })
    ));
    Ok(())
}
