//! Targeted coverage and soundness tests for `zed_zir::validate_ports::consume_graph`:
//! `PortOp::Sync` `StoreTxn` borrow/consumer linearity, malformed-module guard,
//! 2-output `atom_bubble_guarded_val` propagation, `ElseHandle` default arm,
//! `ParBool`/`ParFork` 0-result `HubLayout::slot`, diamond/cyclic callees-first
//! ordering, `partition_region_vals` slow path, and unequal slot/exit checks.

#![forbid(unsafe_code)]

use std::error::Error;
use std::slice::from_ref;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::port_ops::{
    OP_STORE_COMMIT, OP_STORE_DELETE, OP_STORE_GEN, OP_STORE_GET, OP_STORE_PUT, OP_STORE_ROLLBACK,
};
use zed_zir::validate::{ConsumeViolationKind, MustConsumeSpec, validate_must_consume};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ForkMode, FuncId, JoinMode, ModuleBuilder, ParBoolOp,
    ParForkEmitSpec, ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ValueId, WorkQuantum,
    ZirError, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn emit_int(b: &mut ModuleBuilder, r: RegionId, v: i64) -> Result<ValueId, ZirError> {
    Ok(b.emit_const(
        r,
        ConstVal::Int(Int::from(v)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?
    .1)
}

struct CgFix {
    i: Interner,
    commit: SymId,
    st_f: EdgeFact,
    int_f: EdgeFact,
    bool_f: EdgeFact,
    spec: MustConsumeSpec,
}

impl CgFix {
    fn new() -> Self {
        let mut i = Interner::new();
        let (tag, commit, rb) = (
            i.intern("StoreTxn"),
            i.intern("commit"),
            i.intern("rollback"),
        );
        Self {
            i,
            commit,
            st_f: EdgeFact::typed(ZirType::State(tag)),
            int_f: EdgeFact::typed(ZirType::Int),
            bool_f: EdgeFact::typed(ZirType::Bool),
            spec: MustConsumeSpec {
                resource_tag: tag,
                consumers: vec![commit, rb],
                else_msg: "close StoreTxn".to_owned(),
                on_abort: Some(rb),
            },
        }
    }

    fn add_commit(&self, b: &mut ModuleBuilder) -> Result<FuncId, ZirError> {
        let (cf, cr, _) = b.begin_function(
            self.commit,
            &[ParamSpec::new(self.st_f.clone())],
            false,
            Span::synthetic(),
        )?;
        let cz = emit_int(b, cr, 1)?;
        b.set_region_results(cr, &[cz])?;
        Ok(cf)
    }
}

#[test]
fn port_sync_valid_borrows_commit_and_malformed_guard() -> TestRes {
    let sp = Span::synthetic();
    let mut fx = CgFix::new();
    let port = fx.i.intern("store");
    let mut b = ModuleBuilder::new();
    let (mf, mr, mp) = b.begin_function(
        fx.i.intern("main"),
        &[ParamSpec::new(fx.st_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(mf);
    let u = emit_int(&mut b, mr, 0)?;
    let (_, lp) = b.emit_load_param(mr, 0, fx.st_f.clone(), sp)?;
    for op in [OP_STORE_GET, OP_STORE_PUT, OP_STORE_DELETE, OP_STORE_COMMIT] {
        let code = emit_int(&mut b, mr, i64::from(op))?;
        let tok = if op == OP_STORE_COMMIT { lp } else { mp[0] };
        b.emit_port_call(
            mr,
            port,
            PortOp::Sync,
            &[u, code, u, tok],
            from_ref(&fx.int_f),
            sp,
        )?;
    }
    b.set_region_results(mr, &[u])?;
    let mut ok_mod = b.finish();
    assert_eq!(validate_must_consume(&ok_mod, from_ref(&fx.spec)), Ok(()));

    if let Some(fdef) = ok_mod.funcs.get_mut(mf) {
        fdef.body = RegionId(99);
    }
    let bad = validate_must_consume(&ok_mod, from_ref(&fx.spec))
        .err()
        .unwrap_or_default();
    assert!(bad.len() == 1 && bad[0].has_on_abort && bad[0].else_msg.starts_with("malformed"));
    Ok(())
}

#[test]
fn port_sync_double_consume_and_packed_prim_violations() -> TestRes {
    let sp = Span::synthetic();
    let mut fx = CgFix::new();
    let port = fx.i.intern("store");
    let mut b = ModuleBuilder::new();
    let p_specs = [
        ParamSpec::new(fx.st_f.clone()),
        ParamSpec::new(fx.st_f.clone()),
        ParamSpec::new(fx.int_f.clone()),
    ];
    let (mf, mr, mp) = b.begin_function(fx.i.intern("bad"), &p_specs, true, sp)?;
    b.set_entry(mf);
    let u = emit_int(&mut b, mr, 0)?;
    let c_com = emit_int(&mut b, mr, i64::from(OP_STORE_COMMIT))?;
    let c_rb = emit_int(&mut b, mr, i64::from(OP_STORE_ROLLBACK))?;
    let c_get = emit_int(&mut b, mr, i64::from(OP_STORE_GET))?;
    let c_gen = emit_int(&mut b, mr, i64::from(OP_STORE_GEN))?;
    for args in [
        [u, c_com, u, mp[0]],
        [u, c_rb, u, mp[0]],
        [u, c_get, u, mp[0]],
        [u, c_com, mp[1], u],
        [u, c_gen, u, mp[1]],
        [u, mp[2], u, mp[1]],
    ] {
        b.emit_port_call(mr, port, PortOp::Sync, &args, from_ref(&fx.int_f), sp)?;
    }
    b.set_region_results(mr, &[u])?;
    let errs = validate_must_consume(&b.finish(), from_ref(&fx.spec))
        .err()
        .unwrap_or_default();
    let dbl = errs
        .iter()
        .filter(|e| e.kind == ConsumeViolationKind::DoubleConsumed)
        .count();
    let packed = errs
        .iter()
        .filter(|e| e.kind == ConsumeViolationKind::PackedIntoPrimitive)
        .count();
    assert_eq!((dbl, packed), (2, 3));
    Ok(())
}

#[test]
fn atom_bubble_two_output_and_else_default_arm_propagation() -> TestRes {
    let sp = Span::synthetic();
    let mut fx = CgFix::new();
    let unk_f = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();
    let cf = fx.add_commit(&mut b)?;
    let p2 = [
        ParamSpec::new(fx.st_f.clone()),
        ParamSpec::new(fx.st_f.clone()),
    ];
    let (mf, mr, mp) = b.begin_function(fx.i.intern("main"), &p2, true, sp)?;
    b.set_entry(mf);

    let (_, is_err) = b.emit_prim(mr, PrimOp::IsAnyAtom, &[mp[0]], fx.bool_f.clone(), sp)?;
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = b.emit_apply(
        gb0,
        ApplyTarget::Direct(cf),
        &[mp[0]],
        from_ref(&fx.int_f),
        sp,
    )?;
    b.set_region_results(gb0, &[c0[0], mp[1]])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb1, &[mp[0], mp[1]])?;
    let g_facts = [fx.int_f.clone(), unk_f.clone()];
    let (_, g_outs) = b.emit_gamma(mr, is_err, &[], &[gb0, gb1], &g_facts, sp)?;

    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(fx.st_f.clone())])?;
    b.set_region_results(eb, &[ep[0]])?;
    let h_specs = [
        ParamSpec::new(unk_f.clone()),
        ParamSpec::new(fx.st_f.clone()),
    ];
    let (eh, hp) = b.create_region(RegionKind::ElseHandler, &h_specs)?;
    b.set_region_results(eh, &[hp[1]])?;
    let (dh, dp) = b.create_region(RegionKind::ElseHandler, &h_specs)?;
    b.set_region_results(dh, &[dp[1]])?;
    let arm = ElseArm {
        atom: fx.i.intern("ioErr"),
        handler: eh,
    };
    let (_, eo) =
        b.emit_else_handle(mr, eb, &[arm], Some(dh), &[g_outs[1]], from_ref(&unk_f), sp)?;
    let (_, fin) = b.emit_apply(
        mr,
        ApplyTarget::Direct(cf),
        &[eo[0]],
        from_ref(&fx.int_f),
        sp,
    )?;
    b.set_region_results(mr, &[fin[0]])?;
    assert_eq!(
        validate_must_consume(&b.finish(), from_ref(&fx.spec)),
        Ok(())
    );
    Ok(())
}

#[test]
fn par_bool_and_par_fork_zero_result_hub_slot_edges() -> TestRes {
    let sp = Span::synthetic();
    let mut fx = CgFix::new();
    let unk_f = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();
    let cf = fx.add_commit(&mut b)?;
    let (mf, mr, mp) = b.begin_function(
        fx.i.intern("main"),
        &[ParamSpec::new(fx.st_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(mf);

    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, t0) = b.emit_const(pb0, ConstVal::Bool(true), fx.bool_f.clone(), sp)?;
    b.set_region_results(pb0, &[t0])?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, t1) = b.emit_const(pb1, ConstVal::Bool(true), fx.bool_f.clone(), sp)?;
    b.set_region_results(pb1, &[t1])?;
    let _ = b.emit_par_bool(
        mr,
        ParBoolOp::And,
        true,
        &[],
        &[pb0, pb1],
        fx.bool_f.clone(),
        sp,
    )?;

    let (pf0, _) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::new(fx.st_f.clone())],
    )?;
    b.set_region_results(pf0, &[])?;
    let (pf1, pfp1) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::new(fx.st_f.clone())],
    )?;
    b.set_region_results(pf1, &[pfp1[0]])?;
    let pf_outs = [fx.int_f.clone(), unk_f];
    let (_, pfo) = b.emit_par_fork(
        mr,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[mp[0]],
            branches: &[pf0, pf1],
            branch_quanta: vec![WorkQuantum::default(), WorkQuantum::default()],
            out_facts: &pf_outs,
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    let (_, fin) = b.emit_apply(
        mr,
        ApplyTarget::Direct(cf),
        &[pfo[1]],
        from_ref(&fx.int_f),
        sp,
    )?;
    b.set_region_results(mr, &[fin[0]])?;
    assert_eq!(
        validate_must_consume(&b.finish(), from_ref(&fx.spec)),
        Ok(())
    );
    Ok(())
}

#[test]
fn callees_first_diamond_cycle_shared_region_and_partition_slow() -> TestRes {
    let sp = Span::synthetic();
    let mut fx = CgFix::new();
    let mut b = ModuleBuilder::new();
    let p5 = [
        ParamSpec::new(fx.bool_f.clone()),
        ParamSpec::new(fx.st_f.clone()),
        ParamSpec::new(fx.st_f.clone()),
        ParamSpec::new(fx.st_f.clone()),
        ParamSpec::new(fx.st_f.clone()),
    ];
    let (f0, r0, p0) = b.begin_function(fx.i.intern("main"), &p5, true, sp)?;
    b.set_entry(f0);
    let f1 = fx.add_commit(&mut b)?;
    let p2_specs = [
        ParamSpec::new(fx.bool_f.clone()),
        ParamSpec::new(fx.st_f.clone()),
    ];
    let (f2, r2, p2) = b.begin_function(fx.i.intern("helper"), &p2_specs, false, sp)?;

    let (br_s, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let zs = emit_int(&mut b, br_s, 0)?;
    b.set_region_results(br_s, &[zs])?;
    b.emit_gamma(r0, p0[0], &[], &[br_s, br_s], from_ref(&fx.int_f), sp)?;

    let (br_m, bmp) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fx.st_f.clone())])?;
    let _ = emit_int(&mut b, br_m, 7)?;
    b.set_region_results(br_m, &[bmp[0], p0[2], p0[3], p0[4]])?;
    let four_st = [
        fx.st_f.clone(),
        fx.st_f.clone(),
        fx.st_f.clone(),
        fx.st_f.clone(),
    ];
    let (_, mo) = b.emit_gamma(r0, p0[0], &[p0[1]], &[br_m], &four_st, sp)?;
    for &tok in &mo[..3] {
        b.emit_apply(r0, ApplyTarget::Direct(f1), &[tok], from_ref(&fx.int_f), sp)?;
    }
    let (_, hr) = b.emit_apply(
        r0,
        ApplyTarget::Direct(f2),
        &[p0[0], mo[3]],
        from_ref(&fx.int_f),
        sp,
    )?;
    b.set_region_results(r0, &[hr[0]])?;

    let (hb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ctx_v) = b.emit_const(hb0, ConstVal::Int(Int::from(1)), fx.st_f.clone(), sp)?;
    let c_args = [p2[0], p2[1], ctx_v, ctx_v, ctx_v];
    let (_, cyc) = b.emit_apply(
        hb0,
        ApplyTarget::Direct(f0),
        &c_args,
        from_ref(&fx.int_f),
        sp,
    )?;
    b.set_region_results(hb0, &[cyc[0]])?;
    let (hb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, d_o) = b.emit_apply(
        hb1,
        ApplyTarget::Direct(f1),
        &[p2[1]],
        from_ref(&fx.int_f),
        sp,
    )?;
    b.set_region_results(hb1, &[d_o[0]])?;
    let (_, hg) = b.emit_gamma(r2, p2[0], &[], &[hb0, hb1], from_ref(&fx.int_f), sp)?;
    b.set_region_results(r2, &[hg[0]])?;

    let _ = validate_must_consume(&b.finish(), from_ref(&fx.spec));
    Ok(())
}

#[test]
fn slot_agreements_exposed_wrong_tag_and_duplicate_exit_return() -> TestRes {
    let sp = Span::synthetic();
    let mut fx = CgFix::new();
    let tag_b = fx.i.intern("TxnB");
    let st_b = EdgeFact::typed(ZirType::State(tag_b));
    let specs = [
        fx.spec.clone(),
        MustConsumeSpec {
            resource_tag: tag_b,
            consumers: vec![fx.commit],
            else_msg: "commit B".to_owned(),
            on_abort: None,
        },
    ];
    let mut b = ModuleBuilder::new();
    let _ = fx.add_commit(&mut b)?;
    let one_a = [ParamSpec::new(fx.st_f.clone())];

    let (f_pair, r_pair, pp) = b.begin_function(fx.i.intern("pair"), &one_a, false, sp)?;
    let zp = emit_int(&mut b, r_pair, 0)?;
    b.set_region_results(r_pair, &[zp, pp[0]])?;

    let (_, r_long, pl) = b.begin_function(fx.i.intern("ret_long"), &one_a, false, sp)?;
    let zl = emit_int(&mut b, r_long, 0)?;
    b.emit_return(r_long, &[zl, pl[0]], sp)?;
    b.set_region_results(r_long, &[zl])?;

    let (_, r_short, ps) = b.begin_function(fx.i.intern("ret_short"), &one_a, false, sp)?;
    let zs = emit_int(&mut b, r_short, 0)?;
    b.emit_return(r_short, &[zs], sp)?;
    b.set_region_results(r_short, &[zs, ps[0]])?;

    let p3 = [
        ParamSpec::new(fx.bool_f),
        ParamSpec::new(fx.st_f.clone()),
        ParamSpec::new(fx.st_f),
    ];
    let (mf, mr, mp) = b.begin_function(fx.i.intern("main"), &p3, true, sp)?;
    b.set_entry(mf);
    let pair_outs = [fx.int_f.clone(), st_b];
    let _ = b.emit_apply(mr, ApplyTarget::Direct(f_pair), &[mp[1]], &pair_outs, sp)?;
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let gz0 = emit_int(&mut b, gb0, 0)?;
    b.set_region_results(gb0, &[gz0, mp[2]])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let gz1 = emit_int(&mut b, gb1, 0)?;
    b.set_region_results(gb1, &[gz1])?;
    let _ = b.emit_gamma(mr, mp[0], &[], &[gb0, gb1], from_ref(&fx.int_f), sp)?;
    let _ = b.emit_gamma(mr, mp[0], &[], &[gb1, gb0], from_ref(&fx.int_f), sp)?;
    let zm = emit_int(&mut b, mr, 0)?;
    b.set_region_results(mr, &[zm, mp[2], mp[2]])?;

    let errs = validate_must_consume(&b.finish(), &specs)
        .err()
        .unwrap_or_default();
    assert!(
        errs.iter()
            .any(|e| e.kind == ConsumeViolationKind::UnconsumedAtExit)
    );
    assert!(
        errs.iter()
            .any(|e| e.kind == ConsumeViolationKind::DoubleConsumed)
    );
    let mm = errs
        .iter()
        .filter(|e| e.kind == ConsumeViolationKind::BranchConsumptionMismatch)
        .count();
    assert!(mm >= 4);
    Ok(())
}
