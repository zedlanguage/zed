//! Exhaustive structural coverage for `trmc_validate::validate_trmc_hole_ops`
//! (`R4-R3-U3` static rejection of every uncertified `BoxAllocZeroed` / `WriteHoleSlot` form).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, CodegenError, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unit() -> EdgeFact {
    EdgeFact::typed(ZirType::Unit)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn ci(b: &mut ModuleBuilder, r: RegionId, v: i64) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(v)), f_int(), sp())?
        .1)
}
fn cu(b: &mut ModuleBuilder, r: RegionId) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Unit, f_unit(), sp())?.1)
}
fn cf(b: &mut ModuleBuilder, r: RegionId) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Bool(false), f_bool(), sp())?.1)
}
fn ep(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    ef: EdgeFact,
) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_prim(r, op, ins, ef, sp())?.1)
}

fn assert_codegen_rejected(b: ModuleBuilder, atoms: AtomTable, expected_substr: &str) -> TestRes {
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let cfg = JitConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: false,
        atoms,
    };
    match JitModule::compile(&m, &rc, cfg) {
        Err(CodegenError::Backend(msg)) => {
            assert!(
                msg.contains(expected_substr),
                "expected `{expected_substr}` in `{msg}`"
            );
            Ok(())
        }
        Err(e) => Err(format!("expected Backend({expected_substr}), got {e:?}").into()),
        Ok(_) => Err(format!("expected Backend({expected_substr}), got Ok").into()),
    }
}

fn emit_dummy_theta(b: &mut ModuleBuilder, parent: RegionId) -> Result<ValueId, Box<dyn Error>> {
    let u = cu(b, parent)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_unk())])?;
    let stop = cf(b, tb)?;
    b.set_region_results(tb, &[stop, tp[0]])?;
    Ok(b.emit_theta(parent, tb, &[u], &[f_unk()], sp())?.1[0])
}

#[test]
fn trmc_validate_rejects_every_structural_and_cycle_violation() -> TestRes {
    let mut int = Interner::new();
    let atoms = AtomTable::from_interner(&mut int);

    // 1. Multiple top-level Thetas when hole op exists.
    {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(int.intern("two_thetas"), &[], true, sp())?;
        let _ = emit_dummy_theta(&mut b, body)?;
        let u = cu(&mut b, body)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_unk())])?;
        let (t0, h0, v7, ub, stop) = (
            ci(&mut b, tb, 0)?,
            ci(&mut b, tb, 0)?,
            ci(&mut b, tb, 7)?,
            cu(&mut b, tb)?,
            cf(&mut b, tb)?,
        );
        let c = ep(&mut b, tb, PrimOp::BoxAllocZeroed, &[t0, ub, v7], f_unk())?;
        let _ = ep(&mut b, tb, PrimOp::IsAnyAtom, &[c], f_bool())?;
        let _ = ep(&mut b, tb, PrimOp::WriteHoleSlot, &[tp[0], h0, v7], f_unk())?;
        b.set_region_results(tb, &[stop, c])?;
        let (_, to) = b.emit_theta(body, tb, &[u], &[f_unk()], sp())?;
        b.set_region_results(body, &[to[0]])?;
        b.set_entry(fid);
        assert_codegen_rejected(b, atoms, "multiple top-level Theta")?;
    }

    // 2. Function does not return its single Theta output.
    {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(int.intern("bad_ret"), &[], true, sp())?;
        let u = cu(&mut b, body)?;
        let z = ci(&mut b, body, 0)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_unk())])?;
        let (t0, h0, v7, ub, stop) = (
            ci(&mut b, tb, 0)?,
            ci(&mut b, tb, 0)?,
            ci(&mut b, tb, 7)?,
            cu(&mut b, tb)?,
            cf(&mut b, tb)?,
        );
        let c = ep(&mut b, tb, PrimOp::BoxAllocZeroed, &[t0, ub, v7], f_unk())?;
        let _ = ep(&mut b, tb, PrimOp::WriteHoleSlot, &[tp[0], h0, v7], f_unk())?;
        b.set_region_results(tb, &[stop, c])?;
        let _ = b.emit_theta(body, tb, &[u], &[f_unk()], sp())?;
        b.set_region_results(body, &[z])?;
        b.set_entry(fid);
        assert_codegen_rejected(b, atoms, "must return its single Theta output")?;
    }

    // 3. Direct hole op outside Theta AND sibling child-region Gamma hole op outside Theta.
    for in_sibling_gamma in [false, true] {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(int.intern("outside_th"), &[], true, sp())?;
        let out = emit_dummy_theta(&mut b, body)?;
        if in_sibling_gamma {
            let cond = cf(&mut b, body)?;
            let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (t0, ub, v7) = (ci(&mut b, br0, 0)?, cu(&mut b, br0)?, ci(&mut b, br0, 7)?);
            let c = ep(&mut b, br0, PrimOp::BoxAllocZeroed, &[t0, ub, v7], f_unk())?;
            b.set_region_results(br0, &[c])?;
            let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let z = ci(&mut b, br1, 0)?;
            b.set_region_results(br1, &[z])?;
            let _ = b.emit_gamma(body, cond, &[], &[br0, br1], &[f_unk()], sp())?;
        } else {
            let (t0, ub, v7) = (
                ci(&mut b, body, 0)?,
                cu(&mut b, body)?,
                ci(&mut b, body, 7)?,
            );
            let _ = ep(&mut b, body, PrimOp::BoxAllocZeroed, &[t0, ub, v7], f_unk())?;
        }
        b.set_region_results(body, &[out])?;
        b.set_entry(fid);
        assert_codegen_rejected(b, atoms, "outside certified TRMC Theta body")?;
    }

    // 4. Theta lacks Unit-initialized carried hole parameter.
    {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(int.intern("no_unit_param"), &[], true, sp())?;
        let init_i = ci(&mut b, body, 1)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_unk())])?;
        let (t0, h0, v7, ub, stop) = (
            ci(&mut b, tb, 0)?,
            ci(&mut b, tb, 0)?,
            ci(&mut b, tb, 7)?,
            cu(&mut b, tb)?,
            cf(&mut b, tb)?,
        );
        let c = ep(&mut b, tb, PrimOp::BoxAllocZeroed, &[t0, ub, v7], f_unk())?;
        let _ = ep(&mut b, tb, PrimOp::WriteHoleSlot, &[tp[0], h0, v7], f_unk())?;
        b.set_region_results(tb, &[stop, c])?;
        let (_, to) = b.emit_theta(body, tb, &[init_i], &[f_unk()], sp())?;
        b.set_region_results(body, &[to[0]])?;
        b.set_entry(fid);
        assert_codegen_rejected(b, atoms, "lacks Unit-initialized carried hole parameter")?;
    }

    // 5. Zero WriteHoleSlot (or 2 BoxAllocZeroed) inside Theta.
    {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(int.intern("no_write"), &[], true, sp())?;
        let u = cu(&mut b, body)?;
        let (tb, _) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_unk())])?;
        let (t0, v7, ub, stop) = (
            ci(&mut b, tb, 0)?,
            ci(&mut b, tb, 7)?,
            cu(&mut b, tb)?,
            cf(&mut b, tb)?,
        );
        let c = ep(&mut b, tb, PrimOp::BoxAllocZeroed, &[t0, ub, v7], f_unk())?;
        b.set_region_results(tb, &[stop, c])?;
        let (_, to) = b.emit_theta(body, tb, &[u], &[f_unk()], sp())?;
        b.set_region_results(body, &[to[0]])?;
        b.set_entry(fid);
        assert_codegen_rejected(b, atoms, "exactly one BoxAllocZeroed")?;
    }

    // 6. Nested Theta / Lambda / ElseHandle inside Theta containing hole op.
    for kind in 0..3u8 {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(int.intern("nested_hole"), &[], true, sp())?;
        let u = cu(&mut b, body)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_unk())])?;
        let stop = cf(&mut b, tb)?;
        if kind == 0 {
            let u2 = cu(&mut b, tb)?;
            let (nb, _) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_unk())])?;
            let (t0, ub, v7, sf) = (
                ci(&mut b, nb, 0)?,
                cu(&mut b, nb)?,
                ci(&mut b, nb, 7)?,
                cf(&mut b, nb)?,
            );
            let c = ep(&mut b, nb, PrimOp::BoxAllocZeroed, &[t0, ub, v7], f_unk())?;
            b.set_region_results(nb, &[sf, c])?;
            let _ = b.emit_theta(tb, nb, &[u2], &[f_unk()], sp())?;
        } else if kind == 1 {
            let (lb, _) = b.create_region(RegionKind::Lambda, &[])?;
            let (t0, ub, v7) = (ci(&mut b, lb, 0)?, cu(&mut b, lb)?, ci(&mut b, lb, 7)?);
            let c = ep(&mut b, lb, PrimOp::BoxAllocZeroed, &[t0, ub, v7], f_unk())?;
            b.set_region_results(lb, &[c])?;
            let _ = b.emit_lambda(tb, lb, 0, 1, &[], f_unk(), sp())?;
        } else {
            let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
            let z = ci(&mut b, eb, 0)?;
            b.set_region_results(eb, &[z])?;
            let (hb, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(f_unk())])?;
            let (t0, ub, v7) = (ci(&mut b, hb, 0)?, cu(&mut b, hb)?, ci(&mut b, hb, 7)?);
            let c = ep(&mut b, hb, PrimOp::BoxAllocZeroed, &[t0, ub, v7], f_unk())?;
            b.set_region_results(hb, &[c])?;
            let _ = b.emit_else_handle(
                tb,
                eb,
                &[ElseArm {
                    atom: int.intern("err"),
                    handler: hb,
                }],
                None,
                &[],
                &[f_unk()],
                sp(),
            )?;
        }
        b.set_region_results(tb, &[stop, tp[0]])?;
        let (_, to) = b.emit_theta(body, tb, &[u], &[f_unk()], sp())?;
        b.set_region_results(body, &[to[0]])?;
        b.set_entry(fid);
        let want = if kind == 2 {
            "ElseHandle cannot contain"
        } else {
            "nested Theta/Lambda"
        };
        assert_codegen_rejected(b, atoms, want)?;
    }

    // 7. BoxAllocZeroed invalid descriptor / no Unit slot / missing IsAnyAtom OOM guard,
    //    AND WriteHoleSlot non-matching index / non-hole target / LoadParam forwarding.
    for case in 0..6u8 {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(int.intern("box_or_write_bad"), &[], true, sp())?;
        let u = cu(&mut b, body)?;
        let z_init = ci(&mut b, body, 1)?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
        )?;
        let (v7, ub, stop) = (ci(&mut b, tb, 7)?, cu(&mut b, tb)?, cf(&mut b, tb)?);
        let desc = if case == 0 {
            cf(&mut b, tb)?
        } else {
            ci(&mut b, tb, 0)?
        };
        let slot0 = if case == 1 { v7 } else { ub };
        let c = ep(
            &mut b,
            tb,
            PrimOp::BoxAllocZeroed,
            &[desc, slot0, v7],
            f_unk(),
        )?;
        if case != 2 {
            let _ = ep(&mut b, tb, PrimOp::IsAnyAtom, &[c], f_bool())?;
        }
        let (_, loaded_p0) = b.emit_load_param(tb, 0, f_unk(), sp())?;
        let idx = if case == 3 {
            cf(&mut b, tb)?
        } else {
            ci(&mut b, tb, 0)?
        };
        let target = if case == 4 { tp[1] } else { loaded_p0 };
        let child = if case == 5 { loaded_p0 } else { v7 };
        let _ = ep(
            &mut b,
            tb,
            PrimOp::WriteHoleSlot,
            &[target, idx, child],
            f_unk(),
        )?;
        b.set_region_results(tb, &[stop, c, tp[1]])?;
        let (_, to) = b.emit_theta(body, tb, &[u, z_init], &[f_unk(), f_int()], sp())?;
        b.set_region_results(body, &[to[0]])?;
        b.set_entry(fid);
        let want = match case {
            0 => "invalid descriptor",
            1 => "lacks a Unit-initialized hole slot",
            2 => "lacks IsAnyAtom OOM guard",
            3 => "index must match",
            4 => "target must be a Theta-carried hole cell",
            _ => "child cannot reference a carried hole cell",
        };
        assert_codegen_rejected(b, atoms, want)?;
    }

    // 8. Mutated WriteHoleSlot with 2 inputs + clean Lambda/ElseHandle + non-hole LoadParam.
    {
        let mut b = ModuleBuilder::new();
        let (_, hbody, _) = b.begin_function(int.intern("no_hole_helper"), &[], false, sp())?;
        let hz = ci(&mut b, hbody, 0)?;
        b.set_region_results(hbody, &[hz])?;
        let (fid, body, _) = b.begin_function(int.intern("bad_w_arity"), &[], true, sp())?;
        let u = cu(&mut b, body)?;
        let z0 = ci(&mut b, body, 0)?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
        )?;
        let (t0, h0, v7, ub, stop) = (
            ci(&mut b, tb, 0)?,
            ci(&mut b, tb, 0)?,
            ci(&mut b, tb, 7)?,
            cu(&mut b, tb)?,
            cf(&mut b, tb)?,
        );
        let c = ep(&mut b, tb, PrimOp::BoxAllocZeroed, &[t0, ub, v7], f_unk())?;
        let _ = ep(&mut b, tb, PrimOp::IsAnyAtom, &[c], f_bool())?;
        let _ = b.emit_load_param(tb, 1, f_int(), sp())?;
        let (lb, _) = b.create_region(RegionKind::Lambda, &[])?;
        let lz = ci(&mut b, lb, 0)?;
        b.set_region_results(lb, &[lz])?;
        let _ = b.emit_lambda(tb, lb, 0, 1, &[], f_unk(), sp())?;
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let ez = ci(&mut b, eb, 0)?;
        b.set_region_results(eb, &[ez])?;
        let (db, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(f_unk())])?;
        let dz = ci(&mut b, db, 0)?;
        b.set_region_results(db, &[dz])?;
        let _ = b.emit_else_handle(tb, eb, &[], Some(db), &[], &[f_int()], sp())?;
        let (wnid, _) = b.emit_prim(tb, PrimOp::WriteHoleSlot, &[tp[0], h0, v7], f_unk(), sp())?;
        b.set_region_results(tb, &[stop, c, tp[1]])?;
        let (_, to) = b.emit_theta(body, tb, &[u, z0], &[f_unk(), f_int()], sp())?;
        b.set_region_results(body, &[to[0]])?;
        b.set_entry(fid);
        let mut m = b.finish();
        let rc = plan_module_rc(&m)?;
        let cfg = JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            atoms,
        };
        assert!(JitModule::compile(&m, &rc, cfg).is_ok());
        if let Some(node) = m.nodes.get_mut(wnid) {
            node.inputs.len = 2;
        }
        let cfg2 = JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            atoms,
        };
        assert!(JitModule::compile(&m, &rc, cfg2).is_err());
    }

    // 9. Hole op inside ElseHandle default_arm rejected cleanly, plus Atom descriptor & non-const index.
    {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(int.intern("def_arm"), &[], true, sp())?;
        let u = cu(&mut b, body)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_unk())])?;
        let stop = cf(&mut b, tb)?;
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let ez = ci(&mut b, eb, 0)?;
        b.set_region_results(eb, &[ez])?;
        let (db, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(f_unk())])?;
        let (dt0, dub, dv7) = (ci(&mut b, db, 0)?, cu(&mut b, db)?, ci(&mut b, db, 7)?);
        let dc = ep(
            &mut b,
            db,
            PrimOp::BoxAllocZeroed,
            &[dt0, dub, dv7],
            f_unk(),
        )?;
        b.set_region_results(db, &[dc])?;
        let _ = b.emit_else_handle(tb, eb, &[], Some(db), &[], &[f_unk()], sp())?;
        b.set_region_results(tb, &[stop, tp[0]])?;
        let (_, to) = b.emit_theta(body, tb, &[u], &[f_unk()], sp())?;
        b.set_region_results(body, &[to[0]])?;
        b.set_entry(fid);
        assert_codegen_rejected(b, atoms, "ElseHandle cannot contain")?;
    }
    {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) =
            b.begin_function(int.intern("atom_desc_nonconst_idx"), &[], true, sp())?;
        let u = cu(&mut b, body)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_unk())])?;
        let (_, adesc) = b.emit_const(tb, ConstVal::Atom(int.intern("wrap")), f_unk(), sp())?;
        let (ub, v7, stop) = (cu(&mut b, tb)?, ci(&mut b, tb, 7)?, cf(&mut b, tb)?);
        let c = ep(&mut b, tb, PrimOp::BoxAllocZeroed, &[adesc, ub], f_unk())?;
        let _ = ep(&mut b, tb, PrimOp::IsAnyAtom, &[c], f_bool())?;
        // Use non-Const `c` (NodeOutput of Prim) as index to cover const_val_of non-Const path.
        let _ = ep(&mut b, tb, PrimOp::WriteHoleSlot, &[tp[0], c, v7], f_unk())?;
        b.set_region_results(tb, &[stop, c])?;
        let (_, to) = b.emit_theta(body, tb, &[u], &[f_unk()], sp())?;
        b.set_region_results(body, &[to[0]])?;
        b.set_entry(fid);
        assert_codegen_rejected(b, atoms, "index must match")?;
    }

    // 10. In-Theta non-Unit-param 2-cell RC cycle bypasses rejected statically:
    //     (a) cell stored into non-Unit `p1` via Gamma and embedded in next iter's BoxAllocZeroed;
    //     (b) cell stored into non-Unit `p1` via Gamma and written as WriteHoleSlot child.
    for embed_in_box in [true, false] {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(int.intern("in_theta_2cell"), &[], true, sp())?;
        let s0 = ci(&mut b, body, 0)?;
        let u0 = cu(&mut b, body)?;
        let p1_init = ci(&mut b, body, 0)?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new(f_unk()),
                ParamSpec::new(f_unk()),
            ],
        )?;
        let (t0, v7, ub, z0) = (
            ci(&mut b, tb, 0)?,
            ci(&mut b, tb, 7)?,
            cu(&mut b, tb)?,
            ci(&mut b, tb, 0)?,
        );
        let non_hole_field = if embed_in_box { tp[2] } else { v7 };
        let c = ep(
            &mut b,
            tb,
            PrimOp::BoxAllocZeroed,
            &[t0, non_hole_field, ub],
            f_unk(),
        )?;
        let _ = ep(&mut b, tb, PrimOp::IsAnyAtom, &[c], f_bool())?;
        let is_step0 = ep(&mut b, tb, PrimOp::Eq, &[tp[0], z0], f_bool())?;
        let g_ins = [tp[1], tp[2], c];
        let g_specs = [
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_unk()),
        ];
        // Branch 0 (false: step != 0): WriteHoleSlot(p0, 1, child) and stop.
        let (br_f, bf_p) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
        let h1 = ci(&mut b, br_f, 1)?;
        let child = if embed_in_box { bf_p[2] } else { bf_p[1] };
        let _ = ep(
            &mut b,
            br_f,
            PrimOp::WriteHoleSlot,
            &[bf_p[0], h1, child],
            f_unk(),
        )?;
        let (f_cont, f_s2, f_u, f_z) = (
            cf(&mut b, br_f)?,
            ci(&mut b, br_f, 2)?,
            cu(&mut b, br_f)?,
            ci(&mut b, br_f, 0)?,
        );
        b.set_region_results(br_f, &[f_cont, f_s2, f_u, f_z])?;
        // Branch 1 (true: step == 0): carry `c` in both `p0` and non-Unit `p1`, continue.
        let (br_t, bt_p) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
        let (_, t_cont) = b.emit_const(br_t, ConstVal::Bool(true), f_bool(), sp())?;
        let t_s1 = ci(&mut b, br_t, 1)?;
        b.set_region_results(br_t, &[t_cont, t_s1, bt_p[2], bt_p[2]])?;
        let (_, gout) = b.emit_gamma(
            tb,
            is_step0,
            &g_ins,
            &[br_f, br_t],
            &[f_bool(), f_int(), f_unk(), f_unk()],
            sp(),
        )?;
        b.set_region_results(tb, &gout)?;
        let (_, to) = b.emit_theta(
            body,
            tb,
            &[s0, u0, p1_init],
            &[f_int(), f_unk(), f_unk()],
            sp(),
        )?;
        b.set_region_results(body, &[to[0]])?;
        b.set_entry(fid);
        let want = if embed_in_box {
            "non-hole field cannot reference a carried cell"
        } else {
            "child cannot reference a carried hole cell"
        };
        assert_codegen_rejected(b, atoms, want)?;
    }

    // 11. `R4-R4-U1` (`C2`): outer `TupleMake(Unit, _)` moved into Unit-initialized hole params
    //     on a continuing branch (`cycle2`, `self1`, `control`) MUST be rejected statically,
    //     while a valid TRMC loop looping back `LoadParam(hole)`/`BoxAllocZeroed` (and returning
    //     a non-hole value only on an exit branch `cont = false`) compiles & runs with 0 leaks.
    for kind in ["cycle2", "self1", "control"] {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(int.intern("outer_cyc2"), &[], true, sp())?;
        let s0 = ci(&mut b, body, 0)?;
        let (u0, u1, ub) = (cu(&mut b, body)?, cu(&mut b, body)?, cu(&mut b, body)?);
        let (c7, c8) = (ci(&mut b, body, 7)?, ci(&mut b, body, 8)?);
        let f1 = ep(&mut b, body, PrimOp::TupleMake, &[ub, c7], f_unk())?;
        let f2 = ep(&mut b, body, PrimOp::TupleMake, &[ub, c8], f_unk())?;
        let specs = [
            ParamSpec::new(f_int()),
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_unk()),
        ];
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &specs)?;
        let (t0, v7, ub2, z0) = (
            ci(&mut b, tb, 0)?,
            ci(&mut b, tb, 7)?,
            cu(&mut b, tb)?,
            ci(&mut b, tb, 0)?,
        );
        let c = ep(&mut b, tb, PrimOp::BoxAllocZeroed, &[t0, ub2, v7], f_unk())?;
        let _ = ep(&mut b, tb, PrimOp::IsAnyAtom, &[c], f_bool())?;
        let is_step0 = ep(&mut b, tb, PrimOp::Eq, &[tp[0], z0], f_bool())?;
        let g_ins = [tp[1], tp[2], tp[3], tp[4]];
        let g_specs = [
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_unk()),
        ];
        let (br_f, bf_p) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
        let (h0, k7, k8) = (
            ci(&mut b, br_f, 0)?,
            ci(&mut b, br_f, 7)?,
            ci(&mut b, br_f, 8)?,
        );
        let (child_a, child_b) = match kind {
            "cycle2" => (bf_p[3], bf_p[2]),
            "self1" => (bf_p[2], k8),
            _ => (k7, k8),
        };
        let _ = ep(
            &mut b,
            br_f,
            PrimOp::WriteHoleSlot,
            &[bf_p[0], h0, child_a],
            f_unk(),
        )?;
        let _ = ep(
            &mut b,
            br_f,
            PrimOp::WriteHoleSlot,
            &[bf_p[1], h0, child_b],
            f_unk(),
        )?;
        let (f_cont, f_s2, fu0, fu1, fz0, fz1) = (
            cf(&mut b, br_f)?,
            ci(&mut b, br_f, 2)?,
            cu(&mut b, br_f)?,
            cu(&mut b, br_f)?,
            ci(&mut b, br_f, 0)?,
            ci(&mut b, br_f, 0)?,
        );
        b.set_region_results(br_f, &[f_cont, f_s2, fu0, fu1, fz0, fz1])?;
        let (br_t, bt_p) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
        let (_, t_cont) = b.emit_const(br_t, ConstVal::Bool(true), f_bool(), sp())?;
        let t_s1 = ci(&mut b, br_t, 1)?;
        b.set_region_results(br_t, &[t_cont, t_s1, bt_p[2], bt_p[3], bt_p[2], bt_p[3]])?;
        let (_, gout) = b.emit_gamma(
            tb,
            is_step0,
            &g_ins,
            &[br_f, br_t],
            &[f_bool(), f_int(), f_unk(), f_unk(), f_unk(), f_unk()],
            sp(),
        )?;
        b.set_region_results(tb, &gout)?;
        let (_, to) = b.emit_theta(
            body,
            tb,
            &[s0, u0, u1, f1, f2],
            &[f_int(), f_unk(), f_unk(), f_unk(), f_unk()],
            sp(),
        )?;
        b.set_region_results(body, &[to[0]])?;
        b.set_entry(fid);
        assert_codegen_rejected(b, atoms, "TRMC hole parameter loop-back must trace only")?;
    }

    // 12. `R4-R4-U1` (`O-B1`), `R4-R5-U1`, & `R4-R6-C3` (`M1c`): 0-input `ElseHandle`, nested
    //     `Theta`, 1-input `ElseHandle` forwarding carried hole param `cell_p` through `params[1]`
    //     of `default_arm` (mode 3) and `ElseArm` (mode 4), AND `ElseBody` returning carried cell
    //     while `ElseHandler` stores `hp[0]` (`err_param`) into a `BoxAllocZeroed` non-hole field
    //     and returns constant `0` (mode 5, kills `M1c` revert!) MUST all reject.
    for wrap_mode in 0..6u8 {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(int.intern("child_reg_capture"), &[], true, sp())?;
        let u0 = cu(&mut b, body)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_unk())])?;
        if wrap_mode == 5 {
            let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
            let ez = ci(&mut b, eb, 0)?;
            b.set_region_results(eb, &[tp[0], ez])?;
            let (hb, hp) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(f_unk())])?;
            let hz = ci(&mut b, hb, 0)?;
            b.set_region_results(hb, &[hz, hp[0]])?;
            let eh_out = b
                .emit_else_handle(tb, eb, &[], Some(hb), &[], &[f_unk(), f_unk()], sp())?
                .1;
            let (t0, h0, ub, stop) = (
                ci(&mut b, tb, 0)?,
                ci(&mut b, tb, 0)?,
                cu(&mut b, tb)?,
                cf(&mut b, tb)?,
            );
            let c = ep(
                &mut b,
                tb,
                PrimOp::BoxAllocZeroed,
                &[t0, ub, eh_out[1]],
                f_unk(),
            )?;
            let _ = ep(&mut b, tb, PrimOp::IsAnyAtom, &[c], f_bool())?;
            let _ = ep(&mut b, tb, PrimOp::WriteHoleSlot, &[tp[0], h0, c], f_unk())?;
            b.set_region_results(tb, &[stop, c])?;
            let (_, to) = b.emit_theta(body, tb, &[u0], &[f_unk()], sp())?;
            b.set_region_results(body, &[to[0]])?;
            b.set_entry(fid);
            assert_codegen_rejected(b, atoms, "non-hole field cannot reference a carried cell")?;
            continue;
        }
        let hidden = if wrap_mode >= 3 {
            let boom = int.intern("boom");
            let (eb, _) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_unk())])?;
            let (_, fail) = b.emit_const(eb, ConstVal::Atom(boom), f_unk(), sp())?;
            b.set_region_results(eb, &[fail])?;
            let (hb, hp) = b.create_region(
                RegionKind::ElseHandler,
                &[ParamSpec::new(f_unk()), ParamSpec::new(f_unk())],
            )?;
            b.set_region_results(hb, &[hp[1]])?;
            if wrap_mode == 3 {
                b.emit_else_handle(tb, eb, &[], Some(hb), &[tp[0]], &[f_unk()], sp())?
                    .1[0]
            } else {
                b.emit_else_handle(
                    tb,
                    eb,
                    &[ElseArm {
                        atom: boom,
                        handler: hb,
                    }],
                    None,
                    &[tp[0]],
                    &[f_unk()],
                    sp(),
                )?
                .1[0]
            }
        } else if wrap_mode == 0 {
            let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
            b.set_region_results(eb, &[tp[0]])?;
            b.emit_else_handle(tb, eb, &[], None, &[], &[f_unk()], sp())?
                .1[0]
        } else if wrap_mode == 1 {
            let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
            let ez = ci(&mut b, eb, 0)?;
            b.set_region_results(eb, &[ez])?;
            let (hb, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(f_unk())])?;
            b.set_region_results(hb, &[tp[0]])?;
            b.emit_else_handle(
                tb,
                eb,
                &[ElseArm {
                    atom: int.intern("err"),
                    handler: hb,
                }],
                None,
                &[],
                &[f_unk()],
                sp(),
            )?
            .1[0]
        } else {
            let (nb, np) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_unk())])?;
            let nstop = cf(&mut b, nb)?;
            b.set_region_results(nb, &[nstop, np[0]])?;
            b.emit_theta(tb, nb, &[tp[0]], &[f_unk()], sp())?.1[0]
        };
        let (t0, h0, ub, stop) = (
            ci(&mut b, tb, 0)?,
            ci(&mut b, tb, 0)?,
            cu(&mut b, tb)?,
            cf(&mut b, tb)?,
        );
        let c = ep(
            &mut b,
            tb,
            PrimOp::BoxAllocZeroed,
            &[t0, ub, hidden],
            f_unk(),
        )?;
        let _ = ep(&mut b, tb, PrimOp::IsAnyAtom, &[c], f_bool())?;
        let _ = ep(&mut b, tb, PrimOp::WriteHoleSlot, &[tp[0], h0, c], f_unk())?;
        b.set_region_results(tb, &[stop, c])?;
        let (_, to) = b.emit_theta(body, tb, &[u0], &[f_unk()], sp())?;
        b.set_region_results(body, &[to[0]])?;
        b.set_entry(fid);
        assert_codegen_rejected(b, atoms, "non-hole field cannot reference a carried cell")?;
    }

    // 13. Valid TRMC controls: `LoadParam(hole)` looped back on continuing branch + non-hole
    //     returned on exit (`cont = false`) branch compiles & executes with `live_objects() == 0`.
    {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(int.intern("valid_hole_lp"), &[], true, sp())?;
        let u0 = cu(&mut b, body)?;
        let s0 = ci(&mut b, body, 0)?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
        )?;
        let (t0, h0, v7, ub, z0) = (
            ci(&mut b, tb, 0)?,
            ci(&mut b, tb, 0)?,
            ci(&mut b, tb, 7)?,
            cu(&mut b, tb)?,
            ci(&mut b, tb, 0)?,
        );
        let c = ep(&mut b, tb, PrimOp::BoxAllocZeroed, &[t0, ub, v7], f_unk())?;
        let _ = ep(&mut b, tb, PrimOp::IsAnyAtom, &[c], f_bool())?;
        let _ = ep(&mut b, tb, PrimOp::WriteHoleSlot, &[tp[0], h0, v7], f_unk())?;
        let (_, lp_h) = b.emit_load_param(tb, 0, f_unk(), sp())?;
        let is_step0 = ep(&mut b, tb, PrimOp::Eq, &[tp[1], z0], f_bool())?;
        let g_specs = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
        let (br_exit, _) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
        let (ef, ev42, es1) = (
            cf(&mut b, br_exit)?,
            ci(&mut b, br_exit, 42)?,
            ci(&mut b, br_exit, 1)?,
        );
        b.set_region_results(br_exit, &[ef, ev42, es1])?;
        let (br_cont, cp) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
        let (_, ct) = b.emit_const(br_cont, ConstVal::Bool(true), f_bool(), sp())?;
        let cs1 = ci(&mut b, br_cont, 1)?;
        b.set_region_results(br_cont, &[ct, cp[0], cs1])?;
        let (_, gout) = b.emit_gamma(
            tb,
            is_step0,
            &[lp_h, tp[1]],
            &[br_exit, br_cont],
            &[f_bool(), f_unk(), f_int()],
            sp(),
        )?;
        b.set_region_results(tb, &gout)?;
        let (_, to) = b.emit_theta(body, tb, &[u0, s0], &[f_unk(), f_int()], sp())?;
        b.set_region_results(body, &[to[0]])?;
        b.set_entry(fid);
        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        let jit = JitModule::compile(
            &m,
            &rc,
            JitConfig {
                opt_level: OptLevel::Fast,
                enable_proof_opts: false,
                atoms,
            },
        )?;
        let mut ctx = zed_rt::RtContext::default();
        let out = jit.call_entry_owned(&mut ctx)?;
        assert_eq!(out.as_int(), Some(42));
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    // 14. `R4-R6-U1`: `validate_hole_param_loopbacks` MUST key `visited` on exact
    //     `matches_own_gamma_cont(zir, val, cont)` (NOT `cont.is_some()`), rejecting
    //     a continuing branch (`Some(true)`) that aliases a dead exit branch (`Some(c1)`)
    //     carrying non-hole tuples `f1`/`f2` that would otherwise form a 2-cell RC cycle.
    {
        let ct = |b: &mut ModuleBuilder, r: RegionId| -> Result<ValueId, Box<dyn Error>> {
            Ok(b.emit_const(r, ConstVal::Bool(true), f_bool(), sp())?.1)
        };
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(int.intern("alias_cycle"), &[], true, sp())?;
        let (ua, ub, i1, i2) = (
            cu(&mut b, body)?,
            cu(&mut b, body)?,
            ci(&mut b, body, 1)?,
            ci(&mut b, body, 2)?,
        );
        let f1 = ep(&mut b, body, PrimOp::TupleMake, &[ua, i1], f_unk())?;
        let f2 = ep(&mut b, body, PrimOp::TupleMake, &[ub, i2], f_unk())?;
        let (s0, u0, u1) = (ci(&mut b, body, 0)?, cu(&mut b, body)?, cu(&mut b, body)?);
        let specs = [
            ParamSpec::new(f_int()),
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_unk()),
        ];
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &specs)?;
        let (t0, ub_t, v7) = (ci(&mut b, tb, 0)?, cu(&mut b, tb)?, ci(&mut b, tb, 7)?);
        let dummy_box = ep(&mut b, tb, PrimOp::BoxAllocZeroed, &[t0, ub_t, v7], f_unk())?;
        let _ = ep(&mut b, tb, PrimOp::IsAnyAtom, &[dummy_box], f_bool())?;

        let g1_cond = cf(&mut b, tb)?;
        let g1_sp = [
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_unk()),
        ];
        let (g1_b0, g1_p0) = b.create_region(RegionKind::GammaBranch, &g1_sp)?;
        let g1_f = cf(&mut b, g1_b0)?;
        b.set_region_results(g1_b0, &[g1_f, g1_p0[0], g1_p0[1]])?;
        let (g1_b1, g1_p1) = b.create_region(RegionKind::GammaBranch, &g1_sp)?;
        let g1_t = ct(&mut b, g1_b1)?;
        b.set_region_results(g1_b1, &[g1_t, g1_p1[2], g1_p1[2]])?;
        let g1_out = b
            .emit_gamma(
                tb,
                g1_cond,
                &[tp[3], tp[4], dummy_box],
                &[g1_b0, g1_b1],
                &[f_bool(), f_unk(), f_unk()],
                sp(),
            )?
            .1;
        let (c1, v_h0, v_h1) = (g1_out[0], g1_out[1], g1_out[2]);

        let go_sp = [
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_unk()),
        ];
        let (go_b0, p0) = b.create_region(RegionKind::GammaBranch, &go_sp)?;
        let (b0_t, b0_s1) = (ct(&mut b, go_b0)?, ci(&mut b, go_b0, 1)?);
        b.set_region_results(go_b0, &[b0_t, b0_s1, v_h0, v_h1, p0[2], p0[3]])?;

        let (go_b1, p1) = b.create_region(RegionKind::GammaBranch, &go_sp)?;
        let slot0 = ci(&mut b, go_b1, 0)?;
        let _ = ep(
            &mut b,
            go_b1,
            PrimOp::WriteHoleSlot,
            &[p1[0], slot0, p1[3]],
            f_unk(),
        )?;
        let _ = ep(
            &mut b,
            go_b1,
            PrimOp::WriteHoleSlot,
            &[p1[1], slot0, p1[2]],
            f_unk(),
        )?;
        let (b1_f, b1_s2, b1_u0, b1_u1, b1_z0, b1_z1) = (
            cf(&mut b, go_b1)?,
            ci(&mut b, go_b1, 2)?,
            cu(&mut b, go_b1)?,
            cu(&mut b, go_b1)?,
            ci(&mut b, go_b1, 0)?,
            ci(&mut b, go_b1, 0)?,
        );
        b.set_region_results(go_b1, &[b1_f, b1_s2, b1_u0, b1_u1, b1_z0, b1_z1])?;

        let (go_b2, p2) = b.create_region(RegionKind::GammaBranch, &go_sp)?;
        let b2_s2 = ci(&mut b, go_b2, 2)?;
        b.set_region_results(go_b2, &[c1, b2_s2, v_h0, v_h1, p2[2], p2[3]])?;

        let gout = b
            .emit_gamma(
                tb,
                tp[0],
                &[tp[1], tp[2], tp[3], tp[4]],
                &[go_b0, go_b1, go_b2],
                &[f_bool(), f_int(), f_unk(), f_unk(), f_unk(), f_unk()],
                sp(),
            )?
            .1;
        b.set_region_results(tb, &gout)?;
        let to = b
            .emit_theta(
                body,
                tb,
                &[s0, u0, u1, f1, f2],
                &[f_int(), f_unk(), f_unk(), f_unk(), f_unk()],
                sp(),
            )?
            .1;
        b.set_region_results(body, &[to[0]])?;
        b.set_entry(fid);
        assert_codegen_rejected(b, atoms, "TRMC hole parameter loop-back must trace only")?;
    }

    // 15. `R4-R6-U1` positive control: `(val, true)` skipped when `(val, false)` already visited
    //     on a sound `Gamma` whose branches both return a valid `BoxAllocZeroed` cell.
    {
        let ct = |b: &mut ModuleBuilder, r: RegionId| -> Result<ValueId, Box<dyn Error>> {
            Ok(b.emit_const(r, ConstVal::Bool(true), f_bool(), sp())?.1)
        };
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(int.intern("valid_dual_cont"), &[], true, sp())?;
        let (s0, u0) = (ci(&mut b, body, 0)?, cu(&mut b, body)?);
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_unk())],
        )?;
        let (t0, h0, ub, v7) = (
            ci(&mut b, tb, 0)?,
            ci(&mut b, tb, 0)?,
            cu(&mut b, tb)?,
            ci(&mut b, tb, 7)?,
        );
        let c = ep(&mut b, tb, PrimOp::BoxAllocZeroed, &[t0, ub, v7], f_unk())?;
        let _ = ep(&mut b, tb, PrimOp::IsAnyAtom, &[c], f_bool())?;
        let _ = ep(&mut b, tb, PrimOp::WriteHoleSlot, &[tp[1], h0, v7], f_unk())?;
        let g1_sp = [ParamSpec::new(f_unk())];
        let (g1_b0, g1_p0) = b.create_region(RegionKind::GammaBranch, &g1_sp)?;
        let g1_f = cf(&mut b, g1_b0)?;
        b.set_region_results(g1_b0, &[g1_f, g1_p0[0]])?;
        let (g1_b1, g1_p1) = b.create_region(RegionKind::GammaBranch, &g1_sp)?;
        let g1_t = ct(&mut b, g1_b1)?;
        b.set_region_results(g1_b1, &[g1_t, g1_p1[0]])?;
        let g1_cond = cf(&mut b, tb)?;
        let g1_out = b
            .emit_gamma(
                tb,
                g1_cond,
                &[c],
                &[g1_b0, g1_b1],
                &[f_bool(), f_unk()],
                sp(),
            )?
            .1;
        let (c1, vc) = (g1_out[0], g1_out[1]);
        let (ob0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let ob0_s = ci(&mut b, ob0, 1)?;
        b.set_region_results(ob0, &[c1, ob0_s, vc])?;
        let (ob1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (ob1_t, ob1_s) = (ct(&mut b, ob1)?, ci(&mut b, ob1, 1)?);
        b.set_region_results(ob1, &[ob1_t, ob1_s, vc])?;
        let gout = b
            .emit_gamma(
                tb,
                tp[0],
                &[],
                &[ob0, ob1],
                &[f_bool(), f_int(), f_unk()],
                sp(),
            )?
            .1;
        b.set_region_results(tb, &gout)?;
        let to = b
            .emit_theta(body, tb, &[s0, u0], &[f_int(), f_unk()], sp())?
            .1;
        b.set_region_results(body, &[to[0]])?;
        b.set_entry(fid);
        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        let jit = JitModule::compile(
            &m,
            &rc,
            JitConfig {
                opt_level: OptLevel::Fast,
                enable_proof_opts: false,
                atoms,
            },
        )?;
        let mut ctx = zed_rt::RtContext::default();
        let out = jit.call_entry_owned(&mut ctx)?;
        assert_eq!(out.as_int(), Some(1));
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}
