//! Targeted replay & codec branch tests covering Gamma/Theta/ElseHandle
//! structural inlining, failure-atom drops, and SROA Gamma/Theta/Direct/Escape
//! edge branches.

use zed_intern::Interner;
use zed_span::Span;
use zed_verify::{InlineCheckError, InlineSiteCert, build_inline_cert, verify_inline_cert};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirType,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;
type StructuredParts = (Vec<NodeId>, Vec<ValueId>, Vec<RegionId>, ValueId);

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn inline_replay_structured_gamma_theta_else_and_failure_atom_drop() -> TestRes {
    let mut interner = Interner::new();
    let f_cal = interner.intern("cal_struct");
    let f_top = interner.intern("top_struct");
    let px = interner.intern("x");
    let atom_a = interner.intern("err_a");
    let atom_b = interner.intern("err_b");

    // Helper to build a structured callee (Gamma + Theta + ElseHandle) in a module.
    let build_structured_body = |b: &mut ModuleBuilder,
                                 reg: RegionId,
                                 p0: ValueId|
     -> Result<StructuredParts, Box<dyn std::error::Error>> {
        let mut nodes = Vec::new();
        let mut vals = Vec::new();
        let mut regs = Vec::new();

        let (n_cond, v_cond) = b.emit_const(
            reg,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )?;
        nodes.push(n_cond);
        vals.push(v_cond);

        let (br0, bp0) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec {
                name: Some(px),
                fact: EdgeFact::typed(ZirType::Int),
            }],
        )?;
        b.set_region_results(br0, &[bp0[0]])?;
        let (br1, bp1) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec {
                name: Some(px),
                fact: EdgeFact::typed(ZirType::Int),
            }],
        )?;
        b.set_region_results(br1, &[bp1[0]])?;
        regs.extend([br0, br1]);
        let (n_g, v_g) = b.emit_gamma(
            reg,
            v_cond,
            &[p0],
            &[br0, br1],
            &[EdgeFact::typed(ZirType::Int)],
            sp(),
        )?;
        nodes.push(n_g);
        vals.push(v_g[0]);

        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec {
                name: Some(px),
                fact: EdgeFact::typed(ZirType::Int),
            }],
        )?;
        let (_, tc) = b.emit_const(
            tb,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )?;
        b.set_region_results(tb, &[tc, tp[0]])?;
        regs.push(tb);
        let (n_t, v_t) =
            b.emit_theta(reg, tb, &[v_g[0]], &[EdgeFact::typed(ZirType::Int)], sp())?;
        nodes.push(n_t);
        vals.push(v_t[0]);

        let (eb, ep) = b.create_region(
            RegionKind::ElseBody,
            &[ParamSpec {
                name: Some(px),
                fact: EdgeFact::typed(ZirType::Int),
            }],
        )?;
        b.set_region_results(eb, &[ep[0]])?;
        let (ea, eap) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec {
                    name: Some(px),
                    fact: EdgeFact::typed(ZirType::Int),
                },
                ParamSpec {
                    name: None,
                    fact: EdgeFact::typed(ZirType::Unknown),
                },
            ],
        )?;
        b.set_region_results(ea, &[eap[0]])?;
        let (ed, edp) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec {
                    name: Some(px),
                    fact: EdgeFact::typed(ZirType::Int),
                },
                ParamSpec {
                    name: None,
                    fact: EdgeFact::typed(ZirType::Unknown),
                },
            ],
        )?;
        b.set_region_results(ed, &[edp[0]])?;
        regs.extend([eb, ea, ed]);
        let (n_e, v_e) = b.emit_else_handle(
            reg,
            eb,
            &[ElseArm {
                atom: atom_a,
                handler: ea,
            }],
            Some(ed),
            &[v_t[0]],
            &[EdgeFact::typed(ZirType::Union(vec![
                ZirType::Int,
                ZirType::Atom(Some(atom_a)),
            ]))],
            sp(),
        )?;
        nodes.push(n_e);
        vals.push(v_e[0]);
        Ok((nodes, vals, regs, v_e[0]))
    };

    // Before module: callee has structured body; caller calls callee + padding so growth <= 1.35x.
    let mut bb = ModuleBuilder::new();
    let (cf, cr, cp) = bb.begin_function(
        f_cal,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        false,
        sp(),
    )?;
    let (_, c_vals, c_regs, c_res) = build_structured_body(&mut bb, cr, cp[0])?;
    bb.set_region_results(cr, &[c_res])?;
    let (mf, mr, mp) = bb.begin_function(
        f_top,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        true,
        sp(),
    )?;
    let mut cur = mp[0];
    let (_, k1) = bb.emit_const(
        mr,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    for _ in 0..16 {
        let (_, nxt) = bb.emit_prim(
            mr,
            PrimOp::Add,
            &[cur, k1],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        cur = nxt;
    }
    let (call_nid, couts) = bb.emit_apply(
        mr,
        ApplyTarget::Direct(cf),
        &[cur],
        &[EdgeFact::typed(ZirType::Union(vec![
            ZirType::Int,
            ZirType::Atom(Some(atom_a)),
        ]))],
        sp(),
    )?;
    bb.set_region_results(mr, &[couts[0]])?;
    let mut before = bb.finish();
    before.entry = Some(mf);

    // After module: same callee + caller with structured body spliced in place of call.
    let mut ba = ModuleBuilder::new();
    let (cf2, cr2, cp2) = ba.begin_function(
        f_cal,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        false,
        sp(),
    )?;
    let (_, _, _, c_res2) = build_structured_body(&mut ba, cr2, cp2[0])?;
    ba.set_region_results(cr2, &[c_res2])?;
    let (mf2, mr2, mp2) = ba.begin_function(
        f_top,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        true,
        sp(),
    )?;
    let mut cur2 = mp2[0];
    let (_, k1_2) = ba.emit_const(
        mr2,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    for _ in 0..16 {
        let (_, nxt) = ba.emit_prim(
            mr2,
            PrimOp::Add,
            &[cur2, k1_2],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        cur2 = nxt;
    }
    let (s_nodes, s_vals, s_regs, s_res) = build_structured_body(&mut ba, mr2, cur2)?;
    ba.set_region_results(mr2, &[s_res])?;
    let mut after = ba.finish();
    after.entry = Some(mf2);
    let _ = cf2;

    let mut value_map = vec![(cp[0], cur2)];
    for (&cv, &sv) in c_vals.iter().zip(s_vals.iter()) {
        value_map.push((cv, sv));
    }
    let mut region_map = vec![(cr, mr2)];
    for (&crg, &srg) in c_regs.iter().zip(s_regs.iter()) {
        region_map.push((crg, srg));
    }

    let site = InlineSiteCert {
        caller_func: mf,
        callee_func: cf,
        call_node: call_nid,
        caller_region: mr,
        caller_cryptosafe: false,
        callee_cryptosafe: false,
        caller_fuel: None,
        callee_fuel: None,
        callee_noinline: false,
        arg_values: vec![cur],
        return_values: vec![s_res],
        spliced_nodes: s_nodes,
        value_map,
        region_map,
        preserved_failure_atoms: vec![atom_a],
    };
    let cert = build_inline_cert(&before, &after, vec![site.clone()], &interner)?;
    verify_inline_cert(&before, &after, &cert, &interner)?;

    // FailureAtomDropped: claim atom_b is preserved when after's return type only has atom_a.
    let mut s_drop = site.clone();
    s_drop.preserved_failure_atoms.push(atom_b);
    let c_drop = build_inline_cert(&before, &after, vec![s_drop], &interner)?;
    assert!(matches!(
        verify_inline_cert(&before, &after, &c_drop, &interner),
        Err(InlineCheckError::FailureAtomDropped { .. })
    ));

    // ArgWiringMismatch: map callee param to wrong value.
    let mut s_arg = site.clone();
    s_arg.arg_values[0] = mp[0];
    let c_arg = build_inline_cert(&before, &after, vec![s_arg], &interner)?;
    assert!(matches!(
        verify_inline_cert(&before, &after, &c_arg, &interner),
        Err(InlineCheckError::ArgWiringMismatch { .. })
    ));

    // StructuralBodyMismatch on spliced node output mismatch.
    let mut s_out = site;
    s_out.value_map[1].1 = mp2[0];
    let c_out = build_inline_cert(&before, &after, vec![s_out], &interner)?;
    assert!(matches!(
        verify_inline_cert(&before, &after, &c_out, &interner),
        Err(InlineCheckError::StructuralBodyMismatch { .. })
    ));
    Ok(())
}
