//! Targeted coverage tests (Part E) closing the final region/line gaps across
//! `hoist_set.rs`, `hoist_map.rs`, `hoist_map_match.rs`, `hoist_map_pipe.rs`,
//! and `map_key_injective.rs`.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_zir::builder::ModuleBuilder;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, NodeId, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
    validate_module,
};

use super::hoist_map::{collect_map_get_reads, try_hoist_map_producer};
use super::hoist_map_match::match_coll_builder_producer;
use super::hoist_set::try_hoist_set_producer;
use super::map_key_injective::{
    KeyInjectivityProof, collect_direct_uses_in_region, mid_escapes_region,
    prove_theta_keys_injective, value_available_before,
};
use super::tests::{TestRes, c_int, f_arr, f_bool, f_int, pspec, sp};

fn f_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_set() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}
fn regs_and_uses(m: &ZirModule, root: RegionId) -> (Vec<RegionId>, FastHashMap<ValueId, u32>) {
    let regs = super::clone::collect_subtree_regions(m, root);
    let mut uses: FastHashMap<ValueId, u32> = FastHashMap::default();
    for &r in &regs {
        if let Some(reg) = m.regions.get(r) {
            for &nid in &reg.nodes {
                for &v in m.node_inputs(nid).unwrap_or(&[]) {
                    *uses.entry(v).or_insert(0) += 1;
                }
            }
            for &v in &reg.results {
                *uses.entry(v).or_insert(0) += 1;
            }
        }
    }
    (regs, uses)
}

fn emit_map_prod(
    b: &mut ModuleBuilder,
    body: RegionId,
    n: ValueId,
) -> Result<(NodeId, ValueId), Box<dyn std::error::Error>> {
    let c0 = c_int(b, body, 0)?;
    let (_, em) = b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(2, f_int()), pspec(3, f_int()), pspec(4, f_map())],
    )?;
    let c1 = c_int(b, tb, 1)?;
    let (_, m1) = b.emit_prim(tb, PrimOp::MapSet, &[tp[2], tp[0], tp[0]], f_map(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, tp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, tp[1], m1])?;
    let (tn, to) = b.emit_theta(body, tb, &[c0, n, em], &[f_int(), f_int(), f_map()], sp())?;
    Ok((tn, to[2]))
}

#[test]
fn cov_e_hoist_set_and_hoist_map_negative_matrix() -> TestRes {
    let mut interner = Interner::new();
    let nf = interner.intern("notFound");
    let em = interner.intern("empty");
    let other = interner.intern("other");
    let mut b = ModuleBuilder::new();
    let (_, body, ps) = b.begin_function(SymId(300), &[pspec(1, f_int())], false, sp())?;
    let c0 = c_int(&mut b, body, 0)?;

    // 1. Set escaping, multi-use Set, escaping SeqOrderedValues, ElseHandle non-ParFold & wrong-arm
    let mk_set = |b: &mut ModuleBuilder| -> Result<(NodeId, ValueId), Box<dyn std::error::Error>> {
        let (_, es) = b.emit_prim(body, PrimOp::SetMake, &[], f_set(), sp())?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[pspec(2, f_int()), pspec(3, f_int()), pspec(4, f_set())],
        )?;
        let c1 = c_int(b, tb, 1)?;
        let (_, s1) = b.emit_prim(tb, PrimOp::SetInsert, &[tp[2], tp[0]], f_set(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, tp[1]], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, tp[1], s1])?;
        let (tn, to) = b.emit_theta(
            body,
            tb,
            &[c0, ps[0], es],
            &[f_int(), f_int(), f_set()],
            sp(),
        )?;
        Ok((tn, to[2]))
    };
    let (s_esc_n, s_esc_v) = mk_set(&mut b)?;
    let (s_mul_n, s_mul_v) = mk_set(&mut b)?;
    let _ = b.emit_prim(body, PrimOp::SetLen, &[s_mul_v], f_int(), sp())?;
    let _ = b.emit_prim(body, PrimOp::SetLen, &[s_mul_v], f_int(), sp())?;
    let (s_proj_esc_n, s_proj_esc_v) = mk_set(&mut b)?;
    let (_, arr_esc) = b.emit_prim(
        body,
        PrimOp::SeqOrderedValues,
        &[s_proj_esc_v],
        f_arr(),
        sp(),
    )?;

    let (s_ebad_n, s_ebad_v) = mk_set(&mut b)?;
    let (_, arr_ebad) = b.emit_prim(body, PrimOp::SeqOrderedValues, &[s_ebad_v], f_arr(), sp())?;
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[pspec(10, f_arr())])?;
    let (_, al) = b.emit_prim(eb, PrimOp::ArrayLen, &[ebp[0]], f_int(), sp())?;
    b.set_region_results(eb, &[al])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[pspec(11, EdgeFact::unknown()), pspec(12, f_arr())],
    )?;
    let z0 = c_int(&mut b, eh, 0)?;
    b.set_region_results(eh, &[z0])?;
    let _ = b.emit_else_handle(
        body,
        eb,
        &[ElseArm {
            atom: em,
            handler: eh,
        }],
        None,
        &[arr_ebad],
        &[f_int()],
        sp(),
    )?;

    let (s_earm_n, s_earm_v) = mk_set(&mut b)?;
    let (_, arr_earm) = b.emit_prim(body, PrimOp::SeqOrderedValues, &[s_earm_v], f_arr(), sp())?;
    let (eb2, ebp2) = b.create_region(RegionKind::ElseBody, &[pspec(13, f_arr())])?;
    let (_, al2) = b.emit_prim(eb2, PrimOp::ArrayLen, &[ebp2[0]], f_int(), sp())?;
    b.set_region_results(eb2, &[al2])?;
    let (eh2, _) = b.create_region(
        RegionKind::ElseHandler,
        &[pspec(14, EdgeFact::unknown()), pspec(15, f_arr())],
    )?;
    let z1 = c_int(&mut b, eh2, 0)?;
    b.set_region_results(eh2, &[z1])?;
    let _ = b.emit_else_handle(
        body,
        eb2,
        &[ElseArm {
            atom: other,
            handler: eh2,
        }],
        None,
        &[arr_earm],
        &[f_int()],
        sp(),
    )?;

    // 2. Map with 3 uses + ElseHandle(MapGet) with 2 arms, extra node in body, and late query
    let (m3_n, m3_v) = emit_map_prod(&mut b, body, ps[0])?;
    let _ = b.emit_prim(body, PrimOp::MapLen, &[m3_v], f_int(), sp())?;
    let _ = b.emit_prim(body, PrimOp::MapLen, &[m3_v], f_int(), sp())?;
    let _ = b.emit_prim(body, PrimOp::MapLen, &[m3_v], f_int(), sp())?;

    let (me2_n, me2_v) = emit_map_prod(&mut b, body, ps[0])?;
    let (eb3, ebp3) = b.create_region(
        RegionKind::ElseBody,
        &[pspec(20, f_map()), pspec(21, f_int())],
    )?;
    let (_, mg3) = b.emit_prim(eb3, PrimOp::MapGet, &[ebp3[0], ebp3[1]], f_int(), sp())?;
    b.set_region_results(eb3, &[mg3])?;
    let (eh3a, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            pspec(22, EdgeFact::unknown()),
            pspec(23, f_map()),
            pspec(24, f_int()),
        ],
    )?;
    let za = c_int(&mut b, eh3a, 0)?;
    b.set_region_results(eh3a, &[za])?;
    let (eh3b, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            pspec(25, EdgeFact::unknown()),
            pspec(26, f_map()),
            pspec(27, f_int()),
        ],
    )?;
    let zb = c_int(&mut b, eh3b, 1)?;
    b.set_region_results(eh3b, &[zb])?;
    let _ = b.emit_else_handle(
        body,
        eb3,
        &[
            ElseArm {
                atom: nf,
                handler: eh3a,
            },
            ElseArm {
                atom: other,
                handler: eh3b,
            },
        ],
        None,
        &[me2_v, ps[0]],
        &[f_int()],
        sp(),
    )?;

    let (mel_n, mel_v) = emit_map_prod(&mut b, body, ps[0])?;
    let (_, q_late) = b.emit_prim(body, PrimOp::Add, &[ps[0], c0], f_int(), sp())?;
    let (eb4, ebp4) = b.create_region(
        RegionKind::ElseBody,
        &[pspec(30, f_map()), pspec(31, f_int())],
    )?;
    let (_, _extra) = b.emit_prim(eb4, PrimOp::Add, &[ebp4[1], ebp4[1]], f_int(), sp())?;
    let (_, mg4) = b.emit_prim(eb4, PrimOp::MapGet, &[ebp4[0], ebp4[1]], f_int(), sp())?;
    b.set_region_results(eb4, &[mg4])?;
    let (eh4, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            pspec(32, EdgeFact::unknown()),
            pspec(33, f_map()),
            pspec(34, f_int()),
        ],
    )?;
    let z4 = c_int(&mut b, eh4, 0)?;
    b.set_region_results(eh4, &[z4])?;
    let _ = b.emit_else_handle(
        body,
        eb4,
        &[ElseArm {
            atom: nf,
            handler: eh4,
        }],
        None,
        &[mel_v, q_late],
        &[f_int()],
        sp(),
    )?;

    b.set_region_results(body, &[s_esc_v, arr_esc])?;
    let mut m = b.finish();
    validate_module(&m)?;
    let (regs, uses) = regs_and_uses(&m, body);
    let pure = vec![true; m.funcs.len()];
    let syms = (Some(nf), Some(em));
    for sn in [s_esc_n, s_mul_n, s_proj_esc_n, s_ebad_n, s_earm_n] {
        assert!(
            try_hoist_set_producer(&mut m, body, &regs, &uses, (body, sn), &pure, Some(em))
                .is_none()
        );
    }
    for mn in [m3_n, me2_n, mel_n] {
        assert!(
            try_hoist_map_producer(&mut m, body, &regs, &uses, body, mn, &pure, syms).is_none()
        );
    }
    // collect_map_get_reads skips ElseHandle whose body is ArrayLen (not MapGet) -> hits line 396
    let empty_set: FastHashSet<ValueId> = FastHashSet::default();
    assert!(collect_map_get_reads(&m, body, &empty_set, &empty_set).is_empty());
    Ok(())
}

#[test]
fn cov_e_map_key_injective_overflow_depth_and_match_guards() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, body, ps) = b.begin_function(SymId(310), &[pspec(1, f_int())], false, sp())?;
    let (c0_n, c0) = b.emit_const(body, ConstVal::Int(0.into()), f_int(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(2, f_int()), pspec(3, f_int())],
    )?;
    let c1 = c_int(&mut b, tb, 1)?;
    let c2 = c_int(&mut b, tb, 2)?;
    let cmax = c_int(&mut b, tb, i64::MAX)?;
    let cneg = c_int(&mut b, tb, -1)?;
    // Overflow Add/Sub/Mul
    let (_, ov_add) = b.emit_prim(tb, PrimOp::Add, &[cmax, c1], f_int(), sp())?;
    let (_, ov_sub) = b.emit_prim(tb, PrimOp::Sub, &[cmax, cneg], f_int(), sp())?;
    let (_, ov_mul1) = b.emit_prim(tb, PrimOp::Mul, &[cmax, c2], f_int(), sp())?;
    let (_, ov_mul2) = b.emit_prim(tb, PrimOp::Mul, &[tp[0], cmax], f_int(), sp())?;
    let (_, ov_mul3) = b.emit_prim(tb, PrimOp::Mul, &[ov_mul2, c2], f_int(), sp())?;
    let (_, sub_rev) = b.emit_prim(tb, PrimOp::Sub, &[c1, tp[0]], f_int(), sp())?;
    // 3-way Gamma for extract_const_stride line 160
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g0, &[c1])?;
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g1, &[c2])?;
    let (g2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g2, &[c1])?;
    let (_, ni_3way) = b.emit_gamma(tb, tp[0], &[], &[g0, g1, g2], &[f_int()], sp())?;
    let (_, cond) = b.emit_prim(tb, PrimOp::Lt, &[tp[0], tp[1]], f_bool(), sp())?;
    // First slot steps by sub_rev (Sub(1, iv) -> None), second slot steps by 3-way gamma (-> None)
    b.set_region_results(tb, &[cond, sub_rev, ni_3way[0]])?;
    let _ = b.emit_theta(body, tb, &[c0, ps[0]], &[f_int(), f_int()], sp())?;
    // Nested region returning ps[0] in results (mid_escapes_region line 305)
    let (sub, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(sub, &[ps[0]])?;
    let (sub2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(sub2, &[c0])?;
    let (_, ok) = b.emit_prim(body, PrimOp::Lt, &[c0, ps[0]], f_bool(), sp())?;
    let (_, go) = b.emit_gamma(body, ok, &[], &[sub, sub2], &[f_int()], sp())?;
    b.set_region_results(body, &[go[0]])?;
    let m = b.finish();

    // Invalid IDs
    assert_eq!(
        prove_theta_keys_injective(&m, RegionId(9999), &[c0], 1),
        KeyInjectivityProof::NotProven
    );
    assert!(collect_direct_uses_in_region(&m, RegionId(9999), c0).is_none());
    assert!(value_available_before(&m, RegionId(9999), c0, c0_n));
    assert!(!value_available_before(&m, body, ValueId(9999), c0_n));
    assert!(mid_escapes_region(&m, &[body, tb, sub, sub2], body, ps[0]));
    // Overflow & non-injective stride checks
    for k in [ov_add, ov_sub, ov_mul1, ov_mul3] {
        assert_eq!(
            prove_theta_keys_injective(&m, tb, &[k], 1),
            KeyInjectivityProof::NotProven
        );
    }
    // match_coll_builder_producer on Const node -> None
    let (_, uses) = regs_and_uses(&m, body);
    assert!(match_coll_builder_producer(&m, &uses, body, c0_n, &[true], false).is_none());
    Ok(())
}
