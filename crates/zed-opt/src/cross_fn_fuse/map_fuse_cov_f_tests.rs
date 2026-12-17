//! Targeted coverage tests (Part E) closing the final region/line gaps across
//! `hoist_set.rs`, `hoist_map.rs`, `hoist_map_match.rs`, `hoist_map_pipe.rs`,
//! and `map_key_injective.rs`.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_zir::builder::ModuleBuilder;
use zed_zir::{
    EdgeFact, ElseArm, NodeId, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
    validate_module,
};

use super::hoist_map::try_hoist_map_producer;
use super::hoist_map_match::match_coll_builder_producer;
use super::hoist_set::try_hoist_set_producer;
use super::tests::{TestRes, c_int, call1, f_arr, f_bool, f_int, pspec, sp};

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
fn cov_e_m2c_pipeline_rejection_matrix() -> TestRes {
    let mut interner = Interner::new();
    let nf = interner.intern("notFound");
    let em = interner.intern("empty");
    let mut b = ModuleBuilder::new();
    let (impure_f, ib, ips) = b.begin_function(SymId(319), &[pspec(1, f_int())], false, sp())?;
    b.set_region_results(ib, &[ips[0]])?;
    let (_, body, ps) = b.begin_function(SymId(320), &[pspec(1, f_int())], false, sp())?;
    let c0 = c_int(&mut b, body, 0)?;
    let c1 = c_int(&mut b, body, 1)?;
    let (_, m2_init) = b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?;

    // Helper building M2c consumer with configurable fault mode:
    // 0: consumers = (MapKeys, MapLen) [line 81]
    // 1: keys escapes [line 101]
    // 2: br_z has non-const Add [line 116]
    // 3: cons_theta starts at 1 instead of 0 [line 140]
    // 4: cons_theta mutates invariant slot [line 163]
    // 5: out_next is RegionParam [line 185]
    // 6: out_next is MapRemove (not MapSet) [line 188]
    // 7: MapSet uses wrong key (tp[0] instead of k) [line 192]
    // 8: val_expr uses Call (impure/unsupported in collect_pure_value_slice) [line 239]
    let mut bad_prods = Vec::new();
    let mut esc_val = c0;
    for mode in 0u8..=12 {
        let (pn, m1) = emit_map_prod(&mut b, body, ps[0])?;
        bad_prods.push(pn);
        let (_, ks) = b.emit_prim(body, PrimOp::MapKeys, &[m1], f_arr(), sp())?;
        if mode == 0 {
            let _ = b.emit_prim(body, PrimOp::MapLen, &[m1], f_int(), sp())?;
            continue;
        }
        if mode == 1 {
            esc_val = ks;
        }
        let (_, len) = b.emit_prim(body, PrimOp::ArrayLen, &[ks], f_int(), sp())?;
        let (_, cmp) = b.emit_prim(body, PrimOp::Lt, &[c0, len], f_bool(), sp())?;
        let (bz, pz) = b.create_region(
            RegionKind::GammaBranch,
            &[
                pspec(10, f_arr()),
                pspec(11, f_map()),
                pspec(12, f_map()),
                pspec(13, f_int()),
            ],
        )?;
        if mode == 2 {
            let _ = b.emit_prim(bz, PrimOp::Add, &[pz[3], pz[3]], f_int(), sp())?;
        }
        b.set_region_results(bz, &[pz[2]])?;
        let (br, pr) = b.create_region(
            RegionKind::GammaBranch,
            &[
                pspec(14, f_arr()),
                pspec(15, f_map()),
                pspec(16, f_map()),
                pspec(17, f_int()),
            ],
        )?;
        let start = if mode == 3 {
            c_int(&mut b, br, 1)?
        } else {
            c_int(&mut b, br, 0)?
        };
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[
                pspec(20, f_int()),
                pspec(21, f_arr()),
                pspec(22, f_map()),
                pspec(23, f_map()),
                pspec(24, f_int()),
            ],
        )?;
        let (_, k) = if mode == 10 {
            (NodeId(0), tp[0])
        } else {
            b.emit_prim(tb, PrimOp::ArrayGet, &[tp[1], tp[0]], f_int(), sp())?
        };
        let (_, v) = b.emit_prim(tb, PrimOp::MapGet, &[tp[2], k], f_int(), sp())?;
        let c1t = c_int(&mut b, tb, 1)?;
        let inv_next = if mode == 4 {
            b.emit_prim(tb, PrimOp::Add, &[tp[4], c1t], f_int(), sp())?
                .1
        } else {
            tp[4]
        };
        let m2_next = match mode {
            5 => tp[3],
            6 => {
                b.emit_prim(tb, PrimOp::MapRemove, &[tp[3], k], f_map(), sp())?
                    .1
            }
            7 => {
                b.emit_prim(tb, PrimOp::MapSet, &[tp[3], tp[0], v], f_map(), sp())?
                    .1
            }
            8 | 9 => {
                let cv = call1(&mut b, tb, impure_f, v, f_int())?;
                b.emit_prim(tb, PrimOp::MapSet, &[tp[3], k, cv], f_map(), sp())?
                    .1
            }
            12 => {
                b.emit_prim(tb, PrimOp::MapSet, &[tp[3], k, tp[0]], f_map(), sp())?
                    .1
            }
            _ => {
                b.emit_prim(tb, PrimOp::MapSet, &[tp[3], k, v], f_map(), sp())?
                    .1
            }
        };
        let (_, nj) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1t], f_int(), sp())?;
        let (_, klen) = b.emit_prim(tb, PrimOp::ArrayLen, &[tp[1]], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[nj, klen], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, nj, tp[1], tp[2], m2_next, inv_next])?;
        let (_, touts) = b.emit_theta(
            br,
            tb,
            &[start, pr[0], pr[1], pr[2], pr[3]],
            &[f_int(), f_arr(), f_map(), f_map(), f_int()],
            sp(),
        )?;
        b.set_region_results(br, &[touts[3]])?;
        if mode == 11 {
            let (b3, p3) = b.create_region(
                RegionKind::GammaBranch,
                &[
                    pspec(18, f_arr()),
                    pspec(19, f_map()),
                    pspec(25, f_map()),
                    pspec(26, f_int()),
                ],
            )?;
            b.set_region_results(b3, &[p3[2]])?;
            let _ = b.emit_gamma(
                body,
                cmp,
                &[ks, m1, m2_init, c1],
                &[bz, br, b3],
                &[f_map()],
                sp(),
            )?;
        } else {
            let _ = b.emit_gamma(
                body,
                cmp,
                &[ks, m1, m2_init, c1],
                &[bz, br],
                &[f_map()],
                sp(),
            )?;
        }
    }

    b.set_region_results(body, &[esc_val])?;
    let mut m = b.finish();
    validate_module(&m)?;
    let (regs, uses) = regs_and_uses(&m, body);
    let mut pure = vec![true; m.funcs.len()];
    pure[impure_f.0 as usize] = false;
    let syms = (Some(nf), Some(em));
    for pn in bad_prods {
        assert!(
            try_hoist_map_producer(&mut m, body, &regs, &uses, body, pn, &pure, syms).is_none()
        );
    }
    Ok(())
}

#[test]
fn cov_e_producer_match_and_set_else_extra_guards() -> TestRes {
    let mut interner = Interner::new();
    let em = interner.intern("empty");
    let mut b = ModuleBuilder::new();
    let (_, body, ps) = b.begin_function(SymId(330), &[pspec(1, f_int())], false, sp())?;
    let c0 = c_int(&mut b, body, 0)?;
    let (_, empty_m) = b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?;
    let (_, ok) = b.emit_prim(body, PrimOp::Lt, &[c0, ps[0]], f_bool(), sp())?;

    // 1. 3-way Gamma producer -> hoist_map_match line 57
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g0, &[empty_m])?;
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g1, &[empty_m])?;
    let (g2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g2, &[empty_m])?;
    let (gam3, _) = b.emit_gamma(body, ps[0], &[], &[g0, g1, g2], &[f_map()], sp())?;

    // 2. Theta with 2 outputs (Int + Map) where Map body has unsupported MapUnion (line 204, 290)
    let (tb1, tp1) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(2, f_int()), pspec(3, f_map())],
    )?;
    let c1 = c_int(&mut b, tb1, 1)?;
    let (_, ni1) = b.emit_prim(tb1, PrimOp::Add, &[tp1[0], c1], f_int(), sp())?;
    let (_, mu1) = b.emit_prim(tb1, PrimOp::Add, &[tp1[1], tp1[1]], f_map(), sp())?;
    let (_, co1) = b.emit_prim(tb1, PrimOp::Lt, &[ni1, tp1[0]], f_bool(), sp())?;
    b.set_region_results(tb1, &[co1, ni1, mu1])?;
    let (_, em_0) = b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?;
    let (th_bad_op, o_bad_op) = b.emit_theta(body, tb1, &[c0, em_0], &[f_int(), f_map()], sp())?;

    // 3. Theta with 10 chained MapSets (> depth 8 -> line 255)
    let (tb2, tp2) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(4, f_int()), pspec(5, f_map())],
    )?;
    let c1b = c_int(&mut b, tb2, 1)?;
    let mut cur = tp2[1];
    for _ in 0..20 {
        cur = b
            .emit_prim(tb2, PrimOp::MapSet, &[cur, tp2[0], tp2[0]], f_map(), sp())?
            .1;
    }
    let (_, ni2) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], c1b], f_int(), sp())?;
    let (_, co2) = b.emit_prim(tb2, PrimOp::Lt, &[ni2, tp2[0]], f_bool(), sp())?;
    b.set_region_results(tb2, &[co2, ni2, cur])?;
    let (_, em_1) = b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?;
    let (th_deep, o_deep) = b.emit_theta(body, tb2, &[c0, em_1], &[f_int(), f_map()], sp())?;

    // 4. Theta with 0 inserts (returns param directly -> line 241/237)
    let (tb3, tp3) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(6, f_int()), pspec(7, f_map())],
    )?;
    let c1c = c_int(&mut b, tb3, 1)?;
    let (_, ni3) = b.emit_prim(tb3, PrimOp::Add, &[tp3[0], c1c], f_int(), sp())?;
    let (_, co3) = b.emit_prim(tb3, PrimOp::Lt, &[ni3, tp3[0]], f_bool(), sp())?;
    b.set_region_results(tb3, &[co3, ni3, tp3[1]])?;
    let (_, em_2) = b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?;
    let (th_zero, o_zero) = b.emit_theta(body, tb3, &[c0, em_2], &[f_int(), f_map()], sp())?;

    // 5. Theta with double-used cur_coll (non-linear -> line 264) & 3-way inner Gamma (line 310)
    let (tb4, tp4) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(8, f_int()), pspec(9, f_map())],
    )?;
    let c1d = c_int(&mut b, tb4, 1)?;
    let (_, ms4) = b.emit_prim(
        tb4,
        PrimOp::MapSet,
        &[tp4[1], tp4[0], tp4[0]],
        f_map(),
        sp(),
    )?;
    let _ = b.emit_prim(tb4, PrimOp::MapLen, &[ms4], f_int(), sp())?;
    let (_, ni4) = b.emit_prim(tb4, PrimOp::Add, &[tp4[0], c1d], f_int(), sp())?;
    let (_, co4) = b.emit_prim(tb4, PrimOp::Lt, &[ni4, tp4[0]], f_bool(), sp())?;
    b.set_region_results(tb4, &[co4, ni4, ms4])?;
    let (_, em_3) = b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?;
    let (th_nonlin, o_nonlin) = b.emit_theta(body, tb4, &[c0, em_3], &[f_int(), f_map()], sp())?;

    // 6. Set with ElseHandle returning RegionParam (line 298) & 2 arms (line 287)
    let (_, es) = b.emit_prim(body, PrimOp::SetMake, &[], f_set(), sp())?;
    let (tbs, tps) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(10, f_int()), pspec(11, f_int()), pspec(12, f_set())],
    )?;
    let c1s = c_int(&mut b, tbs, 1)?;
    let (_, s1) = b.emit_prim(tbs, PrimOp::SetInsert, &[tps[2], tps[0]], f_set(), sp())?;
    let (_, nis) = b.emit_prim(tbs, PrimOp::Add, &[tps[0], c1s], f_int(), sp())?;
    let (_, cs) = b.emit_prim(tbs, PrimOp::Lt, &[nis, tps[1]], f_bool(), sp())?;
    b.set_region_results(tbs, &[cs, nis, tps[1], s1])?;
    let (s_rp_n, s_rp_o) = b.emit_theta(
        body,
        tbs,
        &[c0, ps[0], es],
        &[f_int(), f_int(), f_set()],
        sp(),
    )?;
    let (_, arr_rp) = b.emit_prim(body, PrimOp::SeqOrderedValues, &[s_rp_o[2]], f_arr(), sp())?;
    let (eb_rp, ebp_rp) = b.create_region(RegionKind::ElseBody, &[pspec(13, f_arr())])?;
    b.set_region_results(eb_rp, &[ebp_rp[0]])?;
    let (eh_rp, _) = b.create_region(
        RegionKind::ElseHandler,
        &[pspec(14, EdgeFact::unknown()), pspec(15, f_arr())],
    )?;
    b.set_region_results(eh_rp, &[arr_rp])?;
    let _ = b.emit_else_handle(
        body,
        eb_rp,
        &[ElseArm {
            atom: em,
            handler: eh_rp,
        }],
        None,
        &[arr_rp],
        &[f_arr()],
        sp(),
    )?;

    // 7. Guarded 2-output Gamma (Int + Map with mismatched br_run result) -> hoist_map_match lines 137/141/144/156/178
    let (tb7, tp7) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(30, f_int()), pspec(31, f_map())],
    )?;
    let c17 = c_int(&mut b, tb7, 1)?;
    let (_, ms7) = b.emit_prim(
        tb7,
        PrimOp::MapSet,
        &[tp7[1], tp7[0], tp7[0]],
        f_map(),
        sp(),
    )?;
    let (_, ni7) = b.emit_prim(tb7, PrimOp::Add, &[tp7[0], c17], f_int(), sp())?;
    let (_, co7) = b.emit_prim(tb7, PrimOp::Lt, &[ni7, tp7[0]], f_bool(), sp())?;
    b.set_region_results(tb7, &[co7, ni7, ms7])?;
    let (bz7, pz7) = b.create_region(
        RegionKind::GammaBranch,
        &[pspec(32, f_int()), pspec(33, f_map())],
    )?;
    b.set_region_results(bz7, &[pz7[0], pz7[1]])?;
    let (br7, pr7) = b.create_region(
        RegionKind::GammaBranch,
        &[pspec(34, f_int()), pspec(35, f_map())],
    )?;
    let c07 = c_int(&mut b, br7, 0)?;
    let (_, to7) = b.emit_theta(br7, tb7, &[c07, pr7[1]], &[f_int(), f_map()], sp())?;
    b.set_region_results(br7, &[to7[0], pr7[1]])?;
    let (_, em_g7) = b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?;
    let (gam7, o_gam7) = b.emit_gamma(
        body,
        ok,
        &[ps[0], em_g7],
        &[bz7, br7],
        &[f_int(), f_map()],
        sp(),
    )?;
    for mv in [o_bad_op[1], o_deep[1], o_zero[1], o_nonlin[1], o_gam7[1]] {
        let _ = b.emit_prim(body, PrimOp::MapLen, &[mv], f_int(), sp())?;
    }
    let _ = b.emit_prim(body, PrimOp::Add, &[o_gam7[0], c0], f_int(), sp())?;
    b.set_region_results(body, &[c0])?;
    let mut m = b.finish();
    let (regs, uses) = regs_and_uses(&m, body);
    let pure = vec![true; m.funcs.len()];
    for n in [gam3, th_bad_op, th_deep, th_zero, th_nonlin, gam7] {
        assert!(match_coll_builder_producer(&m, &uses, body, n, &pure, false).is_none());
    }
    assert!(
        try_hoist_set_producer(&mut m, body, &regs, &uses, (body, s_rp_n), &pure, Some(em))
            .is_none()
    );
    Ok(())
}
