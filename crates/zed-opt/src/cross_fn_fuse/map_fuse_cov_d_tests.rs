//! Targeted coverage tests (Part D) exercising negative guard paths, captured
//! `Gamma` builders, `collect_map_get_reads` on `ElseHandle`, `clone_flat_node`
//! rejection, `map_key_injective` depth/overflow/mismatch/escape paths, and
//! `hoist_map_pipe` / `hoist_set` / `hoist_map_match` rejection matrices.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_zir::builder::ModuleBuilder;
use zed_zir::{
    EdgeFact, ElseArm, NodeId, PrimOp, RegionId, RegionKind, ValueId, ZirType, validate_module,
};

use super::hoist_map::{clone_flat_node, collect_map_get_reads, try_hoist_map_producer};
use super::hoist_map_match::match_coll_builder_producer;
use super::hoist_set::try_hoist_set_producer;
use super::map_key_injective::{
    KeyInjectivityProof, mid_escapes_region, prove_theta_keys_injective,
};
use super::tests::{TestRes, c_int, f_arr, f_bool, f_int, pspec, sp};
use super::{CrossFnFuseConfig, fuse_cross_function_collections};

fn regs_and_uses(
    m: &zed_zir::ZirModule,
    root: RegionId,
) -> (Vec<RegionId>, FastHashMap<ValueId, u32>) {
    let regs = super::clone::collect_subtree_regions(m, root);
    let mut uses: FastHashMap<ValueId, u32> = FastHashMap::default();
    for &r in &regs {
        if let Some(reg) = m.regions.get(r) {
            for &nid in &reg.nodes {
                if let Some(ins) = m.node_inputs(nid) {
                    for &v in ins {
                        *uses.entry(v).or_insert(0) += 1;
                    }
                }
            }
            for &v in &reg.results {
                *uses.entry(v).or_insert(0) += 1;
            }
        }
    }
    (regs, uses)
}

fn f_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_set() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}

/// Builds a standalone guarded Map producer node inside `body`, returning `(gamma_nid, map_val)`.
fn emit_inline_map_prod(
    b: &mut ModuleBuilder,
    body: RegionId,
    n_val: ValueId,
    captured_init: bool,
    non_injective: bool,
    captured_gamma_body: bool,
) -> Result<(NodeId, ValueId), Box<dyn std::error::Error>> {
    let c0 = c_int(b, body, 0)?;
    let (_, em) = b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(2, f_int()), pspec(3, f_int()), pspec(4, f_map())],
    )?;
    let c1 = c_int(b, tb, 1)?;
    let c4 = c_int(b, tb, 4)?;
    let key = if non_injective {
        b.emit_prim(tb, PrimOp::Mod, &[tp[0], c4], f_int(), sp())?.1
    } else {
        tp[0]
    };
    let m_next = if captured_gamma_body {
        let (_, eq) = b.emit_prim(tb, PrimOp::Eq, &[tp[0], c1], f_bool(), sp())?;
        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(g0, &[tp[2]])?;
        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, ms) = b.emit_prim(g1, PrimOp::MapSet, &[tp[2], key, tp[0]], f_map(), sp())?;
        b.set_region_results(g1, &[ms])?;
        b.emit_gamma(tb, eq, &[], &[g0, g1], &[f_map()], sp())?.1[0]
    } else {
        b.emit_prim(tb, PrimOp::MapSet, &[tp[2], key, tp[0]], f_map(), sp())?
            .1
    };
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, tp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, tp[1], m_next])?;
    let (_, ok) = b.emit_prim(body, PrimOp::Lt, &[c0, n_val], f_bool(), sp())?;
    let (gn, gouts) = if captured_init {
        let (bz, _) = b.create_region(RegionKind::GammaBranch, &[pspec(5, f_int())])?;
        b.set_region_results(bz, &[em])?;
        let (br, pr) = b.create_region(RegionKind::GammaBranch, &[pspec(6, f_int())])?;
        let c0r = c_int(b, br, 0)?;
        let (_, touts) = b.emit_theta(
            br,
            tb,
            &[c0r, pr[0], em],
            &[f_int(), f_int(), f_map()],
            sp(),
        )?;
        b.set_region_results(br, &[touts[2]])?;
        b.emit_gamma(body, ok, &[n_val], &[bz, br], &[f_map()], sp())?
    } else {
        let (bz, pz) = b.create_region(
            RegionKind::GammaBranch,
            &[pspec(5, f_int()), pspec(6, f_map())],
        )?;
        b.set_region_results(bz, &[pz[1]])?;
        let (br, pr) = b.create_region(
            RegionKind::GammaBranch,
            &[pspec(7, f_int()), pspec(8, f_map())],
        )?;
        let c0r = c_int(b, br, 0)?;
        let (_, touts) = b.emit_theta(
            br,
            tb,
            &[c0r, pr[0], pr[1]],
            &[f_int(), f_int(), f_map()],
            sp(),
        )?;
        b.set_region_results(br, &[touts[2]])?;
        b.emit_gamma(body, ok, &[n_val, em], &[bz, br], &[f_map()], sp())?
    };
    Ok((gn, gouts[0]))
}

#[test]
fn cov_hoist_map_and_set_negative_guards_and_else_reads() -> TestRes {
    let mut interner = Interner::new();
    let nf = interner.intern("notFound");
    let em = interner.intern("empty");
    let other = interner.intern("other");
    let mut b = ModuleBuilder::new();
    let (_, body, ps) = b.begin_function(SymId(200), &[pspec(1, f_int())], false, sp())?;

    // 1. Captured init_val + captured Gamma body -> exercises hoist_map_match lines 133, 153, 413
    let (gn1, mv1) = emit_inline_map_prod(&mut b, body, ps[0], true, false, true)?;
    // Consumer with query defined AFTER producer -> try_fuse_contains line 119
    let (_, q_late) = b.emit_prim(body, PrimOp::Add, &[ps[0], ps[0]], f_int(), sp())?;
    let (_, _has1) = b.emit_prim(body, PrimOp::MapContains, &[mv1, q_late], f_bool(), sp())?;

    // 2. Escaping map (returned in body.results) -> try_hoist_map_producer line 61
    let (gn2, mv2) = emit_inline_map_prod(&mut b, body, ps[0], false, false, false)?;

    // 3. Unsupported consumer (MapSet) -> line 101
    let (gn3, mv3) = emit_inline_map_prod(&mut b, body, ps[0], false, false, false)?;
    let (_, _ms3) = b.emit_prim(body, PrimOp::MapSet, &[mv3, ps[0], ps[0]], f_map(), sp())?;

    // 4. ElseHandle with wrong atom / non-MapGet body / late query -> try_fuse_else_map_get guards
    let (gn4, mv4) = emit_inline_map_prod(&mut b, body, ps[0], false, false, false)?;
    let (eb4, ebp4) = b.create_region(RegionKind::ElseBody, &[pspec(10, f_map())])?;
    let (_, l4) = b.emit_prim(eb4, PrimOp::MapLen, &[ebp4[0]], f_int(), sp())?;
    b.set_region_results(eb4, &[l4])?;
    let (eh4, _) = b.create_region(
        RegionKind::ElseHandler,
        &[pspec(11, EdgeFact::unknown()), pspec(12, f_map())],
    )?;
    let z4 = c_int(&mut b, eh4, 0)?;
    b.set_region_results(eh4, &[z4])?;
    let (_, _e4) = b.emit_else_handle(
        body,
        eb4,
        &[ElseArm {
            atom: other,
            handler: eh4,
        }],
        None,
        &[mv4],
        &[f_int()],
        sp(),
    )?;

    // 5. Bare MapGet with late query -> try_fuse_bare_map_get line 163
    let (gn5, mv5) = emit_inline_map_prod(&mut b, body, ps[0], false, false, false)?;
    let (_, q5) = b.emit_prim(body, PrimOp::Add, &[ps[0], ps[0]], f_int(), sp())?;
    let (_, _g5) = b.emit_prim(body, PrimOp::MapGet, &[mv5, q5], f_int(), sp())?;

    // 6. ElseHandle capturing mv6 directly -> hits collect_map_get_reads lines 385-397!
    let (eb6, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, mg6) = b.emit_prim(eb6, PrimOp::MapGet, &[mv2, ps[0]], f_int(), sp())?;
    b.set_region_results(eb6, &[mg6])?;
    let (eh6, _) = b.create_region(RegionKind::ElseHandler, &[pspec(13, EdgeFact::unknown())])?;
    let z6 = c_int(&mut b, eh6, 0)?;
    b.set_region_results(eh6, &[z6])?;
    let (_, e6) = b.emit_else_handle(
        body,
        eb6,
        &[ElseArm {
            atom: nf,
            handler: eh6,
        }],
        None,
        &[],
        &[f_int()],
        sp(),
    )?;

    // 7. Set producer with unsupported consumer (SetInsert) -> hoist_set line 70
    let c0 = c_int(&mut b, body, 0)?;
    let (_, es) = b.emit_prim(body, PrimOp::SetMake, &[], f_set(), sp())?;
    let (tbs, tps) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(20, f_int()), pspec(21, f_int()), pspec(22, f_set())],
    )?;
    let c1s = c_int(&mut b, tbs, 1)?;
    let (_, s1) = b.emit_prim(tbs, PrimOp::SetInsert, &[tps[2], tps[0]], f_set(), sp())?;
    let (_, nis) = b.emit_prim(tbs, PrimOp::Add, &[tps[0], c1s], f_int(), sp())?;
    let (_, cs) = b.emit_prim(tbs, PrimOp::Lt, &[nis, tps[1]], f_bool(), sp())?;
    b.set_region_results(tbs, &[cs, nis, tps[1], s1])?;
    let (tsn, tso) = b.emit_theta(
        body,
        tbs,
        &[c0, ps[0], es],
        &[f_int(), f_int(), f_set()],
        sp(),
    )?;
    let (_, _si) = b.emit_prim(body, PrimOp::SetInsert, &[tso[2], ps[0]], f_set(), sp())?;

    b.set_region_results(body, &[mv2])?;
    let mut m = b.finish();
    validate_module(&m)?;

    // Exercise collect_map_get_reads on ElseHandle (lines 385-397) + invalid region (line 380)
    let mids: FastHashSet<ValueId> = [mv2].into_iter().collect();
    let ks: FastHashSet<ValueId> = [ps[0]].into_iter().collect();
    assert_eq!(collect_map_get_reads(&m, body, &mids, &ks), vec![e6[0]]);
    assert!(collect_map_get_reads(&m, RegionId(9999), &mids, &ks).is_empty());

    // Exercise clone_flat_node rejecting Gamma (line 421)
    let mut vm: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    assert!(clone_flat_node(&mut m, gn1, body, &mut vm).is_none());

    let pure = vec![true; m.funcs.len()];
    let syms = (Some(nf), Some(em));
    let (regs, uses) = regs_and_uses(&m, body);
    // All negative sites must cleanly return None without panicking
    assert!(try_hoist_map_producer(&mut m, body, &regs, &uses, body, gn1, &pure, syms).is_none());
    assert!(try_hoist_map_producer(&mut m, body, &regs, &uses, body, gn2, &pure, syms).is_none());
    assert!(try_hoist_map_producer(&mut m, body, &regs, &uses, body, gn3, &pure, syms).is_none());
    assert!(try_hoist_map_producer(&mut m, body, &regs, &uses, body, gn4, &pure, syms).is_none());
    assert!(try_hoist_map_producer(&mut m, body, &regs, &uses, body, gn5, &pure, syms).is_none());
    assert!(
        try_hoist_set_producer(&mut m, body, &regs, &uses, (body, tsn), &pure, Some(em)).is_none()
    );
    // Extract on non-producer node -> None
    assert!(
        match_coll_builder_producer(
            &m,
            &FastHashMap::default(),
            body,
            NodeId(9999),
            &pure,
            false
        )
        .is_none()
    );
    Ok(())
}

#[test]
fn cov_map_key_injective_depth_mul_gamma_mismatch_and_nested_escape() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, body, ps) = b.begin_function(SymId(210), &[pspec(1, f_int())], false, sp())?;
    let c0 = c_int(&mut b, body, 0)?;

    // Theta with: Mul IV step (non-const stride), Gamma with mismatched strides,
    // deep Add chain (> 8 depth), and non-affine i * i
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(2, f_int()), pspec(3, f_int()), pspec(4, f_int())],
    )?;
    let c1 = c_int(&mut b, tb, 1)?;
    let c2 = c_int(&mut b, tb, 2)?;
    let (_, ni_mul) = b.emit_prim(tb, PrimOp::Mul, &[tp[0], c2], f_int(), sp())?;
    let (_, cond) = b.emit_prim(tb, PrimOp::Lt, &[tp[1], c2], f_bool(), sp())?;
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &[pspec(5, f_int())])?;
    let c1g = c_int(&mut b, g0, 1)?;
    let (_, s0) = b.emit_prim(g0, PrimOp::Add, &[gp0[0], c1g], f_int(), sp())?;
    b.set_region_results(g0, &[s0])?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &[pspec(6, f_int())])?;
    let c2g = c_int(&mut b, g1, 2)?;
    let (_, s1) = b.emit_prim(g1, PrimOp::Add, &[gp1[0], c2g], f_int(), sp())?;
    b.set_region_results(g1, &[s1])?;
    let (_, ni_gam) = b.emit_gamma(tb, cond, &[tp[1]], &[g0, g1], &[f_int()], sp())?;
    let (_, ni_ok) = b.emit_prim(tb, PrimOp::Add, &[tp[2], c1], f_int(), sp())?;
    // Non-affine i * i
    let (_, sq) = b.emit_prim(tb, PrimOp::Mul, &[tp[2], tp[2]], f_int(), sp())?;
    // Deep Add chain of depth 10 (> MAX_EXPR_DEPTH=8)
    let mut deep = tp[2];
    for _ in 0..10 {
        deep = b.emit_prim(tb, PrimOp::Add, &[deep, c1], f_int(), sp())?.1;
    }
    // Tuple with non-injective component -> common_tuple_affine_for_all returns None
    let (_, bad_tup) = b.emit_prim(
        tb,
        PrimOp::TupleMake,
        &[sq, deep],
        EdgeFact::unknown(),
        sp(),
    )?;
    // Also capture ps[0] inside g0 to exercise nested mid_escapes_region!
    b.set_region_results(tb, &[cond, ni_mul, ni_gam[0], ni_ok])?;
    let _ = b.emit_theta(body, tb, &[c0, c0, c0], &[f_int(), f_int(), f_int()], sp())?;
    // Sub-region using c0 (for mid_escapes_region line 312)
    let (sub, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _use_c0) = b.emit_prim(sub, PrimOp::Add, &[c0, c0], f_int(), sp())?;
    b.set_region_results(sub, &[_use_c0])?;
    let (sub2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(sub2, &[ps[0]])?;
    let (_, ok) = b.emit_prim(body, PrimOp::Lt, &[c0, ps[0]], f_bool(), sp())?;
    let (_, gout) = b.emit_gamma(body, ok, &[], &[sub, sub2], &[f_int()], sp())?;
    b.set_region_results(body, &[gout[0]])?;

    let m = b.finish();
    assert_eq!(
        prove_theta_keys_injective(&m, tb, &[sq], 1),
        KeyInjectivityProof::NotProven
    );
    assert_eq!(
        prove_theta_keys_injective(&m, tb, &[deep], 1),
        KeyInjectivityProof::NotProven
    );
    assert_eq!(
        prove_theta_keys_injective(&m, tb, &[bad_tup], 1),
        KeyInjectivityProof::NotProven
    );
    assert!(mid_escapes_region(
        &m,
        &[body, tb, g0, g1, sub, sub2],
        body,
        c0
    ));
    Ok(())
}

#[test]
fn cov_m2c_pipeline_rejection_matrix_and_captured_gamma() -> TestRes {
    let mut interner = Interner::new();
    let nf = interner.intern("notFound");
    let em = interner.intern("empty");
    let mut b = ModuleBuilder::new();
    let (_, body, ps) = b.begin_function(SymId(220), &[pspec(1, f_int())], false, sp())?;

    // 1. Non-injective producer into M2c -> hoist_map_pipe line 69
    let (gn_ni, m_ni) = emit_inline_map_prod(&mut b, body, ps[0], false, true, false)?;
    let (_, ks_ni) = b.emit_prim(body, PrimOp::MapKeys, &[m_ni], f_arr(), sp())?;
    let (_, _len_ni) = b.emit_prim(body, PrimOp::MapLen, &[m_ni], f_int(), sp())?;

    // 2. Captured Gamma producer into valid M2c -> hits hoist_map_pipe lines 403-416!
    let c0 = c_int(&mut b, body, 0)?;
    let (_, m2_init) = b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?;
    let (gn_cg, m_cg) = emit_inline_map_prod(&mut b, body, ps[0], false, false, true)?;
    let (_, ks_cg) = b.emit_prim(body, PrimOp::MapKeys, &[m_cg], f_arr(), sp())?;
    let (_, len_cg) = b.emit_prim(body, PrimOp::ArrayLen, &[ks_cg], f_int(), sp())?;
    let (_, cmp_cg) = b.emit_prim(body, PrimOp::Lt, &[c0, len_cg], f_bool(), sp())?;
    let (bz, pz) = b.create_region(
        RegionKind::GammaBranch,
        &[pspec(10, f_arr()), pspec(11, f_map()), pspec(12, f_map())],
    )?;
    b.set_region_results(bz, &[pz[2]])?;
    let (br, pr) = b.create_region(
        RegionKind::GammaBranch,
        &[pspec(13, f_arr()), pspec(14, f_map()), pspec(15, f_map())],
    )?;
    let c0r = c_int(&mut b, br, 0)?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            pspec(20, f_int()),
            pspec(21, f_arr()),
            pspec(22, f_map()),
            pspec(23, f_map()),
        ],
    )?;
    let (_, k) = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[1], tp[0]], f_int(), sp())?;
    let (_, v) = b.emit_prim(tb, PrimOp::MapGet, &[tp[2], k], f_int(), sp())?;
    let c1 = c_int(&mut b, tb, 1)?;
    let (_, v2) = b.emit_prim(tb, PrimOp::Add, &[v, c1], f_int(), sp())?;
    let (_, m2n) = b.emit_prim(tb, PrimOp::MapSet, &[tp[3], k, v2], f_map(), sp())?;
    let (_, nj) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, klen) = b.emit_prim(tb, PrimOp::ArrayLen, &[tp[1]], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[nj, klen], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, nj, tp[1], tp[2], m2n])?;
    let (_, touts) = b.emit_theta(
        br,
        tb,
        &[c0r, pr[0], pr[1], pr[2]],
        &[f_int(), f_arr(), f_map(), f_map()],
        sp(),
    )?;
    b.set_region_results(br, &[touts[3]])?;
    let (_, gouts) = b.emit_gamma(
        body,
        cmp_cg,
        &[ks_cg, m_cg, m2_init],
        &[bz, br],
        &[f_map()],
        sp(),
    )?;
    let (_, out_len) = b.emit_prim(body, PrimOp::MapLen, &[gouts[0]], f_int(), sp())?;
    let (_, out_sum) = b.emit_prim(body, PrimOp::Add, &[out_len, _len_ni], f_int(), sp())?;
    let _ = ks_ni;
    b.set_region_results(body, &[out_sum])?;

    let mut m = b.finish();
    validate_module(&m)?;
    let pure = vec![true; m.funcs.len()];
    let syms = (Some(nf), Some(em));
    let (regs, uses) = regs_and_uses(&m, body);
    assert!(try_hoist_map_producer(&mut m, body, &regs, &uses, body, gn_ni, &pure, syms).is_none());
    assert!(try_hoist_map_producer(&mut m, body, &regs, &uses, body, gn_cg, &pure, syms).is_some());
    let _ = (
        CrossFnFuseConfig::default(),
        fuse_cross_function_collections,
    );
    Ok(())
}
