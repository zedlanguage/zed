#![forbid(unsafe_code)]
//! Regression tests for canonical α-invariant tie-breaking on tied mutual-recursion
//! SCCs: distinguishing repeated vs distinct peer calls and multi-hop topologies
//! while preserving exact α-invariance under all `FuncId` permutations, binder
//! renamings, interner shifts, and independent-node reorderings.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, OriginDescriptor, ParamSpec, PrimOp, Purity, RegionId, RegionKind, ValueId,
    ValueKeyPath, ZirError, ZirModule, ZirType, alpha_hash_func, alpha_hash_module,
    alpha_hash_region, validate_module, value_fact_addr,
};

type TestRes = Result<(), Box<dyn Error>>;

struct BuiltCycle {
    module: ZirModule,
    fids: Vec<FuncId>,
    regions: Vec<RegionId>,
    first_sub_val: ValueId,
}

/// Builds a `k`-function cycle where logical node `i` returns
/// `Apply(target_a(i), x) - Apply(target_b(i), x)`, allocating `FuncId`s in
/// `perm` order and optionally emitting the second call node before the first.
fn build_cycle_module(
    interner: &mut Interner,
    perm: &[usize],
    callee_offsets: (usize, usize),
    reverse_pure_calls: bool,
    rename_prefix: &str,
) -> Result<BuiltCycle, ZirError> {
    let k = perm.len();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let one_int = std::slice::from_ref(&int_f);
    let mut b = ModuleBuilder::new();

    // Allocate functions in `perm` order so `FuncId(slot)` corresponds to logical `perm[slot]`.
    let mut logical_fid = vec![FuncId(0); k];
    let mut logical_rid = vec![RegionId(0); k];
    let mut logical_param = vec![ValueId(0); k];
    for &logical in perm {
        let fname = interner.intern(&format!("{rename_prefix}_{logical}"));
        let pname = interner.intern(&format!("p_{rename_prefix}_{logical}"));
        let (rid, ps) = b.create_region(
            RegionKind::Function,
            &[ParamSpec::named(pname, int_f.clone())],
        )?;
        let fid = b.add_function(fname, rid, true, sp)?;
        logical_fid[logical] = fid;
        logical_rid[logical] = rid;
        logical_param[logical] = ps[0];
    }
    b.set_entry(logical_fid[0]);

    let mut first_sub_val = ValueId(0);
    for i in 0..k {
        let rid = logical_rid[i];
        let x = logical_param[i];
        let lhs_target = ApplyTarget::Direct(logical_fid[(i + callee_offsets.0) % k]);
        let rhs_target = ApplyTarget::Direct(logical_fid[(i + callee_offsets.1) % k]);
        let (lhs_v, rhs_v) = if reverse_pure_calls {
            let (_, rv) = b.emit_apply(rid, rhs_target, &[x], one_int, sp)?;
            let (_, lv) = b.emit_apply(rid, lhs_target, &[x], one_int, sp)?;
            (lv[0], rv[0])
        } else {
            let (_, lv) = b.emit_apply(rid, lhs_target, &[x], one_int, sp)?;
            let (_, rv) = b.emit_apply(rid, rhs_target, &[x], one_int, sp)?;
            (lv[0], rv[0])
        };
        let (_, diff) = b.emit_prim(rid, PrimOp::Sub, &[lhs_v, rhs_v], int_f.clone(), sp)?;
        b.set_region_results(rid, &[diff])?;
        if i == 0 {
            first_sub_val = diff;
        }
    }

    let module = b.finish();
    validate_module(&module)?;
    Ok(BuiltCycle {
        module,
        fids: logical_fid,
        regions: logical_rid,
        first_sub_val,
    })
}

#[test]
fn scc_peer_aliasing_distinction_and_all_six_permutations() -> TestRes {
    let mut i_a = Interner::new();
    let mut i_b = Interner::new();
    let base_a = build_cycle_module(&mut i_a, &[0, 1, 2], (1, 1), false, "a")?;
    let base_b = build_cycle_module(&mut i_b, &[0, 1, 2], (1, 2), false, "b")?;

    let hash_a = alpha_hash_module(&base_a.module, &i_a)?;
    let hash_b = alpha_hash_module(&base_b.module, &i_b)?;
    assert_ne!(
        hash_a, hash_b,
        "SCC (next, next) and (next, prev) must NOT collide on alpha_hash_module"
    );
    assert_ne!(
        alpha_hash_func(&base_a.module, base_a.fids[0], &i_a)?,
        alpha_hash_func(&base_b.module, base_b.fids[0], &i_b)?
    );
    assert_ne!(
        alpha_hash_region(&base_a.module, base_a.regions[0], &i_a)?,
        alpha_hash_region(&base_b.module, base_b.regions[0], &i_b)?
    );
    assert_ne!(
        value_fact_addr(&base_a.module, base_a.first_sub_val, &i_a)?.static_node_addr,
        value_fact_addr(&base_b.module, base_b.first_sub_val, &i_b)?.static_node_addr
    );

    // Every single one of the 6 FuncId permutations + interner shift + independent pure-node
    // reordering MUST stay bit-for-bit α-invariant for BOTH Module A and Module B.
    let perms: [[usize; 3]; 6] = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    for (p_idx, perm) in perms.iter().enumerate() {
        for reverse_calls in [false, true] {
            let mut ia = Interner::new();
            let mut ib = Interner::new();
            for s in 0..(p_idx * 5 + 3) {
                let _ = ia.intern(&format!("shift_a_{s}"));
                let _ = ib.intern(&format!("shift_b_{s}"));
            }
            let ca = build_cycle_module(&mut ia, perm, (1, 1), reverse_calls, "perm_a")?;
            let cb = build_cycle_module(&mut ib, perm, (1, 2), reverse_calls, "perm_b")?;
            assert_eq!(alpha_hash_module(&ca.module, &ia)?, hash_a);
            assert_eq!(alpha_hash_module(&cb.module, &ib)?, hash_b);
            assert_eq!(
                alpha_hash_func(&ca.module, ca.fids[0], &ia)?,
                alpha_hash_func(&base_a.module, base_a.fids[0], &i_a)?
            );
            assert_eq!(
                alpha_hash_func(&cb.module, cb.fids[0], &ib)?,
                alpha_hash_func(&base_b.module, base_b.fids[0], &i_b)?
            );
        }
    }
    Ok(())
}

#[test]
fn four_node_regular_scc_topology_distinction_and_invariance() -> TestRes {
    // Both 4-node SCCs have 2 DISTINCT peer callees per node, yet different multi-hop topology:
    // Graph 1: f_i -> (f_{i+1}, f_{i+2}) mod 4
    // Graph 2: f_i -> (f_{i+1}, f_{i+3}) mod 4
    let mut i1 = Interner::new();
    let mut i2 = Interner::new();
    let g1 = build_cycle_module(&mut i1, &[0, 1, 2, 3], (1, 2), false, "g1")?;
    let g2 = build_cycle_module(&mut i2, &[0, 1, 2, 3], (1, 3), false, "g2")?;
    let h1 = alpha_hash_module(&g1.module, &i1)?;
    let h2 = alpha_hash_module(&g2.module, &i2)?;
    assert_ne!(
        h1, h2,
        "4-node 2-regular SCCs with distinct multi-hop topologies must get distinct digests"
    );

    for perm in [[3, 1, 0, 2], [2, 3, 1, 0], [1, 2, 3, 0]] {
        let mut ia = Interner::new();
        let mut ib = Interner::new();
        let p1 = build_cycle_module(&mut ia, &perm, (1, 2), true, "p1")?;
        let p2 = build_cycle_module(&mut ib, &perm, (1, 3), true, "p2")?;
        assert_eq!(alpha_hash_module(&p1.module, &ia)?, h1);
        assert_eq!(alpha_hash_module(&p2.module, &ib)?, h2);
    }
    Ok(())
}

/// Builds a 2-function tied SCC exercising `Gamma`, `Theta`, `Lambda`, `ElseHandle`
/// (arms + default), `ValueKeyPath` (params + outputs), `PortCall`, shared DAG reuse,
/// and optionally an unreached dead peer call.
fn build_rich_tied_scc(
    interner: &mut Interner,
    swap_funcs: bool,
    swap_else_arms: bool,
    self_call_in_gamma: bool,
    with_else_default: bool,
) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let impure_int = EdgeFact::typed(ZirType::Int).with_purity(Purity::Impure);
    let one_int = std::slice::from_ref(&int_f);
    let a_err = interner.intern("errA");
    let b_err = interner.intern("errB");

    let mut b = ModuleBuilder::new();
    // Non-SCC helper invoked from the tied SCC (exercises non-SCC direct callee path).
    let (helper_fid, helper_r, helper_p) = b.begin_function(
        interner.intern("non_scc_helper"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    b.set_region_results(helper_r, &[helper_p[0]])?;

    let count = 2usize;
    let order: Vec<usize> = if swap_funcs {
        (0..count).rev().collect()
    } else {
        (0..count).collect()
    };
    let mut fids = vec![FuncId(0); count];
    let mut rids = vec![RegionId(0); count];
    let mut params = vec![Vec::new(); count];
    for &logical in &order {
        let name = interner.intern(&format!("rich_{logical}"));
        let (rid, ps) = b.create_region(
            RegionKind::Function,
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
        )?;
        let fid = b.add_function(name, rid, true, sp)?;
        b.attach_keypath(ValueKeyPath::root(
            ps[0],
            KeyPath::root(),
            OriginDescriptor::synthetic(),
        ))?;
        fids[logical] = fid;
        rids[logical] = rid;
        params[logical] = ps;
    }
    b.set_entry(fids[0]);

    for i in 0..count {
        let rid = rids[i];
        let x = params[i][0];
        let cond = params[i][1];
        let peer = fids[(i + 1) % count];
        let alt_target = if self_call_in_gamma { fids[i] } else { peer };

        // Shared DAG diamond value used twice (exercises visited_nodes stamp dedup).
        let (_, shared) = b.emit_prim(rid, PrimOp::Add, &[x, x], int_f.clone(), sp)?;
        let (_, kp_val) = b.emit_prim(rid, PrimOp::Add, &[shared, x], int_f.clone(), sp)?;
        b.attach_keypath(ValueKeyPath::derived(
            kp_val,
            x,
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::DynamicKey(shared)]),
            OriginDescriptor::synthetic(),
        ))?;

        // Order-sensitive (impure) node not consumed by reg.results (walked via is_order_sensitive).
        let _ = b.emit_prim(rid, PrimOp::Add, &[kp_val, shared], impure_int.clone(), sp)?;

        // Gamma with 2 branches.
        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, g0_c) =
            b.emit_apply(g0, ApplyTarget::Direct(peer), &[shared, cond], one_int, sp)?;
        b.set_region_results(g0, &[g0_c[0]])?;
        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, g1_c) = b.emit_apply(
            g1,
            ApplyTarget::Direct(alt_target),
            &[shared, cond],
            one_int,
            sp,
        )?;
        b.set_region_results(g1, &[g1_c[0]])?;
        let (_, gam) = b.emit_gamma(rid, cond, &[], &[g0, g1], one_int, sp)?;

        // Theta body calling peer.
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
        let (_, c_false) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
        let (_, tc) = b.emit_apply(tb, ApplyTarget::Direct(peer), &[tp[0], cond], one_int, sp)?;
        b.set_region_results(tb, &[c_false, tc[0]])?;
        let (_, th) = b.emit_theta(rid, tb, &[gam[0]], one_int, sp)?;

        // Lambda region calling peer (capturing `cond` explicitly as closure param).
        let (lb, lp) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
        )?;
        let (_, lc) = b.emit_apply(lb, ApplyTarget::Direct(peer), &[lp[0], lp[1]], one_int, sp)?;
        b.set_region_results(lb, &[lc[0]])?;
        let fn_ty = ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        };
        let (_, lam) = b.emit_lambda(rid, lb, 1, 1, &[cond], EdgeFact::typed(fn_ty), sp)?;
        let (_, ind) = b.emit_apply(rid, ApplyTarget::Indirect, &[lam, th[0]], one_int, sp)?;

        // ElseHandle with 2 arms + default arm.
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        b.set_region_results(eb, &[ind[0]])?;
        let h_params = [ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))];
        let (ha, _) = b.create_region(RegionKind::ElseHandler, &h_params)?;
        let (_, ha_c) = b.emit_apply(ha, ApplyTarget::Direct(peer), &[x, cond], one_int, sp)?;
        b.set_region_results(ha, &[ha_c[0]])?;
        let (hb, _) = b.create_region(RegionKind::ElseHandler, &h_params)?;
        let (_, hb_c) = b.emit_apply(hb, ApplyTarget::Direct(fids[i]), &[x, cond], one_int, sp)?;
        b.set_region_results(hb, &[hb_c[0]])?;
        let default_arm = if with_else_default {
            let (hd, _) = b.create_region(RegionKind::ElseHandler, &h_params)?;
            let (_, c0) = b.emit_const(hd, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
            b.set_region_results(hd, &[c0])?;
            Some(hd)
        } else {
            None
        };
        let arms = if swap_else_arms {
            [
                ElseArm {
                    atom: b_err,
                    handler: hb,
                },
                ElseArm {
                    atom: a_err,
                    handler: ha,
                },
            ]
        } else {
            [
                ElseArm {
                    atom: a_err,
                    handler: ha,
                },
                ElseArm {
                    atom: b_err,
                    handler: hb,
                },
            ]
        };
        let (_, eh) = b.emit_else_handle(rid, eb, &arms, default_arm, &[], one_int, sp)?;
        let (_, wrapped) =
            b.emit_apply(rid, ApplyTarget::Direct(helper_fid), &[eh[0]], one_int, sp)?;
        b.set_region_results(rid, &[wrapped[0]])?;
    }

    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

fn build_dead_only_tied_scc(
    interner: &mut Interner,
    perm: &[usize],
) -> Result<ZirModule, ZirError> {
    let (sp, int_f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    let one_int = std::slice::from_ref(&int_f);
    let mut b = ModuleBuilder::new();
    let (fids, rids, ps) = mk_int_fns(&mut b, interner, "dead", perm)?;
    b.set_entry(fids[0]);
    for i in 0..perm.len() {
        let peer = fids[(i + 1) % perm.len()];
        let _ = b.emit_apply(rids[i], ApplyTarget::Direct(peer), &[ps[i]], one_int, sp)?;
        b.set_region_results(rids[i], &[ps[i]])?;
    }
    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn tied_scc_control_regions_keypaths_effects_and_dead_calls() -> TestRes {
    let mut i1 = Interner::new();
    let m1 = build_rich_tied_scc(&mut i1, false, false, false, true)?;
    let mut i2 = Interner::new();
    for k in 0..9 {
        let _ = i2.intern(&format!("pad_{k}"));
    }
    let m2 = build_rich_tied_scc(&mut i2, true, true, false, true)?;
    assert_eq!(alpha_hash_module(&m1, &i1)?, alpha_hash_module(&m2, &i2)?);

    // Without default ElseHandle arm stays α-invariant and differs from default-arm version.
    let m_nodef_a = build_rich_tied_scc(&mut i1, false, false, false, false)?;
    let m_nodef_b = build_rich_tied_scc(&mut i2, true, true, false, false)?;
    assert_eq!(
        alpha_hash_module(&m_nodef_a, &i1)?,
        alpha_hash_module(&m_nodef_b, &i2)?
    );
    assert_ne!(
        alpha_hash_module(&m1, &i1)?,
        alpha_hash_module(&m_nodef_a, &i1)?
    );

    // Changing one branch target from peer to self changes the digest.
    let m_self = build_rich_tied_scc(&mut i1, false, false, true, true)?;
    assert_ne!(
        alpha_hash_module(&m1, &i1)?,
        alpha_hash_module(&m_self, &i1)?
    );

    // Tied SCC where peers are only called from unreached dead pure nodes stays α-invariant.
    let m_dead_a = build_dead_only_tied_scc(&mut i1, &[0, 1, 2])?;
    let m_dead_b = build_dead_only_tied_scc(&mut i2, &[2, 0, 1])?;
    assert_eq!(
        alpha_hash_module(&m_dead_a, &i1)?,
        alpha_hash_module(&m_dead_b, &i2)?
    );
    Ok(())
}

#[test]
fn unvalidated_tied_scc_with_out_of_bounds_param_origin_never_panics() -> TestRes {
    // Construct an unvalidated tied 3-node SCC whose region parameters have an
    // out-of-bounds `ValueOrigin::NodeOutput { node: NodeId(999_999) }` returned
    // directly in `reg.results`: both 1-WL and tied-SCC canonicalization must
    // complete cleanly without panicking.
    let mut interner = Interner::new();
    let mut built = build_cycle_module(&mut interner, &[0, 1, 2], (1, 2), false, "oob")?;
    for &rid in &built.regions {
        let param_vid = built
            .module
            .regions
            .get(rid)
            .and_then(|r| r.params.first().copied())
            .ok_or("missing param")?;
        if let Some(vdef) = built.module.values.get_mut(param_vid) {
            vdef.origin = zed_zir::ValueOrigin::NodeOutput {
                node: zed_zir::NodeId(999_999),
                index: 0,
            };
        }
        if let Some(reg) = built.module.regions.get_mut(rid) {
            reg.results.push(param_vid);
        }
    }
    let _digest = alpha_hash_module(&built.module, &interner)?;
    Ok(())
}

fn build_dead_circulant_scc(
    interner: &mut Interner,
    perm: &[usize],
    offsets: (usize, usize),
    swap_dead_order: bool,
) -> Result<ZirModule, ZirError> {
    let (sp, int_f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    let one_int = std::slice::from_ref(&int_f);
    let mut b = ModuleBuilder::new();
    let (fids, rids, ps) = mk_int_fns(&mut b, interner, "dcirc", perm)?;
    b.set_entry(fids[0]);
    for i in 0..perm.len() {
        let (p1, p2) = (
            fids[(i + offsets.0) % perm.len()],
            fids[(i + offsets.1) % perm.len()],
        );
        let (first, second) = if swap_dead_order { (p2, p1) } else { (p1, p2) };
        let _ = b.emit_apply(rids[i], ApplyTarget::Direct(first), &[ps[i]], one_int, sp)?;
        let _ = b.emit_apply(rids[i], ApplyTarget::Direct(second), &[ps[i]], one_int, sp)?;
        b.set_region_results(rids[i], &[ps[i]])?;
    }
    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn dead_call_seven_node_topologies_distinguished_and_permutation_invariant() -> TestRes {
    let id_perm = [0, 1, 2, 3, 4, 5, 6];
    let shuf_perm = [4, 1, 6, 0, 5, 2, 3];

    // Undirected 7-cycle (i -> {i+1, i-1}) vs directed circulant (i -> {i+1, i+2})
    // where ALL peer calls are unreached dead pure nodes.
    let mut i1 = Interner::new();
    let m_undir_a = build_dead_circulant_scc(&mut i1, &id_perm, (1, 6), false)?;
    let mut i2 = Interner::new();
    let m_undir_b = build_dead_circulant_scc(&mut i2, &shuf_perm, (1, 6), true)?;
    let mut i3 = Interner::new();
    let m_dir_a = build_dead_circulant_scc(&mut i3, &id_perm, (1, 2), false)?;
    let mut i4 = Interner::new();
    let m_dir_b = build_dead_circulant_scc(&mut i4, &shuf_perm, (1, 2), true)?;

    let d_undir_a = alpha_hash_module(&m_undir_a, &i1)?;
    let d_undir_b = alpha_hash_module(&m_undir_b, &i2)?;
    let d_dir_a = alpha_hash_module(&m_dir_a, &i3)?;
    let d_dir_b = alpha_hash_module(&m_dir_b, &i4)?;

    assert_eq!(d_undir_a, d_undir_b, "dead C_7 must be alpha-invariant");
    assert_eq!(d_dir_a, d_dir_b, "dead C_7(1,2) must be alpha-invariant");
    assert_ne!(
        d_undir_a, d_dir_a,
        "dead-call C_7 and C_7(1,2) topologies must have distinct digests"
    );

    // 7-node 3-regular dead-call circulant i -> {i+1, i+2, i+4} mod 7: all 3 dead
    // neighbors form an oriented 3-cycle with identical DeadProfile; even AND odd
    // FuncId permutations plus reversed dead-node order must produce identical digests.
    let build_dead_3reg = |perm: &[usize], rev: bool| -> Result<(ZirModule, Interner), ZirError> {
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let one_int = std::slice::from_ref(&int_f);
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let mut fids = [FuncId(0); 7];
        let mut rids = [RegionId(0); 7];
        let mut ps = [ValueId(0); 7];
        for &logical in perm {
            let name = interner.intern(&format!("d3_{logical}"));
            let (rid, p) =
                b.create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])?;
            fids[logical] = b.add_function(name, rid, true, sp)?;
            rids[logical] = rid;
            ps[logical] = p[0];
        }
        b.set_entry(fids[0]);
        for i in 0..7 {
            let mut offs = [1usize, 2, 4];
            if rev {
                offs.reverse();
            }
            for o in offs {
                let target = ApplyTarget::Direct(fids[(i + o) % 7]);
                let _ = b.emit_apply(rids[i], target, &[ps[i]], one_int, sp)?;
            }
            b.set_region_results(rids[i], &[ps[i]])?;
        }
        let m = b.finish();
        validate_module(&m)?;
        Ok((m, interner))
    };

    let (m3_id, i3_id) = build_dead_3reg(&[0, 1, 2, 3, 4, 5, 6], false)?;
    let (m3_odd, i3_odd) = build_dead_3reg(&[0, 1, 2, 3, 4, 6, 5], true)?;
    let (m3_shuf, i3_shuf) = build_dead_3reg(&[5, 2, 0, 6, 3, 1, 4], true)?;
    let d3_id = alpha_hash_module(&m3_id, &i3_id)?;
    let d3_odd = alpha_hash_module(&m3_odd, &i3_odd)?;
    let d3_shuf = alpha_hash_module(&m3_shuf, &i3_shuf)?;
    assert_eq!(
        d3_id, d3_odd,
        "dead 3-reg circulant must be invariant under odd perm"
    );
    assert_eq!(
        d3_id, d3_shuf,
        "dead 3-reg circulant must be invariant under shuffle"
    );
    assert_ne!(
        d3_id, d_dir_a,
        "3-reg dead circulant must differ from 2-reg"
    );

    // Multi-pair-tie dead-call SCC: 3 sequential dead-pair ties (0->{1,2}, 1&2->{3,4},
    // 3&4->{5,6}, 5&6->{0}) plus asymmetric second-tie variant stay strictly alpha-invariant.
    let build_dead_pairs = |edges: &[&[usize]],
                            perm: &[usize],
                            rev: bool|
     -> Result<(ZirModule, Interner), ZirError> {
        let (sp, int_f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
        let (mut interner, mut b) = (Interner::new(), ModuleBuilder::new());
        let (fids, rids, ps) = mk_int_fns(&mut b, &mut interner, "mp", perm)?;
        b.set_entry(fids[0]);
        for (i, nbrs) in edges.iter().enumerate() {
            let ordered: Vec<usize> = if rev {
                nbrs.iter().rev().copied().collect()
            } else {
                nbrs.to_vec()
            };
            for target_i in ordered {
                let _ = b.emit_apply(
                    rids[i],
                    ApplyTarget::Direct(fids[target_i]),
                    &[ps[i]],
                    std::slice::from_ref(&int_f),
                    sp,
                )?;
            }
            b.set_region_results(rids[i], &[ps[i]])?;
        }
        let m = b.finish();
        validate_module(&m)?;
        Ok((m, interner))
    };

    let sym_pairs: [&[usize]; 7] = [&[1, 2], &[3, 4], &[3, 4], &[5, 6], &[5, 6], &[0], &[0]];
    let (mp_a, imp_a) = build_dead_pairs(&sym_pairs, &[0, 1, 2, 3, 4, 5, 6], false)?;
    let (mp_b, imp_b) = build_dead_pairs(&sym_pairs, &[6, 4, 2, 0, 5, 3, 1], true)?;
    assert_eq!(
        alpha_hash_module(&mp_a, &imp_a)?,
        alpha_hash_module(&mp_b, &imp_b)?,
        "multi-pair-tie dead SCC must stay alpha-invariant"
    );

    // 8-node dead SCC with asymmetric depth-2 pair tie (exercises min-view selection across leaves).
    let asym_pairs: [&[usize]; 8] = [
        &[1, 2],
        &[3, 4],
        &[5, 6],
        &[4, 7],
        &[7, 0],
        &[6, 0],
        &[7, 0],
        &[0, 1],
    ];
    let (ma_1, ima_1) = build_dead_pairs(&asym_pairs, &[0, 1, 2, 3, 4, 5, 6, 7], false)?;
    let (ma_2, ima_2) = build_dead_pairs(&asym_pairs, &[7, 2, 1, 6, 5, 4, 3, 0], true)?;
    assert_eq!(
        alpha_hash_module(&ma_1, &ima_1)?,
        alpha_hash_module(&ma_2, &ima_2)?,
        "asymmetric multi-tie dead SCC must pick identical canonical min view"
    );
    Ok(())
}

type SccFnTuple = (Vec<FuncId>, Vec<RegionId>, Vec<ValueId>);

fn mk_int_fns(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    prefix: &str,
    perm: &[usize],
) -> Result<SccFnTuple, ZirError> {
    let (sp, int_f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    let k = perm.len();
    let (mut fids, mut rids, mut ps) = (
        vec![FuncId(0); k],
        vec![RegionId(0); k],
        vec![ValueId(0); k],
    );
    for &l in perm {
        let (rid, p) = b.create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])?;
        fids[l] = b.add_function(interner.intern(&format!("{prefix}_{l}")), rid, true, sp)?;
        (rids[l], ps[l]) = (rid, p[0]);
    }
    Ok((fids, rids, ps))
}

#[test]
fn periodic_simple_cycle_and_non_transitive_tied_scc_invariance() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let one_int = std::slice::from_ref(&int_f);

    let build_periodic = |consts: &[i64],
                          perm: &[usize]|
     -> Result<(ZirModule, Interner), ZirError> {
        let (mut interner, mut b) = (Interner::new(), ModuleBuilder::new());
        let (fids, rids, ps) = mk_int_fns(&mut b, &mut interner, "per", perm)?;
        b.set_entry(fids[0]);
        for i in 0..perm.len() {
            let next = fids[(i + 1) % perm.len()];
            let (_, c) = b.emit_const(
                rids[i],
                ConstVal::Int(Int::from(consts[i])),
                int_f.clone(),
                sp,
            )?;
            let (_, call) =
                b.emit_apply(rids[i], ApplyTarget::Direct(next), &[ps[i]], one_int, sp)?;
            let (_, sum) = b.emit_prim(rids[i], PrimOp::Add, &[call[0], c], int_f.clone(), sp)?;
            b.set_region_results(rids[i], &[sum])?;
        }
        let m = b.finish();
        validate_module(&m)?;
        Ok((m, interner))
    };

    let (m_abc_1, i_abc_1) = build_periodic(&[1, 2, 3, 1, 2, 3], &[0, 1, 2, 3, 4, 5])?;
    let (m_abc_2, i_abc_2) = build_periodic(&[1, 2, 3, 1, 2, 3], &[4, 2, 0, 5, 3, 1])?;
    let (m_acb, i_acb) = build_periodic(&[1, 3, 2, 1, 3, 2], &[0, 1, 2, 3, 4, 5])?;
    let d_abc_1 = alpha_hash_module(&m_abc_1, &i_abc_1)?;
    assert_eq!(d_abc_1, alpha_hash_module(&m_abc_2, &i_abc_2)?);
    assert_ne!(d_abc_1, alpha_hash_module(&m_acb, &i_acb)?);
    let (m_kmp1, i_kmp1) = build_periodic(&[1, 1, 2, 1, 1, 2], &[0, 1, 2, 3, 4, 5])?;
    let (m_kmp2, i_kmp2) = build_periodic(&[1, 1, 2, 1, 1, 2], &[3, 1, 4, 2, 5, 0])?;
    assert_eq!(
        alpha_hash_module(&m_kmp1, &i_kmp1)?,
        alpha_hash_module(&m_kmp2, &i_kmp2)?
    );

    let build_non_trans = |perm: &[usize]| -> Result<(ZirModule, Interner), ZirError> {
        let edges: [(usize, usize); 6] = [(1, 2), (2, 3), (0, 4), (4, 5), (5, 0), (3, 1)];
        let (mut interner, mut b) = (Interner::new(), ModuleBuilder::new());
        let (fids, rids, ps) = mk_int_fns(&mut b, &mut interner, "nt", perm)?;
        b.set_entry(fids[0]);
        for (i, &(e1, e2)) in edges.iter().enumerate() {
            let (_, c1) = b.emit_apply(
                rids[i],
                ApplyTarget::Direct(fids[e1]),
                &[ps[i]],
                one_int,
                sp,
            )?;
            let (_, c2) = b.emit_apply(
                rids[i],
                ApplyTarget::Direct(fids[e2]),
                &[ps[i]],
                one_int,
                sp,
            )?;
            let (_, diff) =
                b.emit_prim(rids[i], PrimOp::Sub, &[c1[0], c2[0]], int_f.clone(), sp)?;
            b.set_region_results(rids[i], &[diff])?;
        }
        let m = b.finish();
        validate_module(&m)?;
        Ok((m, interner))
    };
    let (m_nt_1, i_nt_1) = build_non_trans(&[0, 1, 2, 3, 4, 5])?;
    let (m_nt_2, i_nt_2) = build_non_trans(&[5, 3, 1, 4, 2, 0])?;
    assert_eq!(
        alpha_hash_module(&m_nt_1, &i_nt_1)?,
        alpha_hash_module(&m_nt_2, &i_nt_2)?
    );
    Ok(())
}

#[test]
fn large_symmetry_dead_wheel_12leaf_hub_ladder_and_complex_dead_are_exact() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let one_int = std::slice::from_ref(&int_f);

    let build_dead_graph = |edges: &[Vec<usize>],
                            perm: &[usize],
                            rev: bool,
                            complex: bool|
     -> Result<(ZirModule, Interner), ZirError> {
        let (mut interner, mut b) = (Interner::new(), ModuleBuilder::new());
        let (fids, rids, ps) = mk_int_fns(&mut b, &mut interner, "fn", perm)?;
        b.set_entry(fids[0]);
        for (i, nbrs) in edges.iter().enumerate() {
            let ordered: Vec<usize> = if rev {
                nbrs.iter().copied().rev().collect()
            } else {
                nbrs.clone()
            };
            for t in ordered {
                let (_, out) =
                    b.emit_apply(rids[i], ApplyTarget::Direct(fids[t]), &[ps[i]], one_int, sp)?;
                if complex {
                    let (_, k1) = b.emit_const(
                        rids[i],
                        ConstVal::Int(Int::from(if t % 2 == 0 { 1 } else { 2 })),
                        int_f.clone(),
                        sp,
                    )?;
                    let _ = b.emit_prim(rids[i], PrimOp::Add, &[out[0], k1], int_f.clone(), sp)?;
                }
            }
            b.set_region_results(rids[i], &[ps[i]])?;
        }
        let m = b.finish();
        validate_module(&m)?;
        Ok((m, interner))
    };

    // 1. 13-function C/A/B wheel (C->A0..A5, Ai->C,Bi, Bi->B_{i+1},A_{i+1} mod 6).
    let mut wheel = vec![Vec::new(); 13];
    for i in 0..6 {
        wheel[0].push(1 + i);
        wheel[1 + i] = vec![0, 7 + i];
        wheel[7 + i] = vec![7 + ((i + 1) % 6), 1 + ((i + 1) % 6)];
    }
    let fwd: Vec<usize> = (0..13).collect();
    let rev: Vec<usize> = (0..13).rev().collect();
    let mix = [6, 12, 3, 9, 0, 11, 2, 8, 5, 10, 1, 7, 4];
    let (mw1, iw1) = build_dead_graph(&wheel, &fwd, false, false)?;
    let (mw2, iw2) = build_dead_graph(&wheel, &rev, false, false)?;
    let (mw3, iw3) = build_dead_graph(&wheel, &mix, true, false)?;
    let dw1 = alpha_hash_module(&mw1, &iw1)?;
    assert_eq!(dw1, alpha_hash_module(&mw2, &iw2)?);
    assert_eq!(dw1, alpha_hash_module(&mw3, &iw3)?);

    // 2. 12-leaf hub + 6-cycle + two 3-cycles across 24 permutations (0/24 mismatches).
    let mut hub12 = vec![Vec::new(); 25];
    for leaf in 1..=12 {
        hub12[0].push(leaf);
        hub12[leaf].push(0);
    }
    for i in 0..6 {
        hub12[0].push(13 + i);
        hub12[13 + i] = vec![0, 13 + ((i + 1) % 6)];
    }
    for base in [19usize, 22usize] {
        for i in 0..3 {
            hub12[0].push(base + i);
            hub12[base + i] = vec![0, base + ((i + 1) % 3)];
        }
    }
    let base_perm: Vec<usize> = (0..25).collect();
    let (mh0, ih0) = build_dead_graph(&hub12, &base_perm, false, false)?;
    let dh0 = alpha_hash_module(&mh0, &ih0)?;
    for p_idx in 0..24usize {
        let s = (p_idx * 2 + 1) % 25;
        let stride = if s == 0 || s % 5 == 0 { 7 } else { s };
        let perm: Vec<usize> = (0..25).map(|i| (p_idx + i * stride) % 25).collect();
        let (mhi, ihi) = build_dead_graph(&hub12, &perm, p_idx % 2 == 1, false)?;
        assert_eq!(dh0, alpha_hash_module(&mhi, &ihi)?);
    }

    // 3. 7-layer dead-call binary ladder (2^7 = 128 symmetry leaves, exact without cutoff).
    let mut ladder = vec![Vec::new(); 15];
    ladder[0] = vec![1, 2];
    for layer in 0..6 {
        let (a, b) = (1 + layer * 2, 2 + layer * 2);
        let (na, nb) = (3 + layer * 2, 4 + layer * 2);
        ladder[a] = vec![na, nb];
        ladder[b] = vec![na, nb];
    }
    ladder[13] = vec![0];
    ladder[14] = vec![0];
    let (ml1, il1) = build_dead_graph(&ladder, &(0..15).collect::<Vec<_>>(), false, false)?;
    let (ml2, il2) = build_dead_graph(&ladder, &(0..15).rev().collect::<Vec<_>>(), true, false)?;
    assert_eq!(
        alpha_hash_module(&ml1, &il1)?,
        alpha_hash_module(&ml2, &il2)?
    );

    // 4. Complex dead calls, K4 true twins, asymmetric-multiplicity 3-clique, const/keypath star.
    let star4 = vec![vec![1, 2, 3, 4], vec![0], vec![0], vec![0], vec![0]];
    let (mc1, ic1) = build_dead_graph(&star4, &[0, 1, 2, 3, 4], false, true)?;
    let (mc2, ic2) = build_dead_graph(&star4, &[4, 2, 0, 3, 1], true, true)?;
    assert_eq!(
        alpha_hash_module(&mc1, &ic1)?,
        alpha_hash_module(&mc2, &ic2)?
    );
    let clique4 = vec![vec![1, 2, 3], vec![0, 2, 3], vec![0, 1, 3], vec![0, 1, 2]];
    let (mk1, ik1) = build_dead_graph(&clique4, &[0, 1, 2, 3], false, false)?;
    let (mk2, ik2) = build_dead_graph(&clique4, &[3, 1, 0, 2], true, false)?;
    assert_eq!(
        alpha_hash_module(&mk1, &ik1)?,
        alpha_hash_module(&mk2, &ik2)?
    );
    let asym3 = vec![vec![1, 2, 2], vec![2, 0, 0], vec![0, 1, 1]];
    let (ma3_1, ia3_1) = build_dead_graph(&asym3, &[0, 1, 2], false, false)?;
    let (ma3_2, ia3_2) = build_dead_graph(&asym3, &[2, 0, 1], true, false)?;
    assert_eq!(
        alpha_hash_module(&ma3_1, &ia3_1)?,
        alpha_hash_module(&ma3_2, &ia3_2)?
    );

    let build_const_dead_star = |perm: &[usize],
                                 swap: bool,
                                 kp: bool|
     -> Result<(ZirModule, Interner), ZirError> {
        let (mut interner, mut b) = (Interner::new(), ModuleBuilder::new());
        let (fids, rids, ps) = mk_int_fns(&mut b, &mut interner, "cs", perm)?;
        b.set_entry(fids[0]);
        let (c_a, c_b) = if swap { (20, 10) } else { (10, 20) };
        let (_, k1) = b.emit_const(rids[0], ConstVal::Int(Int::from(c_a)), int_f.clone(), sp)?;
        let (_, k2) = b.emit_const(rids[0], ConstVal::Int(Int::from(c_b)), int_f.clone(), sp)?;
        if kp {
            let (_, kv) = b.emit_prim(rids[0], PrimOp::Add, &[ps[0], k1], int_f.clone(), sp)?;
            let (_, pv) = b.emit_prim(rids[0], PrimOp::Add, &[ps[0], k2], int_f.clone(), sp)?;
            b.attach_keypath(ValueKeyPath::derived(
                kv,
                ps[0],
                LineageTransform::Preserve,
                KeyPath::from_steps(vec![KeyStep::DynamicKey(k2), KeyStep::Rank(0)]),
                OriginDescriptor::synthetic(),
            ))?;
            let _ = b.emit_apply(rids[0], ApplyTarget::Direct(fids[1]), &[kv], one_int, sp)?;
            let _ = b.emit_apply(rids[0], ApplyTarget::Direct(fids[2]), &[pv], one_int, sp)?;
            b.set_region_results(rids[0], &[kv])?;
        } else {
            let _ = b.emit_apply(rids[0], ApplyTarget::Direct(fids[1]), &[k1], one_int, sp)?;
            let _ = b.emit_apply(rids[0], ApplyTarget::Direct(fids[2]), &[k2], one_int, sp)?;
            b.set_region_results(rids[0], &[ps[0]])?;
        }
        for i in [1usize, 2usize] {
            let _ = b.emit_apply(rids[i], ApplyTarget::Direct(fids[0]), &[ps[i]], one_int, sp)?;
            b.set_region_results(rids[i], &[ps[i]])?;
        }
        let m = b.finish();
        validate_module(&m)?;
        Ok((m, interner))
    };
    let (mcs1, ics1) = build_const_dead_star(&[0, 1, 2], false, false)?;
    let (mcs2, ics2) = build_const_dead_star(&[2, 0, 1], true, false)?;
    assert_eq!(
        alpha_hash_module(&mcs1, &ics1)?,
        alpha_hash_module(&mcs2, &ics2)?
    );
    let (mkp1, ikp1) = build_const_dead_star(&[0, 1, 2], false, true)?;
    let (mkp2, ikp2) = build_const_dead_star(&[1, 2, 0], false, true)?;
    assert_eq!(
        alpha_hash_module(&mkp1, &ikp1)?,
        alpha_hash_module(&mkp2, &ikp2)?
    );

    // 5. Child-region dead peer calls (two distinct Gammas + swapped ElseHandle arm order)
    // stay strictly alpha-invariant and never falsely collapse distinct peer orbits as twins.
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let build_gamma_dead =
        |perm: &[usize], entry_i: usize| -> Result<(ZirModule, Interner), ZirError> {
            let (mut interner, mut b) = (Interner::new(), ModuleBuilder::new());
            let (fids, rids, ps) = mk_int_fns(&mut b, &mut interner, "gd", perm)?;
            b.set_entry(fids[entry_i]);
            let (_, cond) = b.emit_const(rids[0], ConstVal::Bool(true), bool_f.clone(), sp)?;
            let mut gouts = [ValueId(0); 2];
            for (idx, (c0, c1, target)) in [(10, 11, fids[1]), (30, 31, fids[2])]
                .into_iter()
                .enumerate()
            {
                let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                let (_, v0) = b.emit_const(b0, ConstVal::Int(Int::from(c0)), int_f.clone(), sp)?;
                let _ = b.emit_apply(b0, ApplyTarget::Direct(target), &[ps[0]], one_int, sp)?;
                b.set_region_results(b0, &[v0])?;
                let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                let (_, v1) = b.emit_const(b1, ConstVal::Int(Int::from(c1)), int_f.clone(), sp)?;
                b.set_region_results(b1, &[v1])?;
                gouts[idx] = b.emit_gamma(rids[0], cond, &[], &[b0, b1], one_int, sp)?.1[0];
            }
            let (_, sum) = b.emit_prim(
                rids[0],
                PrimOp::Add,
                &[gouts[0], gouts[1]],
                int_f.clone(),
                sp,
            )?;
            b.set_region_results(rids[0], &[sum])?;
            for i in [1usize, 2usize] {
                let (_, out) =
                    b.emit_apply(rids[i], ApplyTarget::Direct(fids[0]), &[ps[i]], one_int, sp)?;
                b.set_region_results(rids[i], &[out[0]])?;
            }
            let m = b.finish();
            validate_module(&m)?;
            Ok((m, interner))
        };
    let (mg1, ig1) = build_gamma_dead(&[0, 1, 2], 1)?;
    let (mg2, ig2) = build_gamma_dead(&[0, 2, 1], 1)?;
    let (mg3, ig3) = build_gamma_dead(&[0, 1, 2], 2)?;
    assert_eq!(
        alpha_hash_module(&mg1, &ig1)?,
        alpha_hash_module(&mg2, &ig2)?
    );
    assert_ne!(
        alpha_hash_module(&mg1, &ig1)?,
        alpha_hash_module(&mg3, &ig3)?
    );

    let build_else_dead =
        |perm: &[usize], swap_arms: bool| -> Result<(ZirModule, Interner), ZirError> {
            let (mut interner, mut b) = (Interner::new(), ModuleBuilder::new());
            let (fids, rids, ps) = mk_int_fns(&mut b, &mut interner, "ed", perm)?;
            b.set_entry(fids[0]);
            let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
            b.set_region_results(eb, &[ps[0]])?;
            let hp = [ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))];
            let (a_sym, b_sym) = (interner.intern("err_a"), interner.intern("err_b"));
            let (ha, _) = b.create_region(RegionKind::ElseHandler, &hp)?;
            let _ = b.emit_apply(ha, ApplyTarget::Direct(fids[1]), &[ps[0]], one_int, sp)?;
            let (_, va) = b.emit_const(ha, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
            b.set_region_results(ha, &[va])?;
            let (hb, _) = b.create_region(RegionKind::ElseHandler, &hp)?;
            let _ = b.emit_apply(hb, ApplyTarget::Direct(fids[2]), &[ps[0]], one_int, sp)?;
            let (_, vb) = b.emit_const(hb, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
            b.set_region_results(hb, &[vb])?;
            let mut arms = [
                ElseArm {
                    atom: a_sym,
                    handler: ha,
                },
                ElseArm {
                    atom: b_sym,
                    handler: hb,
                },
            ];
            if swap_arms {
                arms.reverse();
            }
            let (_, eh) = b.emit_else_handle(rids[0], eb, &arms, None, &[], one_int, sp)?;
            b.set_region_results(rids[0], &[eh[0]])?;
            for i in [1usize, 2usize] {
                let (_, out) =
                    b.emit_apply(rids[i], ApplyTarget::Direct(fids[0]), &[ps[i]], one_int, sp)?;
                b.set_region_results(rids[i], &[out[0]])?;
            }
            let m = b.finish();
            validate_module(&m)?;
            Ok((m, interner))
        };
    let (me1, ie1) = build_else_dead(&[0, 1, 2], false)?;
    let (me2, ie2) = build_else_dead(&[2, 0, 1], true)?;
    assert_eq!(
        alpha_hash_module(&me1, &ie1)?,
        alpha_hash_module(&me2, &ie2)?
    );
    Ok(())
}
