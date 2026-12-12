//! ZIR fixture builder and pure-Zed driver serializer for live Rust-vs-Zed
//! differential parity across `reactive/lattice.zed`, `reactive.zed`, and
//! `hoist.zed`.

use std::error::Error;
use std::fmt::Write as _;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::hoist::{HoistDirective, HoistKind, HoistPlan};
use zed_span::Span;
use zed_stage::reactive::{
    ChangeStratum as CS, ReactiveAction as RAct, ReactiveReason as RR, WaveRootSpec,
};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, NodeKind, ParamSpec, PrimOp, RegionKind, ZirModule,
    ZirType,
};

use super::{ints_lit, read_zed, strip_main};

pub(super) fn enc_stratum(s: CS) -> i64 {
    match s {
        CS::Static => 0,
        CS::InitOnce => 65536,
        CS::LoopInvariant(d) => 131072 + i64::from(d),
        CS::WaveReactive(d) => 196608 + i64::from(d),
        CS::HotTransient => 262144,
    }
}

pub(super) fn enc_act(a: RAct) -> i64 {
    match a {
        RAct::InlineRecompute => 0,
        RAct::FoldStatic => 1,
        RAct::EmitStaticLut { .. } => 2,
        RAct::HoistInitOnce => 3,
        RAct::HoistLoopInvariant { .. } => 4,
        RAct::MemoCheckpoint { .. } => 5,
    }
}

pub(super) fn enc_reason(r: RR) -> i64 {
    match r {
        RR::SecretOrCryptosafeCeiling => 1,
        RR::ImpureEffectCeiling => 2,
        RR::StructuralControlNode => 3,
        RR::StaticFoldProfitable => 4,
        RR::StaticLutProfitable => 5,
        RR::CompileOrLutBudgetExhausted => 6,
        RR::FallibleZeroTripRefused => 7,
        RR::HoistMemoryCostTooHigh => 8,
        RR::InitOnceHoisted => 9,
        RR::LoopInvariantLazyGuarded => 10,
        RR::LoopInvariantHoisted => 11,
        RR::ReactiveDisabled => 12,
        RR::MemoBudgetExhausted => 13,
        RR::BelowMemoComputeFloor => 14,
        RR::InsufficientMemoBenefit => 15,
        RR::MemoCheckpointAdmitted => 16,
    }
}

pub(super) fn build_rich_zir()
-> Result<(ZirModule, WaveRootSpec, HoistPlan, HoistPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fi, fb, s) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    );
    let pi = ParamSpec::typed(None, ZirType::Int);
    let (ps3, fi3) = (
        [pi.clone(), pi.clone(), pi.clone()],
        [fi.clone(), fi.clone(), fi.clone()],
    );
    let (fid, r_fn, fp) = b.begin_function(interner.intern("rich_reactive"), &ps3, true, s)?;
    b.set_entry(fid);
    let (_, vc7) = b.emit_const(r_fn, ConstVal::Int(Int::from(7)), fi.clone(), s)?;
    let (_, vc3) = b.emit_const(r_fn, ConstVal::Int(Int::from(3)), fi.clone(), s)?;
    let (_, v_st) = b.emit_prim(r_fn, PrimOp::Mul, &[vc7, vc3], fi.clone(), s)?;

    let (r_out, op) = b.create_region(RegionKind::ThetaBody, &ps3)?;
    let (r_in, ip) = b.create_region(RegionKind::ThetaBody, &ps3)?;
    let (_, ic1) = b.emit_const(r_in, ConstVal::Int(Int::from(1)), fi.clone(), s)?;
    let (_, ic0) = b.emit_const(r_in, ConstVal::Int(Int::from(0)), fi.clone(), s)?;
    let (n_pure, v_pu) = b.emit_prim(r_in, PrimOp::Mul, &[ip[1], ip[1]], fi.clone(), s)?;
    let (n_chain, v_ch) = b.emit_prim(r_in, PrimOp::Add, &[v_pu, ip[1]], fi.clone(), s)?;
    let (n_fdiv, v_dv) = b.emit_prim(r_in, PrimOp::Div, &[v_ch, ip[1]], fi.clone(), s)?;
    let (n_sec, v_sc) = b.emit_prim(r_in, PrimOp::Add, &[ip[1], ic1], fi.clone(), s)?;
    let (n_var, v_va) = b.emit_prim(r_in, PrimOp::Add, &[ip[0], v_dv], fi.clone(), s)?;
    let _ = b.emit_prim(r_in, PrimOp::Add, &[v_va, v_sc], fi.clone(), s)?;
    let (_, vin) = b.emit_prim(r_in, PrimOp::Sub, &[ip[0], ic1], fi.clone(), s)?;
    let (_, vic) = b.emit_prim(r_in, PrimOp::Gt, &[vin, ic0], fb.clone(), s)?;
    b.set_region_results(r_in, &[vic, vin, ip[1], ip[2]])?;
    let (n_ith, i_outs) = b.emit_theta(r_out, r_in, &[op[0], op[1], op[0]], &fi3, s)?;
    let (r_lam, lp0) = b.create_region(RegionKind::Lambda, std::slice::from_ref(&pi))?;
    let (_, v_lam) = b.emit_prim(r_lam, PrimOp::Add, &[lp0[0], vc7], fi.clone(), s)?;
    b.set_region_results(r_lam, &[v_lam])?;
    let _ = b.emit_lambda(r_out, r_lam, 1, 1, &[], fi.clone(), s)?;
    let (_, oc1) = b.emit_const(r_out, ConstVal::Int(Int::from(1)), fi.clone(), s)?;
    let (_, oc0) = b.emit_const(r_out, ConstVal::Int(Int::from(0)), fi.clone(), s)?;
    let (_, voa) = b.emit_prim(r_out, PrimOp::Add, &[op[2], i_outs[0]], fi.clone(), s)?;
    let (_, von) = b.emit_prim(r_out, PrimOp::Sub, &[op[0], oc1], fi.clone(), s)?;
    let (_, voc) = b.emit_prim(r_out, PrimOp::Gt, &[von, oc0], fb.clone(), s)?;
    b.set_region_results(r_out, &[voc, von, op[1], voa])?;
    let (n_oth, o_outs) = b.emit_theta(r_fn, r_out, &[v_st, fp[0], vc3], &fi3, s)?;

    let (_, vsel) = b.emit_prim(r_fn, PrimOp::Gt, &[fp[1], vc3], fb, s)?;
    let (rg0, gp0) = b.create_region(RegionKind::GammaBranch, std::slice::from_ref(&pi))?;
    let (n_ga, vg0) = b.emit_prim(rg0, PrimOp::Add, &[gp0[0], vc7], fi.clone(), s)?;
    b.set_region_results(rg0, &[vg0])?;
    let (rg1, gp1) = b.create_region(RegionKind::GammaBranch, &[pi])?;
    let (_, vg1) = b.emit_prim(rg1, PrimOp::Sub, &[gp1[0], vc3], fi.clone(), s)?;
    b.set_region_results(rg1, &[vg1])?;
    let (_, g_outs) = b.emit_gamma(
        r_fn,
        vsel,
        &[o_outs[2]],
        &[rg0, rg1],
        std::slice::from_ref(&fi),
        s,
    )?;

    let (n_wm, v_wm) = b.emit_prim(r_fn, PrimOp::Add, &[g_outs[0], fp[1]], fi.clone(), s)?;
    let (n_um, v_um) = b.emit_prim(r_fn, PrimOp::Add, &[v_wm, fp[2]], fi, s)?;
    b.emit_return(r_fn, &[v_um], s)?;
    b.set_region_results(r_fn, &[v_um])?;

    let nodes = RichNodes {
        fp,
        ids: [
            n_oth, n_ith, n_pure, n_chain, n_fdiv, n_sec, n_var, n_ga, n_wm, n_um,
        ],
    };
    let (spec, hp_ref, hp_lz) = build_rich_specs(nodes);
    Ok((b.finish(), spec, hp_ref, hp_lz))
}

struct RichNodes {
    fp: Vec<zed_zir::ValueId>,
    ids: [NodeId; 10],
}

fn build_rich_specs(n: RichNodes) -> (WaveRootSpec, HoistPlan, HoistPlan) {
    let [
        n_oth,
        n_ith,
        n_pure,
        n_chain,
        n_fdiv,
        n_sec,
        n_var,
        n_ga,
        n_wm,
        n_um,
    ] = n.ids;
    let mut spec = WaveRootSpec::default();
    spec.init_once_values.insert(n.fp[0]);
    spec.wave_values.extend([n.fp[1], n.fp[2]]);
    spec.untrusted_values.insert(n.fp[2]);
    spec.secret_nodes.insert(n_sec);
    spec.loop_min_trips.insert(n_ith, 8);
    spec.narrow_waist_nodes.insert(n_wm);
    spec.explicit_node_costs.extend([(n_wm, 600), (n_um, 500)]);

    let d_io = |node| HoistDirective {
        node,
        kind: HoistKind::InitOnce,
    };
    let d_li = |node, lazy_guarded| HoistDirective {
        node,
        kind: HoistKind::LoopInvariant {
            target_depth: 0,
            lazy_guarded,
        },
    };
    let mut hp_ref = HoistPlan::default();
    hp_ref.known_non_zero_trip_loops.insert(n_oth);
    hp_ref.secret_nodes.insert(n_sec);
    hp_ref.directives = vec![
        d_io(n_chain),
        d_io(n_pure),
        d_li(n_fdiv, false),
        d_io(n_sec),
        d_io(n_var),
        d_io(n_ga),
        d_io(n_pure),
        d_io(NodeId(999)),
    ];
    let mut hp_lz = hp_ref.clone();
    hp_lz.directives[2] = d_li(n_fdiv, true);
    (spec, hp_ref, hp_lz)
}

fn pack_csr<T>(
    it: impl Iterator<Item = T>,
    mut f: impl FnMut(T, &mut Vec<i64>),
) -> (Vec<i64>, Vec<i64>, Vec<i64>) {
    let (mut s, mut l, mut d) = (Vec::new(), Vec::new(), Vec::new());
    for item in it {
        let st = d.len() as i64;
        f(item, &mut d);
        s.push(st);
        l.push(d.len() as i64 - st);
    }
    (s, l, d)
}

fn wfs(out: &mut String, fields: &[(&str, &[i64])]) {
    for &(k, v) in fields {
        let _ = write!(out, ", {k}: {}", ints_lit(v));
    }
}

struct FlatZir {
    nl: usize,
    vl: usize,
    rl: usize,
    reg_meta: [Vec<i64>; 3],
    reg_params: [Vec<i64>; 3],
    reg_results: [Vec<i64>; 3],
    node_meta: [Vec<i64>; 4],
    node_costs: [Vec<i64>; 4],
    node_in: [Vec<i64>; 3],
    node_out: [Vec<i64>; 3],
    node_cr: [Vec<i64>; 3],
}

fn flatten_zir(zir: &ZirModule, spec: &WaveRootSpec) -> FlatZir {
    let (nl, vl, rl) = (zir.nodes.len(), zir.values.len(), zir.regions.len());
    let (mut rk, mut rp, mut ro) = (vec![0i64; rl], vec![-1i64; rl], vec![-1i64; rl]);
    let (rps, rpl, rpar) = pack_csr(zir.regions.iter_enumerated(), |(rid, reg), d| {
        rk[rid.0 as usize] = match reg.kind {
            RegionKind::ThetaBody => 2,
            RegionKind::GammaBranch => 3,
            RegionKind::Lambda => 1,
            _ => 0,
        };
        d.extend(reg.params.iter().map(|p| i64::from(p.0)));
    });
    let (rrs, rrl, rres) = pack_csr(zir.regions.iter_enumerated(), |(_, reg), d| {
        d.extend(reg.results.iter().map(|r| i64::from(r.0)));
    });
    let (mut nk, mut nr, mut elig, mut fall) = (
        vec![0i64; nl],
        vec![0i64; nl],
        vec![0i64; nl],
        vec![0i64; nl],
    );
    let (mut cev, mut sv, mut sc, mut invm) = (
        vec![1i64; nl],
        vec![16i64; nl],
        vec![40i64; nl],
        vec![-1i64; vl],
    );
    let (ins, inl, nin) = pack_csr(zir.nodes.iter_enumerated(), |(nid, _), d| {
        d.extend(
            zir.node_inputs(nid)
                .unwrap_or(&[])
                .iter()
                .map(|v| i64::from(v.0)),
        );
    });
    let (ous, oul, nou) = pack_csr(zir.nodes.iter_enumerated(), |(nid, _), d| {
        let no = zir.node_outputs(nid).unwrap_or(&[]);
        if let Some(f) = no.first().and_then(|&v| zir.edge_fact(v)) {
            sv[nid.0 as usize] = if matches!(f.ty, ZirType::Bool) { 8 } else { 16 };
        }
        d.extend(no.iter().map(|v| i64::from(v.0)));
    });
    let (crs, crl, ncr) = pack_csr(zir.nodes.iter_enumerated(), |(nid, node), d| {
        let i = nid.0 as usize;
        nr[i] = i64::from(node.region.0);
        match node.kind {
            NodeKind::Const(_) => (nk[i], elig[i], sc[i], cev[i]) = (0, 1, 16, 1),
            NodeKind::Prim(op) => {
                (nk[i], elig[i], sc[i], fall[i]) =
                    (1, 1, 24, i64::from(matches!(op, PrimOp::Div | PrimOp::Mod)));
                cev[i] = match op {
                    PrimOp::Add | PrimOp::Sub | PrimOp::Gt => 2,
                    PrimOp::Mul => 4,
                    PrimOp::Div | PrimOp::Mod => 24,
                    _ => 16,
                };
            }
            NodeKind::Theta { body } => {
                (nk[i], rp[body.0 as usize], ro[body.0 as usize]) =
                    (5, i64::from(node.region.0), i64::from(nid.0));
                d.push(i64::from(body.0));
                let ni = zir.node_inputs(nid).unwrap_or(&[]);
                if let Some(br) = zir.regions.get(body) {
                    for (slot, &pv) in br.params.iter().enumerate() {
                        if br.results.get(slot + 1).copied() == Some(pv)
                            && let Some(&ov) = ni.get(slot)
                        {
                            invm[pv.0 as usize] = i64::from(ov.0);
                        }
                    }
                }
            }
            NodeKind::Gamma { branches } => {
                nk[i] = 6;
                for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                    d.push(i64::from(br.0));
                    (rp[br.0 as usize], ro[br.0 as usize]) =
                        (i64::from(node.region.0), i64::from(nid.0));
                }
            }
            NodeKind::Lambda { body, .. } => {
                (nk[i], rp[body.0 as usize], ro[body.0 as usize]) =
                    (7, i64::from(node.region.0), i64::from(nid.0));
                d.push(i64::from(body.0));
            }
            _ => nk[i] = 8,
        }
        if let Some(&ec) = spec.explicit_node_costs.get(&nid) {
            cev[i] = ec as i64;
        }
    });
    FlatZir {
        nl,
        vl,
        rl,
        reg_meta: [rk, rp, ro],
        reg_params: [rps, rpl, rpar],
        reg_results: [rrs, rrl, rres],
        node_meta: [nk, nr, elig, fall],
        node_costs: [cev, sv, sc, invm],
        node_in: [ins, inl, nin],
        node_out: [ous, oul, nou],
        node_cr: [crs, crl, ncr],
    }
}

struct SeedVecs {
    val: [Vec<i64>; 3],
    node: [Vec<i64>; 4],
    dir: [Vec<i64>; 3],
}

fn build_seed_vecs(zir: &ZirModule, f: &FlatZir, spec: &WaveRootSpec, hp: &HoistPlan) -> SeedVecs {
    let (mut vss, mut vsu) = (vec![0i64; f.vl], vec![0i64; f.vl]);
    let vreg = zir
        .values
        .iter_enumerated()
        .map(|(_, vd)| i64::from(vd.region.0))
        .collect();
    for &v in &spec.init_once_values {
        vss[v.0 as usize] = enc_stratum(CS::InitOnce);
    }
    for &v in &spec.wave_values {
        vss[v.0 as usize] = enc_stratum(CS::WaveReactive(0));
    }
    for &v in &spec.untrusted_values {
        vsu[v.0 as usize] = 1;
    }
    let (mut nsec, mut nar, mut tmin, mut tnz) = (
        vec![0i64; f.nl],
        vec![0i64; f.nl],
        vec![0i64; f.nl],
        vec![0i64; f.nl],
    );
    for &n in &spec.secret_nodes {
        nsec[n.0 as usize] = 1;
    }
    for &n in &spec.narrow_waist_nodes {
        nar[n.0 as usize] = 1;
    }
    for (&tn, &trips) in &spec.loop_min_trips {
        tmin[tn.0 as usize] = trips as i64;
    }
    for &tn in &hp.known_non_zero_trip_loops {
        tnz[tn.0 as usize] = 1;
    }
    let (mut dn, mut dk, mut dt) = (Vec::new(), Vec::new(), Vec::new());
    for d in &hp.directives {
        dn.push(i64::from(d.node.0));
        match d.kind {
            HoistKind::InitOnce => {
                dk.push(0);
                dt.push(0);
            }
            HoistKind::LoopInvariant { target_depth, .. } => {
                dk.push(1);
                dt.push(i64::from(target_depth));
            }
        }
    }
    SeedVecs {
        val: [vss, vsu, vreg],
        node: [nsec, nar, tmin, tnz],
        dir: [dn, dk, dt],
    }
}

fn emit_graph_decl(
    o: &mut String,
    f: &FlatZir,
    sd: &SeedVecs,
    zn: &[i64],
    zv: &[i64],
) -> Result<(), Box<dyn Error>> {
    write!(
        o,
        "mk_g() -> RlatGraph = RlatGraph(n_len: {}, v_len: {}, r_len: {}, in_cryptosafe: 0",
        f.nl, f.vl, f.rl
    )?;
    let (rm, rp, rr, nm) = (&f.reg_meta, &f.reg_params, &f.reg_results, &f.node_meta);
    let (ni, no, nc, c) = (&f.node_in, &f.node_out, &f.node_cr, &f.node_costs);
    wfs(
        o,
        &[
            ("reg_kind", &rm[0]),
            ("reg_parent", &rm[1]),
            ("reg_owner", &rm[2]),
        ],
    );
    wfs(
        o,
        &[("rp_s", &rp[0]), ("rp_l", &rp[1]), ("reg_params", &rp[2])],
    );
    wfs(
        o,
        &[("rr_s", &rr[0]), ("rr_l", &rr[1]), ("reg_results", &rr[2])],
    );
    wfs(
        o,
        &[
            ("node_kind", &nm[0]),
            ("node_region", &nm[1]),
            ("node_param_idx", zn),
        ],
    );
    wfs(
        o,
        &[("in_s", &ni[0]), ("in_l", &ni[1]), ("node_in", &ni[2])],
    );
    wfs(
        o,
        &[("out_s", &no[0]), ("out_l", &no[1]), ("node_out", &no[2])],
    );
    wfs(
        o,
        &[("cr_s", &nc[0]), ("cr_l", &nc[1]), ("node_cr", &nc[2])],
    );
    wfs(
        o,
        &[
            ("val_seed_s", &sd.val[0]),
            ("val_seed_sec", zv),
            ("val_seed_unt", &sd.val[1]),
        ],
    );
    wfs(
        o,
        &[
            ("node_seed_sec", &sd.node[0]),
            ("node_seed_unt", zn),
            ("node_seed_imp", zn),
        ],
    );
    wfs(o, &[("node_costs", &c[0])]);
    writeln!(o, ");")?;
    Ok(())
}

fn emit_plan_and_hoist(
    o: &mut String,
    f: &FlatZir,
    sd: &SeedVecs,
    zn: &[i64],
    zr: &[i64],
) -> Result<(), Box<dyn Error>> {
    let (nl, rl) = (f.nl, f.rl);
    write!(
        o,
        "run_plan(pid: int) -> Vec(int) = {{ g = mk_g(); lat = rlat_analyze(g); nd = loop i {{ initial .o: Vec(int) = []; while i < {nl}; o' = o.push(lat.loop_depth[g.node_region[i] else #outOfBounds -> 0] else #outOfBounds -> 0); }}.o; ic = loop i {{ initial .o: Vec(int) = []; while i < {nl}; o' = o.push(lat.in_cond[g.node_region[i] else #outOfBounds -> 0] else #outOfBounds -> 0); }}.o; out = rplan_solve(RplanInput(n_len: {nl}, r_len: {rl}, wave_depth: 0, has_wave_roots: 1, strata: lat.node_strata, is_secret: lat.node_secret, is_impure: lat.node_impure, is_untrusted: lat.node_untrusted, node_region: g.node_region, reg_parent: g.reg_parent, enclosing_theta: lat.enclosing_theta, reg_loop_depth: lat.loop_depth, node_depth: nd, in_cond: ic, down_cost: lat.downstream_costs"
    )?;
    wfs(
        o,
        &[
            ("is_elig_kind", &f.node_meta[2]),
            ("theta_min_trips", &sd.node[2]),
            ("is_fallible", &f.node_meta[3]),
        ],
    );
    wfs(
        o,
        &[
            ("is_discharged", zn),
            ("c_eval", &f.node_costs[0]),
            ("s_val", &f.node_costs[1]),
        ],
    );
    wfs(
        o,
        &[
            ("s_code", &f.node_costs[2]),
            ("dom_card", zn),
            ("is_narrow", &sd.node[1]),
        ],
    );
    writeln!(
        o,
        "), rplan_profile_by_id(pid)); (loop i {{ initial .o: Vec(int) = []; while i < {nl}; o' = o.push(lat.node_strata[i] else #outOfBounds -> 0).push(out.actions[i] else #outOfBounds -> 0).push(out.reasons[i] else #outOfBounds -> 0); }}.o).push(out.compile_work_used).push(out.lut_bytes_used).push(out.memo_bytes_used) }};"
    )?;
    write!(
        o,
        "run_hoist(lg_flag: int) -> Vec(int) = {{ g = mk_g(); lat = rlat_analyze(g); ho = rhoist_pass(RhoistInput(n_len: {nl}, r_len: {rl}, reg_kind: g.reg_kind, reg_parent: g.reg_parent, reg_owner: g.reg_owner, loop_depth: lat.loop_depth, in_cond: lat.in_cond, node_kind: g.node_kind, node_region: g.node_region, in_s: g.in_s, in_l: g.in_l, node_in: g.node_in, out_s: g.out_s, out_l: g.out_l, node_out: g.node_out, dir_lazy: [0, 0, lg_flag, 0, 0, 0, 0, 0]"
    )?;
    wfs(
        o,
        &[
            ("in_crypto", zr),
            ("node_secret", &sd.node[0]),
            ("node_impure", zn),
        ],
    );
    wfs(
        o,
        &[
            ("node_fallible", &f.node_meta[3]),
            ("node_discharged", zn),
            ("theta_nonzero", &sd.node[3]),
        ],
    );
    wfs(
        o,
        &[
            ("val_region", &sd.val[2]),
            ("inv_param_map", &f.node_costs[3]),
        ],
    );
    wfs(
        o,
        &[
            ("dir_node", &sd.dir[0]),
            ("dir_kind", &sd.dir[1]),
            ("dir_tdepth", &sd.dir[2]),
        ],
    );
    writeln!(
        o,
        ")); w1 = loop i {{ initial .o = [ho.hoisted_init_once, ho.hoisted_loop_inv, ho.w_node.len, ho.r_node.len, ho.lazy_nodes.len]; while i < ho.w_node.len; o' = o.push(ho.w_node[i] else #outOfBounds -> -1).push(ho.w_to_reg[i] else #outOfBounds -> -1).push(ho.w_remapped[i] else #outOfBounds -> 0); }}.o; loop i {{ initial .o = w1; while i < ho.r_node.len; o' = o.push(ho.r_node[i] else #outOfBounds -> -1).push(ho.r_reason[i] else #outOfBounds -> -1); }}.o }};\nmain() -> int = 0;"
    )?;
    Ok(())
}

pub(super) fn serialize_zir_driver(
    zir: &ZirModule,
    spec: &WaveRootSpec,
    hp: &HoistPlan,
) -> Result<String, Box<dyn Error>> {
    let f = flatten_zir(zir, spec);
    let sd = build_seed_vecs(zir, &f, spec, hp);
    let (zn, zv, zr) = (vec![0i64; f.nl], vec![0i64; f.vl], vec![0i64; f.rl]);
    let mut o = String::new();
    for rel in [
        "zed/bootstrap_full/compiler/reactive/lattice/model.zed",
        "zed/bootstrap_full/compiler/reactive/lattice.zed",
        "zed/bootstrap_full/compiler/reactive.zed",
        "zed/bootstrap_full/compiler/hoist.zed",
    ] {
        o.push_str(&strip_main(&read_zed(rel)?));
        o.push('\n');
    }
    emit_graph_decl(&mut o, &f, &sd, &zn, &zv)?;
    emit_plan_and_hoist(&mut o, &f, &sd, &zn, &zr)?;
    Ok(o)
}
