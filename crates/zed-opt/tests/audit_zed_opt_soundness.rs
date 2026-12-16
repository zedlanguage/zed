//! Adversarial pre-v0.0.1 soundness and `@cryptosafe` isolation regression tests
//! for `zed-opt` (`S1: ad_opt::cleanup`, `S3: loop_nest_opt::iv_mod_sr`; `S2` is
//! tested in-crate in `cross_fn_fuse::tests`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::ad_opt::{AdOptConfig, optimize_ad_module};
use zed_opt::loop_nest_opt::strength_reduce_unit_stride_mods;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, JvpMode, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirAdKind, ZirAdSite, ZirError, ZirModule, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn build_ad_pair_module(with_ad_sites: bool) -> Result<(ZirModule, usize, usize), ZirError> {
    let sp = Span::synthetic();
    let mut intern = Interner::new();
    let mut b = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::F64, ZirType::F64]));

    let mut build_fn = |name: &str, crypto: bool| -> Result<(FuncId, usize), ZirError> {
        let (fid, root, pv) = b.begin_function(
            intern.intern(name),
            &[ParamSpec {
                name: None,
                fact: f64_f.clone(),
            }],
            true,
            sp,
        )?;
        if crypto {
            b.record_cryptosafe(fid);
        }
        let (_, z0) = b.emit_const(root, ConstVal::F64(CanonF64::new(0.0)), f64_f.clone(), sp)?;
        let (_, c1) = b.emit_const(root, ConstVal::F64(CanonF64::new(1.0)), f64_f.clone(), sp)?;
        let (_, m0) = b.emit_prim(root, PrimOp::Mul, &[pv[0], z0], f64_f.clone(), sp)?;
        let (_, m1) = b.emit_prim(root, PrimOp::Mul, &[pv[0], c1], f64_f.clone(), sp)?;
        let (_, _dead) = b.emit_prim(root, PrimOp::Add, &[m0, c1], f64_f.clone(), sp)?;
        let (_, mk) = b.emit_prim(root, PrimOp::TupleMake, &[m1, m0], tup_f.clone(), sp)?;
        let (_, g0) = b.emit_prim(root, PrimOp::TupleGet(0), &[mk], f64_f.clone(), sp)?;
        let (_, res) = b.emit_prim(root, PrimOp::Add, &[g0, z0], f64_f.clone(), sp)?;
        b.set_region_results(root, &[res])?;
        Ok((fid, 8))
    };

    let (cfid, crypto_nodes) = build_fn("crypto_ad", true)?;
    let (pfid, pub_nodes) = build_fn("public_ad", false)?;
    let mut m = b.finish();
    if with_ad_sites {
        for fid in [cfid, pfid] {
            m.ad_sites.push(ZirAdSite {
                func: fid,
                primal_func: fid,
                kind: ZirAdKind::Jvp,
                axis: 0,
                use_reals: true,
                kinks_zero: false,
                checkpoints: None,
                steps: None,
                lowered: true,
            });
        }
    }
    validate_module(&m)?;
    Ok((m, crypto_nodes, pub_nodes))
}

#[test]
fn audit_s1_ad_cleanup_isolates_cryptosafe_regions_under_reals_and_dce() -> TestRes {
    for with_ad_sites in [false, true] {
        let (m, crypto_nodes, pub_nodes) = build_ad_pair_module(with_ad_sites)?;
        let cfg = AdOptConfig {
            mode: JvpMode::Reals,
            fold_tuple_projections: true,
            eliminate_dead_nodes: true,
        };
        let res = optimize_ad_module(&m, &cfg)?;
        validate_module(&res.module)?;

        let crypto_reg = res.module.funcs.get(FuncId(0)).ok_or("f0")?.body;
        let pub_reg = res.module.funcs.get(FuncId(1)).ok_or("f1")?.body;
        let crypto_after = res.module.regions.get(crypto_reg).ok_or("r0")?.nodes.len();
        let pub_after = res.module.regions.get(pub_reg).ok_or("r1")?.nodes.len();

        assert_eq!(crypto_after, crypto_nodes);
        assert!(pub_after < pub_nodes);
        assert!(res.stats.identities_folded > 0);
        assert!(res.stats.tuple_projections_folded > 0);
        assert!(res.stats.dead_nodes_eliminated > 0);
    }
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum EvalVal {
    Int(i64),
    Bool(bool),
}

fn eval_region(
    m: &ZirModule,
    rid: RegionId,
    args: &[EvalVal],
    env: &mut FastHashMap<ValueId, EvalVal>,
) -> Result<Vec<EvalVal>, &'static str> {
    let reg = m.regions.get(rid).ok_or("bad_region")?;
    for (&p, v) in reg.params.iter().zip(args.iter()) {
        env.insert(p, v.clone());
    }
    for &nid in &reg.nodes {
        let nd = m.nodes.get(nid).ok_or("bad_node")?;
        let ins = m.node_inputs(nid).unwrap_or(&[]);
        let outs = m.node_outputs(nid).unwrap_or(&[]);
        match nd.kind {
            NodeKind::Const(cid) => {
                let cv = m.const_val(cid).ok_or("bad_const")?;
                let val = match cv {
                    ConstVal::Int(i) => EvalVal::Int(i.to_i64().ok_or("big_int")?),
                    ConstVal::Bool(b) => EvalVal::Bool(*b),
                    _ => return Err("unsupported_const"),
                };
                env.insert(outs[0], val);
            }
            NodeKind::Prim(op) => {
                let a = env.get(&ins[0]).ok_or("missing_a")?.clone();
                let b = env.get(&ins[1]).ok_or("missing_b")?.clone();
                let (EvalVal::Int(x), EvalVal::Int(y)) = (a, b) else {
                    return Err("expected_int");
                };
                let v = match op {
                    PrimOp::Add => EvalVal::Int(x + y),
                    PrimOp::Mod => {
                        if y == 0 {
                            return Err("divByZero");
                        }
                        EvalVal::Int(x.rem_euclid(y))
                    }
                    PrimOp::Lt => EvalVal::Bool(x < y),
                    PrimOp::Gt => EvalVal::Bool(x > y),
                    PrimOp::Eq => EvalVal::Bool(x == y),
                    _ => return Err("unsupported_prim"),
                };
                env.insert(outs[0], v);
            }
            NodeKind::Gamma { branches } => {
                let EvalVal::Bool(pred) = env.get(&ins[0]).ok_or("missing_pred")? else {
                    return Err("pred_not_bool");
                };
                let brs = m.gamma_branches(branches).ok_or("bad_brs")?;
                let fwd: Vec<EvalVal> = ins[1..]
                    .iter()
                    .map(|v| env.get(v).cloned().ok_or("missing_fwd"))
                    .collect::<Result<_, _>>()?;
                let res = eval_region(m, brs[usize::from(*pred)], &fwd, env)?;
                for (&o, v) in outs.iter().zip(res) {
                    env.insert(o, v);
                }
            }
            NodeKind::Theta { body } => {
                let mut cur: Vec<EvalVal> = ins
                    .iter()
                    .map(|v| env.get(v).cloned().ok_or("missing_tin"))
                    .collect::<Result<_, _>>()?;
                for _ in 0..10_000 {
                    let step = eval_region(m, body, &cur, env)?;
                    let EvalVal::Bool(cont) = step[0] else {
                        return Err("cont_not_bool");
                    };
                    cur = step[1..].to_vec();
                    if !cont {
                        break;
                    }
                }
                for (&o, v) in outs.iter().zip(cur) {
                    env.insert(o, v);
                }
            }
            NodeKind::Return => {}
            _ => return Err("unsupported_node"),
        }
    }
    reg.results
        .iter()
        .map(|v| env.get(v).cloned().ok_or("missing_res"))
        .collect()
}

fn build_unrefined_mod_sum_module(use_base: bool) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let mut intern = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut pspecs = vec![
        ParamSpec {
            name: None,
            fact: int_f.clone(),
        },
        ParamSpec {
            name: None,
            fact: int_f.clone(),
        },
    ];
    if use_base {
        pspecs.push(ParamSpec {
            name: None,
            fact: int_f.clone(),
        });
    }
    let (_, root, pv) = b.begin_function(intern.intern("mod_sum"), &pspecs, true, sp)?;
    let (_, z0) = b.emit_const(root, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, base_const) = b.emit_const(root, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
    let tfacts = [int_f.clone(), int_f.clone(), int_f.clone(), int_f.clone()];
    let tspecs: Vec<ParamSpec> = tfacts
        .iter()
        .cloned()
        .map(|fact| ParamSpec { name: None, fact })
        .collect();
    let (body, bp) = b.create_region(RegionKind::ThetaBody, &tspecs)?;
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let dividend = if use_base {
        b.emit_prim(body, PrimOp::Add, &[base_const, bp[0]], int_f.clone(), sp)?
            .1
    } else {
        bp[0]
    };
    let (_, rem) = b.emit_prim(body, PrimOp::Mod, &[dividend, bp[3]], int_f.clone(), sp)?;
    let (_, next_acc) = b.emit_prim(body, PrimOp::Add, &[bp[1], rem], int_f.clone(), sp)?;
    let (_, next_j) = b.emit_prim(body, PrimOp::Add, &[bp[0], c1], int_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[next_j, bp[2]], bool_f, sp)?;
    b.set_region_results(body, &[cont, next_j, next_acc, bp[2], bp[3]])?;
    let (_, touts) = b.emit_theta(root, body, &[z0, z0, pv[0], pv[1]], &tfacts, sp)?;
    b.set_region_results(root, &[touts[1]])?;
    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn audit_s3_iv_mod_sr_preserves_negative_divisor_and_div_by_zero_parity() -> TestRes {
    for (use_base, n, expected_cases) in [
        (
            false,
            6i64,
            vec![(3i64, Ok(6i64)), (-3, Ok(6)), (0, Err("divByZero"))],
        ),
        (
            true,
            7i64,
            vec![(4i64, Ok(12i64)), (-4, Ok(12)), (0, Err("divByZero"))],
        ),
    ] {
        let orig = build_unrefined_mod_sum_module(use_base)?;
        let mut opt = orig.clone();
        assert_eq!(strength_reduce_unit_stride_mods(&mut opt)?, 1);
        validate_module(&opt)?;

        let orig_root = orig.funcs.get(FuncId(0)).ok_or("f0")?.body;
        let opt_root = opt.funcs.get(FuncId(0)).ok_or("f0")?.body;

        for (u, expected) in expected_cases {
            let mut args = vec![EvalVal::Int(n), EvalVal::Int(u)];
            if use_base {
                args.push(EvalVal::Int(5));
            }
            let r_orig = eval_region(&orig, orig_root, &args, &mut FastHashMap::default()).map(
                |v| match v[0] {
                    EvalVal::Int(x) => x,
                    EvalVal::Bool(_) => i64::MIN,
                },
            );
            let r_opt = eval_region(&opt, opt_root, &args, &mut FastHashMap::default()).map(|v| {
                match v[0] {
                    EvalVal::Int(x) => x,
                    EvalVal::Bool(_) => i64::MIN,
                }
            });
            assert_eq!(r_orig, expected, "orig mismatch for u={u}");
            assert_eq!(r_opt, expected, "opt mismatch for u={u}");
            assert_eq!(r_orig, r_opt);
        }
    }
    Ok(())
}

#[test]
fn audit_s1_ad_cleanup_reals_helper_propagation_and_strict_site_isolation() -> TestRes {
    let sp = Span::synthetic();
    let mut intern = Interner::new();
    let mut b = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let pspec = [ParamSpec {
        name: None,
        fact: f64_f.clone(),
    }];

    // Private spliced AD helper with symbol in AD_HELPER_SYM_LO..AD_HELPER_SYM_HI.
    let helper_sym = zed_intern::SymId(0x7800_0001);
    let (hfid, hroot, hpv) = b.begin_function(helper_sym, &pspec, false, sp)?;
    let (_, hz0) = b.emit_const(hroot, ConstVal::F64(CanonF64::new(0.0)), f64_f.clone(), sp)?;
    let (_, hres) = b.emit_prim(hroot, PrimOp::Add, &[hpv[0], hz0], f64_f.clone(), sp)?;
    b.set_region_results(hroot, &[hres])?;

    // Strict IEEE AD site (use_reals: false): must NOT fold x + 0.0.
    let (sfid, sroot, spv) = b.begin_function(intern.intern("strict_ad"), &pspec, true, sp)?;
    let (_, sz0) = b.emit_const(sroot, ConstVal::F64(CanonF64::new(0.0)), f64_f.clone(), sp)?;
    let (_, sres) = b.emit_prim(sroot, PrimOp::Add, &[spv[0], sz0], f64_f.clone(), sp)?;
    b.set_region_results(sroot, &[sres])?;

    // Reals AD site calling the private AD helper inside a child Gamma region.
    let (rfid, rroot, rpv) = b.begin_function(intern.intern("reals_ad"), &pspec, true, sp)?;
    let (_, btrue) = b.emit_const(
        rroot,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &pspec)?;
    let (_, call0) = b.emit_apply(
        g0,
        zed_zir::ApplyTarget::Direct(hfid),
        &[gp0[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    b.set_region_results(g0, &[call0[0]])?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &pspec)?;
    let (_, call1) = b.emit_apply(
        g1,
        zed_zir::ApplyTarget::Direct(hfid),
        &[gp1[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    b.set_region_results(g1, &[call1[0]])?;
    let (_, gouts) = b.emit_gamma(rroot, btrue, &[rpv[0]], &[g0, g1], &[f64_f], sp)?;
    b.set_region_results(rroot, &gouts)?;

    let mut m = b.finish();
    for (fid, use_reals) in [(sfid, false), (rfid, true)] {
        m.ad_sites.push(ZirAdSite {
            func: fid,
            primal_func: fid,
            kind: ZirAdKind::Jvp,
            axis: 0,
            use_reals,
            kinks_zero: false,
            checkpoints: None,
            steps: None,
            lowered: true,
        });
    }
    let cfg = AdOptConfig {
        mode: JvpMode::Reals,
        fold_tuple_projections: true,
        eliminate_dead_nodes: true,
    };
    let out = optimize_ad_module(&m, &cfg)?;
    validate_module(&out.module)?;
    // Helper folded x + 0.0 under Reals; strict_ad preserved x + 0.0 under StrictIeee.
    assert_eq!(
        out.module
            .regions
            .get(out.module.funcs.get(hfid).ok_or("h")?.body)
            .ok_or("hr")?
            .nodes
            .len(),
        0
    );
    assert_eq!(
        out.module
            .regions
            .get(out.module.funcs.get(sfid).ok_or("s")?.body)
            .ok_or("sr")?
            .nodes
            .len(),
        2
    );
    Ok(())
}
