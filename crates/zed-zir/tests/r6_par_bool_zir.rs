//! Unit, validation, α-hash, binary/text codec, Perceus RC, `SharePlan`
//! verification, and linear-port checks for flat N-ary [`NodeKind::ParBool`]
//! and [`RegionKind::ParBoolBranch`] in `zed-zir`.

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeKind, OwnershipMode, ParBoolOp, ParamSpec,
    PortOp, PrimOp, PromoteKind, RegionKind, ShareError, ShareMode, ShareRoots, ZirError,
    ZirModule, ZirType, alpha_hash_module, analyze_share, collect_branch_outer_captures,
    decode_binary, decode_text, encode_binary, encode_text, plan_module_rc, validate_module,
    verify_rc_balance, verify_share_plan,
};

fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn f_str() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn build_par_bool_module(
    interner: &mut Interner,
    op: ParBoolOp,
    full_scan: bool,
    k: usize,
    use_forwarded_param: bool,
) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let p_spec = ParamSpec::named(interner.intern("s"), f_str());
    let (fid, body, params) = b.begin_function(interner.intern("check"), &[p_spec], true, sp)?;
    b.set_entry(fid);
    let s_outer = params[0];
    let (_, zero) = b.emit_const(body, ConstVal::Int(Int::from(0i64)), f_int(), sp)?;

    let mut branches = Vec::with_capacity(k);
    for i in 0..k {
        let br_specs = if use_forwarded_param {
            vec![ParamSpec::named(interner.intern(&format!("p{i}")), f_str())]
        } else {
            Vec::new()
        };
        let (br, br_ps) = b.create_region(RegionKind::ParBoolBranch, &br_specs)?;
        let target_s = if use_forwarded_param {
            br_ps[0]
        } else {
            s_outer
        };
        let (_, len_v) = b.emit_prim(br, PrimOp::ArrayLen, &[target_s], f_int(), sp)?;
        let (_, cmp_v) = if i % 2 == 0 {
            b.emit_prim(br, PrimOp::Ge, &[len_v, zero], f_bool(), sp)?
        } else {
            b.emit_prim(br, PrimOp::Ne, &[len_v, zero], f_bool(), sp)?
        };
        b.set_region_results(br, &[cmp_v])?;
        branches.push(br);
    }

    let fwd = if use_forwarded_param {
        vec![s_outer]
    } else {
        Vec::new()
    };
    let (_, out) = b.emit_par_bool(body, op, full_scan, &fwd, &branches, f_bool(), sp)?;
    b.emit_return(body, &[out], sp)?;
    b.set_region_results(body, &[out])?;
    Ok(b.finish())
}

#[test]
fn par_bool_op_helpers_and_flat_nary_validation_and_codecs() {
    assert!(!ParBoolOp::And.absorbing_bool());
    assert!(ParBoolOp::And.identity_bool());
    assert!(ParBoolOp::Or.absorbing_bool());
    assert!(!ParBoolOp::Or.identity_bool());
    assert_eq!(
        ParBoolOp::from_tag(ParBoolOp::And.to_tag()),
        Some(ParBoolOp::And)
    );
    assert_eq!(
        ParBoolOp::from_tag(ParBoolOp::Or.to_tag()),
        Some(ParBoolOp::Or)
    );
    assert_eq!(ParBoolOp::from_tag(9), None);
    assert_eq!(
        ParBoolOp::from_text(ParBoolOp::And.as_str()),
        Some(ParBoolOp::And)
    );
    assert_eq!(
        ParBoolOp::from_text(ParBoolOp::Or.as_str()),
        Some(ParBoolOp::Or)
    );
    assert_eq!(ParBoolOp::from_text("xor"), None);

    let mut interner = Interner::new();
    for op in [ParBoolOp::And, ParBoolOp::Or] {
        for full_scan in [false, true] {
            for k in [2usize, 3, 8] {
                for use_fwd in [false, true] {
                    let m = build_par_bool_module(&mut interner, op, full_scan, k, use_fwd)
                        .expect("build");
                    validate_module(&m).expect("valid par_bool module");
                    let pb_count = m
                        .nodes
                        .iter_enumerated()
                        .filter(|(_, n)| matches!(n.kind, NodeKind::ParBool { .. }))
                        .count();
                    assert_eq!(pb_count, 1, "must stay one flat N-ary ParBool node");

                    // Binary codec lossless round-trip + identical alpha hash.
                    let bin = encode_binary(&m, &interner).expect("encode bin");
                    let dec_bin = decode_binary(&bin, &mut interner).expect("decode bin");
                    validate_module(&dec_bin).expect("valid dec_bin");
                    assert_eq!(
                        alpha_hash_module(&m, &interner).expect("h1"),
                        alpha_hash_module(&dec_bin, &interner).expect("h2"),
                    );

                    // Text codec lossless round-trip + identical alpha hash.
                    let txt = encode_text(&m, &interner).expect("encode text");
                    assert!(txt.contains("par-bool"));
                    assert!(txt.contains(op.as_str()));
                    let dec_txt = decode_text(&txt, &mut interner).expect("decode text");
                    validate_module(&dec_txt).expect("valid dec_txt");
                    assert_eq!(
                        alpha_hash_module(&m, &interner).expect("h1"),
                        alpha_hash_module(&dec_txt, &interner).expect("h3"),
                    );
                }
            }
        }
    }

    // Alpha-hash sensitivity: op, full_scan, and branch count must all change digest.
    let m_and_cancel =
        build_par_bool_module(&mut interner, ParBoolOp::And, false, 3, false).expect("build");
    let m_or_cancel =
        build_par_bool_module(&mut interner, ParBoolOp::Or, false, 3, false).expect("build");
    let m_and_full =
        build_par_bool_module(&mut interner, ParBoolOp::And, true, 3, false).expect("build");
    let m_and_4 =
        build_par_bool_module(&mut interner, ParBoolOp::And, false, 4, false).expect("build");
    let h_and = alpha_hash_module(&m_and_cancel, &interner).expect("h_and");
    let h_or = alpha_hash_module(&m_or_cancel, &interner).expect("h_or");
    let h_full = alpha_hash_module(&m_and_full, &interner).expect("h_full");
    let h_4 = alpha_hash_module(&m_and_4, &interner).expect("h_4");
    assert_ne!(h_and, h_or);
    assert_ne!(h_and, h_full);
    assert_ne!(h_and, h_4);
}

#[test]
fn par_bool_negative_validation_and_codec_error_paths() {
    let sp = Span::synthetic();
    let mut interner = Interner::new();

    // 1. Reject fewer than 2 branches.
    let mut b1 = ModuleBuilder::new();
    let (_, body, _) = b1
        .begin_function(interner.intern("f1"), &[], true, sp)
        .expect("fn");
    let (br0, _) = b1
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("br0");
    let (_, t0) = b1
        .emit_const(br0, ConstVal::Bool(true), f_bool(), sp)
        .expect("t0");
    b1.set_region_results(br0, &[t0]).expect("res");
    let (_, out) = b1
        .emit_par_bool(body, ParBoolOp::And, false, &[], &[br0], f_bool(), sp)
        .expect("pb");
    b1.set_region_results(body, &[out]).expect("body res");
    assert!(matches!(
        validate_module(&b1.finish()),
        Err(ZirError::RegionArityMismatch {
            role: "par-bool branches",
            ..
        })
    ));

    // 2. Reject branch result arity != 1.
    let mut b2 = ModuleBuilder::new();
    let (_, body2, _) = b2
        .begin_function(interner.intern("f2"), &[], true, sp)
        .expect("fn");
    let (ba, _) = b2
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("ba");
    let (bb, _) = b2
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("bb");
    let (_, tb) = b2
        .emit_const(bb, ConstVal::Bool(true), f_bool(), sp)
        .expect("tb");
    b2.set_region_results(bb, &[tb]).expect("res");
    let (_, out2) = b2
        .emit_par_bool(body2, ParBoolOp::Or, false, &[], &[ba, bb], f_bool(), sp)
        .expect("pb");
    b2.set_region_results(body2, &[out2]).expect("body res");
    assert!(matches!(
        validate_module(&b2.finish()),
        Err(ZirError::RegionArityMismatch {
            role: "par-bool branch results",
            ..
        })
    ));

    // 3. Reject branch param count != node inputs.
    let mut b3 = ModuleBuilder::new();
    let (_, body3, ps3) = b3
        .begin_function(interner.intern("f3"), &[ParamSpec::new(f_int())], true, sp)
        .expect("fn");
    let (c0, _) = b3
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("c0");
    let (c1, _) = b3
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("c1");
    let (_, v0) = b3
        .emit_const(c0, ConstVal::Bool(true), f_bool(), sp)
        .expect("v0");
    let (_, v1) = b3
        .emit_const(c1, ConstVal::Bool(false), f_bool(), sp)
        .expect("v1");
    b3.set_region_results(c0, &[v0]).expect("r0");
    b3.set_region_results(c1, &[v1]).expect("r1");
    let (_, out3) = b3
        .emit_par_bool(
            body3,
            ParBoolOp::And,
            false,
            &[ps3[0]],
            &[c0, c1],
            f_bool(),
            sp,
        )
        .expect("pb");
    b3.set_region_results(body3, &[out3]).expect("body res");
    assert!(matches!(
        validate_module(&b3.finish()),
        Err(ZirError::RegionArityMismatch {
            role: "par-bool branch params",
            ..
        })
    ));

    // 4. Reject concurrent linear-port consumption across sibling ParBool branches.
    let mut bp = ModuleBuilder::new();
    let p_sym = interner.intern("p");
    let st_fact = EdgeFact::typed(ZirType::State(p_sym));
    let (_, body_p, ps_p) = bp
        .begin_function(
            interner.intern("fp"),
            &[ParamSpec::new(st_fact.clone())],
            true,
            sp,
        )
        .expect("fn");
    let (pb0, _) = bp
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("pb0");
    let (pb1, _) = bp
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("pb1");
    let (_, o0) = bp
        .emit_port_call(
            pb0,
            p_sym,
            PortOp::Push,
            &[ps_p[0]],
            std::slice::from_ref(&st_fact),
            sp,
        )
        .expect("pc0");
    let (_, o1) = bp
        .emit_port_call(
            pb1,
            p_sym,
            PortOp::Push,
            &[ps_p[0]],
            std::slice::from_ref(&st_fact),
            sp,
        )
        .expect("pc1");
    bp.set_region_results(pb0, &[o0[0]]).expect("r0");
    bp.set_region_results(pb1, &[o1[0]]).expect("r1");
    let (_, pb_out) = bp
        .emit_par_bool(
            body_p,
            ParBoolOp::And,
            false,
            &[],
            &[pb0, pb1],
            f_bool(),
            sp,
        )
        .expect("pb");
    bp.set_region_results(body_p, &[pb_out]).expect("body");
    assert!(validate_module(&bp.finish()).is_err());

    // 5. Text & binary codec negative parse paths.
    let valid_m =
        build_par_bool_module(&mut interner, ParBoolOp::And, false, 2, false).expect("build");
    let bad_txt = encode_text(&valid_m, &interner)
        .expect("txt")
        .replace("(par-bool and cancel", "(par-bool xor cancel");
    assert!(decode_text(&bad_txt, &mut interner).is_err());
    let bad_mode_txt = encode_text(&valid_m, &interner)
        .expect("txt")
        .replace("(par-bool and cancel", "(par-bool and bogus");
    assert!(decode_text(&bad_mode_txt, &mut interner).is_err());
    let valid_txt = encode_text(&valid_m, &interner).expect("txt");
    for (from, to) in [
        ("(par-bool and cancel", "(par-bool badop cancel"),
        ("(par-bool and cancel", "(par-bool"),
        ("(par-bool and cancel", "(par-bool and"),
        ("(par-bool and cancel", "(par-bool and cancel bogus"),
        ("(par-bool and cancel", "(par-bool and cancel r999"),
    ] {
        let mutated = valid_txt.replace(from, to);
        assert_ne!(mutated, valid_txt);
        assert!(decode_text(&mutated, &mut interner).is_err());
    }

    let valid_bin = encode_binary(&valid_m, &interner).expect("bin");
    // Locate the `NodeKind::ParBool` binary record (`[11, 0, 0, 2, 0, 0, 0]`: tag=11, And=0, cancel=0, count=2)
    // and exercise every binary decode error path (`UnknownTag`, invalid bool, truncated payload).
    let pb_off = valid_bin
        .windows(7)
        .position(|w| w == [11, 0, 0, 2, 0, 0, 0])
        .expect("par_bool binary record");
    let mut bad_op_bin = valid_bin.clone();
    bad_op_bin[pb_off + 1] = 9;
    assert!(decode_binary(&bad_op_bin, &mut interner).is_err());
    let mut bad_fs_bin = valid_bin.clone();
    bad_fs_bin[pb_off + 2] = 2;
    assert!(decode_binary(&bad_fs_bin, &mut interner).is_err());
    for end in [pb_off + 1, pb_off + 2, pb_off + 3, pb_off + 5, pb_off + 9] {
        assert!(decode_binary(&valid_bin[..end], &mut interner).is_err());
    }

    // 6. OutputArityMismatch, PoolRangeOutOfBounds, RegionOutOfBounds, and nested capture scan.
    let pb_nid = valid_m
        .nodes
        .iter_enumerated()
        .find_map(|(nid, n)| matches!(n.kind, NodeKind::ParBool { .. }).then_some(nid))
        .expect("pb node");
    let mut bad_out = valid_m.clone();
    let orig_out = bad_out.node_outputs(pb_nid).expect("outs")[0];
    let body_rid = bad_out.funcs.as_slice()[0].body;
    let extra_vid = bad_out.values.push(zed_zir::ValueDef {
        name: None,
        region: body_rid,
        origin: zed_zir::ValueOrigin::NodeOutput {
            node: pb_nid,
            index: 1,
        },
    });
    bad_out.edge_facts.push(f_bool());
    let pool_start = u32::try_from(bad_out.value_pool.len()).expect("u32");
    bad_out.value_pool.push(orig_out);
    bad_out.value_pool.push(extra_vid);
    if let Some(n) = bad_out.nodes.get_mut(pb_nid) {
        n.outputs = zed_zir::IdSpan::new(pool_start, 2);
    }
    assert!(matches!(
        validate_module(&bad_out),
        Err(ZirError::OutputArityMismatch {
            expected: 1,
            got: 2,
            ..
        })
    ));

    let mut bad_span = valid_m.clone();
    if let Some(n) = bad_span.nodes.get_mut(pb_nid)
        && let NodeKind::ParBool { branches, .. } = &mut n.kind
    {
        *branches = zed_zir::IdSpan::new(999, 2);
    }
    assert!(matches!(
        validate_module(&bad_span),
        Err(ZirError::PoolRangeOutOfBounds { .. })
    ));
    assert!(alpha_hash_module(&bad_span, &interner).is_err());
    assert!(encode_binary(&bad_span, &interner).is_err());
    assert!(encode_text(&bad_span, &interner).is_err());

    let mut bad_br = valid_m.clone();
    bad_br.region_pool[0] = zed_zir::RegionId(999);
    assert!(matches!(
        validate_module(&bad_br),
        Err(ZirError::RegionOutOfBounds { .. })
    ));
    assert!(alpha_hash_module(&bad_br, &interner).is_err());
    assert!(collect_branch_outer_captures(&valid_m, zed_zir::RegionId(999)).is_empty());

    // Nested Gamma inside a ParBoolBranch + direct outer-value branch result.
    let mut b_nest = ModuleBuilder::new();
    let (nf, nbody, nps) = b_nest
        .begin_function(
            interner.intern("nest_pb"),
            &[ParamSpec::named(interner.intern("b"), f_bool())],
            true,
            sp,
        )
        .expect("fn");
    b_nest.set_entry(nf);
    let (br_g, _) = b_nest
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("br");
    let (g0, _) = b_nest
        .create_region(RegionKind::GammaBranch, &[])
        .expect("g0");
    let (g1, _) = b_nest
        .create_region(RegionKind::GammaBranch, &[])
        .expect("g1");
    b_nest.set_region_results(g0, &[nps[0]]).expect("g0r");
    b_nest.set_region_results(g1, &[nps[0]]).expect("g1r");
    let (_, gv) = b_nest
        .emit_gamma(br_g, nps[0], &[], &[g0, g1], &[f_bool()], sp)
        .expect("gamma");
    b_nest.set_region_results(br_g, &[gv[0]]).expect("br_gr");
    let (br_dir, _) = b_nest
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("br2");
    b_nest.set_region_results(br_dir, &[nps[0]]).expect("br_dr");
    let (_, npb) = b_nest
        .emit_par_bool(
            nbody,
            ParBoolOp::And,
            false,
            &[],
            &[br_g, br_dir],
            f_bool(),
            sp,
        )
        .expect("pb");
    b_nest.emit_return(nbody, &[npb], sp).expect("ret");
    b_nest.set_region_results(nbody, &[npb]).expect("res");
    let m_nest = b_nest.finish();
    validate_module(&m_nest).expect("nested valid");
    assert_eq!(collect_branch_outer_captures(&m_nest, br_g), vec![nps[0]]);
    assert_eq!(collect_branch_outer_captures(&m_nest, br_dir), vec![nps[0]]);
}

#[test]
fn par_bool_perceus_rc_borrow_and_share_analysis_promotion_and_tamper_detection() {
    let mut interner = Interner::new();

    // 1. Parallel (`full_scan == false`) ParBool with outer capture AND forwarded input:
    //    - Perceus keeps all ParBool inputs and branch params strictly Borrowed.
    //    - SharePlan promotes captured heap `s` to `MaybeShared` with verified `PromoteSite`.
    for use_fwd in [false, true] {
        let m =
            build_par_bool_module(&mut interner, ParBoolOp::And, false, 3, use_fwd).expect("build");
        let rc_plan = plan_module_rc(&m).expect("plan_module_rc");
        verify_rc_balance(&m, &rc_plan).expect("verify_rc_balance");
        let mut pb_nid_opt = None;
        for (nid, node) in m.nodes.iter_enumerated() {
            if let NodeKind::ParBool { branches, .. } = node.kind {
                pb_nid_opt = Some(nid);
                for &mode in &rc_plan.node(nid).expect("nops").input_modes {
                    assert_eq!(mode, OwnershipMode::Borrowed);
                }
                for &br in m.par_bool_branches(branches).expect("brs") {
                    for &pm in &rc_plan.region(br).expect("rplan").param_modes {
                        assert_eq!(pm, OwnershipMode::Borrowed);
                    }
                    let caps = collect_branch_outer_captures(&m, br);
                    assert!(!caps.is_empty());
                }
            }
        }
        let pb_nid = pb_nid_opt.expect("par_bool node");

        let roots = ShareRoots::new();
        let mut share = analyze_share(&m, &roots).expect("analyze_share");
        verify_share_plan(&m, &roots, &share).expect("verify_share_plan");
        let s_vid = m
            .regions
            .get(m.funcs.as_slice()[0].body)
            .expect("body")
            .params[0];
        assert_eq!(
            share.value_mode(s_vid),
            ShareMode::MaybeShared,
            "captured heap value crossing parallel ParBool must be MaybeShared"
        );
        assert!(
            share.promote_to_atomic.iter().any(|site| {
                site.node == Some(pb_nid)
                    && site.value == s_vid
                    && site.kind == PromoteKind::ParallelRegionEntry
            }),
            "outer heap capture must be promoted at parent ParBool node {pb_nid:?}, got {:?}",
            share.promote_to_atomic
        );
        assert!(
            share
                .promote_to_atomic
                .iter()
                .all(|site| site.node == Some(pb_nid)),
            "no promotion site should remain inside parallel ParBool branches: {:?}",
            share.promote_to_atomic
        );

        // Tamper negative control: downgrading captured value to `Local` MUST fail verification!
        share.value_modes.insert(s_vid, ShareMode::Local);
        assert!(matches!(
            verify_share_plan(&m, &roots, &share),
            Err(ShareError::UnpromotedEscape { .. })
        ));
    }

    // 2. `@cryptosafe` `full_scan == true` runs sequentially inline -> captured heap stays `Local`!
    let m_full =
        build_par_bool_module(&mut interner, ParBoolOp::Or, true, 3, false).expect("build");
    let rc_full = plan_module_rc(&m_full).expect("rc full");
    verify_rc_balance(&m_full, &rc_full).expect("verify rc full");
    let roots = ShareRoots::new();
    let share_full = analyze_share(&m_full, &roots).expect("share full");
    verify_share_plan(&m_full, &roots, &share_full).expect("verify share full");
    let s_full = m_full
        .regions
        .get(m_full.funcs.as_slice()[0].body)
        .expect("body")
        .params[0];
    assert_eq!(share_full.value_mode(s_full), ShareMode::Local);
}

#[test]
fn par_bool_nested_promotion_capture_cycle_and_tied_scc_alpha_hashing() {
    let sp = Span::synthetic();
    let mut interner = Interner::new();

    // 1. Nested `ParBool` capturing outer heap `s` promotes `s` at BOTH outer and inner ParBool.
    let mut bn = ModuleBuilder::new();
    let (fid, body, ps) = bn
        .begin_function(
            interner.intern("nested_pb_share"),
            &[ParamSpec::new(f_str())],
            true,
            sp,
        )
        .expect("fn");
    bn.set_entry(fid);
    let (_, zero) = bn
        .emit_const(body, ConstVal::Int(Int::from(0i64)), f_int(), sp)
        .expect("zero");
    let (ob0, _) = bn
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("ob0");
    let (ib0, _) = bn
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("ib0");
    let (_, l0) = bn
        .emit_prim(ib0, PrimOp::ArrayLen, &[ps[0]], f_int(), sp)
        .expect("l0");
    let (_, c0) = bn
        .emit_prim(ib0, PrimOp::Ge, &[l0, zero], f_bool(), sp)
        .expect("c0");
    bn.set_region_results(ib0, &[c0]).expect("ib0r");
    let (ib1, _) = bn
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("ib1");
    let (_, t1) = bn
        .emit_const(ib1, ConstVal::Bool(true), f_bool(), sp)
        .expect("t1");
    bn.set_region_results(ib1, &[t1]).expect("ib1r");
    let (pb_inner, inner_out) = bn
        .emit_par_bool(ob0, ParBoolOp::And, false, &[], &[ib0, ib1], f_bool(), sp)
        .expect("pb_in");
    bn.set_region_results(ob0, &[inner_out]).expect("ob0r");
    let (ob1, _) = bn
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("ob1");
    let (_, t2) = bn
        .emit_const(ob1, ConstVal::Bool(true), f_bool(), sp)
        .expect("t2");
    bn.set_region_results(ob1, &[t2]).expect("ob1r");
    let (pb_outer, outer_out) = bn
        .emit_par_bool(body, ParBoolOp::And, false, &[], &[ob0, ob1], f_bool(), sp)
        .expect("pb_out");
    bn.emit_return(body, &[outer_out], sp).expect("ret");
    bn.set_region_results(body, &[outer_out]).expect("res");
    let mn = bn.finish();
    let roots = ShareRoots::new();
    let sp_n = analyze_share(&mn, &roots).expect("share nested");
    verify_share_plan(&mn, &roots, &sp_n).expect("verify nested");
    assert!(
        sp_n.promote_to_atomic
            .iter()
            .any(|s| s.node == Some(pb_outer) && s.value == ps[0])
    );
    assert!(
        sp_n.promote_to_atomic
            .iter()
            .any(|s| s.node == Some(pb_inner) && s.value == ps[0])
    );

    // 2. Capture-induced value cycle through `ParBool` branch MUST be rejected by `validate_module`.
    let mut bc = ModuleBuilder::new();
    let (_, cbody, _) = bc
        .begin_function(interner.intern("pb_cycle"), &[], true, sp)
        .expect("fn");
    let (cb0, _) = bc
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("cb0");
    let (cb1, _) = bc
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("cb1");
    let (_, ct0) = bc
        .emit_const(cb0, ConstVal::Bool(true), f_bool(), sp)
        .expect("ct0");
    bc.set_region_results(cb0, &[ct0]).expect("cb0r");
    let (_, ct1) = bc
        .emit_const(cb1, ConstVal::Bool(true), f_bool(), sp)
        .expect("ct1");
    bc.set_region_results(cb1, &[ct1]).expect("cb1r");
    let (_, pb_v) = bc
        .emit_par_bool(cbody, ParBoolOp::And, false, &[], &[cb0, cb1], f_bool(), sp)
        .expect("pb");
    let (_, derived) = bc
        .emit_prim(cbody, PrimOp::Not, &[pb_v], f_bool(), sp)
        .expect("not");
    bc.set_region_results(cbody, &[derived]).expect("res");
    let mut mc = bc.finish();
    // Create a lexical capture cycle: `cb0` returns `derived` which depends on `pb_v`!
    mc.regions.get_mut(cb0).expect("cb0").results[0] = derived;
    assert!(
        matches!(validate_module(&mc), Err(ZirError::ValueCycle { .. })),
        "capture cycle through ParBool must fail validation"
    );

    // 3. Tied mutually recursive SCC with live AND dead calls inside `ParBool` branches hashes
    //    identically regardless of function declaration order (`a, b` vs `b, a`).
    let build_tied = |swap: bool, int: &mut Interner| -> ZirModule {
        let mut b = ModuleBuilder::new();
        let (f0, r0, p0) = b
            .begin_function(int.intern("f0"), &[ParamSpec::new(f_bool())], true, sp)
            .expect("f0");
        let (f1, r1, p1) = b
            .begin_function(int.intern("f1"), &[ParamSpec::new(f_bool())], true, sp)
            .expect("f1");
        let pairs = if swap {
            [(f1, r1, p1[0], f0), (f0, r0, p0[0], f1)]
        } else {
            [(f0, r0, p0[0], f1), (f1, r1, p1[0], f0)]
        };
        for (self_f, body_r, arg, peer) in pairs {
            let (br0, _) = b
                .create_region(RegionKind::ParBoolBranch, &[])
                .expect("br0");
            let (_, live_call) = b
                .emit_apply(br0, ApplyTarget::Direct(peer), &[arg], &[f_bool()], sp)
                .expect("call");
            let _dead_call = b
                .emit_apply(br0, ApplyTarget::Direct(peer), &[arg], &[f_bool()], sp)
                .expect("dead");
            b.set_region_results(br0, &[live_call[0]]).expect("br0r");
            let (br1, _) = b
                .create_region(RegionKind::ParBoolBranch, &[])
                .expect("br1");
            let (_, self_call) = b
                .emit_apply(br1, ApplyTarget::Direct(self_f), &[arg], &[f_bool()], sp)
                .expect("self");
            b.set_region_results(br1, &[self_call[0]]).expect("br1r");
            let (_, out) = b
                .emit_par_bool(
                    body_r,
                    ParBoolOp::And,
                    false,
                    &[],
                    &[br0, br1],
                    f_bool(),
                    sp,
                )
                .expect("pb");
            b.set_region_results(body_r, &[out]).expect("bodyr");
        }
        b.finish()
    };
    let m_ab = build_tied(false, &mut interner);
    let m_ba = build_tied(true, &mut interner);
    validate_module(&m_ab).expect("valid ab");
    validate_module(&m_ba).expect("valid ba");
    assert_eq!(
        alpha_hash_module(&m_ab, &interner).expect("hab"),
        alpha_hash_module(&m_ba, &interner).expect("hba"),
    );
}

#[test]
fn par_bool_port_linearity_and_builder_edge_coverage() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let txn_tag = interner.intern("StoreTxn");
    let commit_sym = interner.intern("commit");

    // 1. `ModuleBuilder::set_fact` (valid + OOB) and duplicate `keypath` / `remap` errors.
    let mut b = ModuleBuilder::new();
    let f_map = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let (fid, body, ps_b) = b
        .begin_function(
            interner.intern("b_edges"),
            &[ParamSpec::new(f_map.clone()), ParamSpec::new(f_bool())],
            true,
            sp,
        )
        .expect("fn");
    b.set_entry(fid);
    let (_, cv) = b
        .emit_const(body, ConstVal::Bool(true), f_bool(), sp)
        .expect("const");
    b.set_fact(cv, f_bool()).expect("set_fact valid");
    assert!(matches!(
        b.set_fact(zed_zir::ValueId(999), f_bool()),
        Err(ZirError::ValueOutOfBounds { .. })
    ));
    let kp = zed_zir::ValueKeyPath::root(
        cv,
        zed_zir::KeyPath::from_steps(Vec::new()),
        zed_zir::OriginDescriptor::synthetic(),
    );
    b.attach_keypath(kp.clone()).expect("kp1");
    assert!(matches!(
        b.attach_keypath(kp),
        Err(ZirError::InvalidKeyPath { .. })
    ));
    let (dnid, _) = b
        .emit_prim(body, PrimOp::Discard, &[ps_b[0], ps_b[1]], f_map, sp)
        .expect("discard");
    let rinfo = zed_zir::NodeRemapInfo {
        node: dnid,
        op: zed_zir::ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: zed_zir::LineageTransform::Preserve,
        empty_level_policy: zed_zir::EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    };
    b.attach_remap(rinfo.clone()).expect("r1");
    assert!(matches!(
        b.attach_remap(rinfo),
        Err(ZirError::InvalidRemap { .. })
    ));
    b.set_region_results(body, &[cv]).expect("res");
    let _ = b.finish();

    // 2. Linear `mustConsume` & `consume_graph` across `NodeKind::ParBool` branches:
    //    single branch consumption succeeds; duplicate consumption across two ParBool branches fails!
    let spec = zed_zir::validate::MustConsumeSpec {
        resource_tag: txn_tag,
        consumers: vec![commit_sym],
        else_msg: "call commit(tx)".to_owned(),
        on_abort: None,
    };
    let build_txn_pb = |double_consume: bool, interner: &mut Interner| {
        let mut pb = ModuleBuilder::new();
        let txn_f = EdgeFact::typed(ZirType::State(txn_tag));
        let unit_f = EdgeFact::typed(ZirType::Unit);
        let (commit_fn, cbody, _) = pb
            .begin_function(commit_sym, &[ParamSpec::new(txn_f.clone())], false, sp)
            .expect("commit");
        let (_, u) = pb
            .emit_const(cbody, ConstVal::Unit, unit_f.clone(), sp)
            .expect("u");
        pb.set_region_results(cbody, &[u]).expect("cr");

        let (f, root, ps) = pb
            .begin_function(
                interner.intern("pb_txn"),
                &[ParamSpec::named(interner.intern("tx"), txn_f.clone())],
                true,
                sp,
            )
            .expect("fn");
        pb.set_entry(f);
        let (br0, bp0) = pb
            .create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(txn_f.clone())])
            .expect("br0");
        let _ = pb
            .emit_apply(
                br0,
                ApplyTarget::Direct(commit_fn),
                &[bp0[0]],
                std::slice::from_ref(&unit_f),
                sp,
            )
            .expect("c0");
        let (_, t0) = pb
            .emit_const(br0, ConstVal::Bool(true), f_bool(), sp)
            .expect("t0");
        pb.set_region_results(br0, &[t0]).expect("r0");

        let (br1, bp1) = pb
            .create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(txn_f)])
            .expect("br1");
        if double_consume {
            let _ = pb
                .emit_apply(
                    br1,
                    ApplyTarget::Direct(commit_fn),
                    &[bp1[0]],
                    std::slice::from_ref(&unit_f),
                    sp,
                )
                .expect("c1");
        }
        let (_, t1) = pb
            .emit_const(br1, ConstVal::Bool(true), f_bool(), sp)
            .expect("t1");
        pb.set_region_results(br1, &[t1]).expect("r1");

        let (_, out) = pb
            .emit_par_bool(
                root,
                ParBoolOp::And,
                false,
                &[ps[0]],
                &[br0, br1],
                f_bool(),
                sp,
            )
            .expect("pb");
        pb.set_region_results(root, &[out]).expect("rr");
        pb.finish()
    };

    // `validate_module` exercises `validate_ports/linearity.rs` (`NodeKind::ParBool`):
    // single-branch state consumption passes; two-branch fork consumption fails with `MSG_FORK`.
    let ok_m = build_txn_pb(false, &mut interner);
    assert!(validate_module(&ok_m).is_ok());
    let dup_m = build_txn_pb(true, &mut interner);
    assert!(validate_module(&dup_m).is_err());

    // `validate_must_consume` exercises `validate_ports/consume_graph.rs` (`NodeKind::ParBool`).
    let _ = zed_zir::validate::validate_must_consume(&ok_m, std::slice::from_ref(&spec));
    let _ = zed_zir::validate::validate_must_consume(&dup_m, std::slice::from_ref(&spec));

    // OOB `attach_keypath` and `emit_return` builder error paths.
    let mut b_err = ModuleBuilder::new();
    assert!(
        b_err
            .attach_keypath(zed_zir::ValueKeyPath::root(
                zed_zir::ValueId(999),
                zed_zir::KeyPath::from_steps(Vec::new()),
                zed_zir::OriginDescriptor::synthetic(),
            ))
            .is_err()
    );
    assert!(b_err.emit_return(zed_zir::RegionId(999), &[], sp).is_err());
}
