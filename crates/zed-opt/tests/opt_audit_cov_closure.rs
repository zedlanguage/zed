//! Coverage closure integration tests for `zed-opt` (`contify_scc`, `fold_plan_lower`, `converge`).

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration test fixtures"
)]

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::fold_plan_lower::apply_fold_plans;
use zed_opt::{ContifySccConfig, ConvergeConfig, Determinism, contify_scc_module, converge_module};
use zed_span::Span;
use zed_zir::par_fold_flags::{self as pf, ParFoldFlags};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType,
};

fn sp() -> Span {
    Span::synthetic()
}
fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn arr_i_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn map_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

#[test]
fn contify_scc_verify_after_false_and_fold_plan_invalid_opcode() {
    let mut b = ModuleBuilder::new();
    let mut intern = Interner::new();
    let (fa, ba, pa) = b
        .begin_function(
            intern.intern("ping"),
            &[ParamSpec::new(int_f())],
            true,
            sp(),
        )
        .expect("fa");
    let (fb, bb, pb) = b
        .begin_function(
            intern.intern("pong"),
            &[ParamSpec::new(int_f())],
            true,
            sp(),
        )
        .expect("fb");
    let (_, c0a) = b
        .emit_const(ba, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("c0a");
    let (_, c1a) = b
        .emit_const(ba, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("c1a");
    let (_, pga) = b
        .emit_prim(ba, PrimOp::Le, &[pa[0], c0a], bool_f(), sp())
        .expect("pga");
    let (ba0, bp0) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])
        .expect("ba0");
    let (_, dec_a) = b
        .emit_prim(ba0, PrimOp::Sub, &[bp0[0], c1a], int_f(), sp())
        .expect("da");
    let (_, call_b) = b
        .emit_apply(ba0, ApplyTarget::Direct(fb), &[dec_a], &[int_f()], sp())
        .expect("cb");
    b.set_region_results(ba0, &[call_b[0]]).expect("ba0r");
    let (ba1, bp1) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])
        .expect("ba1");
    b.set_region_results(ba1, &[bp1[0]]).expect("ba1r");
    let (_, ga) = b
        .emit_gamma(ba, pga, &[pa[0]], &[ba0, ba1], &[int_f()], sp())
        .expect("ga");
    b.set_region_results(ba, &[ga[0]]).expect("bar");
    let (_, call_a) = b
        .emit_apply(bb, ApplyTarget::Direct(fa), &[pb[0]], &[int_f()], sp())
        .expect("ca");
    b.set_region_results(bb, &[call_a[0]]).expect("bbr");
    let m = b.finish();
    let cfg = ContifySccConfig {
        verify_after: false,
        ..ContifySccConfig::default()
    };
    let res = contify_scc_module(&m, &intern, &cfg).expect("contify");
    assert_eq!(res.stats.sccs_contified, 1);

    let mut b2 = ModuleBuilder::new();
    let mut intern2 = Interner::new();
    let (_, f2, p2) = b2
        .begin_function(
            intern2.intern("bad_pf"),
            &[ParamSpec::new(arr_i_f())],
            true,
            sp(),
        )
        .expect("f2");
    let bad_flags = ParFoldFlags {
        op: 15,
        policy: pf::policy::CANONICAL_TREE,
        carrier: pf::carrier::AUTO,
        empty_returns_atom: false,
    };
    let (_, fc) = b2
        .emit_const(
            f2,
            ConstVal::Int(Int::from(bad_flags.encode())),
            int_f(),
            sp(),
        )
        .expect("fc");
    let (_, pf_out) = b2
        .emit_prim(f2, PrimOp::ParFold, &[p2[0], fc], int_f(), sp())
        .expect("pf");
    b2.set_region_results(f2, &[pf_out]).expect("f2r");
    let mut m2 = b2.finish();
    assert!(apply_fold_plans(&mut m2, Determinism::BitIdentical).is_err());
}

fn emit_bare_map_get_converge(
    use_gamma: bool,
    use_theta: bool,
    use_map_make: bool,
) -> (ZirModule, Interner) {
    let mut b = ModuleBuilder::new();
    let mut intern = Interner::new();
    let oob_sym = intern.intern("outOfBounds");
    let ps = [ParamSpec::new(arr_i_f()), ParamSpec::new(int_f())];
    let (step_fid, sb, spm) = b
        .begin_function(intern.intern("step"), &ps, true, sp())
        .expect("sf");
    let (eb, eps) = b.create_region(RegionKind::ElseBody, &ps).expect("eb");
    let (_, got) = b
        .emit_prim(eb, PrimOp::ArrayGet, &[eps[0], eps[1]], int_f(), sp())
        .expect("got");
    b.set_region_results(eb, &[got]).expect("ebr");
    let hps = [
        ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob_sym)))),
        ParamSpec::new(arr_i_f()),
        ParamSpec::new(int_f()),
    ];
    let (ha, hps_v) = b.create_region(RegionKind::ElseHandler, &hps).expect("ha");
    b.set_region_results(ha, &[hps_v[2]]).expect("har");
    let (_, step_out) = b
        .emit_else_handle(
            sb,
            eb,
            &[ElseArm {
                atom: oob_sym,
                handler: ha,
            }],
            None,
            &spm,
            &[int_f()],
            sp(),
        )
        .expect("eh");
    b.set_region_results(sb, &[step_out[0]]).expect("sbr");

    let (_, fb, fp) = b
        .begin_function(
            intern.intern("walk"),
            &[ParamSpec::new(arr_i_f()), ParamSpec::new(int_f())],
            true,
            sp(),
        )
        .expect("wf");
    let (_, c0) = b
        .emit_const(fb, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("c0");
    let (_, c1) = b
        .emit_const(fb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("c1");
    let (_, n) = b
        .emit_prim(fb, PrimOp::ArrayLen, &[fp[0]], int_f(), sp())
        .expect("len");
    let init_map = if use_map_make {
        let (_, m0) = b
            .emit_prim(fb, PrimOp::MapMake, &[], map_f(), sp())
            .expect("m0");
        b.emit_prim(fb, PrimOp::MapSet, &[m0, c0, fp[1]], map_f(), sp())
            .expect("ms")
            .1
    } else {
        b.emit_prim(fb, PrimOp::ArrayMake, &[], arr_i_f(), sp())
            .expect("notmap")
            .1
    };
    let map_val = if !use_gamma {
        init_map
    } else {
        let (_, pred) = b
            .emit_prim(fb, PrimOp::Le, &[c1, n], bool_f(), sp())
            .expect("le");
        let (br0, bp0) = b
            .create_region(RegionKind::GammaBranch, &[ParamSpec::new(map_f())])
            .expect("br0");
        b.set_region_results(br0, &[bp0[0]]).expect("br0r");
        let (br1, bp1) = b
            .create_region(RegionKind::GammaBranch, &[ParamSpec::new(map_f())])
            .expect("br1");
        let br1_res = if !use_theta {
            bp1[0]
        } else {
            let (tb, tp) = b
                .create_region(
                    RegionKind::ThetaBody,
                    &[ParamSpec::new(int_f()), ParamSpec::new(map_f())],
                )
                .expect("tb");
            let (_, tc1) = b
                .emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
                .expect("tc1");
            let (_, prev_k) = b
                .emit_prim(tb, PrimOp::Sub, &[tp[0], tc1], int_f(), sp())
                .expect("pk");
            let (_, prev_v) = b
                .emit_prim(tb, PrimOp::MapGet, &[tp[1], prev_k], int_f(), sp())
                .expect("pv");
            let (_, next_v) = b
                .emit_apply(
                    tb,
                    ApplyTarget::Direct(step_fid),
                    &[fp[0], prev_v],
                    &[int_f()],
                    sp(),
                )
                .expect("nv");
            let (_, next_m) = b
                .emit_prim(
                    tb,
                    PrimOp::MapSet,
                    &[tp[1], tp[0], next_v[0]],
                    map_f(),
                    sp(),
                )
                .expect("nm");
            let (_, next_k) = b
                .emit_prim(tb, PrimOp::Add, &[tp[0], tc1], int_f(), sp())
                .expect("nk");
            let (_, cond) = b
                .emit_prim(tb, PrimOp::Le, &[next_k, n], bool_f(), sp())
                .expect("cond");
            b.set_region_results(tb, &[cond, next_k, next_m])
                .expect("tbr");
            b.emit_theta(br1, tb, &[c1, bp1[0]], &[int_f(), map_f()], sp())
                .expect("th")
                .1[1]
        };
        b.set_region_results(br1, &[br1_res]).expect("br1r");
        b.emit_gamma(fb, pred, &[init_map], &[br0, br1], &[map_f()], sp())
            .expect("gm")
            .1[0]
    };
    let nf_sym = intern.intern("notFound");
    let (oeb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("oeb");
    let (_, raw_out) = b
        .emit_prim(oeb, PrimOp::MapGet, &[map_val, n], int_f(), sp())
        .expect("out");
    b.set_region_results(oeb, &[raw_out]).expect("oebr");
    let (oeh, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(nf_sym))))],
        )
        .expect("oeh");
    b.set_region_results(oeh, &[fp[1]]).expect("oehr");
    let (_, out) = b
        .emit_else_handle(
            fb,
            oeb,
            &[ElseArm {
                atom: nf_sym,
                handler: oeh,
            }],
            None,
            &[],
            &[int_f()],
            sp(),
        )
        .expect("oeh_n");
    b.set_region_results(fb, &[out[0]]).expect("fbr");
    (b.finish(), intern)
}

#[test]
fn converge_indexed_bare_map_get_and_rejection_paths() {
    let cfg = ConvergeConfig::default();
    for (g, t, m) in [
        (true, true, true),
        (false, true, true),
        (true, false, true),
        (true, true, false),
    ] {
        let (module, intern) = emit_bare_map_get_converge(g, t, m);
        let res = converge_module(&module, &intern, &cfg).expect("converge");
        if g && t && m {
            assert_eq!(res.stats.from_bounded_indexed, 1);
        } else {
            assert_eq!(res.stats.from_bounded_indexed, 0);
        }
    }
}

#[test]
fn fold_plan_error_and_contify_empty_interner_and_rec_fuse_empty() {
    // 1. contify_scc_module with empty Interner hits alpha_hash_module error path.
    let mut b = ModuleBuilder::new();
    let mut intern = Interner::new();
    let (_, fb, _) = b
        .begin_function(intern.intern("only_fn"), &[], true, sp())
        .expect("fn");
    let (_, z) = b
        .emit_const(fb, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z");
    b.set_region_results(fb, &[z]).expect("r");
    let m = b.finish();
    let cfg = ContifySccConfig::default();
    assert!(contify_scc_module(&m, &Interner::new(), &cfg).is_ok());

    // 2. apply_fold_plans on invalid module & incompatible policy/carrier hits lines 59-60.
    let mut bad_mod = ZirModule::new();
    bad_mod.entry = Some(zed_zir::FuncId(999));
    assert!(apply_fold_plans(&mut bad_mod, Determinism::BitIdentical).is_err());

    let mut b2 = ModuleBuilder::new();
    let mut i2 = Interner::new();
    let (_, f2, p2) = b2
        .begin_function(
            i2.intern("pf_bad_pol"),
            &[ParamSpec::new(arr_i_f())],
            true,
            sp(),
        )
        .expect("f2");
    let flags = ParFoldFlags {
        op: pf::op::ADD,
        policy: pf::policy::COMPENSATED_F64,
        carrier: pf::carrier::INT,
        empty_returns_atom: false,
    };
    let (_, fc) = b2
        .emit_const(f2, ConstVal::Int(Int::from(flags.encode())), int_f(), sp())
        .expect("fc");
    let (_, out) = b2
        .emit_prim(f2, PrimOp::ParFold, &[p2[0], fc], int_f(), sp())
        .expect("pf");
    b2.set_region_results(f2, &[out]).expect("f2r");
    let mut m2 = b2.finish();
    assert!(apply_fold_plans(&mut m2, Determinism::BitIdentical).is_err());

    // 3. optimize_rec_fuse on 0-param function hits rec_fuse_analyze_rec line 31.
    let m3 = m.clone();
    let _ = zed_opt::rec_fuse::optimize_rec_fuse(
        &m3,
        &intern,
        &zed_opt::rec_fuse::RecFuseConfig::default(),
    );
}
