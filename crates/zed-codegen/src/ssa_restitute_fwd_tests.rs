#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, Node, NodeKind, ParBoolOp,
    ParamSpec, PrimOp, RegionKind, ZirGraph, ZirType, plan_module_rc,
};

use super::{func_is_acyclic_direct_dag, region_tree_node_count_capped};

#[test]
fn region_tree_node_count_walks_nested_control_and_caps() {
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let mut mb = ModuleBuilder::new();
    let (root, ps) = mb
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec::new(f_bool.clone()),
                ParamSpec::new(f_int.clone()),
            ],
        )
        .expect("root");
    let (g0, _) = mb.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    let (_, a0) = mb
        .emit_prim(g0, PrimOp::Add, &[ps[1], ps[1]], f_int.clone(), sp)
        .expect("a0");
    mb.set_region_results(g0, &[a0]).expect("r0");
    let (g1, _) = mb.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    mb.set_region_results(g1, &[ps[1]]).expect("r1");
    let (_, go) = mb
        .emit_gamma(
            root,
            ps[0],
            &[],
            &[g0, g1],
            std::slice::from_ref(&f_int),
            sp,
        )
        .expect("g");
    let (th, tps) = mb
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int.clone())])
        .expect("th");
    mb.set_region_results(th, &[ps[0], tps[0]]).expect("rth");
    let (_, tho) = mb
        .emit_theta(root, th, &[go[0]], std::slice::from_ref(&f_int), sp)
        .expect("theta");
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[]).expect("eb");
    mb.set_region_results(eb, &[tho[0]]).expect("reb");
    let (eh, _) = mb.create_region(RegionKind::ElseHandler, &[]).expect("eh");
    mb.set_region_results(eh, &[ps[1]]).expect("reh");
    let (ed, _) = mb.create_region(RegionKind::ElseHandler, &[]).expect("ed");
    mb.set_region_results(ed, &[ps[1]]).expect("red");
    let (_, eo) = mb
        .emit_else_handle(
            root,
            eb,
            &[ElseArm {
                atom: zed_intern::SymId(0),
                handler: eh,
            }],
            Some(ed),
            &[],
            std::slice::from_ref(&f_int),
            sp,
        )
        .expect("else");
    let (pb0, _) = mb
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("pb0");
    mb.set_region_results(pb0, &[ps[0]]).expect("rpb0");
    let (_, _) = mb
        .emit_par_bool(root, ParBoolOp::And, false, &[], &[pb0], f_bool, sp)
        .expect("pb");
    mb.set_region_results(root, &eo).expect("rr");
    let m = mb.finish();
    assert_eq!(region_tree_node_count_capped(&m, root, 100), 5);
    assert_eq!(region_tree_node_count_capped(&m, root, 4), 4);
    assert_eq!(
        region_tree_node_count_capped(&m, zed_zir::RegionId(99_999), 10),
        0
    );
    assert_eq!(
        crate::LinkerKind::detect_in_paths(None),
        crate::LinkerKind::SystemDriver
    );
    let empty_g = ZirGraph { regions: vec![] };
    assert!(crate::eval_i64_jit(&empty_g, crate::OptLevel::Fast).is_err());
    assert!(crate::emit_object(&empty_g, crate::OptLevel::Fast).is_err());
}

fn begin_int_fn(
    mb: &mut ModuleBuilder,
    it: &mut Interner,
    name: &str,
) -> (FuncId, zed_zir::RegionId, zed_zir::ValueId) {
    let int_f = EdgeFact::typed(ZirType::Int);
    let (fid, r, ps) = mb
        .begin_function(
            it.intern(name),
            std::slice::from_ref(&ParamSpec::new(int_f)),
            true,
            Span::synthetic(),
        )
        .expect("fn");
    (fid, r, ps[0])
}

fn direct_int_call(
    mb: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    callee: FuncId,
    arg: zed_zir::ValueId,
) -> zed_zir::ValueId {
    let int_f = EdgeFact::typed(ZirType::Int);
    mb.emit_apply(
        r,
        ApplyTarget::Direct(callee),
        &[arg],
        std::slice::from_ref(&int_f),
        Span::synthetic(),
    )
    .expect("call")
    .1[0]
}

#[test]
fn func_is_acyclic_direct_dag_covers_diamond_cycle_indirect_and_oob() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut mb = ModuleBuilder::new();

    let (f3, r3, p3) = begin_int_fn(&mut mb, &mut it, "f3");
    mb.set_region_results(r3, &[p3]).expect("r3");
    let (f1, r1, p1) = begin_int_fn(&mut mb, &mut it, "f1");
    let c1 = direct_int_call(&mut mb, r1, f3, p1);
    mb.set_region_results(r1, &[c1]).expect("r1");
    let (f2, r2, p2) = begin_int_fn(&mut mb, &mut it, "f2");
    let c2 = direct_int_call(&mut mb, r2, f3, p2);
    mb.set_region_results(r2, &[c2]).expect("r2");
    let (f0, r0, p0) = begin_int_fn(&mut mb, &mut it, "f0");
    let a = direct_int_call(&mut mb, r0, f1, p0);
    let b = direct_int_call(&mut mb, r0, f2, a);
    let d = direct_int_call(&mut mb, r0, f1, b);
    mb.set_region_results(r0, &[d]).expect("r0");

    let (cyc_a, ra, pa) = begin_int_fn(&mut mb, &mut it, "cyc_a");
    let (cyc_b, rb, pb) = begin_int_fn(&mut mb, &mut it, "cyc_b");
    let cb = direct_int_call(&mut mb, ra, cyc_b, pa);
    mb.set_region_results(ra, &[cb]).expect("ra");
    let ca = direct_int_call(&mut mb, rb, cyc_a, pb);
    mb.set_region_results(rb, &[ca]).expect("rb");

    // Indirect apply inside nested Lambda body
    let (f_ind, rind, pind) = mb
        .begin_function(
            it.intern("f_ind"),
            std::slice::from_ref(&ParamSpec::new(EdgeFact::default())),
            true,
            sp,
        )
        .expect("f_ind");
    let (lbody, lps) = mb
        .create_region(
            RegionKind::Lambda,
            std::slice::from_ref(&ParamSpec::new(EdgeFact::default())),
        )
        .expect("lbody");
    let (_, icall) = mb
        .emit_apply(
            lbody,
            ApplyTarget::Indirect,
            &[lps[0]],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("icall");
    mb.set_region_results(lbody, &icall).expect("lbody_res");
    let (_, clo) = mb
        .emit_lambda(rind, lbody, 1, 1, &[], EdgeFact::default(), sp)
        .expect("clo");
    let _ = pind;
    mb.set_region_results(rind, &[clo]).expect("rind");

    let mut m = mb.finish();
    assert!(func_is_acyclic_direct_dag(&m, f0));
    assert!(func_is_acyclic_direct_dag(&m, f3));
    assert!(!func_is_acyclic_direct_dag(&m, cyc_a));
    assert!(!func_is_acyclic_direct_dag(&m, f_ind));
    assert!(!func_is_acyclic_direct_dag(&m, FuncId(999)));

    // Synthetic OOB direct callee edge
    let bad_nid = m.nodes.push(Node {
        kind: NodeKind::Apply {
            target: ApplyTarget::Direct(FuncId(777)),
        },
        inputs: zed_zir::IdSpan::EMPTY,
        outputs: zed_zir::IdSpan::EMPTY,
        region: r3,
    });
    m.regions.get_mut(r3).expect("r3_mut").nodes.push(bad_nid);
    assert!(!func_is_acyclic_direct_dag(&m, f3));
}

fn emit_add_chain(
    mb: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    seed: zed_zir::ValueId,
    steps: usize,
    sp: Span,
) -> zed_zir::ValueId {
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, one) = mb
        .emit_const(r, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
        .expect("one");
    let mut acc = seed;
    for _ in 0..steps {
        acc = mb
            .emit_prim(r, PrimOp::Add, &[acc, one], int_f.clone(), sp)
            .expect("add")
            .1;
    }
    acc
}

fn emit_push_or_err_gamma(
    mb: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    (arr, elem, flag): (zed_zir::ValueId, zed_zir::ValueId, zed_zir::ValueId),
    err_a: zed_intern::SymId,
    arr_f: &EdgeFact,
    res_f: &EdgeFact,
    sp: Span,
) {
    let err_f = EdgeFact::typed(ZirType::Atom(Some(err_a)));
    let (bf, _) = mb.create_region(RegionKind::GammaBranch, &[]).expect("bf");
    let (_, ea) = mb
        .emit_const(bf, ConstVal::Atom(err_a), err_f, sp)
        .expect("ea");
    mb.set_region_results(bf, &[ea]).expect("rbf");
    let (bt, _) = mb.create_region(RegionKind::GammaBranch, &[]).expect("bt");
    let (_, pushed) = mb
        .emit_prim(bt, PrimOp::ArrayPush, &[arr, elem], arr_f.clone(), sp)
        .expect("push");
    mb.set_region_results(bt, &[pushed]).expect("rbt");
    let (_, go) = mb
        .emit_gamma(r, flag, &[], &[bf, bt], std::slice::from_ref(res_f), sp)
        .expect("gamma");
    mb.set_region_results(r, &go).expect("rres");
}

fn emit_rest_call_else(
    mb: &mut ModuleBuilder,
    mr: zed_zir::RegionId,
    callee: FuncId,
    args: &[zed_zir::ValueId],
    fallback_arr: zed_zir::ValueId,
    (err_a, arr_f, res_f): (zed_intern::SymId, &EdgeFact, &EdgeFact),
    sp: Span,
) -> zed_zir::ValueId {
    let err_f = EdgeFact::typed(ZirType::Atom(Some(err_a)));
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let (_, call_rest) = mb
        .emit_apply(
            eb,
            ApplyTarget::Direct(callee),
            args,
            std::slice::from_ref(res_f),
            sp,
        )
        .expect("call_rest");
    mb.set_region_results(eb, &call_rest).expect("reb");
    let (eh, _) = mb
        .create_region(
            RegionKind::ElseHandler,
            std::slice::from_ref(&ParamSpec::new(err_f)),
        )
        .expect("eh");
    mb.set_region_results(eh, &[fallback_arr]).expect("reh");
    mb.emit_else_handle(
        mr,
        eb,
        &[ElseArm {
            atom: err_a,
            handler: eh,
        }],
        None,
        &[],
        std::slice::from_ref(arr_f),
        sp,
    )
    .expect("else")
    .1[0]
}

fn mk_fn(
    mb: &mut ModuleBuilder,
    it: &mut Interner,
    name: &str,
    facts: &[&EdgeFact],
) -> (FuncId, zed_zir::RegionId, Vec<zed_zir::ValueId>) {
    let specs: Vec<ParamSpec> = facts.iter().map(|&f| ParamSpec::new(f.clone())).collect();
    mb.begin_function(it.intern(name), &specs, true, Span::synthetic())
        .expect("fn")
}

#[test]
fn large_and_tail_borrow_restitute_functions_emit_and_execute_forwarders() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let err_a = it.intern("errA");
    let res_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(err_a))]));
    let mut mb = ModuleBuilder::new();

    let (callee_fid, cr, cps) = mk_fn(&mut mb, &mut it, "tb_rest", &[&arr_f, &arr_f, &bool_f]);
    let (_, tlen) = mb
        .emit_prim(cr, PrimOp::ArrayLen, &[cps[1]], int_f.clone(), sp)
        .expect("tlen");
    let acc = emit_add_chain(&mut mb, cr, tlen, 28, sp);
    emit_push_or_err_gamma(
        &mut mb,
        cr,
        (cps[0], acc, cps[2]),
        err_a,
        &arr_f,
        &res_f,
        sp,
    );

    let (_, tr1, tps1) = mk_fn(&mut mb, &mut it, "tail_owned_borrow", &[&arr_f, &bool_f]);
    let (_, k7) = mb
        .emit_const(tr1, ConstVal::Int(Int::from(7)), int_f.clone(), sp)
        .expect("k7");
    let (_, local_tag) = mb
        .emit_prim(tr1, PrimOp::ArrayMake, &[k7, k7, k7], arr_f.clone(), sp)
        .expect("local_tag");
    let (_, tc1) = mb
        .emit_apply(
            tr1,
            ApplyTarget::Direct(callee_fid),
            &[tps1[0], local_tag, tps1[1]],
            std::slice::from_ref(&res_f),
            sp,
        )
        .expect("tc1");
    mb.set_region_results(tr1, &tc1).expect("rtr1");

    let (_, tr2, tps2) = mk_fn(
        &mut mb,
        &mut it,
        "tail_zero_mask",
        &[&arr_f, &arr_f, &bool_f],
    );
    let (_, tc2) = mb
        .emit_apply(
            tr2,
            ApplyTarget::Direct(callee_fid),
            &[tps2[0], tps2[1], tps2[2]],
            std::slice::from_ref(&res_f),
            sp,
        )
        .expect("tc2");
    mb.set_region_results(tr2, &tc2).expect("rtr2");

    let (plain_fid, pr, pps) = mk_fn(&mut mb, &mut it, "plain_rest", &[&arr_f, &bool_f]);
    let (_, pone) = mb
        .emit_const(pr, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
        .expect("pone");
    let pacc = emit_add_chain(&mut mb, pr, pone, 28, sp);
    emit_push_or_err_gamma(
        &mut mb,
        pr,
        (pps[0], pacc, pps[1]),
        err_a,
        &arr_f,
        &res_f,
        sp,
    );

    let (main_fid, mr, mps) = mk_fn(&mut mb, &mut it, "run_rest", &[&int_f]);
    mb.set_entry(main_fid);
    let (_, z0) = mb
        .emit_const(mr, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
        .expect("z0");
    let (_, flag_b) = mb
        .emit_prim(mr, PrimOp::Gt, &[mps[0], z0], bool_f, sp)
        .expect("flag_b");
    let (_, v10) = mb
        .emit_const(mr, ConstVal::Int(Int::from(10)), int_f.clone(), sp)
        .expect("v10");
    let (_, xs) = mb
        .emit_prim(mr, PrimOp::ArrayMake, &[v10], arr_f.clone(), sp)
        .expect("xs");
    let (_, tag_xs) = mb
        .emit_prim(mr, PrimOp::ArrayMake, &[v10, v10], arr_f.clone(), sp)
        .expect("tag_xs");
    let eo0 = emit_rest_call_else(
        &mut mb,
        mr,
        callee_fid,
        &[xs, tag_xs, flag_b],
        xs,
        (err_a, &arr_f, &res_f),
        sp,
    );
    let (_, len1) = mb
        .emit_prim(mr, PrimOp::ArrayLen, &[eo0], int_f.clone(), sp)
        .expect("len1");
    let peo0 = emit_rest_call_else(
        &mut mb,
        mr,
        plain_fid,
        &[eo0, flag_b],
        eo0,
        (err_a, &arr_f, &res_f),
        sp,
    );
    let (_, len2) = mb
        .emit_prim(mr, PrimOp::ArrayLen, &[peo0], int_f.clone(), sp)
        .expect("len2");
    let (_, sum_len) = mb
        .emit_prim(mr, PrimOp::Add, &[len1, len2], int_f, sp)
        .expect("sum_len");
    mb.set_region_results(mr, &[sum_len]).expect("rmr");

    let m = mb.finish();
    let rc = plan_module_rc(&m).expect("rc");
    let atoms = crate::AtomTable::from_interner(&mut it);
    let clif = crate::dump_module_clif(&m, &rc, atoms, crate::OptLevel::Fast, true).expect("clif");
    assert!(clif.contains("function "));

    let jit = crate::JitModule::compile(
        &m,
        &rc,
        crate::JitConfig {
            atoms,
            opt_level: crate::OptLevel::Speed,
            enable_proof_opts: true,
        },
    )
    .expect("jit");
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. Restituting ElseHandle path (error: 1+1=2 & success: 2+3=5)
    for (iv, want_len) in [(0, 2), (1, 5)] {
        let arg = OwnedWord::int(iv);
        let out = jit
            .call_by_name_owned(it.intern("run_rest"), &mut ctx, &[&arg])
            .expect("run_rest");
        assert_eq!(out.as_int(), Some(want_len));
        ctx.heap.release(out).expect("rel_out");
        ctx.heap.release(arg).expect("rel_arg");
    }

    // 2. Tail-borrow forwarder with tail_borrow_mask != 0 (both #errA and ok)
    for bflag in [false, true] {
        let e0 = OwnedWord::int(5);
        let arr = ctx.heap.alloc_array_owned(&[&e0]).expect("arr");
        let flg = OwnedWord::bool(bflag);
        let out = jit
            .call_by_name_owned(it.intern("tail_owned_borrow"), &mut ctx, &[&arr, &flg])
            .expect("tail_owned_borrow");
        if !bflag {
            assert_eq!(out.as_ref(&ctx.heap).expect("ref").as_atom(), Some(err_a.0));
        }
        ctx.heap.release(out).expect("rel_out");
        ctx.heap.release(arr).expect("rel_arr");
        ctx.heap.release(flg).expect("rel_flg");
    }

    // 3. Tail-borrow forwarder with tail_borrow_mask == 0
    let e0 = OwnedWord::int(9);
    let arr = ctx.heap.alloc_array_owned(&[&e0]).expect("arr");
    let tag_arr = ctx.heap.alloc_array_owned(&[&e0, &e0]).expect("tag_arr");
    let flg = OwnedWord::bool(true);
    let out = jit
        .call_by_name_owned(
            it.intern("tail_zero_mask"),
            &mut ctx,
            &[&arr, &tag_arr, &flg],
        )
        .expect("tail_zero_mask");
    ctx.heap.release(out).expect("rel_out");
    ctx.heap.release(arr).expect("rel_arr");
    ctx.heap.release(tag_arr).expect("rel_tag");
    ctx.heap.release(flg).expect("rel_flg");
    assert_eq!(ctx.heap.live_objects(), 0);
}
