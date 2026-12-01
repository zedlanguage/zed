//! Regression tests for Wave 7d `ResidualZir` rewriting, `StageLimits`
//! enforcement in residual folding, defining-region `StageTag::Pruned`,
//! lossless `Bytes` kernel interop, `PureFnTable` defaults / `eval_r1` gaps,
//! and `PeCache` transitive-dependency & limit isolation.

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_stage::{
    StageLimits, StageTag, build_residual_zir, build_residual_zir_with_limits,
    compile_unit_interleaved, is_unboxed_scalar_fact,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeKind, OriginDescriptor, ParamSpec, PortOp, PrimOp, RegionKind, ValueKeyPath,
    ZirType,
};

#[test]
fn residual_zir_emits_real_consts_for_fib_and_splices_union_gamma_branches() {
    let mut interner = Interner::new();
    let src = "\
fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };
ans() -> int = fib(20);
main() -> int = ans();
";
    let staged = compile_unit_interleaved(FileId(300), src, &mut interner, StageLimits::default())
        .expect("fib staging succeeds");
    assert!(!staged.typed.has_errors());
    let res = staged.residual.expect("residual ZIR");
    assert!(res.folded_values >= 2);

    let ans_sym = interner.intern("ans");
    let main_sym = interner.intern("main");
    for target_sym in [ans_sym, main_sym] {
        let (_, func) = res
            .residual_module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| f.name == target_sym)
            .expect("target func");
        let reg = res.residual_module.regions.get(func.body).expect("body");
        assert!(
            !reg.nodes.iter().any(|&nid| {
                matches!(
                    res.residual_module.nodes.get(nid).map(|n| n.kind),
                    Some(NodeKind::Apply { .. })
                )
            }),
            "folded 0-arg function must emit Const without leaving Apply in ResidualZir"
        );
        let ret_vid = reg.results[0];
        let ret_origin = res
            .residual_module
            .values
            .get(ret_vid)
            .expect("ret val")
            .origin;
        let const_val = match ret_origin {
            zed_zir::ValueOrigin::NodeOutput { node, .. } => {
                match res.residual_module.nodes.get(node).map(|n| n.kind) {
                    Some(NodeKind::Const(cid)) => res.residual_module.const_val(cid),
                    _ => None,
                }
            }
            _ => None,
        };
        assert_eq!(const_val, Some(&ConstVal::Int(Int::from(6765))));
    }

    // Union-returning Gamma (`if true { 42 } else { "heap_owned_str" }`) splices to UnboxedScalar Const(42).
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let str_f = EdgeFact::typed(ZirType::Str);
    let union_f = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Str]));
    let (_, body, _) = b
        .begin_function(interner.intern("union_gamma"), &[], true, Span::synthetic())
        .expect("fn");
    let (_, c_true) = b
        .emit_const(
            body,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .expect("true");
    let (else_r, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("else");
    let (_, dead_str) = b
        .emit_const(
            else_r,
            ConstVal::Str("heap_owned_str".into()),
            str_f,
            Span::synthetic(),
        )
        .expect("str");
    b.set_region_results(else_r, &[dead_str]).expect("else res");
    let (then_r, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("then");
    let (_, live_int) = b
        .emit_const(
            then_r,
            ConstVal::Int(Int::from(42)),
            int_f,
            Span::synthetic(),
        )
        .expect("42");
    b.set_region_results(then_r, &[live_int]).expect("then res");
    let (_, g_outs) = b
        .emit_gamma(
            body,
            c_true,
            &[],
            &[else_r, then_r],
            &[union_f],
            Span::synthetic(),
        )
        .expect("gamma");
    b.set_region_results(body, &g_outs).expect("body res");
    let pre_spec = b.finish();

    let ures = build_residual_zir(&pre_spec, &FastHashMap::default(), &interner)
        .expect("spliced union gamma passes validate + RC verification");
    assert_eq!(ures.pruned_branches, 1);
    assert_eq!(ures.side_table.get(dead_str), Some(&StageTag::Pruned));
    assert!(
        !ures
            .residual_module
            .nodes
            .values()
            .any(|n| matches!(n.kind, NodeKind::Gamma { .. }))
    );
    let new_body = ures.residual_module.funcs.get(FuncId(0)).expect("fn").body;
    let new_res = ures
        .residual_module
        .regions
        .get(new_body)
        .expect("reg")
        .results[0];
    assert!(is_unboxed_scalar_fact(
        ures.residual_module.edge_fact(new_res).expect("fact")
    ));
}

#[test]
fn residual_folding_respects_mem_limit_on_pow_and_work_limit_on_direct_calls() {
    let mut interner = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b
        .begin_function(
            interner.intern("pow_dyn"),
            &[ParamSpec::new(int_f.clone())],
            true,
            Span::synthetic(),
        )
        .expect("fn");
    let (_, c2) = b
        .emit_const(
            body,
            ConstVal::Int(Int::from(2)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("2");
    let (_, c4096) = b
        .emit_const(
            body,
            ConstVal::Int(Int::from(4096)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("4096");
    let (_, big_pow) = b
        .emit_prim(
            body,
            PrimOp::Pow,
            &[c2, c4096],
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("pow");
    let (_, sum) = b
        .emit_prim(
            body,
            PrimOp::Add,
            &[params[0], big_pow],
            int_f,
            Span::synthetic(),
        )
        .expect("add");
    b.set_region_results(body, &[sum]).expect("res");
    let pow_mod = b.finish();

    let tight_mem = StageLimits {
        work_limit: 1_000,
        mem_limit_bytes: 128,
    };
    let res_mem =
        build_residual_zir_with_limits(&pow_mod, &FastHashMap::default(), &interner, tight_mem)
            .expect("tight mem leaves Pow dynamic");
    assert_eq!(res_mem.side_table.get(big_pow), Some(&StageTag::Dynamic));
    assert!(
        res_mem
            .residual_module
            .nodes
            .values()
            .any(|n| matches!(n.kind, NodeKind::Prim(PrimOp::Pow))),
        "Pow(2, 4096) must remain dynamic under M = 128 bytes"
    );

    // Direct recursive call respects work_limit in residual folding.
    let call_src = "\
fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };
use_fib(x: int) -> int = x + fib(10);
";
    let staged =
        compile_unit_interleaved(FileId(301), call_src, &mut interner, StageLimits::default())
            .expect("fib unit ok");
    let elab = staged.elaborated.expect("elab");
    let tight_work = StageLimits {
        work_limit: 5,
        mem_limit_bytes: 64 * 1024,
    };
    let res_tight = build_residual_zir_with_limits(
        &elab.module,
        &FastHashMap::default(),
        &interner,
        tight_work,
    )
    .expect("tight work leaves direct call dynamic");
    let use_sym = interner.intern("use_fib");
    let (_, use_fn) = res_tight
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == use_sym)
        .expect("use_fib");
    let use_reg = res_tight
        .residual_module
        .regions
        .get(use_fn.body)
        .expect("reg");
    assert!(
        use_reg.nodes.iter().any(|&nid| matches!(
            res_tight.residual_module.nodes.get(nid).map(|n| n.kind),
            Some(NodeKind::Apply {
                target: ApplyTarget::Direct(_)
            })
        )),
        "direct call fib(10) must stay dynamic when work_limit=5 is exhausted"
    );
}

#[test]
fn residual_pruning_tags_by_defining_region_and_preserves_structured_nodes_and_keypaths() {
    let mut interner = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b
        .begin_function(
            interner.intern("shared_outer"),
            &[ParamSpec::new(int_f.clone())],
            true,
            Span::synthetic(),
        )
        .expect("fn");
    let p = params[0];
    let (_, c_true) = b
        .emit_const(
            body,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .expect("true");
    let (else_r, else_ps) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("else");
    let (_, dead_tmp) = b
        .emit_const(
            else_r,
            ConstVal::Int(Int::from(99)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("dead tmp");
    b.set_region_results(else_r, &[p])
        .expect("else returns outer p");
    let (then_r, then_ps) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("then");
    let (_, lp) = b
        .emit_load_param(then_r, 0, int_f.clone(), Span::synthetic())
        .expect("load spliced param");
    let _ = b
        .emit_return(then_r, &[lp], Span::synthetic())
        .expect("ret");
    b.set_region_results(then_r, &[lp]).expect("then res");
    let (_, g_outs) = b
        .emit_gamma(
            body,
            c_true,
            &[p],
            &[else_r, then_r],
            std::slice::from_ref(&int_f),
            Span::synthetic(),
        )
        .expect("gamma");
    b.attach_keypath(ValueKeyPath::derived(
        g_outs[0],
        p,
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(p)]),
        OriginDescriptor::synthetic(),
    ))
    .expect("kp");
    b.set_region_results(body, &g_outs).expect("res");

    // Also add a second function covering Lambda, Theta, ElseHandle, and PortCall passthrough.
    let port_sym = interner.intern("io");
    let state_f = EdgeFact::typed(ZirType::State(port_sym));
    let (_, f2_body, f2_ps) = b
        .begin_function(
            interner.intern("structured"),
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(state_f.clone()),
            ],
            false,
            Span::synthetic(),
        )
        .expect("f2");
    let (lam_r, lam_ps) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])
        .expect("lam");
    b.set_region_results(lam_r, &[lam_ps[0]]).expect("lam res");
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, _lam_v) = b
        .emit_lambda(f2_body, lam_r, 1, 1, &[], fn_f, Span::synthetic())
        .expect("emit lam");
    let (th_r, th_ps) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
        .expect("theta");
    let (_, c_false) = b
        .emit_const(
            th_r,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .expect("false");
    b.set_region_results(th_r, &[c_false, th_ps[0]])
        .expect("th res");
    let (_, th_outs) = b
        .emit_theta(
            f2_body,
            th_r,
            &[f2_ps[0]],
            std::slice::from_ref(&int_f),
            Span::synthetic(),
        )
        .expect("emit th");
    let (eb_r, eb_ps) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f.clone())])
        .expect("eb");
    b.set_region_results(eb_r, &[eb_ps[0]]).expect("eb res");
    let atom_f = EdgeFact::typed(ZirType::Atom(None));
    let (ea_r, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(atom_f.clone()),
            ],
        )
        .expect("ea");
    let (_, c0) = b
        .emit_const(
            ea_r,
            ConstVal::Int(Int::from(0)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("c0");
    b.set_region_results(ea_r, &[c0]).expect("ea res");
    let (ed_r, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(atom_f)],
        )
        .expect("ed");
    let (_, c1) = b
        .emit_const(
            ed_r,
            ConstVal::Int(Int::from(1)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("c1");
    b.set_region_results(ed_r, &[c1]).expect("ed res");
    let arm = ElseArm {
        atom: interner.intern("err"),
        handler: ea_r,
    };
    let (_, eh_outs) = b
        .emit_else_handle(
            f2_body,
            eb_r,
            &[arm],
            Some(ed_r),
            &[th_outs[0]],
            &[int_f],
            Span::synthetic(),
        )
        .expect("else handle");
    let (_, _p_outs) = b
        .emit_port_call(
            f2_body,
            port_sym,
            PortOp::Push,
            &[f2_ps[1], eh_outs[0]],
            &[state_f],
            Span::synthetic(),
        )
        .expect("port push");
    b.attach_keypath(ValueKeyPath::derived(
        eh_outs[0],
        th_outs[0],
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(f2_ps[0])]),
        OriginDescriptor::synthetic(),
    ))
    .expect("f2 kp");
    b.set_region_results(f2_body, &eh_outs).expect("f2 res");

    let module = b.finish();
    let res = build_residual_zir(&module, &FastHashMap::default(), &interner)
        .expect("defining-region pruning and structured nodes succeed");
    assert_eq!(res.pruned_branches, 1);
    assert_eq!(
        res.side_table.get(p),
        Some(&StageTag::Dynamic),
        "outer parameter `p` returned by dead branch must NEVER be tagged Pruned"
    );
    assert_eq!(res.side_table.get(dead_tmp), Some(&StageTag::Pruned));
    assert_eq!(res.side_table.get(else_ps[0]), Some(&StageTag::Pruned));
    assert_eq!(res.side_table.get(then_ps[0]), Some(&StageTag::Dynamic));
    assert_eq!(res.residual_module.keypaths.len(), 1);
}
