//! Regression tests for Wave 7d lossless `Bytes` kernel interop, `PureFnTable`
//! parameter defaults, `eval_r1` defaults / top-level puns / parenthesized
//! callees / `f32` ops / atom bubbling, and `O(1)` big-int memory accounting.

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_kernel::{Term, TermArena, Value};
use zed_num::{CanonF32, Int};
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_stage::{
    PeCache, PeEvalOutcome, PureFnTable, StageLimits, compile_unit_interleaved,
    const_to_kernel_value, const_val_mem_bytes, eval_kernel_term_metered, eval_r1_expr,
    kernel_value_to_const,
};
use zed_syntax::ast::{Decl, ExprId};
use zed_syntax::parse_module;
use zed_zir::{ConstVal, Purity};

#[test]
fn bytes_round_trip_losslessly_across_kernel_boundary() {
    let mut interner = Interner::new();
    let samples = [
        Vec::new(),
        b"hello_ascii".to_vec(),
        vec![0xff, 0x00, 0xfe, 0x80, 0xc3, 0x28],
    ];
    for raw in samples {
        let cv = ConstVal::Bytes(raw.clone());
        let kv = const_to_kernel_value(&cv);
        assert_eq!(kv, Value::Bytes(raw.clone()));
        assert_eq!(kernel_value_to_const(&kv), Some(cv.clone()));

        let mut arena = TermArena::new();
        let tid = arena.alloc(Term::Lit(Value::Bytes(raw)));
        assert_eq!(
            eval_kernel_term_metered(&arena, tid, &mut interner, StageLimits::default()),
            PeEvalOutcome::Evaluated(cv)
        );
    }
}

#[test]
fn purity_defaults_eval_r1_defaults_puns_parens_f32_atom_bubble_and_bigint_bytes() {
    let mut interner = Interner::new();
    let src = "\
imp() -> int = { out << 1; 1 };
sneaky_direct(x: int = { out << 1; 1 }) -> int = x;
sneaky_trans(x: int = imp()) -> int = x;
inc(x: int, d: int = 1) -> int = x + d;
chain_def(a: int, b: int = a * 2) -> int = a + b;
id_k(k: int) -> int = k;
dbl(x: int) -> int = x * 2;
k = 10;
use_default = inc(4);
use_chain_def = chain_def(5);
use_pun = id_k(k:);
use_paren = (dbl)(5);
f32_arith = (-1.5f32) + (4.0f32 * 2.0f32) - (3.0f32 / 2.0f32);
f32_cmp = (1.5f32 < 2.0f32) && (2.0f32 <= 2.0f32) && (3.0f32 > 2.0f32) && (2.0f32 >= 2.0f32);
check_default_guard() -> int = if inc(4) == 5 { 1 } else { 1 / 0 };
";
    let staged = compile_unit_interleaved(FileId(302), src, &mut interner, StageLimits::default())
        .expect("stage ok");
    let def_at = |i: usize| {
        staged
            .resolved
            .decl_def(staged.parsed.top_decls[i])
            .expect("def")
    };
    assert_eq!(
        staged.known.fn_purity.get(&def_at(1)),
        Some(&Purity::Impure)
    );
    assert_eq!(
        staged.known.fn_purity.get(&def_at(2)),
        Some(&Purity::Impure)
    );
    assert_eq!(staged.known.fn_purity.get(&def_at(3)), Some(&Purity::Pure));
    assert_eq!(
        staged.known.const_defs.get(&def_at(8)),
        Some(&ConstVal::Int(Int::from(5)))
    );
    assert_eq!(
        staged.known.const_defs.get(&def_at(9)),
        Some(&ConstVal::Int(Int::from(15)))
    );
    assert_eq!(
        staged.known.const_defs.get(&def_at(10)),
        Some(&ConstVal::Int(Int::from(10)))
    );
    assert_eq!(
        staged.known.const_defs.get(&def_at(11)),
        Some(&ConstVal::Int(Int::from(10)))
    );
    assert_eq!(
        staged.known.const_defs.get(&def_at(12)),
        Some(&ConstVal::F32(CanonF32::new(5.0f32)))
    );
    assert_eq!(
        staged.known.const_defs.get(&def_at(13)),
        Some(&ConstVal::Bool(true))
    );
    assert_eq!(staged.metrics.pruned_nodes, 1);

    let atom_src = "\
ignore_int(x: int) -> int = 7;
accept_ok(x: #ok) -> int = 7;
c_bubble = ignore_int(#bad);
c_accept = accept_ok(#ok);
";
    let ap = parse_module(FileId(303), atom_src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let ar = resolve_unit(&ap.arena, &ap.top_decls, &interner, &prelude);
    let mut pf = PureFnTable::default();
    for &d in &ap.top_decls {
        pf.register_decl(&ap.arena, &ar, d);
    }
    pf.finalize_transitive_purity(&ap.arena, &ar, &interner);
    let expr_of = |i: usize| match ap.arena.decl(ap.top_decls[i]) {
        Some(Decl::Bind { value, .. }) => *value,
        _ => ExprId(u32::MAX),
    };
    let bad_sym = interner.intern("bad");
    assert_eq!(
        eval_r1_expr(
            &ap.arena,
            &ar,
            &interner,
            expr_of(2),
            &FastHashMap::default(),
            &pf,
            StageLimits::default(),
        ),
        PeEvalOutcome::Evaluated(ConstVal::Atom(bad_sym))
    );
    assert_eq!(
        eval_r1_expr(
            &ap.arena,
            &ar,
            &interner,
            expr_of(3),
            &FastHashMap::default(),
            &pf,
            StageLimits::default(),
        ),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(7)))
    );

    let huge = ConstVal::Int(Int::from(2).pow(65_536));
    assert!(const_val_mem_bytes(&huge) > 8_192);
    let k1 = PeCache::key_for_expr(ExprId(0), &[(zed_resolve::DefId(0), &huge)]);
    let k2 = PeCache::key_for_expr(ExprId(0), &[(zed_resolve::DefId(0), &huge)]);
    assert_eq!(k1, k2);
}

#[test]
fn record_field_punning_and_stack_overflow_purity_parity() {
    let mut interner = Interner::new();
    let rec_src = "\
x = 12;
mk_rec() -> { x: int } = { x: };
burn_rec(n: int) -> { x: int | #stackOverflow } = { x: n };
";
    let staged_rec =
        compile_unit_interleaved(FileId(304), rec_src, &mut interner, StageLimits::default())
            .expect("record field punning stages cleanly");
    assert!(!staged_rec.typed.has_errors());

    // Functions returning `#stackOverflow` and their callers must stay dynamic in ResidualZir
    // so custom runtime `stack_limit` preserves pre-PE == post-PE parity.
    for (fid, src) in [
        (
            FileId(305),
            "\
burn(n: int) -> int | #stackOverflow = if n <= 0 { 0 } else { 1 + burn(n - 1) };
main() -> int = burn(100) else #stackOverflow -> 777;
",
        ),
        (
            FileId(306),
            "\
burn(n: int) -> int | #stackOverflow = if n <= 0 { 0 } else { 1 + burn(n - 1) };
main() -> int | #stackOverflow = burn(100);
",
        ),
    ] {
        let staged = compile_unit_interleaved(fid, src, &mut interner, StageLimits::default())
            .expect("stack_overflow program stages cleanly");
        assert!(!staged.typed.has_errors());
        let res = staged.residual.expect("residual ZIR");
        let main_sym = interner.intern("main");
        let (_, main_fn) = res
            .residual_module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| f.name == main_sym)
            .expect("main fn");
        let mut rstack = vec![main_fn.body];
        let mut has_direct_apply = false;
        while let Some(rid) = rstack.pop() {
            if let Some(reg) = res.residual_module.regions.get(rid) {
                for &nid in &reg.nodes {
                    match res.residual_module.nodes.get(nid).map(|n| n.kind) {
                        Some(zed_zir::NodeKind::Apply {
                            target: zed_zir::ApplyTarget::Direct(_),
                        }) => has_direct_apply = true,
                        Some(zed_zir::NodeKind::ElseHandle { body, .. }) => rstack.push(body),
                        _ => {}
                    }
                }
            }
        }
        assert!(
            has_direct_apply,
            "burn(100) returning `#stackOverflow` must remain a runtime Direct Apply"
        );
    }
}

#[test]
fn residual_fold_edge_cases_cover_record_overflow_nonbool_gamma_arity_and_param_budget() {
    use zed_span::Span;
    use zed_stage::{StageTag, build_residual_zir_with_limits};
    use zed_zir::{ApplyTarget, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ZirType};

    let mut interner = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();

    // f0: returns a 2-tuple of results (reg.results.len() != 1 -> stays dynamic).
    let (f0, b0, p0) = b
        .begin_function(
            interner.intern("two_res"),
            &[ParamSpec::new(int_f.clone())],
            true,
            Span::synthetic(),
        )
        .expect("f0");
    b.set_region_results(b0, &[p0[0], p0[0]]).expect("r0");

    // f1: Gamma with non-bool (int) predicate + 3-branch Gamma -> stays dynamic.
    let (f1, b1, p1) = b
        .begin_function(
            interner.intern("int_gamma"),
            &[ParamSpec::new(int_f.clone())],
            true,
            Span::synthetic(),
        )
        .expect("f1");
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    let (_, gc0) = b
        .emit_const(
            g0,
            ConstVal::Int(Int::from(1)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("gc0");
    b.set_region_results(g0, &[gc0]).expect("gr0");
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    let (_, gc1) = b
        .emit_const(
            g1,
            ConstVal::Int(Int::from(2)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("gc1");
    b.set_region_results(g1, &[gc1]).expect("gr1");
    let (_, go1) = b
        .emit_gamma(
            b1,
            p1[0],
            &[],
            &[g0, g1],
            std::slice::from_ref(&int_f),
            Span::synthetic(),
        )
        .expect("gamma1");
    b.set_region_results(b1, &go1).expect("r1");

    // f2: 3-branch Gamma with bool predicate -> stays dynamic (`brs.len() != 2`).
    let (f2, b2, _) = b
        .begin_function(
            interner.intern("three_gamma"),
            &[ParamSpec::new(EdgeFact::typed(ZirType::Bool))],
            true,
            Span::synthetic(),
        )
        .expect("f2");
    let (_, ct) = b
        .emit_const(
            b2,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .expect("ct");
    let mut brs3 = Vec::new();
    for v in 0..3 {
        let (r, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("r");
        let (_, c) = b
            .emit_const(
                r,
                ConstVal::Int(Int::from(v)),
                int_f.clone(),
                Span::synthetic(),
            )
            .expect("c");
        b.set_region_results(r, &[c]).expect("rr");
        brs3.push(r);
    }
    let (_, go2) = b
        .emit_gamma(
            b2,
            ct,
            &[],
            &brs3,
            std::slice::from_ref(&int_f),
            Span::synthetic(),
        )
        .expect("gamma3");
    b.set_region_results(b2, &go2).expect("r2");

    // f3: takes two 150-byte string params (fits individually at 174B <= 220B, exceeds 220B inside make_region_frame).
    let str_f = EdgeFact::typed(ZirType::Str);
    let (f3, b3, p3) = b
        .begin_function(
            interner.intern("pair_str"),
            &[ParamSpec::new(str_f.clone()), ParamSpec::new(str_f.clone())],
            true,
            Span::synthetic(),
        )
        .expect("f3");
    b.set_region_results(b3, &[p3[0]]).expect("r3");

    // f4: returns Record containing `#stackOverflow` (exercises ZirType::Record exclusion).
    let sovf = interner.intern("stackOverflow");
    let rec_f = EdgeFact::typed(ZirType::Record(vec![(
        interner.intern("k"),
        ZirType::Atom(Some(sovf)),
    )]));
    let (_, b4, _) = b
        .begin_function(interner.intern("rec_ovf"), &[], true, Span::synthetic())
        .expect("f4");
    let (_, ca) = b
        .emit_const(b4, ConstVal::Atom(sovf), rec_f, Span::synthetic())
        .expect("ca");
    b.set_region_results(b4, &[ca]).expect("r4");

    // Driver calling f0, f1, f2, and f3 with constants.
    let (_, bd, _) = b
        .begin_function(interner.intern("drv"), &[], true, Span::synthetic())
        .expect("fd");
    let (_, c1) = b
        .emit_const(
            bd,
            ConstVal::Int(Int::from(1)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("c1");
    let (_, c_true) = b
        .emit_const(
            bd,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .expect("ct");
    let (_, c_big_s) = b
        .emit_const(
            bd,
            ConstVal::Str("a".repeat(150)),
            str_f.clone(),
            Span::synthetic(),
        )
        .expect("cs");
    let (_, _a0) = b
        .emit_apply(
            bd,
            ApplyTarget::Direct(f0),
            &[c1],
            &[int_f.clone(), int_f.clone()],
            Span::synthetic(),
        )
        .expect("a0");
    let (_, a1) = b
        .emit_apply(
            bd,
            ApplyTarget::Direct(f1),
            &[c1],
            std::slice::from_ref(&int_f),
            Span::synthetic(),
        )
        .expect("a1");
    let (_, a2) = b
        .emit_apply(
            bd,
            ApplyTarget::Direct(f2),
            &[c_true],
            std::slice::from_ref(&int_f),
            Span::synthetic(),
        )
        .expect("a2");
    let (_, a3) = b
        .emit_apply(
            bd,
            ApplyTarget::Direct(f3),
            &[c_big_s, c_big_s],
            std::slice::from_ref(&str_f),
            Span::synthetic(),
        )
        .expect("a3");
    let (_, _s) = b
        .emit_prim(
            bd,
            zed_zir::PrimOp::Add,
            &[a1[0], a2[0]],
            int_f,
            Span::synthetic(),
        )
        .expect("s");
    b.set_region_results(bd, &a3).expect("rd");
    let module = b.finish();

    let limits = StageLimits {
        work_limit: 1_000,
        mem_limit_bytes: 512,
    };
    let res = build_residual_zir_with_limits(&module, &FastHashMap::default(), &interner, limits)
        .expect("residual succeeds");
    assert_eq!(res.side_table.get(a1[0]), Some(&StageTag::Dynamic));
    assert_eq!(res.side_table.get(a2[0]), Some(&StageTag::Dynamic));
    assert_eq!(
        res.side_table.get(a3[0]),
        Some(&StageTag::StaticConst(ConstVal::Str("a".repeat(150))))
    );

    // Lower mem_limit so each 150B string fits at const emit (174B <= 220B),
    // but inserting both params into make_region_frame exceeds 220B and releases frame_bytes.
    let tight = StageLimits {
        work_limit: 1_000,
        mem_limit_bytes: 220,
    };
    let res_tight =
        build_residual_zir_with_limits(&module, &FastHashMap::default(), &interner, tight)
            .expect("tight succeeds");
    assert_eq!(res_tight.side_table.get(a3[0]), Some(&StageTag::Dynamic));
}
