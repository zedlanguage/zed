//! Unit tests for pure R1 partial evaluation (`eval_r1`, `eval_ops`), `PeCache`,
//! kernel interop, `StageLimits`, and `ResidualZir` scalar folding.

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_resolve::{DefId, PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_stage::{
    PeCache, PeEvalOutcome, PureFnTable, ResidualReason, StageLimits, build_residual_zir,
    compile_unit_interleaved, const_to_edge_fact, const_to_kernel_value, const_val_mem_bytes,
    eval_kernel_term_metered, eval_r1_expr, is_unboxed_scalar_fact, kernel_value_to_const,
};
use zed_syntax::ast::{Decl, ExprId};
use zed_syntax::parse_module;
use zed_zir::{ConstVal, alpha_hash_module};

#[test]
fn r1_pe_eval_covers_operators_blocks_prelude_cache_and_limits() {
    let mut interner = Interner::new();
    let src = "\
@checked
helper(a: int, b: int) -> int = {
  local t = a + b;
  1 + 1;
  t * 2
};
impure_fn(x: int) -> int = {
  out << x;
  x
};
pure_caller(n: int) -> int = helper(-n, 1);
e_arith = (10 - 3) * 4 / 2 + (9 mod 4) + (2 ^ 3);
e_cmp = (3 < 4) && (4 <= 4) && (5 > 4) && (5 >= 5) && (1 == 1) && (1 != 2);
e_short = (false && (1 / 0 == 0)) || (true || (1 / 0 == 0));
e_unary = !false;
e_neg = -7;
e_fneg = -1.5;
e_f32 = 1.5f32;
e_str = \"hi\" ++ \"!\";
e_atom = #ok;
e_pre = abs(-5) + abs(5) + min(3, 9) + max(2, 8) + len(\"abcd\");
e_call = pure_caller(3);
e_if_t = if 1 < 2 { 11 } else { 22 };
e_if_f = if 2 < 1 { 11 } else { 22 };
e_if_unit = if false { 1 };
e_block_unit = { 1 + 2; };
e_div0 = 1 / 0;
e_pow_big = 2 ^ 2048;
e_impure = impure_fn(4);
e_tup = (1, 2);
e_bad_unary = -true;
e_bad_bin = 1 + true;
e_bad_if = if 1 { 2 } else { 3 };
e_bad_short = 1 && true;
e_bad_arity = helper(1);
e_bad_pre = len(1);
e_bad_destr = { local a, b = (1, 2); a };
e_bad_ret = { return 1; };
e_bad_callee = (1 + 2)(3);
";
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut pure_fns = PureFnTable::default();
    for &d in &parsed.top_decls {
        pure_fns.register_decl(&parsed.arena, &resolved, d);
    }
    let ok_sym = interner.intern("ok");
    let known = FastHashMap::default();
    let eval_decl = |idx: usize, limits: StageLimits| -> PeEvalOutcome {
        let expr: ExprId = match parsed.arena.decl(parsed.top_decls[idx]) {
            Some(Decl::Bind { value, .. }) => *value,
            _ => ExprId(u32::MAX),
        };
        assert_ne!(expr, ExprId(u32::MAX));
        eval_r1_expr(
            &parsed.arena,
            &resolved,
            &interner,
            expr,
            &known,
            &pure_fns,
            limits,
        )
    };
    let lim = StageLimits::default();
    let expected_ok: &[(usize, ConstVal)] = &[
        (3, ConstVal::Int(Int::from(23))),
        (4, ConstVal::Bool(true)),
        (5, ConstVal::Bool(true)),
        (6, ConstVal::Bool(true)),
        (7, ConstVal::Int(Int::from(-7))),
        (8, ConstVal::F64(CanonF64::new(-1.5))),
        (9, ConstVal::F32(CanonF32::new(1.5))),
        (10, ConstVal::Str("hi!".into())),
        (11, ConstVal::Atom(ok_sym)),
        (12, ConstVal::Int(Int::from(25))),
        (13, ConstVal::Int(Int::from(-4))),
        (14, ConstVal::Int(Int::from(11))),
        (15, ConstVal::Int(Int::from(22))),
        (16, ConstVal::Unit),
        (17, ConstVal::Unit),
    ];
    for (idx, exp) in expected_ok {
        assert_eq!(eval_decl(*idx, lim), PeEvalOutcome::Evaluated(exp.clone()));
    }
    assert_eq!(
        eval_decl(18, lim),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::RuntimeFailure
        }
    );
    assert!(
        matches!(
            eval_decl(19, lim),
            PeEvalOutcome::Evaluated(ConstVal::Int(_))
        ),
        "2 ^ 2048 must evaluate under default StageLimits::mem_limit_bytes"
    );
    assert_eq!(
        eval_decl(
            19,
            StageLimits {
                work_limit: 1000,
                mem_limit_bytes: 128,
            }
        ),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::MemoryLimitExceeded
        }
    );
    assert_eq!(
        eval_decl(20, lim),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::Impure
        }
    );
    assert_eq!(
        eval_decl(21, lim),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::NonStaticOperand
        }
    );
    for bad_idx in [22, 23, 24, 25] {
        assert_eq!(
            eval_decl(bad_idx, lim),
            PeEvalOutcome::Residualized {
                reason: ResidualReason::RuntimeFailure
            }
        );
    }
    for non_static_idx in [26, 27, 28, 29, 30] {
        assert_eq!(
            eval_decl(non_static_idx, lim),
            PeEvalOutcome::Residualized {
                reason: ResidualReason::NonStaticOperand
            }
        );
    }
    // Exercise memory limits on unary, binary, and prelude outputs plus missing ExprId
    assert_eq!(
        eval_decl(
            7,
            StageLimits {
                work_limit: 1000,
                mem_limit_bytes: 17,
            }
        ),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::MemoryLimitExceeded
        }
    );
    assert_eq!(
        eval_decl(
            3,
            StageLimits {
                work_limit: 1000,
                mem_limit_bytes: 36,
            }
        ),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::MemoryLimitExceeded
        }
    );
    assert_eq!(
        eval_decl(
            12,
            StageLimits {
                work_limit: 1000,
                mem_limit_bytes: 20,
            }
        ),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::MemoryLimitExceeded
        }
    );
    assert_eq!(
        eval_r1_expr(
            &parsed.arena,
            &resolved,
            &interner,
            ExprId(99_999),
            &known,
            &pure_fns,
            lim,
        ),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::RuntimeFailure
        }
    );
}

#[test]
fn pe_cache_value_conversions_and_residual_helpers_cover_all_variants() {
    let mut interner = Interner::new();
    let tag = interner.intern("tag");
    let vals = vec![
        ConstVal::Unit,
        ConstVal::Bool(true),
        ConstVal::Int(Int::from(99)),
        ConstVal::Rat(Rat::from_int(Int::from(7))),
        ConstVal::F64(CanonF64::new(2.25)),
        ConstVal::F32(CanonF32::new(1.5)),
        ConstVal::Str("abc".into()),
        ConstVal::Bytes(vec![65, 66]),
        ConstVal::Atom(tag),
    ];

    let mut cache = PeCache::new();
    for (idx, v) in vals.iter().enumerate() {
        assert!(const_val_mem_bytes(v) >= 16);
        let fact = const_to_edge_fact(v);
        if matches!(
            v,
            ConstVal::Int(_)
                | ConstVal::Bool(_)
                | ConstVal::F64(_)
                | ConstVal::F32(_)
                | ConstVal::Unit
                | ConstVal::Atom(_)
        ) {
            assert!(is_unboxed_scalar_fact(&fact));
        }
        let kv = const_to_kernel_value(v);
        if !matches!(v, ConstVal::F32(_)) {
            assert_eq!(kernel_value_to_const(&kv), Some(v.clone()));
        }
        let key = PeCache::key_for_expr(ExprId(idx as u32), &[(DefId(idx as u32), v)]);
        assert!(cache.get(&key).is_none());
        cache.insert(key, PeEvalOutcome::Evaluated(v.clone()));
        assert_eq!(cache.get(&key), Some(PeEvalOutcome::Evaluated(v.clone())));
    }
    assert_eq!(cache.hits, vals.len());
    assert_eq!(cache.misses, vals.len());
    assert_eq!(kernel_value_to_const(&Value::Tuple(vec![])), None);

    let empty_mod = zed_zir::ZirModule::new();
    let res = build_residual_zir(&empty_mod, &FastHashMap::default(), &interner).expect("empty ok");
    assert_eq!(
        res.pre_spec_hash,
        alpha_hash_module(&empty_mod, &interner).unwrap()
    );

    let mut bad_mod = zed_zir::ZirModule::new();
    bad_mod.entry = Some(zed_zir::FuncId(99));
    assert!(build_residual_zir(&bad_mod, &FastHashMap::default(), &interner).is_err());
    let mut bad_span_mod = zed_zir::ZirModule::new();
    bad_span_mod.node_spans.push(zed_span::Span::synthetic());
    assert!(build_residual_zir(&bad_span_mod, &FastHashMap::default(), &interner).is_err());

    let prim_src = "\
zero_arg() -> int = 10;
dbl(n: int) -> int = n * 2;
choose(n: int) -> int = if n > 0 { n } else { 0 };
pow_fn(n: int) -> int = n ^ 2;
a = 10;
b = 3;
fold_all(x: int) -> int = {
  local _t3 = (a, b, a);
  local z = (-a) + (-x) + (a / b) + (a mod b) + (a ^ b) + zero_arg() + dbl(x) + choose(a) + pow_fn(a);
  local p = (!(a == b)) && (!(x == 0)) && ((a != b) || (a <= b) || (a >= b));
  if p { x + z } else { 0 }
};
";
    let prim_staged =
        compile_unit_interleaved(FileId(3), prim_src, &mut interner, StageLimits::default())
            .expect("prim_staged ok");
    assert!(!prim_staged.typed.has_errors());
    let prim_elab = prim_staged.elaborated.expect("prim elab");
    let mut fn_consts = FastHashMap::default();
    if let Some(z_def) = prim_staged
        .resolved
        .decl_def(prim_staged.parsed.top_decls[0])
        && let Some(&z_fid) = prim_elab.func_ids.get(z_def)
    {
        fn_consts.insert(z_fid, ConstVal::Int(Int::from(10)));
    }
    fn_consts.insert(zed_zir::FuncId(999), ConstVal::Int(Int::from(1)));
    let prim_res = build_residual_zir(&prim_elab.module, &fn_consts, &interner).expect("fold ok");
    assert!(prim_res.folded_values >= 5);
    assert!(prim_res.pruned_branches >= 1);

    let mut k_arena = zed_kernel::TermArena::new();
    let tup_t = k_arena.alloc(zed_kernel::Term::Tuple(vec![]));
    assert_eq!(
        eval_kernel_term_metered(&k_arena, tup_t, &mut interner, StageLimits::default()),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::RuntimeFailure
        }
    );
    let bad_var = k_arena.alloc(zed_kernel::Term::Var(tag));
    assert_eq!(
        eval_kernel_term_metered(&k_arena, bad_var, &mut interner, StageLimits::default()),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::RuntimeFailure
        }
    );
}

#[test]
fn r1_semantics_unicode_escapes_floats_mod_scoping_labels_and_transitive_purity() {
    let mut interner = Interner::new();
    let src = "\
sub(a: int, b: int) -> int = a - b;
impure_ret(x: int) -> int = { return { m.stdout <- x; x }; };
mid_impure(x: int) -> int = impure_ret(x);
top_impure(x: int) -> int = mid_impure(x);
e_len_uni = len(\"é\") + len(\"héllo\");
e_esc = \"a\\nb\\\"c\\\\d\";
e_neg_zero = (-0.0 == 0.0) && (1.0 < 2.0) && (2.0 <= 2.0) && (3.0 > 2.0) && (3.0 >= 3.0);
e_nan_eq = (0.0 / 0.0) == (0.0 / 0.0);
e_nan_ne = (0.0 / 0.0) != (0.0 / 0.0);
e_mod_pos = (-1) mod 4;
e_mod_neg_div = (-7) mod (-4);
e_scope = { local x = 1; local y = { local x = 2; x }; x * 10 + y };
e_inner_read = { local x = 1; local y = { local z = 2; x + z }; y };
e_labeled = sub(b: 1, a: 10);
e_punned = { local a = 10; local b = 3; sub(b:, a:) };
e_dup_lbl = sub(a: 1, a: 2);
e_bad_lbl = sub(z: 1, b: 2);
e_too_many = sub(1, 2, 3);
e_trans_impure = top_impure(5);
";
    let parsed = parse_module(FileId(4), src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut pure_fns = PureFnTable::default();
    for &d in &parsed.top_decls {
        pure_fns.register_decl(&parsed.arena, &resolved, d);
    }
    pure_fns.finalize_transitive_purity(&parsed.arena, &resolved, &interner);

    for idx in [1, 2, 3] {
        let d = resolved.decl_def(parsed.top_decls[idx]).expect("def");
        assert_eq!(pure_fns.purity.get(&d), Some(&zed_zir::Purity::Impure));
        assert!(!pure_fns.funcs.contains_key(&d));
    }

    let known = FastHashMap::default();
    let lim = StageLimits::default();
    let eval_at = |idx: usize| -> PeEvalOutcome {
        let value = match parsed.arena.decl(parsed.top_decls[idx]) {
            Some(Decl::Bind { value, .. }) => *value,
            _ => ExprId(u32::MAX),
        };
        assert_ne!(value, ExprId(u32::MAX));
        eval_r1_expr(
            &parsed.arena,
            &resolved,
            &interner,
            value,
            &known,
            &pure_fns,
            lim,
        )
    };
    assert_eq!(
        eval_at(4),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(6)))
    );
    assert_eq!(
        eval_at(5),
        PeEvalOutcome::Evaluated(ConstVal::Str("a\nb\"c\\d".into()))
    );
    assert_eq!(eval_at(6), PeEvalOutcome::Evaluated(ConstVal::Bool(true)));
    assert_eq!(eval_at(7), PeEvalOutcome::Evaluated(ConstVal::Bool(false)));
    assert_eq!(eval_at(8), PeEvalOutcome::Evaluated(ConstVal::Bool(true)));
    assert_eq!(
        eval_at(9),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(3)))
    );
    assert_eq!(
        eval_at(10),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::RuntimeFailure
        }
    );
    assert_eq!(
        eval_at(11),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(12)))
    );
    assert_eq!(
        eval_at(12),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(3)))
    );
    assert_eq!(
        eval_at(13),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(9)))
    );
    assert_eq!(
        eval_at(14),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(7)))
    );
    for err_idx in [15, 16, 17] {
        assert_eq!(
            eval_at(err_idx),
            PeEvalOutcome::Residualized {
                reason: ResidualReason::RuntimeFailure
            }
        );
    }
    assert_eq!(
        eval_at(18),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::Impure
        }
    );
}

#[test]
fn residual_fold_direct_call_guards_arity_results_and_outer_captures() {
    use zed_span::Span;
    use zed_zir::{ApplyTarget, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType};

    let mut interner = Interner::new();
    let f_two_res = interner.intern("two_res");
    let f_caller = interner.intern("caller");
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);

    // Callee returning 2 results (must NOT fold as single-result pure call!)
    let (r_cal, p_cal) = b
        .create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])
        .unwrap();
    b.set_region_results(r_cal, &[p_cal[0], p_cal[0]]).unwrap();
    let fid_two = b
        .add_function(f_two_res, r_cal, true, Span::synthetic())
        .unwrap();

    // Caller invoking `two_res(5)`
    let (r_main, _) = b.create_region(RegionKind::Function, &[]).unwrap();
    let (_, c5) = b
        .emit_const(
            r_main,
            ConstVal::Int(Int::from(5)),
            int_f.clone(),
            Span::synthetic(),
        )
        .unwrap();
    let (_, outs) = b
        .emit_apply(
            r_main,
            ApplyTarget::Direct(fid_two),
            &[c5],
            &[int_f.clone(), int_f.clone()],
            Span::synthetic(),
        )
        .unwrap();
    let (_, sum) = b
        .emit_prim(
            r_main,
            PrimOp::Add,
            &[outs[0], outs[1]],
            int_f,
            Span::synthetic(),
        )
        .unwrap();
    b.set_region_results(r_main, &[sum]).unwrap();
    let _ = b
        .add_function(f_caller, r_main, true, Span::synthetic())
        .unwrap();

    let module = b.finish();
    let res = build_residual_zir(&module, &FastHashMap::default(), &interner).expect("valid");
    assert_eq!(res.folded_values, 0);
}
