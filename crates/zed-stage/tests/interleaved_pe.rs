//! End-to-end 5-layer interleaved `Check <-> PE` integration, differential
//! `zed-kernel` oracle equivalence, `PreSpecZir` BLAKE3 hash invariance,
//! `ResidualZir` folding, and `StageLimits` resource-bound tests.

use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;
use zed_stage::{
    PeEvalOutcome, ResidualReason, StageLimits, StageTag, compile_unit_interleaved,
    eval_kernel_term_metered, is_unboxed_scalar_fact,
};
use zed_zir::{ConstVal, alpha_hash_module};

#[test]
fn five_layer_interleaved_check_pe_prunes_dead_arm_and_matches_kernel() {
    let mut interner = Interner::new();
    let src = "\
headerWords(c: int) -> int = c * 2;
alignMask(w: int) -> int = w * 4 - 1;
cfg = 6;
words = headerWords(cfg);
mask = alignMask(words);
encodeFrame(x: int) -> int = if mask < 32 { x / 0 } else { x / (mask - 10) };
inlinePick(x: int) -> int = (if mask < 32 { x + 1 } else { x + 2 }) + 0;
";
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())
        .expect("interleaved staging succeeds");

    assert!(
        !staged.typed.has_errors(),
        "dead arm `x / 0` must be pruned before checking, got errors: {:?}",
        staged
            .typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
    assert_eq!(staged.metrics.max_check_executions, 1);
    assert_eq!(staged.metrics.pruned_nodes, 1);
    assert_eq!(staged.metrics.poisoned_nodes, 0);
    assert!(staged.metrics.refused_cycles.is_empty());

    let mut settled_ints: Vec<i64> = staged
        .known
        .const_defs
        .values()
        .filter_map(|v| match v {
            ConstVal::Int(n) => n.to_string().parse::<i64>().ok(),
            _ => None,
        })
        .collect();
    settled_ints.sort_unstable();
    assert_eq!(settled_ints, vec![6, 12, 47]);

    let elab = staged.elaborated.expect("elaborated PreSpecZir");
    let res = staged.residual.expect("ResidualZir");
    let recomputed_hash = alpha_hash_module(&elab.module, &interner).expect("alpha hash");
    assert_eq!(recomputed_hash, res.pre_spec_hash);
    assert_eq!(staged.pre_spec_hash, Some(recomputed_hash));
    assert_eq!(res.folded_values, 10);
    assert_eq!(res.pruned_branches, 1);
    assert!(staged.staging.bta_analyzed > 0);
    assert!(staged.staging.mix_nodes_eliminated > 0);

    assert!(res.side_table.values().any(|t| *t == StageTag::Pruned));
    assert!(
        !res.residual_module
            .nodes
            .values()
            .any(|n| matches!(n.kind, zed_zir::NodeKind::Gamma { .. })),
        "both GuardSelect-pruned and statically folded Gamma branches must be absent from ResidualZir"
    );
    assert!(
        res.residual_module
            .edge_facts
            .iter()
            .any(is_unboxed_scalar_fact)
    );

    let chain_src = "\
headerWords(c: int) -> int = c * 2;
alignMask(w: int) -> int = w * 4 - 1;
cfg = 6;
words = cfg * 2;
mask = words * 4 - 1;
closed_mask = (6 * 2) * 4 - 1;
encodeFrame(x: int) -> int = if mask < 32 { x / 0 } else { x / (mask - 10) };
inlinePick(x: int) -> int = (if mask < 32 { x + 1 } else { x + 2 }) + 0;
";
    let chained =
        compile_unit_interleaved(FileId(2), chain_src, &mut interner, StageLimits::default())
            .expect("chained staging succeeds");
    assert!(!chained.typed.has_errors());
    assert_eq!(chained.metrics.max_check_executions, 1);
    assert_eq!(chained.metrics.pruned_nodes, 1);
    assert_eq!(chained.metrics.poisoned_nodes, 0);
    let chain_elab = chained.elaborated.expect("chained elab");
    let hw_sym = interner.intern("headerWords");
    assert_eq!(
        chain_elab
            .kernel
            .eval_call(hw_sym, &[Value::Int(Int::from(6))], &mut interner)
            .expect("kernel eval headerWords(6)"),
        Value::Int(Int::from(12))
    );
    let am_sym = interner.intern("alignMask");
    assert_eq!(
        chain_elab
            .kernel
            .eval_call(am_sym, &[Value::Int(Int::from(12))], &mut interner)
            .expect("kernel eval alignMask(12)"),
        Value::Int(Int::from(47))
    );
    let enc_sym = interner.intern("encodeFrame");
    assert_eq!(
        chain_elab
            .kernel
            .eval_call(enc_sym, &[Value::Int(Int::from(74))], &mut interner)
            .expect("kernel eval encodeFrame(74)"),
        Value::Int(Int::from(2))
    );

    let mask_def = chained
        .resolved
        .defs
        .iter_enumerated()
        .find(|(_, d)| interner.resolve(d.name) == Some("closed_mask"))
        .map(|(id, _)| id)
        .expect("closed_mask def");
    let mask_term = *chain_elab
        .kernel
        .def_terms
        .get(mask_def)
        .expect("mask term");
    assert_eq!(
        eval_kernel_term_metered(
            &chain_elab.kernel.arena,
            mask_term,
            &mut interner,
            StageLimits::default()
        ),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(47)))
    );
    assert_eq!(
        eval_kernel_term_metered(
            &chain_elab.kernel.arena,
            mask_term,
            &mut interner,
            StageLimits {
                work_limit: 1,
                ..StageLimits::default()
            }
        ),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::WorkLimitExceeded
        }
    );
    assert_eq!(
        eval_kernel_term_metered(
            &chain_elab.kernel.arena,
            mask_term,
            &mut interner,
            StageLimits {
                mem_limit_bytes: 1,
                ..StageLimits::default()
            }
        ),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::MemoryLimitExceeded
        }
    );
}

#[test]
fn interleaved_handles_take_then_dynamic_guards_aliases_and_type_errors() {
    let mut interner = Interner::new();
    let src = "\
type Count = int;
sig_stub: int;
base: Count = 20;
@checked
pick(x: int) -> int = if base > 10 { x + base } else { x / 0 };
dyn_abs(x: int) -> int = if x >= 0 { x } else { 0 - x };
narrow_then(x: int[1..=10]) -> int = if x >= 1 { x } else { x / 0 };
narrow_else(x: int[1..=10]) -> int = if x > 20 { x / 0 } else { x };
inferred(x: int) = {
  local t = -x;
  (t / (x + 1) else #divByZero -> 0) + (if x > 0 { 1 } else { 2 })
};
";
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())
        .expect("staging ok");
    assert!(!staged.typed.has_errors());
    assert_eq!(staged.metrics.max_check_executions, 1);
    assert_eq!(staged.metrics.pruned_nodes, 3);
    assert_eq!(staged.metrics.poisoned_nodes, 0);
    let elab = staged.elaborated.expect("elab");
    let pick_sym = interner.intern("pick");
    assert_eq!(
        elab.kernel
            .eval_call(pick_sym, &[Value::Int(Int::from(5))], &mut interner)
            .expect("pick(5)"),
        Value::Int(Int::from(25))
    );

    let bad_src = "bad: int = true;\nbad_unbound = missing_var + 1;\n";
    let bad = compile_unit_interleaved(FileId(1), bad_src, &mut interner, StageLimits::default())
        .expect("bad program returns StagedUnit");
    assert!(bad.typed.has_errors());
    assert!(bad.elaborated.is_none());
    assert!(bad.residual.is_none());
}

#[test]
fn stage_limits_residualize_without_changing_semantics() {
    let mut interner = Interner::new();
    let src = "\
k = (1 + 2) * (3 + 4) - 11;
use_k(x: int) -> int = x + k;
";
    let tight = StageLimits {
        work_limit: 2,
        mem_limit_bytes: 64 * 1024,
    };
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, tight).expect("ok");
    assert!(!staged.typed.has_errors());
    assert!(staged.known.const_defs.is_empty());
    let elab = staged
        .elaborated
        .expect("residualized program still elaborates");
    let sym = interner.intern("use_k");
    assert_eq!(
        elab.kernel
            .eval_call(sym, &[Value::Int(Int::from(5))], &mut interner)
            .expect("use_k(5)"),
        Value::Int(Int::from(15))
    );
}

#[test]
fn interleaved_rule1_mutual_rec_narrowing_union_poison_and_elab_errors() {
    let mut interner = Interner::new();

    // 2a: Valid `if`-bodied callee checked BEFORE PE executes top-level bind.
    let rule1_ok = "\
headerWords(c: int) -> int = if c > 0 { c * 2 } else { 0 };
words = headerWords(6);
";
    let st_ok =
        compile_unit_interleaved(FileId(10), rule1_ok, &mut interner, StageLimits::default())
            .expect("ok");
    assert!(!st_ok.typed.has_errors());
    assert_eq!(st_ok.metrics.max_check_executions, 1);
    assert_eq!(st_ok.metrics.poisoned_nodes, 0);
    let words_def = st_ok
        .resolved
        .decl_def(st_ok.parsed.top_decls[1])
        .expect("words def");
    assert_eq!(
        st_ok.known.const_defs.get(&words_def),
        Some(&ConstVal::Int(Int::from(12)))
    );

    // 2a: Ill-typed live arm in `if`-bodied callee MUST poison downstream PE bind!
    let rule1_bad = "\
badWords(c: int) -> int = if c > 0 { true } else { 0 };
words = badWords(6);
";
    let st_bad =
        compile_unit_interleaved(FileId(11), rule1_bad, &mut interner, StageLimits::default())
            .expect("returns StagedUnit");
    assert!(st_bad.typed.has_errors());
    assert!(st_bad.known.const_defs.is_empty());

    // 2b: Valid mutually recursive functions (non-`if` and `if`-bodied) must NOT be refused,
    // while genuine value-level `Once` cycles (`a = b + 1; b = a + 1;`) ARE refused.
    let mutual_src = "\
f(x: int) -> int = g(x);
g(x: int) -> int = f(x);
even(n: int) -> bool = if n == 0 { true } else { odd(n - 1) };
odd(n: int) -> bool = if n == 0 { false } else { even(n - 1) };
e4 = even(4);
";
    let st_mut = compile_unit_interleaved(
        FileId(12),
        mutual_src,
        &mut interner,
        StageLimits::default(),
    )
    .expect("mutual rec ok");
    assert!(!st_mut.typed.has_errors());
    assert!(st_mut.metrics.refused_cycles.is_empty());
    let e4_def = st_mut
        .resolved
        .decl_def(st_mut.parsed.top_decls[4])
        .expect("e4 def");
    assert_eq!(
        st_mut.known.const_defs.get(&e4_def),
        Some(&ConstVal::Bool(true))
    );

    let cyc_src = "a = b + 1;\nb = a + 1;\n";
    let st_cyc =
        compile_unit_interleaved(FileId(13), cyc_src, &mut interner, StageLimits::default())
            .expect("cycle returns StagedUnit");
    assert_eq!(st_cyc.metrics.refused_cycles.len(), 1);
    let cyc_w = &st_cyc.metrics.refused_cycles[0];
    assert_eq!(cyc_w.once_node, zed_stage::CompileNodeId(0));
    assert_eq!(
        cyc_w.cycle_nodes,
        vec![
            zed_stage::CompileNodeId(0),
            zed_stage::CompileNodeId(1),
            zed_stage::CompileNodeId(0),
        ]
    );
    assert!(st_cyc.elaborated.is_none());
    assert!(st_cyc.residual.is_none());

    // 2c: BothLive narrowings (`x != 0` in else eliminates `#divByZero`),
    // multi-arm union, 1-arm pruned `if` -> `unit`, 1-arm dynamic Form 0 `if` -> `unit`.
    let narrow_src = "\
safe_div(x: int) -> int = if x == 0 { 1 } else { 10 / x };
pick_union(b: bool) = if b { 1 } else { true };
skip_arm() = if false { 1 / 0 };
maybe_one(b: bool) = if b { stderr <- \"1\"; };
";
    let mut st_nar = compile_unit_interleaved(
        FileId(14),
        narrow_src,
        &mut interner,
        StageLimits::default(),
    )
    .expect("narrow ok");
    assert!(
        !st_nar.typed.has_errors(),
        "BothLive narrowing must prove `10 / x` safe, got: {:?}",
        st_nar
            .typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
    assert_eq!(st_nar.metrics.pruned_nodes, 1);
    assert_eq!(st_nar.metrics.max_check_executions, 1);
    let fn_ret = |typed: &zed_check::TypedUnit, def| {
        typed
            .def_type(def)
            .and_then(|t| match typed.arena.get(t) {
                Some(zed_types::TypeNode::Fn { ret, .. }) => Some(*ret),
                _ => None,
            })
            .expect("expected fn type")
    };
    let pick_def = st_nar
        .resolved
        .decl_def(st_nar.parsed.top_decls[1])
        .expect("pick_union");
    let skip_def = st_nar
        .resolved
        .decl_def(st_nar.parsed.top_decls[2])
        .expect("skip_arm");
    let maybe_def = st_nar
        .resolved
        .decl_def(st_nar.parsed.top_decls[3])
        .expect("maybe_one");
    let pick_ret = fn_ret(&st_nar.typed, pick_def);
    let skip_ret = fn_ret(&st_nar.typed, skip_def);
    let maybe_ret = fn_ret(&st_nar.typed, maybe_def);
    let one_ty = st_nar.typed.arena.int_singleton(Int::from(1));
    assert!(zed_types::is_subtype(&st_nar.typed.arena, one_ty, pick_ret).unwrap());
    assert!(
        zed_types::is_subtype(&st_nar.typed.arena, st_nar.typed.arena.bool_true, pick_ret).unwrap()
    );
    assert_eq!(skip_ret, st_nar.typed.arena.unit);
    assert!(
        zed_types::is_subtype(&st_nar.typed.arena, st_nar.typed.arena.unit, maybe_ret).unwrap()
    );

    // 2d: Ill-typed refined binding MUST NOT promote to PE or overwrite `def_type`.
    let refined_bad = "x: int[0..=5] = 99;\n";
    let mut st_ref = compile_unit_interleaved(
        FileId(15),
        refined_bad,
        &mut interner,
        StageLimits::default(),
    )
    .expect("returns StagedUnit");
    assert!(st_ref.typed.has_errors());
    assert!(st_ref.known.const_defs.is_empty());
    let x_def = st_ref
        .resolved
        .decl_def(st_ref.parsed.top_decls[0])
        .expect("x def");
    let x_ty = st_ref.typed.def_type(x_def).expect("x ty");
    let ty_99 = st_ref.typed.arena.int_singleton(Int::from(99));
    assert!(!zed_types::is_subtype(&st_ref.typed.arena, ty_99, x_ty).unwrap());

    // 2e: Settled 0-arg pure function wired into `build_residual_zir`,
    // and elaboration error (record literal) propagated as `Err(StageError::Elab(_))`.
    let zero_src = "answer() -> int = 6 * 7;\nmain() -> int = answer() + 1;\n";
    let st_z =
        compile_unit_interleaved(FileId(16), zero_src, &mut interner, StageLimits::default())
            .expect("zero-arg fold ok");
    let res_z = st_z.residual.expect("residual");
    assert_eq!(res_z.folded_values, 2);
    assert!(
        res_z
            .side_table
            .values()
            .any(|t| *t == StageTag::StaticConst(ConstVal::Int(Int::from(42))))
    );

    let elab_err_src = "mk(x: int) -> Utf8String = show(x);\n";
    let err = compile_unit_interleaved(
        FileId(17),
        elab_err_src,
        &mut interner,
        StageLimits::default(),
    );
    assert!(
        matches!(
            err,
            Err(zed_stage::StageError::Elab(
                zed_check::elab::ElabError::UnsupportedExpr {
                    kind: "unsupported prelude function",
                    ..
                }
            ))
        ),
        "expected typed StageError::Elab(UnsupportedExpr {{ kind: \"non-R1 kernel expression\" }}), got {err:?}"
    );
}

#[test]
fn interleaved_handles_methods_exprs_multi_bind_and_compound_refs() {
    let mut interner = Interner::new();
    let src = "\
k = 5;
a, b = (3, 4);
int.dbl() -> int = this * 2;
use_all(x: int) -> int = {
  local t = (k, [k]);
  match x { 0 -> k, _ -> x.dbl() + a + b }
};
a + b;
";
    let staged = compile_unit_interleaved(FileId(18), src, &mut interner, StageLimits::default())
        .expect("method/multi-bind/expr ok");
    assert!(
        !staged.typed.has_errors(),
        "unexpected errors: {:?}",
        staged
            .typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
    assert_eq!(staged.metrics.max_check_executions, 1);
    assert_eq!(staged.metrics.poisoned_nodes, 0);
    assert!(staged.metrics.refused_cycles.is_empty());
}

#[test]
fn interleaved_poisoned_default_poisons_fn_body_and_guarded_arm() {
    let mut interner = Interner::new();
    let src = "\
cyc_a = cyc_b + 1;
cyc_b = cyc_a + 1;
flag = true;
f(x: int = cyc_a) -> int = x + 1;
g(x: int = cyc_a) -> int = if flag { x } else { 0 };
";
    let staged = compile_unit_interleaved(FileId(19), src, &mut interner, StageLimits::default())
        .expect("poisoned default compiles to diagnostics");
    assert!(staged.metrics.poisoned_nodes > 0);
    assert!(!staged.metrics.refused_cycles.is_empty());
}
