//! Regression tests for Slice 04 `zed-stage` audit findings:
//! - `S4-03`: fail-closed `StageLimits` (`WorkLimitExceeded` / `MemoryLimitExceeded`)
//!   whenever a limit hits a PE node feeding a guard-pruning or type-checking decision.
//! - `S4-09`: self-referential top-level bindings enter the DAG cycle check and are
//!   refused with deterministic 1-node self-loop cycle witnesses.
//! - `S4-10`: live-bytes memory accounting releases popped/overwritten/out-of-scope values.
//! - `S2-07`: Euclidean integer division parity in `eval_r1` matching `zed-kernel`.

use std::fmt::Write as _;

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_stage::{
    PeEvalOutcome, PureFnTable, ResidualReason, StageError, StageLimits, compile_unit_interleaved,
    eval_r1_expr,
};
use zed_syntax::ast::{Decl, ExprId};
use zed_syntax::parse_module;
use zed_zir::ConstVal;

#[test]
fn s4_03_guard_limits_fail_closed_under_tight_work_and_memory_bounds() {
    let src = "\
k() -> int = 2 + 3;
f() -> int = if k() == 5 { 1 } else { 1 / 0 };
";
    let mut interner = Interner::new();
    let ok = compile_unit_interleaved(FileId(100), src, &mut interner, StageLimits::default())
        .expect("default limits prune dead arm and type-check");
    assert!(
        !ok.typed.has_errors(),
        "unexpected diags: {:?}",
        ok.typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    assert_eq!(ok.metrics.max_check_executions, 1);
    assert_eq!(ok.metrics.pruned_nodes, 1);

    for work_limit in [1u64, 4] {
        let tight = StageLimits {
            work_limit,
            ..StageLimits::default()
        };
        let err = compile_unit_interleaved(FileId(101), src, &mut interner, tight)
            .expect_err("guard work limit must fail closed rather than residualize");
        assert_eq!(err, StageError::WorkLimitExceeded { limit: work_limit });
    }

    let tight_mem = StageLimits {
        mem_limit_bytes: 8,
        ..StageLimits::default()
    };
    let mem_err = compile_unit_interleaved(FileId(102), src, &mut interner, tight_mem)
        .expect_err("guard memory limit must fail closed rather than residualize");
    assert_eq!(mem_err, StageError::MemoryLimitExceeded { limit: 8 });
}

#[test]
fn s4_03_bind_feeding_guard_direct_and_transitive_fails_closed() {
    let cases = [
        "\
k = 1 + 1 + 1 + 1 + 1;
f() -> int = if k == 5 { 1 } else { 1 / 0 };
",
        "\
k = 1 + 1 + 1 + 1 + 1;
g() -> int = k;
f() -> int = if g() == 5 { 1 } else { 1 / 0 };
",
    ];
    let mut interner = Interner::new();
    for (idx, src) in cases.iter().enumerate() {
        let ok = compile_unit_interleaved(
            FileId(110 + idx as u32),
            src,
            &mut interner,
            StageLimits::default(),
        )
        .expect("default limits succeed");
        assert!(
            !ok.typed.has_errors(),
            "unexpected diags: {:?}",
            ok.typed
                .diags
                .as_slice()
                .iter()
                .map(|d| (&d.code, &d.headline))
                .collect::<Vec<_>>()
        );
        assert_eq!(ok.metrics.pruned_nodes, 1);

        let tight = StageLimits {
            work_limit: 3,
            ..StageLimits::default()
        };
        let err = compile_unit_interleaved(FileId(120 + idx as u32), src, &mut interner, tight)
            .expect_err("bind feeding guard must fail closed on work limit");
        assert_eq!(err, StageError::WorkLimitExceeded { limit: 3 });

        let tight_mem = StageLimits {
            mem_limit_bytes: 8,
            ..StageLimits::default()
        };
        let merr =
            compile_unit_interleaved(FileId(130 + idx as u32), src, &mut interner, tight_mem)
                .expect_err("bind feeding guard must fail closed on memory limit");
        assert_eq!(merr, StageError::MemoryLimitExceeded { limit: 8 });
    }
}

#[test]
fn s4_03_bind_feeding_divisor_or_refinement_check_fails_closed_without_masking_unrelated_errors() {
    let mut interner = Interner::new();
    let div_src = "\
make_five() -> int = 2 + 3;
k = make_five();
safe(x: int) -> int = x / k;
";
    let ok = compile_unit_interleaved(FileId(140), div_src, &mut interner, StageLimits::default())
        .expect("default limits prove divisor non-zero");
    assert!(
        !ok.typed.has_errors(),
        "unexpected diags: {:?}",
        ok.typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );

    let tight = StageLimits {
        work_limit: 2,
        ..StageLimits::default()
    };
    let err = compile_unit_interleaved(FileId(141), div_src, &mut interner, tight)
        .expect_err("limit hit causing downstream #divByZero error must fail closed");
    assert_eq!(err, StageError::WorkLimitExceeded { limit: 2 });

    let ref_src = "\
make_five() -> int = 2 + 3;
k = make_five();
exact: int[5..=5] = k;
";
    let ok_ref =
        compile_unit_interleaved(FileId(142), ref_src, &mut interner, StageLimits::default())
            .expect("default limits satisfy refinement");
    assert!(!ok_ref.typed.has_errors());
    let err_ref = compile_unit_interleaved(FileId(143), ref_src, &mut interner, tight)
        .expect_err("limit hit causing downstream refinement mismatch must fail closed");
    assert_eq!(err_ref, StageError::WorkLimitExceeded { limit: 2 });

    // Unrelated type error must NOT be masked by a limit hit on an unrelated bind.
    let unrelated_src = "\
k = (1 + 2) * (3 + 4);
use_k(x: int) -> int = x + k;
bad: int = true;
";
    let st = compile_unit_interleaved(
        FileId(144),
        unrelated_src,
        &mut interner,
        StageLimits {
            work_limit: 2,
            ..StageLimits::default()
        },
    )
    .expect("unrelated bind limit must not mask unrelated type error");
    assert!(st.typed.has_errors());
}

#[test]
fn s4_09_self_referential_top_level_binds_are_refused_as_cycles() {
    let mut interner = Interner::new();
    let single_src = "\
x = x + 1;
ok = 42;
";
    let st = compile_unit_interleaved(
        FileId(150),
        single_src,
        &mut interner,
        StageLimits::default(),
    )
    .expect("self-cycle returns StagedUnit with refused_cycles");
    assert_eq!(st.metrics.refused_cycles.len(), 1);
    let cyc = &st.metrics.refused_cycles[0].cycle_nodes;
    assert_eq!(cyc.len(), 2);
    assert_eq!(cyc[0], cyc[1]);
    assert!(st.elaborated.is_none());
    let ok_def = st.resolved.decl_def(st.parsed.top_decls[1]).expect("ok");
    assert_eq!(
        st.known.const_defs.get(&ok_def),
        Some(&ConstVal::Int(Int::from(42)))
    );

    let multi_src = "a, b = (1, a);\n";
    let st_m = compile_unit_interleaved(
        FileId(151),
        multi_src,
        &mut interner,
        StageLimits::default(),
    )
    .expect("multi-target self-cycle returns StagedUnit");
    assert_eq!(st_m.metrics.refused_cycles.len(), 1);
    let mcyc = &st_m.metrics.refused_cycles[0].cycle_nodes;
    assert_eq!(mcyc.len(), 2);
    assert_eq!(mcyc[0], mcyc[1]);
    assert!(st_m.elaborated.is_none());
}

#[test]
fn s4_10_live_memory_accounting_releases_temporaries_overwrites_and_call_frames() {
    let mut src = String::from(
        "inc(n: int) -> int = { u = n + 1; u };\n\
         long_seq = {\n  acc = 1;\n",
    );
    for _ in 0..250 {
        let _ = writeln!(src, "  1 + 2;");
        let _ = writeln!(src, "  acc = inc(acc);");
    }
    src.push_str("  acc\n};\n");
    src.push_str("overwrite_strs = {\n  s = \"0123456789abcdef\";\n");
    for _ in 0..80 {
        src.push_str("  s = \"fedcba9876543210\";\n");
    }
    src.push_str("  len(s)\n};\n");
    src.push_str("big_pow = 2 ^ 100;\n");
    src.push_str("big_str = { a = \"0123456789abcdef\"; b = a ++ a; c = b ++ b; c ++ c };\n");

    let mut interner = Interner::new();
    let parsed = parse_module(FileId(160), &src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut pure_fns = PureFnTable::default();
    for &d in &parsed.top_decls {
        pure_fns.register_decl(&parsed.arena, &resolved, d);
    }
    pure_fns.finalize_transitive_purity(&parsed.arena, &resolved, &interner);
    let known = FastHashMap::default();
    let eval_bind = |idx: usize, mem_limit_bytes: usize| -> PeEvalOutcome {
        let val = match parsed.arena.decl(parsed.top_decls[idx]) {
            Some(Decl::Bind { value, .. }) => *value,
            _ => ExprId(u32::MAX),
        };
        eval_r1_expr(
            &parsed.arena,
            &resolved,
            &interner,
            val,
            &known,
            &pure_fns,
            StageLimits {
                work_limit: 100_000,
                mem_limit_bytes,
            },
        )
    };

    // Cumulative pushes exceed 15 KB, yet live bytes stay < 160 B -> succeeds at 256 B.
    assert_eq!(
        eval_bind(1, 256),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(251)))
    );
    // 80 overwrites of 40-byte strings (~3.2 KB cumulative) succeed under 192 B live limit.
    assert_eq!(
        eval_bind(2, 192),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(16)))
    );
    // Live binary output (`2 ^ 100` = 47 B) exceeds 40 B limit right after operands (36 B).
    assert_eq!(
        eval_bind(3, 40),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::MemoryLimitExceeded
        }
    );
    // Pre-allocation string concat guard rejects oversized `c ++ c` cleanly.
    assert_eq!(
        eval_bind(4, 200),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::MemoryLimitExceeded
        }
    );
}

#[test]
fn s2_07_eval_r1_matches_kernel_euclidean_div_and_positive_mod() {
    let src = "\
d1 = 7 div -2;
d2 = -7 div -2;
d3 = -1 div 4;
m_neg = 7 mod -2;
";
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(170), src, &mut interner, StageLimits::default())
        .expect("staging succeeds");
    let def_val = |idx: usize| {
        let def = staged
            .resolved
            .decl_def(staged.parsed.top_decls[idx])
            .expect("def");
        staged.known.const_defs.get(&def).cloned()
    };
    assert_eq!(def_val(0), Some(ConstVal::Int(Int::from(-3))));
    assert_eq!(def_val(1), Some(ConstVal::Int(Int::from(4))));
    assert_eq!(def_val(2), Some(ConstVal::Int(Int::from(-1))));
    assert_eq!(def_val(3), None);
}

#[test]
fn s4_stage_structs_if_methods_collection_pruning_and_eval_r1_mem_edges() {
    let mut interner = Interner::new();
    let ok_src = "\
struct Point { x: int = 1, y: int = 2 }
int.sign(n: int) -> int = if n >= 0 { this } else { -this };
coll_ops(xs: [int]) -> int = xs.len + xs.push(1).len;
";
    let ok = compile_unit_interleaved(FileId(180), ok_src, &mut interner, StageLimits::default())
        .expect("struct + if-method + collection method pruning succeeds");
    assert!(
        !ok.typed.has_errors(),
        "unexpected diags: {:?}",
        ok.typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    assert!(ok.resolved.errors.is_empty());

    let bad_struct_src = "struct Bad { x: int = true }\n";
    let bad = compile_unit_interleaved(
        FileId(181),
        bad_struct_src,
        &mut interner,
        StageLimits::default(),
    )
    .expect("bad struct returns StagedUnit");
    assert!(bad.typed.has_errors());
    assert!(bad.metrics.poisoned_nodes >= 1);

    // Exercise `unit_env` non-tuple multi-bind, non-UnresolvedName resolve error, and field pruning.
    let edge_srcs = [
        "a, b = 1;\n",
        "dup = 1;\ndup = 2;\n",
        "f(xs: [int]) -> int = xs.bogus;\n",
        "f(xs: [int]) -> int = xs.count;\n",
    ];
    for (i, esrc) in edge_srcs.iter().enumerate() {
        let _ = compile_unit_interleaved(
            FileId(185 + i as u32),
            esrc,
            &mut interner,
            StageLimits::default(),
        )
        .expect("edge unit returns StagedUnit");
    }

    // Exercise live-memory and error paths on `LookupPun`, `eval_name_expr`, `PushUnit`, and bad escape.
    let mem_src = "\
sub(a: int, b: int) -> int = a - b;
e_pun = { a = 1; b = 2; sub(b:, a:) };
e_unit_blk = { t = 1; };
e_local_name = { t = 1; s = \"0123456789abcdef\"; s };
e_name = k_big + k_big;
k_big = 1000000;
e_missing_pun = { a = 1; sub(b:, a:) };
k_unsettled = 1;
e_unsettled = k_unsettled;
";
    let parsed = parse_module(FileId(182), mem_src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut pure_fns = PureFnTable::default();
    for &d in &parsed.top_decls {
        pure_fns.register_decl(&parsed.arena, &resolved, d);
    }
    let mut known = FastHashMap::default();
    let k_def = resolved.decl_def(parsed.top_decls[5]).expect("k_big def");
    known.insert(k_def, ConstVal::Int(Int::from(1_000_000)));
    let eval_at = |idx: usize, mem_limit_bytes: usize| {
        let val = match parsed.arena.decl(parsed.top_decls[idx]) {
            Some(Decl::Bind { value, .. }) => *value,
            _ => ExprId(u32::MAX),
        };
        eval_r1_expr(
            &parsed.arena,
            &resolved,
            &interner,
            val,
            &known,
            &pure_fns,
            StageLimits {
                work_limit: 1000,
                mem_limit_bytes,
            },
        )
    };
    let mem_err = PeEvalOutcome::Residualized {
        reason: ResidualReason::MemoryLimitExceeded,
    };
    assert_eq!(eval_at(1, 50), mem_err);
    assert_eq!(eval_at(2, 20), mem_err);
    assert_eq!(eval_at(3, 60), mem_err);
    assert_eq!(eval_at(4, 30), mem_err);
    assert_eq!(
        eval_at(6, 1024),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::NonStaticOperand
        }
    );
    assert_eq!(
        eval_at(8, 1024),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::NonStaticOperand
        }
    );
    // Also exercise `eval_r1` `Expr::Call` with a missing value/label edge and `settled_zero_arg` mem limit.
    let zero_src = "z() -> int = 123456;\nc = z();\n";
    let zp = parse_module(FileId(183), zero_src, &mut interner);
    let zr = resolve_unit(&zp.arena, &zp.top_decls, &interner, &prelude);
    let mut zfns = PureFnTable::default();
    for &d in &zp.top_decls {
        zfns.register_decl(&zp.arena, &zr, d);
    }
    let c_val = match zp.arena.decl(zp.top_decls[1]) {
        Some(Decl::Bind { value, .. }) => *value,
        _ => ExprId(u32::MAX),
    };
    assert_eq!(
        eval_r1_expr(
            &zp.arena,
            &zr,
            &interner,
            c_val,
            &known,
            &zfns,
            StageLimits {
                work_limit: 1000,
                mem_limit_bytes: 18,
            },
        ),
        mem_err
    );
}
