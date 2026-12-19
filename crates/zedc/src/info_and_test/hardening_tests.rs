//! Direct unit coverage for `hardening`, `agent_review_cmd`, `agent_review_extract`,
//! `agent_review_pack`, and `diff_commands` edge paths.

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{CompileConfig, DEFAULT_STACK_LIMIT, SyntaxMode, compile_source_with_mode};
use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{Annot, AstArena, CallArg, PushTarget};

use crate::agent_review_cmd::{
    CheckExeArgs, ContextArgs, SkillArgs, SpecArgs, cmd_check_exe, cmd_context, cmd_skill, cmd_spec,
};
use crate::agent_review_extract::{FnSpecSurface, ModuleSpecSurface, extract_module_spec};
use crate::agent_review_pack::{
    bench_extract_spec_and_context, classify_annots, compute_authority_diff, format_annot,
    pack_context_bfs, preview_dry_run_effects, record_push_target,
};
use crate::diff_commands::{DiffArgs, DiffExtraOptions, cmd_diff_with_options};
use crate::info_and_test::hardening::{HardeningOptions, run_hardening_probes};
use crate::info_and_test::{TestArgs, test_with_all_options};

static UNIT_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let seq = UNIT_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "zedc_hardening_unit_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn hardening_and_agent_review_unit_paths_cover_all_branches() -> anyhow::Result<()> {
    let dir = temp_dir("all");
    let def = HardeningOptions::default();
    assert!(!def.any_enabled());

    // 1. Direct `cmd_skill` (summary/full, plain/json).
    assert!(
        cmd_skill(SkillArgs {
            full: false,
            json: false
        })?
        .contains("zedc skill v")
    );
    assert!(
        cmd_skill(SkillArgs {
            full: true,
            json: true
        })?
        .contains("zedc.skill.v1")
    );

    // 2. Direct `cmd_spec`, `cmd_context`, `bench_extract_spec_and_context`, and `diff` with
    //    `local`, `@cost`, `@assume`, `#bug`, port push, inferred types, and methods.
    let rich = dir.join("rich.zed");
    let rich_src = "\
struct Item { x: int }

local helper(a: int, b: int) -> int = a + b;

@ensure(x >= 0)
@preallocated
bounded_fn(x: int[0..=8]) -> int = x + 1;

use_helper(x: int) -> int = helper(x, bounded_fn(2));

Item.get_val() -> int = this.x;

bug_fn() -> #bug = #bug;

emit_log(m) {
  m.stdout <- \"log\\n\";
}

main(m) {
  v = bounded_fn(2);
  _ = v;
  emit_log(m);
}
";
    fs::write(&rich, rich_src)?;

    let spec_json = cmd_spec(SpecArgs {
        file: rich.clone(),
        dot_assign: true,
        json: true,
    })?;
    assert!(spec_json.contains("bounded_fn") && spec_json.contains("#bug"));
    let spec_plain = cmd_spec(SpecArgs {
        file: rich.clone(),
        dot_assign: true,
        json: false,
    })?;
    assert!(spec_plain.contains("local helper"));

    let ctx_json = cmd_context(ContextArgs {
        file: rich.clone(),
        budget: 512,
        entry: None,
        dot_assign: true,
        json: true,
    })?;
    assert!(ctx_json.contains("zedc.context.v1"));
    let ctx_plain = cmd_context(ContextArgs {
        file: rich.clone(),
        budget: 18,
        entry: Some("main".to_owned()),
        dot_assign: true,
        json: false,
    })?;
    assert!(ctx_plain.contains("truncated=true"));

    let unit = compile_source_with_mode(
        "rich.zed",
        rich_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let (fn_cnt, ctx_cnt) = bench_extract_spec_and_context(&unit, rich_src.len(), 1024);
    assert!(fn_cnt >= 5 && ctx_cnt >= 1);

    // 3. `compute_authority_diff` and `preview_dry_run_effects` across all set-diff orderings.
    let spec_a = ModuleSpecSurface {
        file: "a.zed".to_owned(),
        unit_hash: "0".to_owned(),
        functions: vec![FnSpecSurface {
            name: "f".to_owned(),
            local: false,
            params: vec![],
            ret_ty: "int".to_owned(),
            signature: "() -> int".to_owned(),
            effects: vec!["readsExternal".to_owned()],
            capabilities: vec!["clock".to_owned(), "net".to_owned()],
            contracts: vec![],
            foreign_calls: vec![],
            assumptions: vec![],
            bug_markers: vec![],
            idempotent_write: false,
            callees: vec![],
        }],
        capabilities: vec!["clock".to_owned(), "net".to_owned()],
        effects: vec!["readsExternal".to_owned()],
        foreign_calls: vec![],
        assumptions: vec![],
        bug_markers: vec![],
    };
    let spec_b = ModuleSpecSurface {
        file: "b.zed".to_owned(),
        unit_hash: "1".to_owned(),
        functions: vec![FnSpecSurface {
            name: "f".to_owned(),
            local: false,
            params: vec![],
            ret_ty: "int".to_owned(),
            signature: "() -> int".to_owned(),
            effects: vec!["writesExternal".to_owned()],
            capabilities: vec!["clock".to_owned(), "stdout:push".to_owned()],
            contracts: vec![],
            foreign_calls: vec!["@foreign(\"c\", \"x\")".to_owned()],
            assumptions: vec!["@assume".to_owned()],
            bug_markers: vec!["#bug".to_owned()],
            idempotent_write: true,
            callees: vec![],
        }],
        capabilities: vec!["clock".to_owned(), "stdout:push".to_owned()],
        effects: vec!["writesExternal".to_owned()],
        foreign_calls: vec!["@foreign(\"c\", \"x\")".to_owned()],
        assumptions: vec!["@assume".to_owned()],
        bug_markers: vec!["#bug".to_owned()],
    };
    let ad = compute_authority_diff(&spec_a, &spec_b);
    assert!(ad.capability_escalation);
    assert_eq!(ad.widened_capabilities, vec!["stdout:push"]);
    assert_eq!(ad.narrowed_capabilities, vec!["net"]);
    let steps = preview_dry_run_effects(&spec_b);
    assert_eq!(steps.len(), 2);

    // Empty `pack_context_bfs` path.
    let empty_spec = ModuleSpecSurface {
        file: "e.zed".to_owned(),
        unit_hash: "0".to_owned(),
        functions: vec![],
        capabilities: vec![],
        effects: vec![],
        foreign_calls: vec![],
        assumptions: vec![],
        bug_markers: vec![],
    };
    assert_eq!(pack_context_bfs(&empty_spec, None, 32).items.len(), 0);

    // `format_annot` / `classify_annots` / `record_push_target` all arms.
    let mut interner = Interner::new();
    let arena = AstArena::new();
    let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
    let a_foreign = Annot {
        name: interner.intern("foreign"),
        args: vec![
            CallArg {
                label: Some(interner.intern("lib")),
                value: None,
                span: sp,
            },
            CallArg {
                label: None,
                value: None,
                span: sp,
            },
        ],
        has_parens: true,
        span: sp,
    };
    let a_assume = Annot {
        name: interner.intern("assume"),
        args: vec![],
        has_parens: false,
        span: sp,
    };
    let a_other = Annot {
        name: interner.intern("docHidden"),
        args: vec![],
        has_parens: false,
        span: sp,
    };
    assert!(format_annot(&arena, &interner, &a_foreign).contains("lib:"));
    let (_, fgn, asm) = classify_annots(&arena, &interner, &[&a_foreign, &a_assume, &a_other]);
    assert_eq!(fgn.len(), 1);
    assert_eq!(asm.len(), 1);
    let mut ports = std::collections::BTreeSet::new();
    record_push_target(
        &PushTarget {
            path: vec![interner.intern("main")],
            port: Some(interner.intern("stdout")),
            keys: vec![],
        },
        &interner,
        &mut ports,
    );
    assert!(ports.contains("stdout:push"));

    // 4. `cmd_diff_with_options` with `--dry-run` and `--impact` (plain & JSON).
    let pure_f = dir.join("pure.zed");
    fs::write(&pure_f, "main() -> int = 1;\n")?;
    let diff_plain = cmd_diff_with_options(
        DiffArgs {
            old: pure_f.display().to_string(),
            new: Some(rich.clone()),
            impact: true,
            json: false,
            dot_assign: true,
        },
        DiffExtraOptions {
            dry_run: true,
            compat: false,
        },
    )?;
    assert!(diff_plain.contains("dry-run effect plan:"));
    let diff_json = cmd_diff_with_options(
        DiffArgs {
            old: pure_f.display().to_string(),
            new: Some(rich.clone()),
            impact: false,
            json: true,
            dot_assign: true,
        },
        DiffExtraOptions {
            dry_run: true,
            compat: false,
        },
    )?;
    assert!(diff_json.contains("\"capability_escalation\":true"));

    // 5. `cmd_check_exe` error paths (missing binary, missing source, non-UTF8 `.zed`).
    assert!(
        cmd_check_exe(CheckExeArgs {
            binary: dir.join("missing.bin"),
            source_or_zir: pure_f.clone(),
            max_bytes: 1_048_576,
            dot_assign: false,
            json: false,
        })
        .is_err()
    );
    let fake_elf = dir.join("fake.bin");
    fs::write(&fake_elf, b"not-elf")?;
    assert!(
        cmd_check_exe(CheckExeArgs {
            binary: fake_elf.clone(),
            source_or_zir: dir.join("missing.zed"),
            max_bytes: 1_048_576,
            dot_assign: false,
            json: false,
        })
        .is_err()
    );
    let bad_utf8 = dir.join("bad_utf8.zed");
    fs::write(&bad_utf8, [0xFFu8, 0xFE])?;
    assert!(
        cmd_check_exe(CheckExeArgs {
            binary: fake_elf,
            source_or_zir: bad_utf8,
            max_bytes: 1_048_576,
            dot_assign: false,
            json: false,
        })
        .is_err()
    );

    // 6. Hardening probes: distrust + hostile (including `#bug` failure, stack trap, & PortCall).
    let trap_f = dir.join("trap.zed");
    fs::write(
        &trap_f,
        "rec(n: int[0..=12], acc: int) -> int = if n <= 0 { acc } else { rec(n - 1, acc + n) - rec(n - 1, acc) };\nmain() -> int = rec(1, 0);\n",
    )?;
    let trap_args = TestArgs {
        file: trap_f,
        stack_limit: 2,
        only: None,
        skip: None,
        replay_only: false,
        mutate: false,
        json: false,
        dot_assign: false,
    };
    assert!(
        run_hardening_probes(
            &trap_args,
            HardeningOptions {
                distrust: true,
                hostile: true,
                fault_all: true,
                fault_budget: 8,
            },
        )
        .is_err()
    );

    // File with PortCall + `#bug` exercises `PortCall` fault site and `io_empty_fail` `#bug` check.
    let port_args = TestArgs {
        file: rich,
        stack_limit: DEFAULT_STACK_LIMIT,
        only: None,
        skip: None,
        replay_only: false,
        mutate: false,
        json: true,
        dot_assign: true,
    };
    assert!(
        run_hardening_probes(
            &port_args,
            HardeningOptions {
                distrust: false,
                hostile: true,
                fault_all: true,
                fault_budget: 64,
            },
        )
        .is_err()
    );

    // `test_with_all_options` fallback to normal test runner when no hardening flags are enabled.
    let ok_test = dir.join("ok_t.zed");
    fs::write(&ok_test, "inc(x: int) -> int = x + 1 test { 2 -> 3 }\n")?;
    let base_res = test_with_all_options(
        TestArgs {
            file: ok_test.clone(),
            stack_limit: DEFAULT_STACK_LIMIT,
            only: None,
            skip: None,
            replay_only: false,
            mutate: false,
            json: false,
            dot_assign: false,
        },
        Default::default(),
        Default::default(),
        Default::default(),
        HardeningOptions::default(),
        Default::default(),
    )?;
    assert!(base_res.contains("1 passed"));

    // Cover distrust-only (`hostile=false`, `fault_all=false`), missing-file error, and clock/IO hostile branches.
    let dist_only = run_hardening_probes(
        &TestArgs {
            file: ok_test.clone(),
            stack_limit: DEFAULT_STACK_LIMIT,
            only: None,
            skip: None,
            replay_only: false,
            mutate: false,
            json: false,
            dot_assign: false,
        },
        HardeningOptions {
            distrust: true,
            hostile: false,
            fault_all: false,
            fault_budget: 64,
        },
    )?;
    assert!(dist_only.contains("distrust:"));
    assert!(
        run_hardening_probes(
            &TestArgs {
                file: dir.join("nope.zed"),
                stack_limit: DEFAULT_STACK_LIMIT,
                only: None,
                skip: None,
                replay_only: false,
                mutate: false,
                json: false,
                dot_assign: false,
            },
            HardeningOptions {
                distrust: true,
                hostile: false,
                fault_all: false,
                fault_budget: 64,
            },
        )
        .is_err()
    );
    let io_f = dir.join("io_clk.zed");
    fs::write(
        &io_f,
        "TOP = 1;\nstruct IoCaps { clock: int, stdin: int }\necho_str(s: Utf8String) -> Utf8String = s;\nread_io(c: IoCaps) -> int {\n  _ = c.clock;\n  _ = c.stdin;\n  TOP + abs(-2)\n}\nmain() -> int = read_io(IoCaps(clock: 1, stdin: 2));\nAFTER = 2;\n",
    )?;
    let io_h = run_hardening_probes(
        &TestArgs {
            file: io_f.clone(),
            stack_limit: DEFAULT_STACK_LIMIT,
            only: None,
            skip: None,
            replay_only: false,
            mutate: false,
            json: true,
            dot_assign: true,
        },
        HardeningOptions {
            distrust: true,
            hostile: true,
            fault_all: false,
            fault_budget: 64,
        },
    )?;
    assert!(io_h.contains("clock zero-delta verified") && io_h.contains("I/O failure atoms"));

    // Invalid `.zed` source fails `run_hardening_probes` closed at `native::check`.
    let bad_f = dir.join("bad_hard.zed");
    fs::write(&bad_f, "f(x: int) -> int = \"not_int\";\n")?;
    assert!(
        run_hardening_probes(
            &TestArgs {
                file: bad_f,
                stack_limit: DEFAULT_STACK_LIMIT,
                only: None,
                skip: None,
                replay_only: false,
                mutate: false,
                json: false,
                dot_assign: false,
            },
            HardeningOptions {
                distrust: true,
                hostile: false,
                fault_all: false,
                fault_budget: 64,
            },
        )
        .is_err()
    );

    // Cover `readsExternal` via `now()` and unannotated signature inference.
    let cli_read = extract_module_spec(
        "cli_read.zed",
        "id(x) = x;\nmain(m: MainArgs) {\n  t = now();\n  a = m.args[0] else #outOfBounds -> \"x\";\n  _ = id(t);\n  m.stdout <- a;\n}\n",
        SyntaxMode::DotAssign,
    )?;
    assert!(cli_read.effects.iter().any(|e| e == "writesExternal"));
    assert!(cli_read.effects.iter().any(|e| e == "readsExternal"));

    let _ = extract_module_spec(
        "ok_t.zed",
        "inc(x: int) -> int = x + 1;\n",
        SyntaxMode::Legacy,
    )?;
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn hardening_distrust_retains_upper_int_extremes_and_fault_all_checks_handlers()
-> anyhow::Result<()> {
    let dir = temp_dir("f4_hardening");

    // 1. Finding 13: unbounded `int` must retain upper extremes (`999_999`, `1_000_000`) so
    //    `--distrust` catches a predicate that only fails at the upper end of the range.
    let samples = super::int_boundary_samples(&zed_domains::IntDomain::top());
    assert!(samples.contains(&-1_000_000));
    assert!(samples.contains(&-999_999));
    assert!(samples.contains(&0));
    assert!(samples.contains(&999_999));
    assert!(samples.contains(&1_000_000));

    let upper_bug = dir.join("upper_bug.zed");
    fs::write(
        &upper_bug,
        "prop_under_cap(x: int) -> bool = x < 999_999;\nmain() -> int = if prop_under_cap(0) { 1 } else { 0 };\n",
    )?;
    let upper_res = run_hardening_probes(
        &TestArgs {
            file: upper_bug,
            stack_limit: DEFAULT_STACK_LIMIT,
            only: None,
            skip: None,
            replay_only: false,
            mutate: false,
            json: true,
            dot_assign: true,
        },
        HardeningOptions {
            distrust: true,
            hostile: false,
            fault_all: false,
            fault_budget: 64,
        },
    );
    assert!(
        upper_res.is_err(),
        "distrust must catch prop_under_cap failing at x >= 999_999"
    );

    // 2. Finding 14: `--fault-all` passes when every Div/Mod/ArrayGet/PortCall is handled
    //    (specific atom, wildcard `_`, or statically proven infallible divisor), and FAILS
    //    when unhandled, handled for the wrong atom, or inside an unhandled Lambda/PortCall.
    let all_handled = dir.join("all_handled.zed");
    fs::write(
        &all_handled,
        "\
safe_div(a: int, b: int) -> int = a div b else #divByZero -> 0;
safe_mod(a: int, b: int) -> int = a mod b else _ -> 0;
safe_half(a: int) -> int = a div 2;
safe_idx(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> 0;
safe_now() -> int = now() else _ -> 0;
main() -> int = safe_div(10, 2) + safe_mod(10, 3) + safe_half(8) + safe_idx([1, 2], 0) + safe_now();
",
    )?;
    let ok_fa = run_hardening_probes(
        &TestArgs {
            file: all_handled,
            stack_limit: DEFAULT_STACK_LIMIT,
            only: None,
            skip: None,
            replay_only: false,
            mutate: false,
            json: true,
            dot_assign: true,
        },
        HardeningOptions {
            distrust: false,
            hostile: false,
            fault_all: true,
            fault_budget: 64,
        },
    )?;
    assert!(ok_fa.contains("\"unhandled_sites\":0"), "{ok_fa}");

    for (fname, src) in [
        (
            "unhandled_div.zed",
            "raw_div(a: int, b: int) -> int | #divByZero = a div b;\nmain() -> int = raw_div(4, 2) else #divByZero -> 0;\n",
        ),
        (
            "wrong_else_atom.zed",
            "wrong_div(a: int, b: int) -> int | #divByZero = a div b else #outOfBounds -> 0;\nmain() -> int = wrong_div(4, 2) else #divByZero -> 0;\n",
        ),
        (
            "unhandled_port.zed",
            "raw_now() -> int | #intOverflow | #ioError | #permissionDenied | #timeout = now();\nmain() -> int = raw_now() else _ -> 0;\n",
        ),
        (
            "unhandled_in_lambda.zed",
            "apply_f(f: int -> int | #divByZero, x: int) -> int = f(x) else #divByZero -> 0;\nmain() -> int = apply_f((x: int) -> 10 div x, 2) else #divByZero -> 0;\n",
        ),
    ] {
        let p = dir.join(fname);
        fs::write(&p, src)?;
        let err = run_hardening_probes(
            &TestArgs {
                file: p,
                stack_limit: DEFAULT_STACK_LIMIT,
                only: None,
                skip: None,
                replay_only: false,
                mutate: false,
                json: true,
                dot_assign: true,
            },
            HardeningOptions {
                distrust: false,
                hostile: false,
                fault_all: true,
                fault_budget: 64,
            },
        )
        .expect_err(&format!(
            "{fname} must fail --fault-all with unhandled_sites > 0"
        ));
        let msg = err.to_string();
        assert!(
            msg.contains("\"unhandled_sites\":1"),
            "{fname}: expected unhandled_sites:1 in {msg}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn hardening_faults_covers_theta_sibling_merge_and_zir_edge_types() -> anyhow::Result<()> {
    use zed_zir::{
        ConstVal, EdgeFact, ElseArm, ModuleBuilder, NodeKind, ParamSpec, PortOp, PrimOp,
        RegionKind, ZirType,
    };

    let mut it = Interner::new();
    let div_sym = it.intern("divByZero");
    let io_sym = it.intern("ioError");
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let b_f = EdgeFact::typed(ZirType::Bool);

    let mut b = ModuleBuilder::new();
    let (r0, _) = b.create_region(RegionKind::Function, &[]).unwrap();
    let f0 = b.add_function(it.intern("f0"), r0, true, sp).unwrap();
    let (_, v_one) = b
        .emit_const(r0, ConstVal::Int(1.into()), i_f.clone(), sp)
        .unwrap();

    // 1. Theta body containing a Div with `ZirType::Unknown` and `ZirType::Atom(None)`
    //    and `ZirType::Atom(Some(divByZero))` and `ZirType::Union([Unknown])`.
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .unwrap();
    let (_, v_f) = b.emit_const(tb, ConstVal::Bool(false), b_f, sp).unwrap();
    let _ = b
        .emit_prim(
            tb,
            PrimOp::Div,
            &[tp[0], tp[0]],
            EdgeFact::typed(ZirType::Unknown),
            sp,
        )
        .unwrap();
    let _ = b
        .emit_prim(
            tb,
            PrimOp::Div,
            &[tp[0], tp[0]],
            EdgeFact::typed(ZirType::Atom(None)),
            sp,
        )
        .unwrap();
    let _ = b
        .emit_prim(
            tb,
            PrimOp::Div,
            &[tp[0], tp[0]],
            EdgeFact::typed(ZirType::Atom(Some(div_sym))),
            sp,
        )
        .unwrap();
    let _ = b
        .emit_prim(
            tb,
            PrimOp::Div,
            &[tp[0], tp[0]],
            EdgeFact::typed(ZirType::Union(vec![ZirType::Unknown])),
            sp,
        )
        .unwrap();
    // PortCall whose output type is `ZirType::Atom(Some(ioError))`.
    let (_, v_ports) = b
        .emit_port_call(
            tb,
            it.intern("clock"),
            PortOp::Read,
            &[tp[0]],
            &[EdgeFact::typed(ZirType::Atom(Some(io_sym)))],
            sp,
        )
        .unwrap();
    let v_port = v_ports[0];
    // Two sibling `ElseHandle`s referencing the same result value `v_port` to hit `.and_modify`.
    let make_sib_else = |b: &mut ModuleBuilder, atom| {
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).unwrap();
        b.set_region_results(eb, &[v_port]).unwrap();
        let (eh, _) = b
            .create_region(
                RegionKind::ElseHandler,
                &[ParamSpec::typed(None, ZirType::Unknown)],
            )
            .unwrap();
        let (_, z) = b
            .emit_const(eh, ConstVal::Int(0.into()), i_f.clone(), sp)
            .unwrap();
        b.set_region_results(eh, &[z]).unwrap();
        b.emit_else_handle(
            tb,
            eb,
            &[ElseArm { atom, handler: eh }],
            None,
            &[],
            std::slice::from_ref(&i_f),
            sp,
        )
        .unwrap();
    };
    make_sib_else(&mut b, div_sym);
    make_sib_else(&mut b, io_sym);

    // Div with 0 outputs + Div whose edge_fact will be popped (missing edge_fact).
    let _ = b
        .emit_node(tb, NodeKind::Prim(PrimOp::Div), &[], &[], sp)
        .unwrap();
    let _ = b
        .emit_prim(tb, PrimOp::Div, &[tp[0], tp[0]], i_f.clone(), sp)
        .unwrap();
    b.set_region_results(tb, &[v_f, tp[0]]).unwrap();
    let (_, v_th) = b
        .emit_theta(r0, tb, &[v_one], std::slice::from_ref(&i_f), sp)
        .unwrap();
    b.set_region_results(r0, &[v_th[0]]).unwrap();
    b.set_entry(f0);
    let mut m = b.finish();
    // Truncate the last two edge_facts (v_th[0] and the last Div output) so the final Div hits
    // the missing-`edge_fact` conservative fallback.
    m.edge_facts.pop();
    m.edge_facts.pop();

    let sites = super::super::hardening_faults::collect_fault_sites(&m, &it);
    // 6 unhandled Div sites + 1 PortCall handled by the merged sibling ElseHandles.
    assert_eq!(sites.len(), 7);
    assert_eq!(sites.iter().filter(|s| s.handled).count(), 1);
    assert_eq!(sites.iter().filter(|s| !s.handled).count(), 6);

    // Un-interned `divByZero` hits `None => eff.catches_all`.
    let empty_it = Interner::new();
    let sites_empty = super::super::hardening_faults::collect_fault_sites(&m, &empty_it);
    assert_eq!(sites_empty.len(), 7);
    assert_eq!(sites_empty.iter().filter(|s| s.handled).count(), 1);
    Ok(())
}
