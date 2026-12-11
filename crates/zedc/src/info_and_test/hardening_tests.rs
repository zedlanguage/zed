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
        DiffExtraOptions { dry_run: true },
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
        DiffExtraOptions { dry_run: true },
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
        "rec(n: int[0..=12]) -> int = if n <= 1 { n } else { rec(n - 1) + rec(n - 2) };\nmain() -> int = rec(1);\n",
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
