//! Unit tests exercising all agent-facing `zedc` subcommands (`skills`, `view`,
//! `query`, `edit`, `dev`, `mem`, `size`, `targets`, `explain`, `check --fix-plan`,
//! and `build --target` `TargetBlocker` refusals).

use std::fs;
use std::path::PathBuf;

use anyhow::{Result, anyhow};
use zed_driver::hash_source_hex;

use crate::agent_commands::{DevArgs, EditArgs, QueryArgs, SkillsAction, SkillsArgs, ViewArgs};
use crate::inspect_commands::{ExplainArgs, MemArgs, SizeArgs, TargetsArgs};
use crate::{BuildCliArgs, CliDiagFormat, CliOptLevel, CliOutputMode, Command, execute};

#[test]
fn agent_cli_subcommands_cover_plain_json_and_error_paths() -> Result<()> {
    let dir = std::env::temp_dir().join(format!("zedc-agent-unit-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    let file = dir.join("sample.zed");
    let src = "/// Adds one.\ninc(x: int) -> int = x + 1;\nmain() -> int = inc(41);\n";
    fs::write(&file, src)?;

    // 1. skills
    assert!(
        execute(Command::Skills(SkillsArgs {
            json: false,
            action: None
        }))?
        .contains("core")
    );
    assert!(
        execute(Command::Skills(SkillsArgs {
            json: true,
            action: Some(SkillsAction::List),
        }))?
        .contains("zedc.skills.list.v1")
    );
    assert!(
        execute(Command::Skills(SkillsArgs {
            json: false,
            action: Some(SkillsAction::Get {
                topic: "core".to_owned(),
                section: Some("Functions".to_owned()),
            }),
        }))?
        .contains("Functions and Bindings")
    );
    assert!(
        execute(Command::Skills(SkillsArgs {
            json: true,
            action: Some(SkillsAction::Get {
                topic: "missing".to_owned(),
                section: None,
            }),
        }))
        .is_err()
    );

    // 2. view
    let outline = execute(Command::View(ViewArgs {
        file: file.clone(),
        outline: true,
        decl: None,
        around: None,
        radius: 5,
        handles: true,
        json: false,
    }))?;
    assert!(outline.contains("inc(x: int) -> int") && outline.contains('#'));
    let decl_json = execute(Command::View(ViewArgs {
        file: file.clone(),
        outline: false,
        decl: Some("inc".to_owned()),
        around: None,
        radius: 5,
        handles: false,
        json: true,
    }))?;
    assert!(decl_json.contains("zedc.view.v1") && decl_json.contains("\"mode\":\"decl\""));
    let around_plain = execute(Command::View(ViewArgs {
        file: file.clone(),
        outline: false,
        decl: None,
        around: Some("2".to_owned()),
        radius: 1,
        handles: false,
        json: false,
    }))?;
    assert!(around_plain.contains("inc(x: int)"));
    let full_view = execute(Command::View(ViewArgs {
        file: file.clone(),
        outline: false,
        decl: None,
        around: None,
        radius: 10,
        handles: true,
        json: false,
    }))?;
    assert!(full_view.contains("main() -> int"));

    // 3. query
    let refs_out = execute(Command::Query(QueryArgs {
        file: file.clone(),
        refs: Some("inc".to_owned()),
        calls: None,
        uses_port: None,
        handle: None,
        type_sig: None,
        pure_only: false,
        no_writes: false,
        by_hash: None,
        duplicates: false,
        holes: false,
        relevant_laws: None,
        dot_assign: false,
        json: false,
    }))?;
    assert!(refs_out.contains("expr_ref"));
    let calls_out = execute(Command::Query(QueryArgs {
        file: file.clone(),
        refs: None,
        calls: Some("inc".to_owned()),
        uses_port: None,
        handle: None,
        type_sig: None,
        pure_only: false,
        no_writes: false,
        by_hash: None,
        duplicates: false,
        holes: false,
        relevant_laws: None,
        dot_assign: false,
        json: true,
    }))?;
    assert!(calls_out.contains("incoming_call"));
    assert!(
        execute(Command::Query(QueryArgs {
            file: file.clone(),
            refs: None,
            calls: None,
            uses_port: Some("stdout".to_owned()),
            handle: None,
            type_sig: None,
            pure_only: false,
            no_writes: false,
            by_hash: None,
            duplicates: false,
            holes: false,
            relevant_laws: None,
            dot_assign: false,
            json: false,
        }))
        .is_ok()
    );
    let handle_token = outline
        .split_whitespace()
        .find(|w| w.starts_with('#') && w.len() >= 5)
        .ok_or_else(|| anyhow!("missing handle token in outline"))?
        .to_owned();
    let handle_out = execute(Command::Query(QueryArgs {
        file: file.clone(),
        refs: None,
        calls: None,
        uses_port: None,
        handle: Some(handle_token),
        type_sig: None,
        pure_only: false,
        no_writes: false,
        by_hash: None,
        duplicates: false,
        holes: false,
        relevant_laws: None,
        dot_assign: false,
        json: true,
    }))?;
    assert!(handle_out.contains("\"mode\":\"handle\""));
    let holes_json = execute(Command::Query(QueryArgs {
        file: file.clone(),
        refs: None,
        calls: None,
        uses_port: None,
        handle: None,
        type_sig: None,
        pure_only: false,
        no_writes: false,
        by_hash: None,
        duplicates: false,
        holes: true,
        relevant_laws: None,
        dot_assign: false,
        json: true,
    }))?;
    assert!(holes_json.contains("\"holes\":[]"));
    let holes_dot = execute(Command::Query(QueryArgs {
        file: file.clone(),
        refs: None,
        calls: None,
        uses_port: None,
        handle: None,
        type_sig: None,
        pure_only: false,
        no_writes: false,
        by_hash: None,
        duplicates: false,
        holes: true,
        relevant_laws: None,
        dot_assign: true,
        json: false,
    }))?;
    assert!(holes_dot.contains("holes: 0"));
    assert!(
        execute(Command::Query(QueryArgs {
            file: file.clone(),
            refs: None,
            calls: None,
            uses_port: None,
            handle: None,
            type_sig: Some("int -> int".to_owned()),
            pure_only: true,
            no_writes: true,
            by_hash: None,
            duplicates: false,
            holes: false,
            relevant_laws: None,
            dot_assign: false,
            json: true,
        }))
        .is_ok()
    );
    assert!(
        execute(Command::Query(QueryArgs {
            file: file.clone(),
            refs: None,
            calls: None,
            uses_port: None,
            handle: None,
            type_sig: None,
            pure_only: false,
            no_writes: false,
            by_hash: Some("0000".to_owned()),
            duplicates: false,
            holes: false,
            relevant_laws: None,
            dot_assign: false,
            json: true,
        }))
        .is_ok()
    );
    assert!(
        execute(Command::Query(QueryArgs {
            file: file.clone(),
            refs: None,
            calls: None,
            uses_port: None,
            handle: None,
            type_sig: None,
            pure_only: false,
            no_writes: false,
            by_hash: None,
            duplicates: true,
            holes: false,
            relevant_laws: None,
            dot_assign: false,
            json: true,
        }))
        .is_ok()
    );
    assert!(
        execute(Command::Query(QueryArgs {
            file: file.clone(),
            refs: None,
            calls: None,
            uses_port: None,
            handle: None,
            type_sig: None,
            pure_only: false,
            no_writes: false,
            by_hash: None,
            duplicates: false,
            holes: false,
            relevant_laws: None,
            dot_assign: false,
            json: false,
        }))
        .is_err()
    );

    // 4. dev, mem, size, targets, explain
    assert!(
        execute(Command::Dev(DevArgs {
            file: file.clone(),
            json: true
        }))?
        .contains("zedc.dev.v1")
    );
    assert!(
        execute(Command::Mem(MemArgs {
            file: file.clone(),
            json: true
        }))?
        .contains("zedc.mem.v1")
    );
    assert!(
        execute(Command::Size(SizeArgs {
            target: file.clone(),
            json: true
        }))?
        .contains("retentionReasons")
    );
    assert!(
        execute(Command::Targets(TargetsArgs {
            check: None,
            backend: None,
            json: true
        }))?
        .contains("zedc.targets.v1")
    );
    assert!(
        execute(Command::Targets(TargetsArgs {
            check: Some("cpu".to_owned()),
            backend: None,
            json: true
        }))?
        .contains("\"ready\":true")
    );
    assert!(
        execute(Command::Targets(TargetsArgs {
            check: Some("cpu".to_owned()),
            backend: None,
            json: false
        }))?
        .contains("ready")
    );
    assert!(
        execute(Command::Targets(TargetsArgs {
            check: Some("mcu".to_owned()),
            backend: None,
            json: true
        }))
        .is_err()
    );
    assert!(
        execute(Command::Explain(ExplainArgs {
            rule_id: "E_TYPE_MISMATCH".to_owned(),
            json: false
        }))?
        .contains("E_TYPE_MISMATCH")
    );
    assert!(
        execute(Command::Explain(ExplainArgs {
            rule_id: "E_TYPE_MISMATCH".to_owned(),
            json: true
        }))?
        .contains("\"code\":\"E_TYPE_MISMATCH\"")
    );

    // 5. build --target mcu refuses cleanly with TargetBlocker; --target cpu succeeds!
    let blocked_res = execute(Command::Build(BuildCliArgs {
        file: file.clone(),
        output: dir.join("mcu_bin"),
        strip: true,
        no_dwarf: true,
        opt: CliOptLevel::Fast,
        stack_limit: 64,
        output_mode: CliOutputMode::Print,
        target: Some("mcu".to_owned()),
        backend: None,
        json: true,
        verify_pins: false,
        remarks: None,
        deny_warnings: false,
        cpu_tiers: None,
        dot_assign: false,
        c_library: false,
        debug: false,
        debug_info: false,
        strict: false,
        target_spec: crate::TargetSpecArgs::default(),
    }));
    let Err(blocked_err) = blocked_res else {
        return Err(anyhow!("expected TargetBlocker error for --target mcu"));
    };
    assert!(blocked_err.to_string().contains("E_TARGET_BLOCKED"));
    let cpu_ok = execute(Command::Build(BuildCliArgs {
        file: file.clone(),
        output: dir.join("cpu_bin"),
        strip: true,
        no_dwarf: true,
        opt: CliOptLevel::Fast,
        stack_limit: 64,
        output_mode: CliOutputMode::Print,
        target: Some("cpu".to_owned()),
        backend: Some("cranelift".to_owned()),
        json: false,
        verify_pins: false,
        remarks: None,
        deny_warnings: false,
        cpu_tiers: None,
        dot_assign: false,
        c_library: false,
        debug: false,
        debug_info: false,
        strict: false,
        target_spec: crate::TargetSpecArgs::default(),
    }))?;
    assert!(cpu_ok.contains("built "));

    // 6. check --fix-plan (with and without explicit --max-safety)
    let bad_div = dir.join("div0.zed");
    fs::write(&bad_div, "main() -> int = 10 div 0;\n")?;
    let plan = execute(Command::Check {
        file: bad_div.clone(),
        format: CliDiagFormat::Plain,
        json: true,
        fix_plan: true,
        max_safety: Some("local-control-or-fallback".to_owned()),
        verify_pins: false,
        opt: CliOptLevel::Fast,
        remarks: None,
        deny_warnings: false,
        dot_assign: false,
        incremental: false,
    })?;
    assert!(plan.contains("local-control-or-fallback"));
    let default_plan = execute(Command::Check {
        file: bad_div,
        format: CliDiagFormat::Plain,
        json: false,
        fix_plan: true,
        max_safety: None,
        verify_pins: false,
        opt: CliOptLevel::Fast,
        remarks: None,
        deny_warnings: false,
        dot_assign: false,
        incremental: false,
    })?;
    assert!(default_plan.contains("proof-waiver"));

    // 7. edit (--replace-decl --body & --body-file, missing body-file error, --rename, --add-param)
    let h0 = hash_source_hex(src);
    let e_inline = execute(Command::Edit(EditArgs {
        file: file.clone(),
        expect_hash: h0.clone(),
        replace_decl: Some("inc".to_owned()),
        body: Some("inc(x: int) -> int = x + 3;".to_owned()),
        body_file: None,
        rename: None,
        add_param: None,
        default: None,
        dry_run: true,
        force: false,
        json: false,
    }))?;
    assert!(e_inline.contains("x + 3"));
    assert!(
        execute(Command::Edit(EditArgs {
            file: file.clone(),
            expect_hash: h0.clone(),
            replace_decl: Some("inc".to_owned()),
            body: None,
            body_file: Some(dir.join("missing_body.zed")),
            rename: None,
            add_param: None,
            default: None,
            dry_run: true,
            force: false,
            json: false,
        }))
        .is_err()
    );
    let body_path = dir.join("body.zed");
    let base_edit = |f: PathBuf, h: String| EditArgs {
        file: f,
        expect_hash: h,
        replace_decl: None,
        body: None,
        body_file: None,
        rename: None,
        add_param: None,
        default: None,
        dry_run: true,
        force: false,
        json: false,
    };

    fs::write(&body_path, "inc(x: int) -> int = x + 2;\n")?;
    let e_replace = execute(Command::Edit(EditArgs {
        replace_decl: Some("inc".to_owned()),
        body_file: Some(body_path),
        json: true,
        ..base_edit(file.clone(), h0.clone())
    }))?;
    assert!(e_replace.contains("\"dry_run\":true") && e_replace.contains("x + 2"));

    let e_add = execute(Command::Edit(EditArgs {
        add_param: Some(vec!["inc".to_owned(), "bias:int".to_owned()]),
        default: Some("10".to_owned()),
        dry_run: false,
        ..base_edit(file.clone(), h0)
    }))?;
    assert!(e_add.contains("written"));

    let updated = fs::read_to_string(&file)?;
    let h1 = hash_source_hex(&updated);
    let e_ren = execute(Command::Edit(EditArgs {
        rename: Some(vec!["inc".to_owned(), "bump".to_owned()]),
        dry_run: false,
        json: true,
        ..base_edit(file.clone(), h1)
    }))?;
    assert!(e_ren.contains("\"written\":true") && e_ren.contains("bump"));

    // Missing op / missing args / bad param spec / hash mismatch error branches
    for bad_edit in [
        EditArgs {
            replace_decl: Some("bump".to_owned()),
            ..base_edit(file.clone(), "0".repeat(64))
        },
        EditArgs {
            add_param: Some(vec!["bump".to_owned(), "z:int".to_owned()]),
            ..base_edit(file.clone(), "0".repeat(64))
        },
        EditArgs {
            add_param: Some(vec!["bump".to_owned(), "badparam".to_owned()]),
            default: Some("0".to_owned()),
            ..base_edit(file.clone(), "0".repeat(64))
        },
        base_edit(file.clone(), "0".repeat(64)),
    ] {
        assert!(execute(Command::Edit(bad_edit)).is_err());
    }

    // Error paths across all agent + inspect subcommands (missing files, invalid handles/rules/types).
    let missing = dir.join("does_not_exist.zed");
    let bad_file = dir.join("ill_typed.zed");
    fs::write(&bad_file, "main() -> bool = 1;\n")?;
    assert!(
        execute(Command::View(ViewArgs {
            file: missing.clone(),
            outline: false,
            decl: None,
            around: None,
            radius: 5,
            handles: false,
            json: false,
        }))
        .is_err()
    );
    assert!(
        execute(Command::View(ViewArgs {
            file: file.clone(),
            outline: false,
            decl: Some("no_such_decl".to_owned()),
            around: None,
            radius: 5,
            handles: false,
            json: false,
        }))
        .is_err()
    );
    assert!(
        execute(Command::Query(QueryArgs {
            file: missing.clone(),
            refs: Some("x".to_owned()),
            calls: None,
            uses_port: None,
            handle: None,
            type_sig: None,
            pure_only: false,
            no_writes: false,
            by_hash: None,
            duplicates: false,
            holes: false,
            relevant_laws: None,
            dot_assign: false,
            json: false,
        }))
        .is_err()
    );
    assert!(
        execute(Command::Query(QueryArgs {
            file: file.clone(),
            refs: None,
            calls: None,
            uses_port: None,
            handle: Some("#zzzz".to_owned()),
            type_sig: None,
            pure_only: false,
            no_writes: false,
            by_hash: None,
            duplicates: false,
            holes: false,
            relevant_laws: None,
            dot_assign: false,
            json: false,
        }))
        .is_err()
    );
    assert!(
        execute(Command::Dev(DevArgs {
            file: missing.clone(),
            json: false,
        }))
        .is_err()
    );
    assert!(
        execute(Command::Mem(MemArgs {
            file: missing.clone(),
            json: false,
        }))
        .is_err()
    );
    assert!(
        execute(Command::Mem(MemArgs {
            file: bad_file,
            json: false,
        }))
        .is_err()
    );
    assert!(
        execute(Command::Edit(EditArgs {
            rename: Some(vec!["a".to_owned(), "b".to_owned()]),
            ..base_edit(missing.clone(), "0".repeat(64))
        }))
        .is_err()
    );
    assert!(
        execute(Command::Size(SizeArgs {
            target: missing,
            json: false,
        }))
        .is_err()
    );
    assert!(
        execute(Command::Explain(ExplainArgs {
            rule_id: "E_DOES_NOT_EXIST".to_owned(),
            json: false,
        }))
        .is_err()
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
