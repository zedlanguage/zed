//! Targeted unit coverage tests for Step 6 Gardel Tier-A CLI modules in `zedc`.

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::abi_and_proof::bindings::{BindingsLang, bench_emit_abi_bindings, emit_bindings};
use crate::abi_and_proof::{AbiAction, AbiArgs, cmd_abi};
use crate::agent_commands::{QueryArgs, cmd_query};
use crate::diff_commands::{DiffArgs, DiffExtraOptions, cmd_diff_with_options};
use crate::doc_commands::{DocArgs, cmd_doc};
use crate::info_and_test::verdict::MutantSummary;
use crate::info_and_test::{GardelTestOptions, TestArgs, test_with_gardel_options};
use crate::inspect_commands::{InspectArgs, cmd_inspect};
use crate::port_cli::RunPortArgs;
use crate::trace_commands::{TraceArgs, cmd_replay_check, cmd_trace};
use crate::{CliOptLevel, Command, ToolingCommand, command_wants_json, execute};
use zed_driver::{DEFAULT_STACK_LIMIT, SyntaxMode};

static SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!(
        "zedc_gardel_cov_{tag}_{}_{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

#[test]
fn cov_abi_bindings_all_types_and_cli_paths() {
    assert_eq!(BindingsLang::parse("c").unwrap(), BindingsLang::C);
    assert_eq!(BindingsLang::parse("c11").unwrap(), BindingsLang::C);
    assert_eq!(BindingsLang::parse("python").unwrap(), BindingsLang::Python);
    assert_eq!(BindingsLang::parse("py").unwrap(), BindingsLang::Python);
    assert!(BindingsLang::parse("rust").is_err());

    let src = r#"
@packed(1)
struct PackedS { a: u8, b: i16, c: u16, d: i32, e: u32, f: i64, g: u64, h: f32, i: f64, j: bool }
@export("c")
f_void(x: i8) -> () = ();
@export("c")
f_struct(p: PackedS) -> i64 = p.f;
@export("c", arena: true)
f_arena(x: i32) -> i32 | #rangeErr = if x >= 0 && x <= 10 then x else #rangeErr;
"#;
    let c_code = bench_emit_abi_bindings(src, "cov_pfx", "c").unwrap();
    assert!(c_code.contains("static_assert"));
    assert!(c_code.contains("cov_pfx_f_void_is_ok"));
    let py_code = bench_emit_abi_bindings(src, "cov_pfx", "python").unwrap();
    assert!(py_code.contains("_pack_ = 1"));
    assert!(py_code.contains("TAG_RANGEERR"));
    assert!(bench_emit_abi_bindings("broken( = ;", "p", "c").is_err());

    // Direct synthetic ExportManifest exercising LentUtf8String, Enum, Pointer (opaque & typed),
    // Array, ContiguousDagArena, 0-arg void fn, and all CPrim variants!
    use zed_codegen::c_abi::{
        AbiStandard, CAbiTarget, CEnumDef, CEnumVariant, CFieldDef, CPrim, CStructDef, CType,
        CTypeArena, LayoutAttr,
    };
    use zed_codegen::ffi_export::{
        ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportParamContract,
        ExportReturnMode, plan_c_exports,
    };
    let mut arena = CTypeArena::new();
    let t_void = arena.prim(CPrim::Void);
    let t_i32 = arena.prim(CPrim::I32);
    let t_ptr_void = arena.ptr(t_void, true, true);
    let t_ptr_i32 = arena.ptr(t_i32, false, false);
    let t_arr = arena.array(t_i32, 4);
    let t_enum = arena.alloc(CType::Enum(CEnumDef {
        name: "MyEnum".to_owned(),
        repr: CPrim::I32,
        variants: vec![CEnumVariant {
            name: "Zero".to_owned(),
            value: 0,
        }],
    }));
    let all_fields: Vec<CFieldDef> = [
        ("p_i128", CPrim::I128),
        ("p_u128", CPrim::U128),
        ("p_cl", CPrim::CLong),
        ("p_cul", CPrim::CULong),
        ("p_sz", CPrim::SizeT),
        ("p_ssz", CPrim::SSizeT),
        ("p_pd", CPrim::PtrDiffT),
        ("p_ld", CPrim::LongDouble),
    ]
    .into_iter()
    .map(|(n, p)| CFieldDef::new(n, arena.prim(p)))
    .chain([
        CFieldDef::new("p_vptr", t_ptr_void),
        CFieldDef::new("p_iptr", t_ptr_i32),
        CFieldDef::new("p_arr", t_arr),
        CFieldDef::new("p_en", t_enum),
    ])
    .collect();
    let t_all = arena.alloc(CType::Struct(CStructDef {
        name: "AllPrims".to_owned(),
        fields: all_fields,
        attr: LayoutAttr::DEFAULT,
    }));
    let spec = ExportModuleSpec {
        prefix: "syn_pfx".to_owned(),
        version: "0.1.0".to_owned(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: vec![t_enum, t_all],
        functions: vec![
            ExportFnSpec {
                zed_name: "noop".to_owned(),
                c_symbol: "syn_pfx_noop".to_owned(),
                kind: ExportKind::C,
                params: Vec::new(),
                ret_c_ty: t_void,
                ret_mode: ExportReturnMode::DirectValue,
                failure_atoms: Vec::new(),
                monomorph_args: Vec::new(),
            },
            ExportFnSpec {
                zed_name: "str_arena".to_owned(),
                c_symbol: "syn_pfx_str_arena".to_owned(),
                kind: ExportKind::C,
                params: vec![
                    ExportParam {
                        name: "s".to_owned(),
                        c_ty: t_ptr_void,
                        contract: ExportParamContract::LentUtf8String,
                        has_default: false,
                    },
                    ExportParam {
                        name: "all".to_owned(),
                        c_ty: t_all,
                        contract: ExportParamContract::ByValueScalarOrStruct,
                        has_default: false,
                    },
                    ExportParam {
                        name: "e".to_owned(),
                        c_ty: t_enum,
                        contract: ExportParamContract::ByValueScalarOrStruct,
                        has_default: false,
                    },
                ],
                ret_c_ty: t_ptr_void,
                ret_mode: ExportReturnMode::ContiguousDagArena,
                failure_atoms: vec!["badInput".to_owned()],
                monomorph_args: Vec::new(),
            },
        ],
    };
    let (cache, manifest) = plan_c_exports(&arena, &spec).unwrap();
    let syn_c = emit_bindings(BindingsLang::C, &arena, &cache, &manifest).unwrap();
    assert!(syn_c.contains("syn_pfx_noop_call(void)"));
    assert!(syn_c.contains("struct syn_pfx_str s"));
    let syn_py = emit_bindings(BindingsLang::Python, &arena, &cache, &manifest).unwrap();
    assert!(syn_py.contains("class MyEnum:"));
    assert!(syn_py.contains("ZedStr(len(_b_s), _b_s)"));
    assert!(syn_py.contains("return None"));
    assert!(syn_py.contains("ctypes.POINTER(ctypes.c_int32)"));

    let d = tmp_dir("abi_bind");
    let f = d.join("m.zed");
    fs::write(&f, "@export(\"c\")\nadd2(a: i32, b: i32) -> i64 = a + b;\n").unwrap();
    let out_h = d.join("out.h");
    let msg = cmd_abi(AbiArgs {
        action: AbiAction::Bindings {
            file: f.clone(),
            lang: "c".to_owned(),
            prefix: Some("my_p".to_owned()),
            out: Some(out_h.clone()),
            target_abi: Some("sysv-amd64".to_owned()),
            std: Some("c11".to_owned()),
            dot_assign: true,
        },
    })
    .unwrap();
    assert!(msg.contains("wrote c bindings"));
    assert!(
        fs::read_to_string(&out_h)
            .unwrap()
            .contains("static_assert")
    );

    let py_stdout = cmd_abi(AbiArgs {
        action: AbiAction::Bindings {
            file: f,
            lang: "python".to_owned(),
            prefix: None,
            out: None,
            target_abi: None,
            std: None,
            dot_assign: true,
        },
    })
    .unwrap();
    assert!(py_stdout.contains("ctypes.CDLL"));
    assert!(!command_wants_json(&Command::Tooling(ToolingCommand::Abi(
        AbiArgs {
            action: AbiAction::Bindings {
                file: PathBuf::from("a.zed"),
                lang: "c".to_owned(),
                prefix: None,
                out: None,
                target_abi: None,
                std: None,
                dot_assign: false,
            }
        }
    ))));
    let _ = fs::remove_dir_all(&d);
}

#[test]
fn cov_trace_replay_diff_compat_doc_laws_mutate_and_black_box() {
    let d = tmp_dir("gardel_all");

    // 1. trace stdout mode, file+plain mode, file+json mode, mock_spec mode, replay --check plain & json, missing log error.
    let prog = d.join("p.zed");
    fs::write(
        &prog,
        "main(m: MainArgs) -> int { m.stdout <- \"tr\"; 7 }\n",
    )
    .unwrap();
    let jsonl_stdout = cmd_trace(TraceArgs {
        file: prog.clone(),
        out: None,
        stack_limit: DEFAULT_STACK_LIMIT,
        port: RunPortArgs {
            mock_ports: true,
            ..RunPortArgs::default()
        },
        json: false,
        dot_assign: true,
    })
    .unwrap();
    assert!(jsonl_stdout.contains("\"schema\":\"zedc.trace.v1\""));

    let tr_file = d.join("tr.jsonl");
    let plain_sum = cmd_trace(TraceArgs {
        file: prog.clone(),
        out: Some(tr_file.clone()),
        stack_limit: DEFAULT_STACK_LIMIT,
        port: RunPortArgs::default(),
        json: false,
        dot_assign: true,
    })
    .unwrap();
    assert!(plain_sum.contains("traced "));

    let mock_spec = d.join("mock.spec");
    fs::write(&mock_spec, "clock=1000,10,1\n").unwrap();
    let json_sum = cmd_trace(TraceArgs {
        file: prog.clone(),
        out: Some(tr_file.clone()),
        stack_limit: DEFAULT_STACK_LIMIT,
        port: RunPortArgs {
            mock_spec: Some(mock_spec),
            ..RunPortArgs::default()
        },
        json: true,
        dot_assign: true,
    })
    .unwrap();
    assert!(json_sum.contains("zedc.trace_summary.v1"));

    let rep_plain = cmd_replay_check(
        &tr_file,
        &prog,
        DEFAULT_STACK_LIMIT,
        false,
        SyntaxMode::DotAssign,
    )
    .unwrap();
    assert!(rep_plain.contains("MATCHED"));
    assert!(
        cmd_replay_check(
            &d.join("missing_trace.jsonl"),
            &prog,
            DEFAULT_STACK_LIMIT,
            false,
            SyntaxMode::DotAssign,
        )
        .is_err()
    );
    let prog_div = d.join("p_div.zed");
    fs::write(
        &prog_div,
        "main(m: MainArgs) -> int { m.stdout <- \"X\"; 9 }\n",
    )
    .unwrap();
    assert!(
        cmd_replay_check(
            &tr_file,
            &prog_div,
            DEFAULT_STACK_LIMIT,
            false,
            SyntaxMode::DotAssign
        )
        .is_err()
    );
    // Cover error paths in `cmd_trace` and `cmd_replay_check` (missing file, bad syntax, bad mock_spec, unwritable out).
    assert!(
        cmd_trace(TraceArgs {
            file: d.join("no_such.zed"),
            out: None,
            stack_limit: DEFAULT_STACK_LIMIT,
            port: RunPortArgs::default(),
            json: false,
            dot_assign: true,
        })
        .is_err()
    );
    let bad_zed = d.join("bad_tr.zed");
    fs::write(&bad_zed, "main() -> int = false;\n").unwrap();
    assert!(
        cmd_trace(TraceArgs {
            file: bad_zed.clone(),
            out: None,
            stack_limit: DEFAULT_STACK_LIMIT,
            port: RunPortArgs::default(),
            json: false,
            dot_assign: true,
        })
        .is_err()
    );
    assert!(
        cmd_trace(TraceArgs {
            file: prog.clone(),
            out: None,
            stack_limit: DEFAULT_STACK_LIMIT,
            port: RunPortArgs {
                mock_spec: Some(d.join("missing.spec")),
                ..RunPortArgs::default()
            },
            json: false,
            dot_assign: true,
        })
        .is_err()
    );
    assert!(
        cmd_trace(TraceArgs {
            file: prog.clone(),
            out: Some(d.clone()),
            stack_limit: DEFAULT_STACK_LIMIT,
            port: RunPortArgs {
                mock_ports: true,
                ..RunPortArgs::default()
            },
            json: false,
            dot_assign: true,
        })
        .is_err()
    );
    assert!(
        cmd_replay_check(
            &tr_file,
            &d.join("no_such.zed"),
            DEFAULT_STACK_LIMIT,
            false,
            SyntaxMode::DotAssign
        )
        .is_err()
    );
    let bad_trace = d.join("corrupt.jsonl");
    fs::write(&bad_trace, "not-a-trace\n").unwrap();
    assert!(
        cmd_replay_check(
            &bad_trace,
            &prog,
            DEFAULT_STACK_LIMIT,
            false,
            SyntaxMode::DotAssign
        )
        .is_err()
    );
    assert!(
        cmd_replay_check(
            &tr_file,
            &bad_zed,
            DEFAULT_STACK_LIMIT,
            false,
            SyntaxMode::DotAssign
        )
        .is_err()
    );
    let rep_exec = execute(Command::Replay {
        check: Some(tr_file.clone()),
        file: prog.clone(),
        log: None,
        stack_limit: DEFAULT_STACK_LIMIT,
        json: true,
        dot_assign: true,
    })
    .unwrap();
    assert!(rep_exec.contains("\"matched\":true"));
    assert!(
        execute(Command::Replay {
            check: None,
            file: prog.clone(),
            log: None,
            stack_limit: DEFAULT_STACK_LIMIT,
            json: false,
            dot_assign: true,
        })
        .is_err()
    );
    assert!(command_wants_json(&Command::Replay {
        check: Some(tr_file),
        file: prog,
        log: None,
        stack_limit: DEFAULT_STACK_LIMIT,
        json: true,
        dot_assign: true,
    }));

    // 2. diff --compat plain ok & breaking err.
    let f1 = d.join("v1.zed");
    let f2 = d.join("v2.zed");
    let f3 = d.join("v3.zed");
    fs::write(&f1, "f(x: int[0..=10]) -> int = x;\n").unwrap();
    fs::write(&f2, "f(x: int[0..=20]) -> int = x;\n").unwrap();
    fs::write(&f3, "f(x: int[0..=5]) -> int = x;\n").unwrap();
    let c_ok = cmd_diff_with_options(
        DiffArgs {
            old: f1.display().to_string(),
            new: Some(f2),
            impact: false,
            json: false,
            dot_assign: true,
        },
        DiffExtraOptions {
            dry_run: false,
            compat: true,
        },
    )
    .unwrap();
    assert!(c_ok.contains("COMPATIBLE"));
    assert!(
        cmd_diff_with_options(
            DiffArgs {
                old: f1.display().to_string(),
                new: Some(f3),
                impact: false,
                json: false,
                dot_assign: true,
            },
            DiffExtraOptions {
                dry_run: false,
                compat: true,
            },
        )
        .is_err()
    );

    // 3. mutate_sites: match guard, method, lambda, index, field, with, else, tuple, foreign skip, impure skip!
    let msrc = d.join("msites.zed");
    fs::write(
        &msrc,
        r#"
@foreign("libm.so.6", "cos")
c_cos: (x: f64) -> f64;
impure_f(m: MainArgs) -> int { m.stdout <- "x"; 1 + 1 }
impure_push() -> int { m.stdout <- "y"; 1 + 1 }
struct PairBox { v: int }
@pure
bump(p: PairBox, k: int) -> int = (p.v + k) div 1;
inc_box(p: PairBox, d: int, idx: int) -> int {
  local_add(a: int) -> int = a + 1;
  _tup = (p.v, d);
  p2 = p with { v = p.bump(d) };
  xs = [p2.v, 0];
  z = xs[idx] else #outOfBounds -> 1;
  g = (x: int) -> x * 1;
  m = match z {
    n where n > 0 -> if !false then local_add(g(n)) - 1 else 0,
    _ -> 1,
  };
  m
} test { (PairBox(v: 2), 3, 0) -> 5 }
"#,
    )
    .unwrap();
    let m_out = test_with_gardel_options(
        TestArgs {
            file: msrc,
            stack_limit: DEFAULT_STACK_LIMIT,
            only: None,
            skip: None,
            replay_only: false,
            mutate: true,
            json: false,
            dot_assign: true,
        },
        crate::info_and_test::CacheOptions {
            no_cache: true,
            cache_dir: None,
        },
        Default::default(),
        Default::default(),
        GardelTestOptions {
            max_mutants: Some(3),
            black_box: true,
        },
    )
    .unwrap();
    assert!(m_out.contains("capped"));
    assert_eq!(MutantSummary::default().mutation_score(), 1.0);
    assert_eq!(MutantSummary::default().effective_catch_rate(), 1.0);

    // 4. doc --markdown + query/inspect --relevant-laws plain.
    let doc_f = d.join("doc_m.zed");
    fs::write(
        &doc_f,
        "/// Demo.\n@cryptosafe\nf(x: int[0..=5]) -> int[0..=5] = x;\n",
    )
    .unwrap();
    let md = cmd_doc(DocArgs {
        file: doc_f.clone(),
        out: None,
        test: false,
        json: false,
        markdown: true,
        document_private: false,
        strict_links: false,
        dot_assign: true,
    })
    .unwrap();
    assert!(md.contains("Trust-Boundary Summary"));
    let ql = cmd_query(QueryArgs {
        file: doc_f.clone(),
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
        relevant_laws: Some("f".to_owned()),
        dot_assign: true,
        json: false,
    })
    .unwrap();
    assert!(ql.contains("ConstantTimeExecution"));
    let il = cmd_inspect(InspectArgs {
        emit: "vcode".to_owned(),
        file: doc_f,
        func: None,
        opt: CliOptLevel::Speed,
        no_proof_opts: false,
        json: false,
        cpu_tiers: None,
        relevant_laws: Some("f".to_owned()),
    })
    .unwrap();
    assert!(il.contains("ConstantTimeExecution"));
    let _ = fs::remove_dir_all(&d);
}
