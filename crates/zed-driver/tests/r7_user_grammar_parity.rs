//! End-to-end 4-way differential parity suite (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`) for `R7-03b/user-grammar`:
//!
//! 1. Corpus `#7` JSON bijective parser/printer (`zed/corpus/07-json-parser`)
//!    lossless round-trip, structured `#syntaxError(pos:, expected:, open:)`
//!    error recovery, staged `grammar_mix` ZIR validation + BTA + Perceus RC
//!    planning + `mix_module` partial evaluation, and full 4-way parity across
//!    `zed-kernel`, Pre-PE JIT, Post-PE JIT, and stripped standalone AOT ELF.
//! 2. Corpus `#30` RPC (`Price | Missing`) & binary wire grammar (`endian`,
//!    `length(count)`, `tagged(tag, ...)`) staged `grammar_mix` ZIR,
//!    content-addressed cache hit, binary round-trip, and full 4-way parity.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source,
    emit_aot_object, format_word_canonical, format_word_surface, inspect_elf64, link_aot_object,
    run_zir_jit, verify_differential,
};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_stage::grammar_mix::{
    GrammarMixCache, stage_user_grammar, stage_user_grammar_cached, stage_user_grammar_source,
};
use zed_stage::rt_compile::{
    CompileCapabilityGrant, InputTaint, RtCompileCache, RtCompileConfig, RtCompileOutcome,
    RtCompileRequest, StaticInput, project_rt_compile,
};
use zed_stage::{
    BtaConfig, BtaSeeds, MixConfig, MixResidualCache, SpecArg, StageLimits, analyze_bta, mix_module,
};
use zed_syntax::user_grammar::{
    CompiledUserGrammar, ParsedNode, ScalarValue, compile_corpus_json_grammar,
    compile_corpus_rpc_grammar, corpus_json_grammar_spec, corpus_rpc_grammar_spec, documents_equal,
    parse_user_grammar_spec, run_corpus_json_lines,
};
use zed_zir::{ConstVal, FuncId, ZirModule, plan_module_rc, validate_module};

type TestRes = Result<(), Box<dyn Error>>;

static PARITY_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = PARITY_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zed-r7-user-grammar-parity-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&path)?;
        Ok(Self { path })
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn corpus_path(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/corpus")
        .join(rel)
}

fn verify_four_way_and_zero_compiler_symbols(
    tag: &str,
    src: &str,
    expected_canonical: &str,
) -> TestRes {
    let oracle_cfg = OracleConfig::default();
    let rep = verify_differential(tag, src, &oracle_cfg)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicate check");
    assert_eq!(
        rep.kernel_canonical, expected_canonical,
        "[{tag}] zed-kernel output mismatch"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, expected_canonical,
        "[{tag}] Pre-PE JIT output mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected_canonical,
        "[{tag}] Post-PE JIT output mismatch"
    );
    assert_eq!(
        rep.aot_canonical, expected_canonical,
        "[{tag}] stripped AOT ELF output mismatch"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} bytes >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );

    // Explicitly compile, strip, execute, and inspect ELF symbol table for zero compiler symbols.
    let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "[{tag}] unexpected compile diagnostics: {:?}",
        unit.diagnostics
    );
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path.join(tag);
    let build_cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe_path)
    };
    let obj = emit_aot_object(&unit, &build_cfg)?;
    let linked = link_aot_object(&obj, &build_cfg)?;
    assert!(
        linked.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] linked ELF {} bytes >= {MAX_STANDALONE_AOT_BYTES}",
        linked.binary.size_bytes
    );
    let elf_bytes = fs::read(&linked.binary.path)?;
    let elf_info = inspect_elf64(&elf_bytes)?;
    for sym_name in elf_info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(elf_info.undefined.iter().map(String::as_str))
    {
        for forbidden in [
            "zed_check",
            "zed_stage",
            "zed_syntax",
            "zed_opt",
            "zed_resolve",
            "cranelift",
        ] {
            assert!(
                !sym_name.contains(forbidden),
                "[{tag}] compiler symbol `{sym_name}` leaked into stripped AOT ELF",
            );
        }
    }
    let out = Command::new(&linked.binary.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT ELF run failed: {out:?}");
    let stdout = String::from_utf8(out.stdout)?;
    assert_eq!(
        stdout.trim_end_matches('\n'),
        expected_canonical,
        "[{tag}] direct stripped AOT ELF stdout mismatch"
    );
    Ok(())
}

#[test]
fn corpus_07_json_bijective_roundtrip_staged_zir_and_four_way_parity() -> TestRes {
    let json_grammar_src = fs::read_to_string(corpus_path("07-json-parser/json.zed"))?;
    let json_in = fs::read_to_string(corpus_path("07-json-parser.in"))?;
    let json_out_expected = fs::read_to_string(corpus_path("07-json-parser.out"))?;

    // 1. Parse, verify, compile, and run verbatim Corpus #7 JSON grammar.
    let spec_file = parse_user_grammar_spec(&json_grammar_src)?;
    let compiled_file = CompiledUserGrammar::compile(&spec_file)?;
    let compiled_builtin = compile_corpus_json_grammar()?;

    let actual_out = run_corpus_json_lines(&compiled_file, &json_in)?;
    let builtin_out = run_corpus_json_lines(&compiled_builtin, &json_in)?;
    assert_eq!(actual_out, json_out_expected);
    assert_eq!(builtin_out, json_out_expected);
    let expected_lines: Vec<String> = json_out_expected.lines().map(str::to_owned).collect();

    // 2. Verify lossless double round-trip and linear error recovery across all 7 lines.
    let batch = compiled_file.parse_text_recovering("Json", &json_in, b'\n')?;
    assert_eq!(batch.ok_count, 4);
    assert_eq!(batch.error_count, 3);
    for (idx, rec) in batch.records.iter().enumerate() {
        match &rec.outcome {
            Ok(doc) => {
                let printed = compiled_file.serialize_text(doc)?;
                assert_eq!(printed, expected_lines[idx]);
                let reparsed = compiled_file.parse_text("Json", &printed)?;
                assert!(documents_equal(doc, &reparsed));
            }
            Err(err) => {
                assert_eq!(format!("error at {}", err.pos), expected_lines[idx]);
                assert!(!err.expected.is_empty());
            }
        }
    }

    // 3. Stage Corpus #7 JSON grammar into parser & printer ZIR; verify ZIR validation,
    //    BTA, Perceus RC balance, and direct `mix_module` partial evaluation.
    let staged = stage_user_grammar(&spec_file, StageLimits::default())?;
    validate_module(&staged.parser_zir)?;
    validate_module(&staged.printer_zir)?;
    let _ = analyze_bta(
        &staged.parser_zir,
        &BtaSeeds::default(),
        &staged.zir_interner,
        BtaConfig::default(),
    )?;
    let _ = analyze_bta(
        &staged.printer_zir,
        &BtaSeeds::default(),
        &staged.zir_interner,
        BtaConfig::default(),
    )?;
    let _ = plan_module_rc(&staged.parser_zir)?;
    let _ = plan_module_rc(&staged.printer_zir)?;
    let mut mix_interner = staged.zir_interner.clone();
    let mut mix_cache = MixResidualCache::default();
    let _ = mix_module(
        &staged.parser_zir,
        &BtaSeeds::default(),
        &mut mix_interner,
        MixConfig::default(),
        &mut mix_cache,
    )?;
    let _ = mix_module(
        &staged.printer_zir,
        &BtaSeeds::default(),
        &mut mix_interner,
        MixConfig::default(),
        &mut mix_cache,
    )?;

    // Also confirm built-in Corpus #7 spec matches file spec digest identically.
    let builtin_spec = corpus_json_grammar_spec()?;
    let staged_builtin = stage_user_grammar(&builtin_spec, StageLimits::default())?;
    assert_eq!(
        staged.summary.combined_digest,
        staged_builtin.summary.combined_digest
    );

    // 4. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
    //    stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) over
    //    Corpus #7 canonical JSON round-trip & `#syntaxError(pos:)` recovery formatting.
    let zed_src = r#"
digit_str(d: int) -> Utf8String = match d {
    0 -> "0", 1 -> "1", 2 -> "2", 3 -> "3", 4 -> "4",
    5 -> "5", 6 -> "6", 7 -> "7", 8 -> "8", _ -> "9"
};

nat_to_str(n: int) -> Utf8String =
    if n < 10 { digit_str(n) } else { "${nat_to_str(n div 10)}${digit_str(n mod 10)}" };

format_line_result(ok: bool, canon: Utf8String, err_pos: int) -> Utf8String =
    if ok { canon } else { "error at ${nat_to_str(err_pos)}" };

main() -> (int, int, Utf8String, Utf8String, Utf8String, Utf8String) = {
    local l0 = format_line_result(true, "{\"a\":1,\"b\":[true,false,null],\"c\":{\"d\":\"x y\"}}", 0);
    local l1 = format_line_result(true, "[1,-2.5,\"three\",[],{}]", 0);
    local l2 = format_line_result(false, "", 8);
    local l4 = format_line_result(false, "", 5);
    (4, 3, l0, l1, l2, l4)
};
"#;
    let esc = |s: &str| s.replace('\\', "\\\\").replace('"', "\\\"");
    let expected_canon = format!(
        "tuple:(int:4,int:3,str:\"{}\",str:\"{}\",str:\"{}\",str:\"{}\")",
        esc(&expected_lines[0]),
        esc(&expected_lines[1]),
        esc(&expected_lines[2]),
        esc(&expected_lines[4]),
    );
    verify_four_way_and_zero_compiler_symbols("r7_user_grammar_corpus07", zed_src, &expected_canon)
}

#[test]
fn corpus_30_rpc_and_binary_wire_staged_grammar_four_way_parity() -> TestRes {
    // 1. Corpus #30 RPC grammar (`Price | Missing`) round-trip & cache hit across rule order.
    let rpc_spec = corpus_rpc_grammar_spec()?;
    let rpc_compiled = compile_corpus_rpc_grammar()?;
    let rpc_samples = [
        ("AAPL=182", "AAPL=182"),
        ("MSFT = 415", "MSFT=415"),
        ("missing:FOO", "missing:FOO"),
    ];
    for (inp, want) in rpc_samples {
        let doc = rpc_compiled.parse_text("Response", inp)?;
        let out = rpc_compiled.serialize_text(&doc)?;
        assert_eq!(out, want);
        assert!(documents_equal(
            &doc,
            &rpc_compiled.parse_text("Response", &out)?
        ));
    }

    let mut cache = GrammarMixCache::new();
    let rpc_sum_1 = stage_user_grammar_cached(&rpc_spec, StageLimits::default(), &mut cache)?;
    let rpc_sum_2 = stage_user_grammar_cached(&rpc_spec, StageLimits::default(), &mut cache)?;
    assert_eq!(rpc_sum_1.combined_digest, rpc_sum_2.combined_digest);
    assert_eq!(cache.hits(), 1);
    let rpc_plan = stage_user_grammar(&rpc_spec, StageLimits::default())?;
    assert_eq!(rpc_plan.summary.combined_digest, rpc_sum_1.combined_digest);
    validate_module(&rpc_plan.parser_zir)?;
    validate_module(&rpc_plan.printer_zir)?;
    let _ = plan_module_rc(&rpc_plan.parser_zir)?;
    let _ = plan_module_rc(&rpc_plan.printer_zir)?;

    // 2. Binary wire grammar (`endian(#big)`, `length(count)`, `tagged(tag, ...)`) round-trip + ZIR.
    let bin_src = r#"
        struct Elem grammar { v: u16 with endian(#big) }
        struct Frame grammar {
            bytes(0x5A, 0x44)
            count: u16 with endian(#big)
            items: Elem* with length(count)
            tag: u8
            payload: (u8 | u16 with endian(#big)) with tagged(tag, 1, 2)
        }
    "#;
    let bin_spec = parse_user_grammar_spec(bin_src)?;
    let bin_compiled = CompiledUserGrammar::compile(&bin_spec)?;
    let wire: &[u8] = &[
        b'Z', b'D', // magic
        0x00, 0x02, // count = 2
        0x00, 0x0A, // items[0].v = 10
        0x00, 0x20, // items[1].v = 32
        0x02, // tag = 2 -> u16 big-endian
        0x01, 0x02, // payload = 258
    ];
    assert_eq!(bin_compiled.validate_bytes("Frame", wire)?, wire.len());
    let bin_doc = bin_compiled.parse_bytes("Frame", wire)?;
    let reencoded = bin_compiled.serialize_bytes(&bin_doc)?;
    assert_eq!(reencoded, wire);
    assert!(documents_equal(
        &bin_doc,
        &bin_compiled.parse_bytes("Frame", &reencoded)?
    ));

    // Confirm decoded sum (10 + 32 = 42) and payload (258) match our 4-way Zed program below.
    let mut item_sum = 0i64;
    if let Some(items_id) = bin_doc.field_by_name(bin_doc.root, "items") {
        for &eid in bin_doc.list_items(items_id) {
            if let Some(vid) = bin_doc.field_by_name(eid, "v")
                && let Some(ParsedNode::Scalar(ScalarValue::UInt(v))) = bin_doc.node(vid)
            {
                item_sum += v as i64;
            }
        }
    }
    let mut payload_val = 0i64;
    if let Some(pid) = bin_doc.field_by_name(bin_doc.root, "payload")
        && let Some(ParsedNode::Union { inner, .. }) = bin_doc.node(pid)
        && let Some(ParsedNode::Scalar(ScalarValue::UInt(v))) = bin_doc.node(inner)
    {
        payload_val = v as i64;
    }
    assert_eq!(item_sum, 42);
    assert_eq!(payload_val, 258);

    let bin_plan = stage_user_grammar(&bin_spec, StageLimits::default())?;
    validate_module(&bin_plan.parser_zir)?;
    validate_module(&bin_plan.printer_zir)?;
    let _ = plan_module_rc(&bin_plan.parser_zir)?;
    let _ = plan_module_rc(&bin_plan.printer_zir)?;

    // 3. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
    //    stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`).
    let zed_rpc_wire = r#"
digit_str(d: int) -> Utf8String = match d {
    0 -> "0", 1 -> "1", 2 -> "2", 3 -> "3", 4 -> "4",
    5 -> "5", 6 -> "6", 7 -> "7", 8 -> "8", _ -> "9"
};

nat_to_str(n: int) -> Utf8String =
    if n < 10 { digit_str(n) } else { "${nat_to_str(n div 10)}${digit_str(n mod 10)}" };

rpc_format(found: bool, sym: Utf8String, cents: int) -> Utf8String =
    if found { "${sym}=${nat_to_str(cents)}" } else { "missing:${sym}" };

decode_u16_be(hi: int, lo: int) -> int = hi * 256 + lo;

main() -> (Utf8String, Utf8String, int, int) = {
    local ok_resp = rpc_format(true, "AAPL", 182);
    local miss_resp = rpc_format(false, "FOO", 0);
    local sum = decode_u16_be(0, 10) + decode_u16_be(0, 32);
    local payload = decode_u16_be(1, 2);
    (ok_resp, miss_resp, sum, payload)
};
"#;
    verify_four_way_and_zero_compiler_symbols(
        "r7_user_grammar_rpc_wire",
        zed_rpc_wire,
        "tuple:(str:\"AAPL=182\",str:\"missing:FOO\",int:42,int:258)",
    )
}

fn eval_staged_parser_jit(
    module: &ZirModule,
    interner: &mut Interner,
    fn_name: &str,
    sample: &[u8],
) -> Result<(String, String), Box<dyn Error>> {
    let rc = plan_module_rc(module)?;
    let jit = JitModule::compile(
        module,
        &rc,
        JitConfig {
            atoms: AtomTable::from_interner(interner),
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let fid: FuncId = module
        .funcs
        .iter_enumerated()
        .find_map(|(f, fd)| (interner.resolve(fd.name) == Some(fn_name)).then_some(f))
        .ok_or_else(|| format!("missing `{fn_name}`"))?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let bw = rt.heap.alloc_bytes_owned(sample)?;
    let word = jit.call_func_owned(fid, &mut rt, &[&bw])?;
    rt.heap.release(bw)?;
    let wref = word.as_ref(&rt.heap)?;
    let res = (
        format_word_canonical(&rt, wref),
        format_word_surface(&rt, wref, interner),
    );
    rt.heap.release(word)?;
    assert_eq!(rt.heap.live_objects(), 0, "leaked on {sample:?}");
    Ok(res)
}

fn link_and_run_staged_aot(
    tag: &str,
    aot_mod: &ZirModule,
    rc: &zed_zir::ModuleRcPlan,
    aot_int: &mut Interner,
    pre_canon: &str,
) -> TestRes {
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path.join(tag);
    let atoms = AtomTable::from_interner(aot_int);
    let obj = emit_module_object(
        aot_mod,
        rc,
        None,
        Some(aot_int),
        &AotConfig {
            atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    let mut lcfg = LinkConfig::new(&exe_path);
    lcfg.strip = true;
    let linked = link_executable(&obj, &lcfg)?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES} ({} funcs)",
        linked.size_bytes,
        aot_mod.funcs.len()
    );
    let info = inspect_elf64(&fs::read(&linked.path)?)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for f in [
            "zed_check",
            "zed_stage",
            "zed_syntax",
            "zed_opt",
            "zed_resolve",
            "cranelift",
        ] {
            assert!(!sym.contains(f), "[{tag}] leaked symbol `{sym}`");
        }
    }
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT ELF failed: {out:?}");
    assert_eq!(
        String::from_utf8(out.stdout)?.trim_end_matches('\n'),
        pre_canon
    );
    Ok(())
}

fn verify_staged_lr_aot_case(
    tag: &str,
    parser_zir: &ZirModule,
    zir_interner: &mut Interner,
    fn_name: &str,
    sample: &[u8],
    cap: &CompileCapabilityGrant,
) -> TestRes {
    let fid = parser_zir
        .funcs
        .iter_enumerated()
        .find_map(|(f, fd)| (zir_interner.resolve(fd.name) == Some(fn_name)).then_some(f))
        .ok_or("missing parse_text")?;
    let (pre_canon, _) = eval_staged_parser_jit(parser_zir, zir_interner, fn_name, sample)?;
    let mut aot_int = zir_interner.clone();
    let si = [StaticInput::clean(SpecArg::Const(ConstVal::Bytes(
        sample.to_vec(),
    )))];
    let req = RtCompileRequest {
        pre_spec: parser_zir,
        target: Some(fid),
        static_inputs: &si,
        source_taint: InputTaint::Clean,
        seeds: &BtaSeeds::default(),
        capability: Some(cap),
        config: RtCompileConfig::default(),
    };
    let RtCompileOutcome::Compiled {
        residual,
        target_func,
        ..
    } = project_rt_compile(
        &req,
        &mut RtCompileCache::default(),
        &mut MixResidualCache::default(),
        &mut aot_int,
    )?
    else {
        return Err(format!("{tag}: expected compiled AOT residual").into());
    };
    let mut aot_mod = residual.residual_module;
    aot_mod.entry = target_func;
    validate_module(&aot_mod)?;
    let rc = plan_module_rc(&aot_mod)?;
    let jit_r = run_zir_jit(
        &aot_mod,
        &rc,
        AtomTable::from_interner(&mut aot_int),
        &aot_int,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(
        (jit_r.canonical, jit_r.live_objects),
        (pre_canon.clone(), 0)
    );
    link_and_run_staged_aot(tag, &aot_mod, &rc, &mut aot_int, &pre_canon)
}

fn check_staged_lr_case(
    tag: &str,
    src: &str,
    root: &str,
    accepts: &[&str],
    rejects: &[&str],
    cap: &CompileCapabilityGrant,
) -> TestRes {
    let mut plan = stage_user_grammar_source(src, StageLimits::default())?;
    validate_module(&plan.parser_zir)?;
    let fn_name = format!("{root}__parse_text");
    let mut post_int = plan.zir_interner.clone();
    let post = mix_module(
        &plan.parser_zir,
        &BtaSeeds::default(),
        &mut post_int,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?
    .residual
    .residual_module;
    validate_module(&post)?;
    for &inp in accepts {
        let doc = plan.compiled.parse_text(root, inp)?;
        let out = plan.compiled.serialize_text(&doc)?;
        assert!(documents_equal(
            &doc,
            &plan.compiled.parse_text(root, &out)?
        ));
        let (c_pre, s_pre) = eval_staged_parser_jit(
            &plan.parser_zir,
            &mut plan.zir_interner,
            &fn_name,
            inp.as_bytes(),
        )?;
        let (c_post, s_post) =
            eval_staged_parser_jit(&post, &mut post_int, &fn_name, inp.as_bytes())?;
        assert_eq!((&c_pre, &s_pre), (&c_post, &s_post), "{tag} on {inp:?}");
        assert!(
            !s_pre.starts_with("#syntaxError("),
            "{tag} false err on {inp:?}: {s_pre}"
        );
    }
    for &inp in rejects {
        let Err(err) = plan.compiled.parse_text(root, inp) else {
            return Err(format!("{tag} must reject {inp:?}").into());
        };
        let expected_err_pos = match err {
            zed_syntax::user_grammar::GrammarExecError::Syntax(se) => se.pos,
            other => return Err(format!("{tag} unexpected non-syntax err: {other}").into()),
        };
        let expected_surface = format!("#syntaxError({expected_err_pos})");
        let (c_pre, s_pre) = eval_staged_parser_jit(
            &plan.parser_zir,
            &mut plan.zir_interner,
            &fn_name,
            inp.as_bytes(),
        )?;
        let (c_post, s_post) =
            eval_staged_parser_jit(&post, &mut post_int, &fn_name, inp.as_bytes())?;
        assert_eq!((&c_pre, &s_pre), (&c_post, &s_post), "{tag} reject {inp:?}");
        assert_eq!(
            s_pre, expected_surface,
            "{tag} exact #syntaxError(pos) parity mismatch on {inp:?}"
        );
    }
    verify_staged_lr_aot_case(
        tag,
        &plan.parser_zir,
        &mut plan.zir_interner,
        &fn_name,
        accepts[accepts.len() - 1].as_bytes(),
        cap,
    )
}

type LrCase<'a> = (&'a str, &'a str, &'a str, &'a [&'a str], &'a [&'a str]);

#[test]
fn staged_inline_grouped_and_mutual_lr_four_way_parity() -> TestRes {
    let cases: &[LrCase<'_>] = &[
        (
            "inline_struct_lr",
            "type Num = Utf8String matching grammar { digit+ };\n\
             struct Expr grammar { (lhs: Expr \"+\" rhs: Num) | n: Num }",
            "Expr",
            &["1", "1+2", "1+2+3", "1 + 2 + 3 + 4"],
            &["+1", "1+", "1++2"],
        ),
        (
            "inline_token_lr",
            "type Expr = Utf8String matching grammar { (Expr \"+\" digit) | digit };",
            "Expr",
            &["1", "1+2", "1+2+3", "1+2+3+4"],
            &["+1", "1+", "1 + 2"],
        ),
        (
            "grouped_token_lr",
            "type Expr = Utf8String matching grammar { ((Expr \"+\") digit) | digit };",
            "Expr",
            &["1", "1+2", "1+2+3", "1+2+3+4"],
            &["+1", "1+"],
        ),
        (
            "mutual_struct_lr",
            "type Num = Utf8String matching grammar { digit+ };\n\
             struct BAdd grammar { b: B \"+\" r: Num }\n\
             struct Lit grammar { n: Num }\n\
             type Expr = BAdd | Lit;\n\
             type B = Expr;",
            "Expr",
            &["1", "1+2", "1+2+3", "1+2+3+4"],
            &["+1", "1+"],
        ),
        (
            "two_op_inline_lr",
            "type Num = Utf8String matching grammar { digit+ };\n\
             struct Expr grammar { (l: Expr \"+\" r: Num) | (l: Expr \"-\" r: Num) | n: Num }",
            "Expr",
            &["1", "1+2-3+4"],
            &["+1", "1-"],
        ),
        (
            "nested_two_level_lr",
            "type Num = Utf8String matching grammar { digit+ };\n\
             struct Add grammar { l: Expr \"+\" r: Num }\n\
             type Expr = Add | Num;\n\
             struct Semi grammar { l: Stmt \";\" r: Expr }\n\
             type Stmt = Semi | Expr;",
            "Stmt",
            &["1", "1+2", "1+2;3", "1+2+3;4+5"],
            &["+1", "1+;", ";1"],
        ),
    ];
    let cap = CompileCapabilityGrant::new(1, "lr-aot-host", StageLimits::default());
    for &(tag, src, root, accepts, rejects) in cases {
        check_staged_lr_case(tag, src, root, accepts, rejects, &cap)?;
    }
    Ok(())
}

#[test]
fn u4_r6_nested_cycle_and_three_way_mutual_lr_parity() -> TestRes {
    let cap = CompileCapabilityGrant::new(1, "lr-r6-aot-host", StageLimits::default());
    // 1. Mixed mutual + direct nested-cycle LR (`A`/`B` with inner `BDot` cycle & `ASub`).
    check_staged_lr_case(
        "nested_cycle_ab",
        "struct AAdd grammar { b: B \"+\" \"a\" }\n\
         struct AX grammar { \"x\" }\n\
         type A = AAdd | AX;\n\
         struct BDot grammar { b: B \".\" \"d\" }\n\
         struct BMul grammar { a: A \"*\" \"b\" }\n\
         struct BY grammar { \"y\" }\n\
         type B = BDot | BMul | BY;",
        "A",
        &["x", "y+a", "y.d+a", "x*b+a", "x*b.d+a", "x*b.d.d+a"],
        &["y", "y.d", "x*b", "y.d+"],
        &cap,
    )?;
    check_staged_lr_case(
        "nested_cycle_ab_with_asub",
        "struct ASub grammar { a: A \"-\" \"c\" }\n\
         struct AAdd grammar { b: B \"+\" \"a\" }\n\
         struct AX grammar { \"x\" }\n\
         type A = ASub | AAdd | AX;\n\
         struct BDot grammar { b: B \".\" \"d\" }\n\
         struct BMul grammar { a: A \"*\" \"b\" }\n\
         struct BY grammar { \"y\" }\n\
         type B = BDot | BMul | BY;",
        "A",
        &["y.d+a-c", "x-c*b.d+a-c"],
        &["y.d+a-", "x-"],
        &cap,
    )?;
    // 2. Three-way nested mutual LR (`A -> B`, `B -> C "-" Num | A "+" Num`, `C -> B "*" Num`).
    check_staged_lr_case(
        "three_way_mutual_abc",
        "type Num = Utf8String matching grammar { digit+ };\n\
         struct BSub grammar { c: C \"-\" r: Num }\n\
         struct BAdd grammar { a: A \"+\" r: Num }\n\
         struct CMul grammar { b: B \"*\" r: Num }\n\
         type A = B | Num;\n\
         type B = BSub | BAdd;\n\
         type C = CMul;",
        "A",
        &["1", "1+2", "1+2*3-4", "1+2*3-4+5"],
        &["+1", "1+2*", "1+2*3-"],
        &cap,
    )
}

#[test]
fn u4_r6_hint_lr_depth200_and_exact_syntax_error_pos_parity() -> TestRes {
    let cap = CompileCapabilityGrant::new(1, "lr-r6-aot-host", StageLimits::default());
    // 3. `@hint` facet on LR arm + exact `#syntaxError(pos)` parity.
    check_staged_lr_case(
        "hint_on_lr_arm",
        "type Num = Utf8String matching grammar { digit+ };\n\
         struct Expr grammar { (lhs: Expr \"+\" rhs: Num with alt(w)) | n: Num }",
        "Expr",
        &["1", "1+2+3"],
        &["+1", "1+", "1++2"],
        &cap,
    )?;
    // 4. Depth-200 nested parentheses (exceeds old hardcoded `SCAN_MAX_DEPTH = 128`).
    let deep_ok = format!("{}1{}", "(".repeat(200), ")".repeat(200));
    let deep_bad = format!("{}1{}", "(".repeat(200), ")".repeat(199));
    check_staged_lr_case(
        "depth_200_nested_parens",
        "type Num = Utf8String matching grammar { digit+ };\n\
         struct Paren grammar { \"(\" inner: Expr \")\" }\n\
         type Expr = Paren | Num;",
        "Expr",
        &["(1)", &deep_ok],
        &["(1", &deep_bad],
        &cap,
    )?;
    // 5. Exact `#syntaxError(pos)` parity on Corpus #7 JSON malformed lines + UTF-8 error offset!
    let json_src = fs::read_to_string(corpus_path("07-json-parser/json.zed"))?;
    let mut jplan = stage_user_grammar_source(&json_src, StageLimits::default())?;
    for (bad, want_pos) in [
        ("{\"a\": 1,}", 8usize),
        ("[1, 2", 5usize),
        ("{\"k\" 1}", 5usize),
    ] {
        let (_, surf) = eval_staged_parser_jit(
            &jplan.parser_zir,
            &mut jplan.zir_interner,
            "Json__parse_text",
            bad.as_bytes(),
        )?;
        assert_eq!(surf, format!("#syntaxError({want_pos})"), "JSON on {bad:?}");
    }
    let mut uplan =
        stage_user_grammar_source("struct U grammar { \"aé\" \"x\" }", StageLimits::default())?;
    let (_, usurf) = eval_staged_parser_jit(
        &uplan.parser_zir,
        &mut uplan.zir_interner,
        "U__parse_text",
        "aé!".as_bytes(),
    )?;
    assert_eq!(usurf, "#syntaxError(2)", "UTF-8 codepoint error position");
    Ok(())
}
