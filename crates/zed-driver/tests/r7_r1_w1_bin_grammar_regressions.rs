//! End-to-end Pre-PE JIT, Post-PE JIT, stripped AOT ELF, and `CompiledUserGrammar`
//! differential regressions for binary relational facets (`length(f)`, `tagged(f, ...)`,
//! `at(off) + terminated(s)`, endian/signed captures) and deep iterative expression
//! lowering (`128`-deep nested parenthesized grammars with `O(1)` Rust call stack).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::value_codec::{format_word_canonical, format_word_surface};
use zed_driver::{RunConfig, inspect_elf64, run_zir_jit};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_stage::bta::BtaSeeds;
use zed_stage::grammar_mix::stage_user_grammar_source;
use zed_stage::mix::{MixConfig, mix_module};
use zed_stage::rt_compile::{
    CompileCapabilityGrant, InputTaint, RtCompileCache, RtCompileConfig, RtCompileOutcome,
    RtCompileRequest, StaticInput, project_rt_compile,
};
use zed_stage::{MixResidualCache, SpecArg, StageLimits};
use zed_zir::{ConstVal, FuncId, ZirModule, plan_module_rc, validate_module};

type TestRes = Result<(), Box<dyn Error>>;
const MAX_STANDALONE_AOT_BYTES: u64 = 1_048_576;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: std::path::PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zed-r7-bin-gram-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&path)?;
        Ok(Self { path })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn find_func(
    module: &ZirModule,
    interner: &Interner,
    name: &str,
) -> Result<FuncId, Box<dyn Error>> {
    module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, fdef)| (interner.resolve(fdef.name) == Some(name)).then_some(fid))
        .ok_or_else(|| format!("function `{name}` not found").into())
}

fn compile_jit(module: &ZirModule, interner: &mut Interner) -> Result<JitModule, Box<dyn Error>> {
    let rc = plan_module_rc(module)?;
    let cfg = JitConfig {
        atoms: AtomTable::from_interner(interner),
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    Ok(JitModule::compile(module, &rc, cfg)?)
}

fn eval_bytes_jit(
    jit: &JitModule,
    fid: FuncId,
    input: &[u8],
    interner: &Interner,
) -> Result<(String, String), Box<dyn Error>> {
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let bw = rt.heap.alloc_bytes_owned(input)?;
    let out = jit.call_func_owned(fid, &mut rt, &[&bw]);
    rt.heap.release(bw)?;
    let word = out?;
    let wref = word.as_ref(&rt.heap)?;
    let canon = format_word_canonical(&rt, wref);
    let surf = format_word_surface(&rt, wref, interner);
    rt.heap.release(word)?;
    assert_eq!(rt.heap.live_objects(), 0, "leaked on {input:?} ({surf})");
    Ok((canon, surf))
}

fn verify_binary_differential(src: &str, rule_name: &str, cases: &[(&[u8], bool)]) -> TestRes {
    let mut plan = stage_user_grammar_source(src, StageLimits::default())?;
    validate_module(&plan.parser_zir)?;
    let fn_name = format!("{rule_name}__parse_bytes");
    let pre_jit = compile_jit(&plan.parser_zir, &mut plan.zir_interner)?;
    let pre_fid = find_func(&plan.parser_zir, &plan.zir_interner, &fn_name)?;

    let mut mix_int = plan.zir_interner.clone();
    let post = mix_module(
        &plan.parser_zir,
        &BtaSeeds::default(),
        &mut mix_int,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?
    .residual
    .residual_module;
    validate_module(&post)?;
    let post_jit = compile_jit(&post, &mut mix_int)?;
    let post_fid = find_func(&post, &mix_int, &fn_name)?;

    for &(input, expect_ok) in cases {
        let ref_ok = plan.compiled.parse_bytes(rule_name, input).is_ok();
        assert_eq!(
            ref_ok, expect_ok,
            "reference engine disagreed on {rule_name} {input:?}"
        );
        let (c_pre, s_pre) = eval_bytes_jit(&pre_jit, pre_fid, input, &plan.zir_interner)?;
        let (c_post, s_post) = eval_bytes_jit(&post_jit, post_fid, input, &mix_int)?;
        assert_eq!((&c_pre, &s_pre), (&c_post, &s_post));
        assert_eq!(
            !s_pre.starts_with("#syntaxError("),
            expect_ok,
            "{fn_name} on {input:?}: {s_pre}"
        );
    }
    Ok(())
}

#[test]
fn binary_frame_length_tagged_and_terminated_agree_with_reference_in_pre_and_post_pe_jit() -> TestRes
{
    let frame_src = r#"
        struct Elem grammar { v: u16 with endian(#little) }
        struct Frame grammar {
            bytes(0xCA, 0xFE)
            hi: int with bits(4) with bitorder(#msb)
            lo: int with bits(4) with bitorder(#msb)
            n: u8
            xs: Elem* with length(n)
            tag: u8
            body: (u16 with endian(#big) | u32 with endian(#little)) with tagged(tag, 1, 2)
            name: u8 with terminated(0)
        }
    "#;
    let valid_n0_tag1: &[u8] = &[0xCA, 0xFE, 0x3A, 0x00, 0x01, 0x12, 0x34, b'z', 0x00];
    let valid_n1_tag1: &[u8] = &[
        0xCA, 0xFE, 0x3A, 0x01, 0x11, 0x22, 0x01, 0x12, 0x34, b'a', 0x00,
    ];
    let valid_n2_tag2: &[u8] = &[
        0xCA, 0xFE, 0x3A, 0x02, 0x11, 0x22, 0x33, 0x44, 0x02, 0x01, 0x02, 0x03, 0x04, b'o', b'k',
        0x00,
    ];
    let trunc_xs: &[u8] = &[
        0xCA, 0xFE, 0x3A, 0x02, 0x11, 0x22, 0x01, 0x12, 0x34, b'a', 0x00,
    ];
    let extra_xs: &[u8] = &[
        0xCA, 0xFE, 0x3A, 0x01, 0x11, 0x22, 0x33, 0x44, 0x01, 0x12, 0x34, b'a', 0x00,
    ];
    let bad_tag_99: &[u8] = &[
        0xCA, 0xFE, 0x3A, 0x01, 0x11, 0x22, 0x63, 0x01, 0x02, b'a', 0x00,
    ];
    let missing_nul: &[u8] = &[0xCA, 0xFE, 0x3A, 0x00, 0x01, 0x12, 0x34, b'z'];
    let trailing_byte: &[u8] = &[0xCA, 0xFE, 0x3A, 0x00, 0x01, 0x12, 0x34, b'z', 0x00, 0xFF];
    verify_binary_differential(
        frame_src,
        "Frame",
        &[
            (valid_n0_tag1, true),
            (valid_n1_tag1, true),
            (valid_n2_tag2, true),
            (trunc_xs, false),
            (extra_xs, false),
            (bad_tag_99, false),
            (missing_nul, false),
            (trailing_byte, false),
        ],
    )
}

#[test]
fn binary_at_plus_terminated_and_endian_signed_captures_fail_closed() -> TestRes {
    let at_term_src = r#"
        struct AtTerm grammar {
            k: u16 with endian(#little)
            pad: u8* with length(k)
            tail: u8 with at(4) with terminated(0)
        }
    "#;
    let at_ok: &[u8] = &[0x02, 0x00, 0xAA, 0xBB, b'h', b'i', 0x00];
    let at_wrong_short: &[u8] = &[0x01, 0x00, 0xAA, b'h', b'i', 0x00];
    let at_wrong_long: &[u8] = &[0x03, 0x00, 0xAA, 0xBB, 0xCC, b'h', b'i', 0x00];
    verify_binary_differential(
        at_term_src,
        "AtTerm",
        &[
            (at_ok, true),
            (at_wrong_short, false),
            (at_wrong_long, false),
        ],
    )?;

    let signed_be_src = r#"
        struct SignedPkt grammar {
            cnt: i8 with at(0)
            xs: u8* with length(cnt)
            kind: u16 with endian(#big)
            val: (u8 | u32 with endian(#big)) with tagged(kind, 1, 258)
        }
    "#;
    let ok_u8: &[u8] = &[0x01, 0x99, 0x00, 0x01, 0x77];
    let ok_u32: &[u8] = &[0x00, 0x01, 0x02, 0xAA, 0xBB, 0xCC, 0xDD];
    let neg_cnt: &[u8] = &[0xFF, 0x00, 0x01, 0x77];
    let bad_kind: &[u8] = &[0x00, 0x01, 0x03, 0x77];
    verify_binary_differential(
        signed_be_src,
        "SignedPkt",
        &[
            (ok_u8, true),
            (ok_u32, true),
            (neg_cnt, false),
            (bad_kind, false),
        ],
    )?;

    let widths_src = r#"
        struct Widths grammar {
            n32: u32 with endian(#little)
            xs: u8* with length(n32)
            t16: i16 with endian(#little)
            b1: (u8 | u16 with endian(#little)) with tagged(t16, 1, -1)
            t32: i32 with endian(#big)
            b2: (u8 | u16 with endian(#big)) with tagged(t32, 2, -2)
        }
    "#;
    let w_ok: &[u8] = &[
        0x01, 0x00, 0x00, 0x00, 0x42, 0xFF, 0xFF, 0x10, 0x20, 0xFF, 0xFF, 0xFF, 0xFE, 0x30, 0x40,
    ];
    let w_bad: &[u8] = &[
        0x01, 0x00, 0x00, 0x00, 0x42, 0x00, 0x00, 0x10, 0xFF, 0xFF, 0xFF, 0xFE, 0x30, 0x40,
    ];
    verify_binary_differential(widths_src, "Widths", &[(w_ok, true), (w_bad, false)])
}

#[test]
fn deep_128_nested_parens_grammar_lowers_iteratively_with_jit_and_aot_parity() -> TestRes {
    let depth = 128usize;
    let mut src = String::with_capacity(depth * 2 + 80);
    src.push_str("type Deep = Utf8String matching grammar { ");
    for _ in 0..depth {
        src.push('(');
    }
    src.push_str("\"ok\"");
    for _ in 0..depth {
        src.push(')');
    }
    src.push_str(" };\n");

    let mut plan = stage_user_grammar_source(&src, StageLimits::default())?;
    validate_module(&plan.parser_zir)?;
    let fid = find_func(&plan.parser_zir, &plan.zir_interner, "Deep__parse_text")?;
    let pre_jit = compile_jit(&plan.parser_zir, &mut plan.zir_interner)?;

    let mut mix_int = plan.zir_interner.clone();
    let post = mix_module(
        &plan.parser_zir,
        &BtaSeeds::default(),
        &mut mix_int,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?
    .residual
    .residual_module;
    validate_module(&post)?;
    let post_jit = compile_jit(&post, &mut mix_int)?;
    let post_fid = find_func(&post, &mix_int, "Deep__parse_text")?;

    for (inp, expect_ok) in [(b"ok".as_slice(), true), (b"no".as_slice(), false)] {
        let (c_pre, s_pre) = eval_bytes_jit(&pre_jit, fid, inp, &plan.zir_interner)?;
        let (c_post, s_post) = eval_bytes_jit(&post_jit, post_fid, inp, &mix_int)?;
        assert_eq!((&c_pre, &s_pre), (&c_post, &s_post));
        assert_eq!(!s_pre.starts_with("#syntaxError("), expect_ok, "{s_pre}");
    }

    verify_deep_aot_parity(&mut plan, fid)
}

fn verify_deep_aot_parity(
    plan: &mut zed_stage::grammar_mix::StagedGrammarPlan,
    fid: FuncId,
) -> TestRes {
    let cap = CompileCapabilityGrant::new(1, "deep-aot", StageLimits::default());
    let seeds = BtaSeeds::default();
    let sample = b"ok";
    let pre_jit = compile_jit(&plan.parser_zir, &mut plan.zir_interner)?;
    let (pre_canon, _) = eval_bytes_jit(&pre_jit, fid, sample, &plan.zir_interner)?;
    let mut mix_int = plan.zir_interner.clone();
    let si = [StaticInput::clean(SpecArg::Const(ConstVal::Bytes(
        sample.to_vec(),
    )))];
    let req = RtCompileRequest {
        pre_spec: &plan.parser_zir,
        target: Some(fid),
        static_inputs: &si,
        source_taint: InputTaint::Clean,
        seeds: &seeds,
        capability: Some(&cap),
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
        &mut mix_int,
    )?
    else {
        return Err("expected compiled artifact".into());
    };
    let mut aot_mod = residual.residual_module;
    aot_mod.entry = target_func;
    validate_module(&aot_mod)?;
    let atoms = AtomTable::from_interner(&mut mix_int);
    let rc_plan = plan_module_rc(&aot_mod)?;
    let post_r = run_zir_jit(
        &aot_mod,
        &rc_plan,
        atoms,
        &mix_int,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(
        (post_r.canonical, post_r.live_objects),
        (pre_canon.clone(), 0)
    );
    link_and_verify_stripped_elf("deep128", &aot_mod, &rc_plan, atoms, &mix_int, &pre_canon)
}

fn link_and_verify_stripped_elf(
    tag: &str,
    aot_mod: &ZirModule,
    rc_plan: &zed_zir::ModuleRcPlan,
    atoms: AtomTable,
    interner: &Interner,
    expected_stdout: &str,
) -> TestRes {
    let tmp = TempDir::new(tag)?;
    let exe_path = tmp.path.join(tag);
    let obj = emit_module_object(
        aot_mod,
        rc_plan,
        None,
        Some(interner),
        &AotConfig {
            atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let info = inspect_elf64(&fs::read(&linked.path)?)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for f in ["zed_check", "zed_stage", "zed_syntax", "cranelift"] {
            assert!(!sym.contains(f), "leaked symbol `{sym}`");
        }
    }
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success());
    assert_eq!(
        String::from_utf8(out.stdout)?.trim_end_matches('\n'),
        expected_stdout
    );
    Ok(())
}
