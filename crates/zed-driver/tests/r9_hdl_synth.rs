#![forbid(unsafe_code)]
//! End-to-end verification of `R9-02a/hdl-synth` (`zed/backend/hdl.zed` and
//! `zed/backend/hdl/{targets,digest,graph,pipeline,circuits,verilog}.zed`):
//! parse/format/LOC/typecheck, 4-way differential parity + stripped AOT ELF < 1 MB,
//! exhaustive target/port/width/wavefront/cycle/tamper checks, and independent
//! SV2012 & V2001 structural/behavioral RTL parsing + cycle-accurate simulation.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    build_aot, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
    word_to_kernel,
};
use zed_hash::{Domain, Hasher};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

const HDL_MODULES: [&str; 7] = [
    "zed/backend/hdl/targets.zed",
    "zed/backend/hdl/digest.zed",
    "zed/backend/hdl/graph.zed",
    "zed/backend/hdl/pipeline.zed",
    "zed/backend/hdl/circuits.zed",
    "zed/backend/hdl/verilog.zed",
    "zed/backend/hdl.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn combined_hdl_source() -> Result<String, Box<dyn Error>> {
    let mut combined = String::new();
    for rel in HDL_MODULES {
        combined.push_str(&read_zed(rel)?);
        combined.push('\n');
    }
    Ok(combined)
}

fn compile_with_helpers(extra_zed: &str) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let mut src = combined_hdl_source()?;
    src.push_str(extra_zed);
    src.push_str("\nmain() -> int = hdl_self_check();\n");
    let unit = compile_source_with_mode(
        "r9_hdl_combined.zed",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "HDL compile failed:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        )
        .into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok((unit, jit))
}

fn call_jit(
    unit: &CompiledUnit,
    jit: &JitModule,
    name: &str,
    raw_args: &[Word],
) -> Result<Value, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    let mut ctx = RtContext::default();
    let mut owned_args = Vec::with_capacity(raw_args.len());
    for &w in raw_args {
        owned_args.push(OwnedWord::from_scalar(w)?);
    }
    let refs: Vec<&OwnedWord> = owned_args.iter().collect();
    let out = jit.call_by_name_owned(sym, &mut ctx, &refs)?;
    let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
    for a in owned_args {
        ctx.heap.release(a).map_err(|e| format!("{e:?}"))?;
    }
    if ctx.heap.live_objects() != 0 {
        return Err(format!("{name}: RC leak live_objects={}", ctx.heap.live_objects()).into());
    }
    Ok(val)
}

fn value_to_ints(v: &Value, label: &str) -> Result<Vec<i64>, Box<dyn Error>> {
    let Value::Tuple(items) = v else {
        return Err(format!("{label}: expected Tuple/Vec, got {v:?}").into());
    };
    let mut out = Vec::with_capacity(items.len());
    for (idx, it) in items.iter().enumerate() {
        let Value::Int(bi) = it else {
            return Err(format!("{label}[{idx}]: expected Int, got {it:?}").into());
        };
        let n = bi
            .to_i64()
            .ok_or_else(|| format!("{label}[{idx}]: int out of i64 range"))?;
        out.push(n);
    }
    Ok(out)
}

fn value_to_bytes(v: &Value, label: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    let ints = value_to_ints(v, label)?;
    let mut out = Vec::with_capacity(ints.len());
    for (idx, n) in ints.into_iter().enumerate() {
        let b = u8::try_from(n).map_err(|_| format!("{label}[{idx}]: invalid byte {n}"))?;
        out.push(b);
    }
    Ok(out)
}

fn run_4way_parity(label: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let r =
        verify_differential_with_mode(label, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    let eq = r.kernel_canonical == r.jit_pre_pe_canonical
        && r.jit_pre_pe_canonical == r.jit_post_pe_canonical
        && r.jit_post_pe_canonical == r.aot_canonical;
    if !eq {
        return Err(format!(
            "{label}: {}/{}/{}/{}",
            r.kernel_canonical, r.jit_pre_pe_canonical, r.jit_post_pe_canonical, r.aot_canonical
        )
        .into());
    }
    if r.max_check_executions > 1
        || r.aot_size_bytes >= MAX_STANDALONE_AOT_BYTES
        || r.kernel_canonical.starts_with("err:")
    {
        return Err(format!(
            "{label}: chk={} elf={} val={}",
            r.max_check_executions, r.aot_size_bytes, r.kernel_canonical
        )
        .into());
    }
    Ok(r.kernel_canonical)
}

fn call_u64_vec(
    unit: &CompiledUnit,
    jit: &JitModule,
    name: &str,
    args: &[Word],
) -> Result<Vec<u64>, Box<dyn Error>> {
    Ok(value_to_ints(&call_jit(unit, jit, name, args)?, name)?
        .into_iter()
        .map(|x| x as u64)
        .collect())
}

fn verify_rtl_both_dialects(
    unit: &CompiledUnit,
    jit: &JitModule,
    emit_fn: &str,
    base_args: &[Word],
    num_in: usize,
    trace: &[u64],
    want_wave: &[u64],
) -> TestRes {
    for (dialect, is_sv) in [(0_i64, true), (1_i64, false)] {
        let mut args = base_args.to_vec();
        args.push(Word::int(dialect));
        let text = String::from_utf8(value_to_bytes(
            &call_jit(unit, jit, emit_fn, &args)?,
            emit_fn,
        )?)?;
        let parsed = parse_and_audit_rtl(&text, is_sv)?;
        let sim_v = simulate_parsed_rtl(&parsed, num_in, 1, trace)?;
        assert_eq!(
            sim_v.as_slice(),
            want_wave,
            "{emit_fn} wave mismatch sv={is_sv}"
        );
    }
    Ok(())
}

// --- Independent Rust Verilog-2001 / SystemVerilog-2012 Parser & RTL Simulator ---

#[derive(Clone, Debug)]
enum VExpr {
    Ident(String),
    Lit(u64),
    Bin(&'static str, String, String),
    Shift(bool, String, u32),
    Mux(String, String, String),
    CmpLt(String, String),
}

#[derive(Clone, Debug)]
struct ParsedRtl {
    inputs: BTreeMap<String, u32>,
    outputs: BTreeMap<String, u32>,
    signals: BTreeMap<String, u32>,
    comb_assigns: Vec<(String, VExpr)>,
    reset_assigns: Vec<(String, u64)>,
    clk_assigns: Vec<(String, String)>,
}

fn mask_u64(val: u64, width: u32) -> u64 {
    if width == 0 {
        0
    } else if width >= 64 {
        val
    } else {
        val & ((1_u64 << width) - 1)
    }
}

fn parse_width_slice(tok: &str) -> Result<u32, Box<dyn Error>> {
    let inner = tok
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(":0]"))
        .ok_or_else(|| format!("malformed width slice `{tok}`"))?;
    let hi: u32 = inner.parse()?;
    Ok(hi + 1)
}

fn parse_sized_lit(tok: &str) -> Result<(u32, u64), Box<dyn Error>> {
    let (w_s, v_s) = tok
        .split_once("'d")
        .ok_or_else(|| format!("malformed literal `{tok}`"))?;
    Ok((w_s.parse()?, v_s.parse()?))
}

fn parse_vexpr(rhs: &str) -> Result<VExpr, Box<dyn Error>> {
    let s = rhs.trim();
    if let Some((cond, rest)) = s.split_once(" ? ") {
        let (tv, fv) = rest.split_once(" : ").ok_or("bad ternary")?;
        if let Some(inner) = cond.strip_prefix('(').and_then(|x| x.strip_suffix(')'))
            && let Some((a, b)) = inner.split_once(" < ")
        {
            return Ok(VExpr::CmpLt(a.trim().to_string(), b.trim().to_string()));
        }
        return Ok(VExpr::Mux(
            cond.trim().into(),
            tv.trim().into(),
            fv.trim().into(),
        ));
    }
    if let Some((a, b)) = s.split_once(" << ") {
        return Ok(VExpr::Shift(true, a.trim().into(), b.trim().parse()?));
    }
    if let Some((a, b)) = s.split_once(" >> ") {
        return Ok(VExpr::Shift(false, a.trim().into(), b.trim().parse()?));
    }
    for op in [" + ", " - ", " * ", " & ", " | ", " ^ "] {
        if let Some((a, b)) = s.split_once(op) {
            return Ok(VExpr::Bin(op.trim(), a.trim().into(), b.trim().into()));
        }
    }
    if s.contains("'d") {
        return Ok(VExpr::Lit(parse_sized_lit(s)?.1));
    }
    Ok(VExpr::Ident(s.to_string()))
}

fn expect_atom(unit: &CompiledUnit, v: Value, name: &str) -> TestRes {
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing atom `{name}`"))?;
    if v != Value::atom(sym) {
        return Err(format!("expected #{name}, got {v:?}").into());
    }
    Ok(())
}

fn split_assign<'a>(line: &'a str, sep: &str) -> Result<(&'a str, &'a str), Box<dyn Error>> {
    let clean = line
        .strip_suffix(';')
        .ok_or_else(|| format!("missing `;` in `{line}`"))?;
    let (l, r) = clean
        .split_once(sep)
        .ok_or_else(|| format!("expected `{sep}` in `{line}`"))?;
    Ok((l.trim(), r.trim()))
}

fn parse_and_audit_rtl(rtl: &str, expect_sv2012: bool) -> Result<ParsedRtl, Box<dyn Error>> {
    if rtl.contains('#') {
        return Err("synthesis hazard: `#delay` in RTL".into());
    }
    if !rtl.starts_with("`timescale 1ns/1ps\nmodule zed_hdl_top (") || !rtl.ends_with("endmodule\n")
    {
        return Err("missing module header or endmodule".into());
    }
    let need_comb = if expect_sv2012 {
        "always_comb begin"
    } else {
        "always @(*) begin"
    };
    if !rtl.contains(need_comb) {
        return Err(format!("missing `{need_comb}`").into());
    }
    let (mut inputs, mut outputs, mut signals) =
        (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    let (mut comb_assigns, mut reset_assigns, mut clk_assigns) =
        (Vec::new(), Vec::new(), Vec::new());
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Section {
        Header,
        Body,
        Comb,
        SeqReset,
        SeqClk,
        SeqClose,
    }
    let mut sec = Section::Header;

    for raw_line in rtl.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('`') || line.starts_with("module ") {
            continue;
        }
        if line == ");" {
            sec = Section::Body;
            continue;
        }
        if line == "endmodule" {
            break;
        }
        match sec {
            Section::Header => {
                let clean = line.trim_end_matches(',');
                let toks: Vec<&str> = clean.split_whitespace().collect();
                if toks.len() == 3 && (toks[2] == "clk" || toks[2] == "rst_n") {
                    continue;
                }
                if toks.len() != 4 {
                    return Err(format!("unexpected port decl `{line}`").into());
                }
                let w = parse_width_slice(toks[2])?;
                let (exp_kw, map) = match toks[0] {
                    "input" => (if expect_sv2012 { "logic" } else { "wire" }, &mut inputs),
                    "output" => (if expect_sv2012 { "logic" } else { "reg" }, &mut outputs),
                    _ => return Err(format!("unknown port dir `{line}`").into()),
                };
                if toks[1] != exp_kw {
                    return Err(format!("port kw mismatch `{line}`").into());
                }
                map.insert(toks[3].to_string(), w);
            }
            Section::Body => {
                if line == "always_comb begin" || line == "always @(*) begin" {
                    sec = Section::Comb;
                } else if line == "always_ff @(posedge clk or negedge rst_n) begin"
                    || line == "always @(posedge clk or negedge rst_n) begin"
                {
                    if expect_sv2012 != line.starts_with("always_ff") {
                        return Err(format!("dialect mismatch on seq block `{line}`").into());
                    }
                    sec = Section::SeqReset;
                } else {
                    let clean = line
                        .strip_suffix(';')
                        .ok_or_else(|| format!("missing `;` on decl `{line}`"))?;
                    let toks: Vec<&str> = clean.split_whitespace().collect();
                    let expected_kw = if expect_sv2012 { "logic" } else { "reg" };
                    if toks.len() != 3 || toks[0] != expected_kw {
                        return Err(format!("unexpected signal decl `{line}`").into());
                    }
                    let w = parse_width_slice(toks[1])?;
                    signals.insert(toks[2].to_string(), w);
                }
            }
            Section::Comb => {
                if line == "end" {
                    sec = Section::Body;
                    continue;
                }
                if line.contains("<=") {
                    return Err(format!("non-blocking assign in always_comb `{line}`").into());
                }
                let (lhs, rhs) = split_assign(line, " = ")?;
                comb_assigns.push((lhs.to_string(), parse_vexpr(rhs)?));
            }
            Section::SeqReset => {
                if line == "if (!rst_n) begin" {
                    continue;
                }
                if line == "end else begin" {
                    sec = Section::SeqClk;
                    continue;
                }
                let (lhs, rhs) = split_assign(line, " <= ")?;
                reset_assigns.push((lhs.to_string(), parse_sized_lit(rhs)?.1));
            }
            Section::SeqClk => {
                if line == "end" {
                    sec = Section::SeqClose;
                    continue;
                }
                let (lhs, rhs) = split_assign(line, " <= ")?;
                clk_assigns.push((lhs.to_string(), rhs.to_string()));
            }
            Section::SeqClose => {
                if line != "end" {
                    return Err(format!("expected outer `end`, got `{line}`").into());
                }
                sec = Section::Body;
            }
        }
    }

    // Verify zero multi-driver conflicts & latch-free completeness.
    let comb_lhs: BTreeSet<&str> = comb_assigns.iter().map(|(l, _)| l.as_str()).collect();
    let seq_lhs: BTreeSet<&str> = clk_assigns.iter().map(|(l, _)| l.as_str()).collect();
    let rst_lhs: BTreeSet<&str> = reset_assigns.iter().map(|(l, _)| l.as_str()).collect();
    if seq_lhs != rst_lhs {
        return Err("reset and clock sequential register sets disagree".into());
    }
    if comb_lhs.intersection(&seq_lhs).next().is_some() {
        return Err("multi-driver conflict between combinational and sequential blocks".into());
    }
    for sig in signals.keys() {
        if !comb_lhs.contains(sig.as_str()) && !seq_lhs.contains(sig.as_str()) {
            return Err(format!("undriven / inferred latch signal `{sig}`").into());
        }
    }
    for out_p in outputs.keys() {
        if !comb_lhs.contains(out_p.as_str()) {
            return Err(format!("undriven output port `{out_p}`").into());
        }
    }
    Ok(ParsedRtl {
        inputs,
        outputs,
        signals,
        comb_assigns,
        reset_assigns,
        clk_assigns,
    })
}

fn simulate_parsed_rtl(
    rtl: &ParsedRtl,
    num_inputs: usize,
    num_outputs: usize,
    in_trace: &[u64],
) -> Result<Vec<u64>, Box<dyn Error>> {
    let cycles = in_trace.len().checked_div(num_inputs).unwrap_or(0);
    let mut state: BTreeMap<String, u64> = BTreeMap::new();
    for (sig, &w) in &rtl.signals {
        state.insert(sig.clone(), mask_u64(0, w));
    }
    for (sig, val) in &rtl.reset_assigns {
        let w = *rtl
            .signals
            .get(sig)
            .ok_or_else(|| format!("unknown reg `{sig}`"))?;
        state.insert(sig.clone(), mask_u64(*val, w));
    }
    let width_of = |name: &str| -> u32 {
        rtl.signals
            .get(name)
            .or_else(|| rtl.outputs.get(name))
            .or_else(|| rtl.inputs.get(name))
            .copied()
            .unwrap_or(32)
    };
    let get_v = |st: &BTreeMap<String, u64>, k: &str| -> Result<u64, Box<dyn Error>> {
        st.get(k)
            .copied()
            .ok_or_else(|| format!("missing `{k}`").into())
    };
    let mut wave = Vec::with_capacity(cycles * num_outputs);
    for c in 0..cycles {
        for i in 0..num_inputs {
            let name = format!("in_{i}");
            let w = width_of(&name);
            state.insert(name, mask_u64(in_trace[c * num_inputs + i], w));
        }
        for (lhs, expr) in &rtl.comb_assigns {
            let w = width_of(lhs);
            let raw = match expr {
                VExpr::Ident(n) => get_v(&state, n)?,
                VExpr::Lit(val) => *val,
                VExpr::Bin(op, a, b) => {
                    let (av, bv) = (get_v(&state, a)?, get_v(&state, b)?);
                    match *op {
                        "+" => av.wrapping_add(bv),
                        "-" => av.wrapping_sub(bv),
                        "*" => av.wrapping_mul(bv),
                        "&" => av & bv,
                        "|" => av | bv,
                        "^" => av ^ bv,
                        other => return Err(format!("unknown binop `{other}`").into()),
                    }
                }
                VExpr::Shift(left, a, amt) => {
                    let av = get_v(&state, a)?;
                    if *left {
                        if *amt >= w { 0 } else { av.wrapping_shl(*amt) }
                    } else {
                        let aw = width_of(a);
                        if *amt >= aw { 0 } else { av.wrapping_shr(*amt) }
                    }
                }
                VExpr::Mux(sel, tv, fv) => {
                    if get_v(&state, sel)? != 0 {
                        get_v(&state, tv)?
                    } else {
                        get_v(&state, fv)?
                    }
                }
                VExpr::CmpLt(a, b) => u64::from(get_v(&state, a)? < get_v(&state, b)?),
            };
            state.insert(lhs.clone(), mask_u64(raw, w));
        }
        for o in 0..num_outputs {
            wave.push(get_v(&state, &format!("out_{o}"))?);
        }
        let mut next_vals = Vec::with_capacity(rtl.clk_assigns.len());
        for (lhs, rhs) in &rtl.clk_assigns {
            next_vals.push((lhs.clone(), mask_u64(get_v(&state, rhs)?, width_of(lhs))));
        }
        for (lhs, v) in next_vals {
            state.insert(lhs, v);
        }
    }
    Ok(wave)
}

#[test]
fn hdl_modules_parse_format_and_check_cleanly() -> TestRes {
    for rel in HDL_MODULES {
        let src = read_zed(rel)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{rel} exceeds 500 LOC budget ({loc} lines)");
        let mut interner = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
        assert!(
            parsed.errors.is_empty(),
            "{rel}: parse errors: {:?}",
            parsed.errors
        );
        let fmt1 = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)?;
        assert!(!fmt1.changed, "{rel}: CanonFmt(DotAssign) drift");
        let fmt2 =
            format_source_canonical_with_mode(FileId(1), &fmt1.formatted, SyntaxMode::DotAssign)?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "{rel}: formatter not idempotent"
        );
    }
    let _ = compile_with_helpers("")?;
    Ok(())
}

#[test]
fn hdl_4way_differential_parity_and_stripped_elf_audit() -> TestRes {
    // 1. Standalone targets & digest modules 4-way differential parity.
    for (rel, entry) in [
        (
            "zed/backend/hdl/targets.zed",
            "main() -> int = hdl_targets_self_check();",
        ),
        (
            "zed/backend/hdl/digest.zed",
            "main() -> int = hdl_digest_self_check();",
        ),
    ] {
        let full = format!("{}\n{entry}\n", read_zed(rel)?);
        let canon = run_4way_parity(rel, &full)?;
        assert!(
            canon.starts_with("int:"),
            "{rel}: expected int, got {canon}"
        );
    }

    // 2. Full combined 7-module HDL compiler 4-way parity (FIR/ALU, systolic wavefront,
    //    Delta(C)=1 IIR feedback, and fail-closed Delta(C)=0 combinational loop rejection).
    let combined = combined_hdl_source()?;
    let full = format!("{combined}\nmain() -> int = hdl_self_check();\n");
    let canon = run_4way_parity("r9_hdl_combined", &full)?;
    assert!(
        canon.starts_with("int:"),
        "combined: expected int, got {canon}"
    );

    // 3. Build stripped AOT ELF and verify < 1 MB and zero compiler symbols (defined + undefined).
    let unit = compile_source_with_mode(
        "r9_hdl_elf.zed",
        &full,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let tmp_bin = std::env::temp_dir().join(format!("zed-r9-hdl-aot-{}", std::process::id()));
    let mut cfg = BuildConfig::new(&tmp_bin);
    cfg.opt_level = OptLevel::Speed;
    cfg.enable_proof_opts = true;
    cfg.strip = true;
    cfg.emit_dwarf = false;
    let _ = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&tmp_bin)?;
    let _ = fs::remove_file(&tmp_bin);
    eprintln!(
        "r9_hdl_synth: stripped AOT ELF size = {} bytes",
        elf_bytes.len()
    );
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            if sym.contains(bad) {
                return Err(format!("disallowed compiler symbol `{sym}` matched `{bad}`").into());
            }
        }
    }
    Ok(())
}

#[test]
fn hdl_target_hooks_admissibility_wavefront_and_cycle_witnesses() -> TestRes {
    let helpers = r#"
test_wf_ok() -> [int] = hdl_verify_hyperplane_wavefront(1, 2, [2, 1], [1, 0, 0, 1], 2)
    else (#invalidHdlTarget | #invalidWavefront | #queueBoundExceeded) -> hdl_empty_ints();
test_wf_bad() -> [int] | #invalidHdlTarget | #invalidWavefront | #queueBoundExceeded =
    hdl_verify_hyperplane_wavefront(1, 2, [1, -1], [1, 1], 1);
test_wf_q_overflow() -> [int] | #invalidHdlTarget | #invalidWavefront | #queueBoundExceeded =
    hdl_verify_hyperplane_wavefront(2, 2, [1, 1], [1, 0, 0, 1], 3000);
test_comb_loop_rej() -> [int] | #combinationalLoopRejected = hdl_comb_topo_order(hdl_build_comb_loop());
test_comb_loop_witness() -> [int] =
    hdl_find_comb_cycle_witness(hdl_build_comb_loop()) else #acyclic -> hdl_empty_ints();
test_tamper_depth() -> int = {
    fir = hdl_build_fir_alu_dag();
    z = hdl_fill_ints(fir.num_nodes, 0);
    topo = hdl_comb_topo_order(fir) else #combinationalLoopRejected -> z;
    bad = HdlSchedule(stage: z, comb_depth: z, retimed_delay: hdl_fill_ints(fir.edge_src.len, 0),
        topo_zero_delay: topo, num_stages: 1, max_comb_depth: 1, initiation_interval: 1, total_pipe_regs: 0);
    match hdl_verify_schedule(fir, bad, 1, 2) { #logicDepthExceeded -> 1, _ -> 0 }
};
test_tamper_order() -> int = {
    fir = hdl_build_fir_alu_dag();
    z = hdl_fill_ints(fir.num_nodes, 0);
    st = hdl_set_i(z, 0, 2);
    rd = loop {
        initial e = 0; initial .out = hdl_empty_ints();
        while e < fir.edge_src.len;
        out' = out.push(hdl_get_i(st, hdl_get_i(fir.edge_dst, e, 0), 0) - hdl_get_i(st, hdl_get_i(fir.edge_src, e, 0), 0));
        e' = e + 1;
    }.out;
    bad = HdlSchedule(stage: st, comb_depth: z, retimed_delay: rd, topo_zero_delay: z,
        num_stages: 3, max_comb_depth: 1, initiation_interval: 1, total_pipe_regs: 0);
    match hdl_verify_schedule(fir, bad, 1, 6) { #scheduleOrderViolation -> 1, _ -> 0 }
};
chk_mm(g: HdlGraph, bad: HdlSchedule) -> int = {
    tr = [1, 2, 3, 4, 1];
    (match hdl_verify_schedule(g, bad, 1, 6) { #scheduleMismatch -> 1, _ -> 0 })
        + (match hdl_emit_rtl_bytes(g, bad, 1, 6, 0) { #scheduleMismatch -> 1, _ -> 0 })
        + (match hdl_sim_cycles(g, bad, 1, 6, 5, 1, 1, tr) { #scheduleMismatch -> 1, _ -> 0 })
};
mk_s(s: HdlSchedule, tp: [int], ns: int) -> HdlSchedule = HdlSchedule(stage: s.stage, comb_depth: s.comb_depth, retimed_delay: s.retimed_delay, topo_zero_delay: tp, num_stages: ns, max_comb_depth: s.max_comb_depth, initiation_interval: s.initiation_interval, total_pipe_regs: s.total_pipe_regs);
test_p0_1_sched_tampers() -> int = {
    fir = hdl_build_fir_alu_dag();
    s = hdl_schedule_pipeline_raw(fir, 1, 6).sched;
    n = fir.num_nodes;
    rev = loop {
        initial i = n - 1; initial .out = hdl_empty_ints();
        while i >= 0;
        out' = out.push(hdl_get_i(s.topo_zero_delay, i, 0));
        i' = i - 1;
    }.out;
    chk_mm(fir, mk_s(s, rev, s.num_stages))
        + chk_mm(fir, mk_s(s, hdl_fill_ints(n, 0), s.num_stages))
        + chk_mm(fir, mk_s(s, s.topo_zero_delay, s.num_stages + 1))
};
test_p0_2_wide_bw() -> int = {
    b64 = hdl_min_bit_width(0, shl(1, 64) - 1) else (#invalidRange | #bitWidthOverflow) -> 0;
    b128 = hdl_min_bit_width(0, shl(1, 128) - 1) else (#invalidRange | #bitWidthOverflow) -> 0;
    s128 = hdl_min_bit_width(-shl(1, 127), shl(1, 127) - 1) else (#invalidRange | #bitWidthOverflow) -> 0;
    ov_u = match hdl_min_bit_width(0, shl(1, 128)) { #bitWidthOverflow -> 1, _ -> 0 };
    ov_s1 = match hdl_min_bit_width(-shl(1, 127) - 1, 0) { #bitWidthOverflow -> 1, _ -> 0 };
    ov_s2 = match hdl_min_bit_width(-1, shl(1, 127)) { #bitWidthOverflow -> 1, _ -> 0 };
    m48 = if hdl_mask_u(shl(1, 48) + 4294967296, 48) == 4294967296 { 1 } else { 0 };
    (if b64 == 64 { 1 } else { 0 }) + (if b128 == 128 { 1 } else { 0 })
        + (if s128 == 128 { 1 } else { 0 }) + ov_u + ov_s1 + ov_s2 + m48
};
test_p0_3_ports() -> int = {
    dup_in = HdlGraph(num_nodes: 3, node_op: [0, 0, 12], node_width: [8, 8, 8], node_param: [0, 0, 0],
        edge_src: [0], edge_dst: [2], edge_slot: [0], edge_delay: [0]);
    dup_out = HdlGraph(num_nodes: 3, node_op: [0, 12, 12], node_width: [8, 8, 8], node_param: [0, 0, 0],
        edge_src: [0, 0], edge_dst: [1, 2], edge_slot: [0, 0], edge_delay: [0, 0]);
    gap_in = HdlGraph(num_nodes: 2, node_op: [0, 12], node_width: [8, 8], node_param: [1, 0],
        edge_src: [0], edge_dst: [1], edge_slot: [0], edge_delay: [0]);
    gap_out = HdlGraph(num_nodes: 2, node_op: [0, 12], node_width: [8, 8], node_param: [0, 1],
        edge_src: [0], edge_dst: [1], edge_slot: [0], edge_delay: [0]);
    r1 = match hdl_graph_validate(dup_in, 1) { #malformedGraph -> 1, _ -> 0 };
    r2 = match hdl_graph_validate(dup_out, 1) { #malformedGraph -> 1, _ -> 0 };
    si = hdl_schedule_pipeline_raw(gap_in, 1, 4).sched;
    so = hdl_schedule_pipeline_raw(gap_out, 1, 4).sched;
    r3 = match hdl_sim_cycles(gap_in, si, 1, 4, 1, 1, 1, [7]) { #invalidTraceLen -> 1, _ -> 0 };
    r4 = match hdl_sim_cycles(gap_out, so, 1, 4, 1, 1, 1, [7]) { #invalidTraceLen -> 1, _ -> 0 };
    r1 + r2 + r3 + r4
};
test_retiming_infeasible() -> int =
    match hdl_schedule_pipeline(hdl_build_iir_feedback(), 1, 1) { #retimingInfeasible -> 1, _ -> 0 };
"#;
    let (unit, jit) = compile_with_helpers(helpers)?;
    let chk_i = |f, args: &[Word], want: i64| -> TestRes {
        assert_eq!(call_jit(&unit, &jit, f, args)?, Value::Int(want.into()));
        Ok(())
    };
    let chk_a = |f, args: &[Word], atom: &str| -> TestRes {
        expect_atom(&unit, call_jit(&unit, &jit, f, args)?, atom)
    };

    // Exhaustive HdlTargetHooks + port-kind matrix.
    let (wi, wb) = (Word::int, Word::bool);
    for (t, want) in [(1, 6), (2, 8), (3, 16)] {
        chk_i("hdl_target_max_depth", &[wi(t)], want)?;
    }
    chk_a("hdl_target_max_depth", &[wi(99)], "invalidHdlTarget")?;
    chk_i("hdl_check_port_kind", &[wi(1)], 1)?;
    chk_i("hdl_check_port_kind", &[wi(2)], 2)?;
    for p in 3..=8 {
        chk_a("hdl_check_port_kind", &[wi(p)], "hostPortRejected")?;
    }
    chk_a("hdl_check_port_kind", &[wi(42)], "invalidPortKind")?;

    // Static-shape --total bounded-queue admissibility checks.
    const T: bool = true;
    const F: bool = false;
    let adm = |t, tot, da, ul, pk, flt, w, q| {
        [
            wi(t),
            wb(tot),
            wb(da),
            wb(ul),
            wi(pk),
            wb(flt),
            wi(w),
            wi(q),
        ]
    };
    chk_i("hdl_check_admissible", &adm(1, T, F, F, 1, F, 16, 64), 1)?;
    for (t, tot, da, ul, pk, flt, w, q, err) in [
        (9, T, F, F, 1, F, 16, 0, "invalidHdlTarget"),
        (1, F, F, F, 1, F, 16, 0, "nonTotalRejected"),
        (1, T, T, F, 1, F, 16, 0, "dynamicAllocRejected"),
        (1, T, F, T, 1, F, 16, 0, "unboundedLoopRejected"),
        (1, T, F, F, 5, F, 16, 0, "hostPortRejected"),
        (1, T, F, F, 1, T, 16, 0, "floatOpRejected"),
        (1, T, F, F, 1, F, 65, 0, "bitWidthOverflow"),
        (2, T, F, F, 1, F, 16, 2049, "queueBoundExceeded"),
    ] {
        chk_a(
            "hdl_check_admissible",
            &adm(t, tot, da, ul, pk, flt, w, q),
            err,
        )?;
    }

    // Exact interval bit-width inference checks.
    for (lo, hi, want) in [
        (0, 0, 1),
        (0, 255, 8),
        (0, 256, 9),
        (-1, 0, 1),
        (-2, 1, 2),
        (-128, 127, 8),
        (-129, 127, 9),
    ] {
        chk_i("hdl_min_bit_width", &[wi(lo), wi(hi)], want)?;
    }
    chk_a("hdl_min_bit_width", &[wi(5), wi(3)], "invalidRange")?;

    // Wavefront hyperplane checks, exact combinational cycle witness, & schedule tamper checks.
    assert_eq!(
        value_to_ints(&call_jit(&unit, &jit, "test_wf_ok", &[])?, "wf_ok")?,
        vec![4, 2]
    );
    chk_a("test_wf_bad", &[], "invalidWavefront")?;
    chk_a("test_wf_q_overflow", &[], "queueBoundExceeded")?;
    chk_a("test_comb_loop_rej", &[], "combinationalLoopRejected")?;
    let wit = value_to_ints(
        &call_jit(&unit, &jit, "test_comb_loop_witness", &[])?,
        "comb_wit",
    )?;
    assert!(
        wit.len() >= 4 && wit.first() == wit.last(),
        "invalid cycle witness: {wit:?}"
    );
    let valid_comb_edges: BTreeSet<(i64, i64)> = [(2, 3), (3, 4), (4, 2)].into_iter().collect();
    for pair in wit.windows(2) {
        assert!(
            valid_comb_edges.contains(&(pair[0], pair[1])),
            "invalid witness edge {pair:?} in {wit:?}"
        );
    }
    chk_i("test_tamper_depth", &[], 1)?;
    chk_i("test_tamper_order", &[], 1)?;
    chk_i("test_p0_1_sched_tampers", &[], 9)?;
    chk_i("test_p0_2_wide_bw", &[], 7)?;
    chk_i("test_p0_3_ports", &[], 4)?;
    chk_i("test_retiming_infeasible", &[], 1)
}

#[test]
fn hdl_rtl_verilog_parser_blake3_and_cycle_accurate_parity() -> TestRes {
    let helpers = r#"
emit_g(g: HdlGraph, md: int, d: int) -> [int] = {
    r = hdl_schedule_pipeline_raw(g, 1, md);
    if r.err_code != 0 { hdl_empty_ints() } else { hdl_emit_rtl_raw(g, r.sched, d) }
};
sim_g(g: HdlGraph, md: int, ni: int, no: int, nc: int, tr: [int]) -> [int] = {
    r = hdl_schedule_pipeline_raw(g, 1, md);
    if r.err_code != 0 { hdl_empty_ints() } else { hdl_sim_cycles_raw(g, r.sched, ni, no, nc, tr) }
};
emit_fir_rtl(max_d: int, dialect: int) -> [int] = emit_g(hdl_build_fir_alu_dag(), max_d, dialect);
sim_fir(max_d: int) -> [int] = sim_g(hdl_build_fir_alu_dag(), max_d, 5, 1, 6, [10, 20, 7, 15, 1, 10, 20, 7, 15, 0, 100, 250, 40, 99, 1, 65530, 12, 300, 1234, 1, 42, 9, 11, 77, 0, 0, 0, 0, 0, 0]);
emit_iir_rtl(dialect: int) -> [int] = emit_g(hdl_build_iir_feedback(), 4, dialect);
sim_iir() -> [int] = sim_g(hdl_build_iir_feedback(), 4, 1, 1, 8, [13, 27, 1024, 65500, 5, 999, 0, 77]);
emit_systolic_rtl(w0: int, w1: int, ii: int, dialect: int) -> [int] =
    match hdl_build_systolic_stencil_2d(1, [w0, w1], [1, 0, 0, 1], ii) {
        #invalidHdlTarget -> hdl_empty_ints(),
        #invalidWavefront -> hdl_empty_ints(),
        #queueBoundExceeded -> hdl_empty_ints(),
        g -> emit_g(g, 4, dialect),
    };
sim_systolic(w0: int, w1: int, ii: int) -> [int] =
    match hdl_build_systolic_stencil_2d(1, [w0, w1], [1, 0, 0, 1], ii) {
        #invalidHdlTarget -> hdl_empty_ints(),
        #invalidWavefront -> hdl_empty_ints(),
        #queueBoundExceeded -> hdl_empty_ints(),
        g -> sim_g(g, 4, 3, 1, 8, [10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160, 170, 180, 190, 200, 210, 220, 230, 240]),
    };
mk_mux2() -> HdlGraph = HdlGraph(num_nodes: 5, node_op: [0, 0, 0, 10, 12], node_width: [2, 8, 8, 8, 8], node_param: [0, 1, 2, 0, 0], edge_src: [0, 1, 2, 3], edge_dst: [3, 3, 3, 4], edge_slot: [0, 1, 2, 0], edge_delay: [0, 0, 0, 0]);
emit_const48_rtl(dialect: int) -> [int] = emit_g(HdlGraph(num_nodes: 2, node_op: [1, 12], node_width: [48, 48], node_param: [4294967296, 0], edge_src: [0], edge_dst: [1], edge_slot: [0], edge_delay: [0]), 4, dialect);
emit_mux2_rtl(dialect: int) -> [int] = emit_g(mk_mux2(), 4, dialect);
sim_mux2() -> [int] = sim_g(mk_mux2(), 4, 3, 1, 4, [0, 17, 99, 1, 17, 99, 2, 17, 99, 3, 17, 99]);
digest_framed_chain(n_ops: int) -> [int] = hdl_blake3_framed_module(hdl_bench_synth_pipeline(n_ops));
digest_raw_abc() -> [int] = hdl_blake3_bytes([97, 98, 99]);
"#;
    let (unit, jit) = compile_with_helpers(helpers)?;
    let chk_rtl = |f, args: &[Word], ni, tr: &[u64], w: &[u64]| {
        verify_rtl_both_dialects(&unit, &jit, f, args, ni, tr, w)
    };

    // 1. Official raw BLAKE3-256 vector ("abc") + multi-chunk (> 1024 B) Domain::Module parity.
    let abc_got = value_to_bytes(&call_jit(&unit, &jit, "digest_raw_abc", &[])?, "b3_abc")?;
    let abc_want = [
        0x64, 0x37, 0xb3, 0xac, 0x38, 0x46, 0x51, 0x33, 0xff, 0xb6, 0x3b, 0x75, 0x27, 0x3a, 0x8d,
        0xb5, 0x48, 0xc5, 0x58, 0x46, 0x5d, 0x79, 0xdb, 0x03, 0xfd, 0x35, 0x9c, 0x6c, 0xd5, 0xbd,
        0x9d, 0x85,
    ];
    assert_eq!(abc_got.as_slice(), &abc_want, "BLAKE3(\"abc\") mismatch");

    for n_ops in [4_i64, 48_i64] {
        let rtl = value_to_bytes(
            &call_jit(&unit, &jit, "hdl_bench_synth_pipeline", &[Word::int(n_ops)])?,
            "chain_rtl",
        )?;
        assert!(n_ops != 48 || rtl.len() > 1024, "rtl len={}", rtl.len());
        let zed_dig = value_to_bytes(
            &call_jit(&unit, &jit, "digest_framed_chain", &[Word::int(n_ops)])?,
            "chain_dig",
        )?;
        let mut h = Hasher::new(Domain::Module);
        h.write_bytes(&rtl);
        assert_eq!(zed_dig.as_slice(), h.finish().as_bytes(), "n_ops={n_ops}");
    }

    // 2. FIR/ALU DAG: unpipelined (latency=0) vs 2-stage pipelined (latency=1).
    let fir_trace: [u64; 30] = [
        10, 20, 7, 15, 1, 10, 20, 7, 15, 0, 100, 250, 40, 99, 1, 65530, 12, 300, 1234, 1, 42, 9,
        11, 77, 0, 0, 0, 0, 0, 0,
    ];
    let fir_oracle: Vec<u64> = (0..6)
        .map(|c| {
            let [x0, x1, x2, x3, sel] = [0, 1, 2, 3, 4].map(|k| fir_trace[c * 5 + k]);
            if sel != 0 {
                ((((x0.wrapping_add(x1)) & 0xffff) << 1) & 0xffff)
                    .wrapping_add((x2.wrapping_mul(3)) & 0xffff)
                    & 0xffff
            } else {
                (x0 ^ x3) & 0xffff
            }
        })
        .collect();
    let fir0 = call_u64_vec(&unit, &jit, "sim_fir", &[Word::int(6)])?;
    let fir1 = call_u64_vec(&unit, &jit, "sim_fir", &[Word::int(2)])?;
    assert_eq!(fir0, fir_oracle, "unpipelined FIR mismatch");
    assert_eq!(&fir1[1..6], &fir_oracle[0..5], "retimed FIR mismatch");
    chk_rtl("emit_fir_rtl", &[Word::int(6)], 5, &fir_trace, &fir0)?;
    chk_rtl("emit_fir_rtl", &[Word::int(2)], 5, &fir_trace, &fir1)?;

    // 3. Valid Delta(C) == 1 IIR feedback accumulator.
    let iir_trace: [u64; 8] = [13, 27, 1024, 65500, 5, 999, 0, 77];
    let mut acc = 0_u64;
    let mut iir_oracle = Vec::with_capacity(8);
    for &inp in &iir_trace {
        iir_oracle.push(acc);
        acc = ((acc.wrapping_add(inp) & 0xffff) ^ (acc >> 1)) & 0xffff;
    }
    assert_eq!(call_u64_vec(&unit, &jit, "sim_iir", &[])?, iir_oracle);
    chk_rtl("emit_iir_rtl", &[], 1, &iir_trace, &iir_oracle)?;

    // 4. 2D Tier-2/3 TraceOrderCert wavefront systolic stencil.
    let sys_trace: [u64; 24] = [
        10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160, 170, 180, 190, 200,
        210, 220, 230, 240,
    ];
    for (w0, w1, ii) in [(1_i64, 1_i64, 1_i64), (2_i64, 1_i64, 2_i64)] {
        let base = [Word::int(w0), Word::int(w1), Word::int(ii)];
        let sys_zed = call_u64_vec(&unit, &jit, "sim_systolic", &base)?;
        chk_rtl("emit_systolic_rtl", &base, 3, &sys_trace, &sys_zed)?;
    }

    // 5. P0-2 (>32b 48'd4294967296 CONST) & P0-3 (2-bit MUX sel=2 == true-branch).
    for (dialect, is_sv) in [(0_i64, true), (1_i64, false)] {
        let txt = String::from_utf8(value_to_bytes(
            &call_jit(&unit, &jit, "emit_const48_rtl", &[Word::int(dialect)])?,
            "const48",
        )?)?;
        assert!(txt.contains("48'd4294967296"), "missing 48b lit:\n{txt}");
        let parsed = parse_and_audit_rtl(&txt, is_sv)?;
        assert!(
            parsed
                .comb_assigns
                .iter()
                .any(|(_, e)| matches!(e, VExpr::Lit(4294967296)))
        );
    }
    let mux2_trace: [u64; 12] = [0, 17, 99, 1, 17, 99, 2, 17, 99, 3, 17, 99];
    let mux2_want: [u64; 4] = [99, 17, 17, 17];
    assert_eq!(
        call_u64_vec(&unit, &jit, "sim_mux2", &[])?.as_slice(),
        &mux2_want
    );
    chk_rtl("emit_mux2_rtl", &[], 3, &mux2_trace, &mux2_want)
}
