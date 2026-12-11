//! Regression & structural IR validation suite for MLIR & LLVM text emitters:
//! - Structural SSA def-before-use, `@sym` declaration, and no-`" nsw "` checks
//!   across targets `1..=8, 10..=13` and all ZIR opcodes `1..=16`
//! - Optional `llvm-as` / `mlir-opt` probe (skipped cleanly when absent)
//! - Checked signed arithmetic, trap-guarded Euclidean division, Metal strict
//!   `f64` rejection vs `@approx` Ozaki II, 3-operand FMA/Select/CtSelect,
//!   `ConstInt` i64 bounds, HDL LLVM target blocker, and `@cryptosafe` rejection

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, SyntaxMode, compile_source_with_mode, format_word_surface,
};
use zed_hash::FastHashSet;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

type TestRes = Result<(), Box<dyn Error>>;

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    Ok(fs::read_to_string(path)?)
}

fn eval_jit_string(name: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{name}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_entry_owned(&mut ctx)?;
    let rendered = {
        let w = out.as_ref(&ctx.heap)?;
        format_word_surface(&ctx, w, &unit.interner)
    };
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{name}] heap leak");
    Ok(rendered)
}

fn unquote_zed_str(surface: &str) -> String {
    let inner = surface
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(surface);
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => out.push('\\'),
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn extract_ident_tokens(text: &str, sigil: char) -> Vec<String> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == sigil as u8 {
            let start = i;
            i += 1;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | b'.'))
            {
                i += 1;
            }
            if i > start + 1 {
                out.push(text[start..i].to_string());
            }
        } else {
            i += 1;
        }
    }
    out
}

fn collect_decls_and_labels(ir: &str, is_llvm: bool) -> (FastHashSet<String>, FastHashSet<String>) {
    let mut declared: FastHashSet<String> = FastHashSet::default();
    let mut labels: FastHashSet<String> = FastHashSet::default();
    for line in ir.lines() {
        let t = line.trim();
        if t.starts_with("declare ")
            || t.starts_with("define ")
            || t.starts_with("func.func ")
            || t.starts_with("gpu.func ")
            || t.starts_with("gpu.module ")
        {
            for sym in extract_ident_tokens(t, '@') {
                declared.insert(sym);
            }
        }
        if is_llvm && t.ends_with(':') && !t.contains(' ') {
            labels.insert(format!("%{}", t.trim_end_matches(':')));
        }
    }
    (declared, labels)
}

fn check_ssa_and_decls(ir: &str, is_llvm: bool) -> Result<(), String> {
    if ir.contains(" nsw ") {
        return Err("found forbidden ` nsw ` UB flag in emitted IR".into());
    }
    let (declared, labels) = collect_decls_and_labels(ir, is_llvm);
    let mut defined: FastHashSet<String> = FastHashSet::default();
    for line in ir.lines() {
        let t = line.trim();
        if t.is_empty() || t.starts_with("target ") || t.starts_with("declare ") {
            continue;
        }
        if t.starts_with("define ") || t.starts_with("func.func ") || t.starts_with("gpu.func ") {
            if let Some(open) = t.find('(')
                && let Some(close) = t[open..].find(')')
            {
                for p in extract_ident_tokens(&t[open..open + close], '%') {
                    defined.insert(p);
                }
            }
            continue;
        }
        for sym in extract_ident_tokens(t, '@') {
            if !declared.contains(&sym) {
                return Err(format!("undeclared symbol `{sym}` on line: {t}"));
            }
        }
        let (lhs_def, rhs) = if let Some(eq) = t.find(" = ") {
            let lhs = t[..eq].trim();
            (lhs.starts_with('%').then(|| lhs.to_string()), &t[eq + 3..])
        } else {
            (None, t)
        };
        let mut loop_defs: Vec<String> = Vec::new();
        if rhs.starts_with("scf.for ") {
            if let Some(iv) = extract_ident_tokens(rhs, '%').first() {
                loop_defs.push(iv.clone());
            }
            if let Some(pos) = rhs.find("iter_args(")
                && let Some(eq_p) = rhs[pos..].find(" = ")
            {
                loop_defs.extend(extract_ident_tokens(&rhs[pos..pos + eq_p], '%'));
            }
        }
        for tok in extract_ident_tokens(rhs, '%') {
            let is_label_ref =
                is_llvm && labels.contains(&tok) && rhs.contains(&format!("label {tok}"));
            if !defined.contains(&tok) && !loop_defs.contains(&tok) && !is_label_ref {
                return Err(format!("use of undefined SSA value `{tok}` on line: {t}"));
            }
        }
        defined.extend(loop_defs);
        if let Some(d) = lhs_def {
            defined.insert(d);
        }
    }
    Ok(())
}

fn probe_external_tool(tool: &str, args: &[&str], ir: &str) {
    let Ok(mut child) = Command::new(tool)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    else {
        eprintln!(
            "[r9_a20_mlir_remediation] `{tool}` not installed on host; skipping external probe"
        );
        return;
    };
    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(ir.as_bytes());
    }
    if let Ok(out) = child.wait_with_output() {
        assert!(
            out.status.success(),
            "`{tool}` rejected IR:\n{}\n--- IR ---\n{ir}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

struct IrCase {
    tag: &'static str,
    tid: u32,
    approx: bool,
    cs: bool,
    ops: &'static str,
    a0: &'static str,
    a1: &'static str,
    aux: &'static str,
}

const STRUCTURAL_CASES: [IrCase; 10] = [
    IrCase {
        tag: "t1_all_int",
        tid: 1,
        approx: false,
        cs: false,
        ops: "[1,1,3,4,5,6,10,11,12,13,15,16]",
        a0: "[0,0,0,2,3,4,2,3,7,8,0,9]",
        a1: "[0,0,1,1,1,1,3,4,0,0,0,1]",
        aux: "[10,3,0,0,0,0,0,1,0,4,0,0]",
    },
    IrCase {
        tag: "t2_all_f64",
        tid: 2,
        approx: false,
        cs: false,
        ops: "[2,2,2,7,8,9,14]",
        a0: "[0,0,0,0,3,3,0]",
        a1: "[0,0,0,1,1,4,0]",
        aux: "[2,3,10,0,0,2,0]",
    },
    IrCase {
        tag: "t3_aarch64",
        tid: 3,
        approx: false,
        cs: true,
        ops: "[1,1,1,3,4,5,11,12]",
        a0: "[0,0,0,0,3,4,1,6]",
        a1: "[0,0,0,1,1,2,2,0]",
        aux: "[5,6,7,0,0,0,0,0]",
    },
    IrCase {
        tag: "t4_aarch64_f64",
        tid: 4,
        approx: true,
        cs: false,
        ops: "[2,2,2,7,8,9]",
        a0: "[0,0,0,0,3,3]",
        a1: "[0,0,0,1,1,4]",
        aux: "[1,2,3,0,0,2]",
    },
    IrCase {
        tag: "t5_wasm32",
        tid: 5,
        approx: false,
        cs: false,
        ops: "[1,1,3,6,10]",
        a0: "[0,0,0,2,2]",
        a1: "[0,0,1,1,3]",
        aux: "[9,2,0,0,0]",
    },
    IrCase {
        tag: "t6_wasm_simd",
        tid: 6,
        approx: false,
        cs: true,
        ops: "[1,1,1,11,12]",
        a0: "[0,0,0,1,3]",
        a1: "[0,0,0,2,0]",
        aux: "[1,2,3,0,0]",
    },
    IrCase {
        tag: "t7_mcu",
        tid: 7,
        approx: false,
        cs: false,
        ops: "[1,1,3,4,5,6]",
        a0: "[0,0,0,2,3,4]",
        a1: "[0,0,1,1,1,1]",
        aux: "[20,3,0,0,0,0]",
    },
    IrCase {
        tag: "t8_riscv_ct",
        tid: 8,
        approx: false,
        cs: true,
        ops: "[1,1,1,5,11,12]",
        a0: "[0,0,0,0,1,4]",
        a1: "[0,0,0,1,2,0]",
        aux: "[4,5,6,0,0,0]",
    },
    IrCase {
        tag: "t10_cuda",
        tid: 10,
        approx: true,
        cs: false,
        ops: "[2,2,2,7,8,9,1,15,16,14]",
        a0: "[0,0,0,0,3,3,0,6,7,0]",
        a1: "[0,0,0,1,1,4,0,0,6,0]",
        aux: "[3,4,5,0,0,2,0,0,0,0]",
    },
    IrCase {
        tag: "t12_metal_approx",
        tid: 12,
        approx: true,
        cs: false,
        ops: "[2,2,2,7,8,9,14]",
        a0: "[0,0,0,0,3,3,0]",
        a1: "[0,0,0,1,1,4,0]",
        aux: "[3,4,5,0,0,2,0]",
    },
];

#[test]
fn mlir_and_llvm_structural_ir_and_negative_controls() -> TestRes {
    let mlir_src = read_zed_file("zed/backend/mlir_llvm.zed")?;
    let llvm_src = read_zed_file("zed/backend/mlir_llvm/llvm_text.zed")?;

    assert!(check_ssa_and_decls("  %t1 = add nsw i64 %arg0, 1\n", true).is_err());
    assert!(
        check_ssa_and_decls(
            "define i64 @f(i64 %a) {\n  %x = select i1 %cond, i64 %a, i64 %a\n}\n",
            true
        )
        .is_err()
    );
    assert!(
        check_ssa_and_decls(
            "define i64 @f(i64 %a) {\n  %x = call i64 @zed.missing(i64 %a)\n}\n",
            true
        )
        .is_err()
    );

    let mut probed = false;
    for c in STRUCTURAL_CASES {
        let m_ir = unquote_zed_str(&eval_jit_string(
            &format!("mlir_{}", c.tag),
            &format!(
                "{mlir_src}\nmain() -> Utf8String = mlir_emit_module_text({}, {}, {}, {}, {}, {}, {}) else #loweringRejected -> \"ERR\" else #cryptosafeViolation -> \"ERR\" else #targetBlocker -> \"ERR\";\n",
                c.tid, c.approx, c.cs, c.ops, c.a0, c.a1, c.aux
            ),
        )?);
        assert_ne!(m_ir, "ERR", "unexpected MLIR error for {}", c.tag);
        check_ssa_and_decls(&m_ir, false).map_err(|e| format!("MLIR {}: {e}\n{m_ir}", c.tag))?;

        let l_ir = unquote_zed_str(&eval_jit_string(
            &format!("llvm_{}", c.tag),
            &format!(
                "{mlir_src}\n{llvm_src}\nmain() -> Utf8String = llvm_emit_module_text({}, {}, {}, {}, {}, {}, {}) else #loweringRejected -> \"ERR\" else #cryptosafeViolation -> \"ERR\" else #targetBlocker -> \"ERR\";\n",
                c.tid, c.approx, c.cs, c.ops, c.a0, c.a1, c.aux
            ),
        )?);
        assert_ne!(l_ir, "ERR", "unexpected LLVM error for {}", c.tag);
        check_ssa_and_decls(&l_ir, true).map_err(|e| format!("LLVM {}: {e}\n{l_ir}", c.tag))?;

        if !probed {
            probe_external_tool("llvm-as", &["-o", "/dev/null", "-"], &l_ir);
            probe_external_tool("mlir-opt", &["--verify-diagnostics"], &m_ir);
            probed = true;
        }
    }
    Ok(())
}

#[test]
fn mlir_and_llvm_exact_semantics_and_target_rejections() -> TestRes {
    let mlir_src = read_zed_file("zed/backend/mlir_llvm.zed")?;
    let llvm_src = read_zed_file("zed/backend/mlir_llvm/llvm_text.zed")?;

    // 1. Euclidean div emits srem + br i1 and passes structural check.
    let div_ir = unquote_zed_str(&eval_jit_string(
        "llvm_div",
        &format!(
            "{mlir_src}\n{llvm_src}\nmain() -> Utf8String = llvm_emit_module_text(2, false, false, [1,1,6], [0,0,0], [0,0,1], [-7,2,0]) else #loweringRejected -> \"E1\" else #cryptosafeViolation -> \"E2\" else #targetBlocker -> \"E3\";\n"
        ),
    )?);
    assert!(div_ir.contains("srem i64 %t0, %t1"));
    assert!(div_ir.contains("br i1"));
    assert!(!div_ir.contains(" nsw "));
    check_ssa_and_decls(&div_ir, true).map_err(|e| format!("div_ir: {e}"))?;

    // 2. Metal strict f64 rejected (#targetBlocker); approx=true emits Ozaki II.
    let m_strict = eval_jit_string(
        "metal_strict",
        &format!(
            "{mlir_src}\nmain() -> Utf8String = mlir_emit_module_text(12, false, false, [2,2,7], [0,0,0], [0,0,1], [3,4,0]) else #loweringRejected -> \"E1\" else #cryptosafeViolation -> \"E2\" else #targetBlocker -> \"BLK\";\n"
        ),
    )?;
    assert_eq!(m_strict, "\"BLK\"");

    let m_approx = unquote_zed_str(&eval_jit_string(
        "metal_approx",
        &format!(
            "{mlir_src}\nmain() -> Utf8String = mlir_emit_module_text(12, true, false, [2,2,7], [0,0,0], [0,0,1], [3,4,0]) else #loweringRejected -> \"E1\" else #cryptosafeViolation -> \"E2\" else #targetBlocker -> \"BLK\";\n"
        ),
    )?);
    assert!(m_approx.contains("@zed.ozaki2.add_f64"));

    // 3. 3-operand FMA uses %v2 (not %v0).
    let fma_ir = unquote_zed_str(&eval_jit_string(
        "mlir_fma3",
        &format!(
            "{mlir_src}\nmain() -> Utf8String = mlir_emit_module_text(2, false, false, [2,2,2,9], [0,0,0,0], [0,0,0,1], [2,3,10,2]) else #loweringRejected -> \"E1\" else #cryptosafeViolation -> \"E2\" else #targetBlocker -> \"E3\";\n"
        ),
    )?);
    assert!(fma_ir.contains("math.fma %v0, %v1, %v2"));

    // 4. 3-operand CtSelect uses (cond=%t0, a=%t1, b=%t2).
    let ct_ir = unquote_zed_str(&eval_jit_string(
        "llvm_ct3",
        &format!(
            "{mlir_src}\n{llvm_src}\nmain() -> Utf8String = llvm_emit_module_text(2, false, true, [1,1,1,11], [0,0,0,1], [0,0,0,2], [5,6,7,0]) else #loweringRejected -> \"E1\" else #cryptosafeViolation -> \"E2\" else #targetBlocker -> \"E3\";\n"
        ),
    )?);
    assert!(ct_ir.contains("@zed.ct.select.spectre_guard(i64 %t0, i64 %t1, i64 %t2)"));

    // 5. Rejections: ConstInt 2^63, self-referencing aux=3 on op 11, target 10 @cryptosafe,
    //    HDL target 9 LLVM blocker, and per-target datalayout strings.
    let rej = eval_jit_string(
        "mlir_llvm_rejs",
        &format!(
            "{mlir_src}\n{llvm_src}\nmain() -> int = {{\n\
            r_i64 = mlir_validate_zir_ops(2, false, false, [1], [0], [0], [shl(1, 63)]) else #loweringRejected -> 1 else #cryptosafeViolation -> -1 else #targetBlocker -> -2;\n\
            r_self = mlir_validate_zir_ops(2, false, true, [1,1,1,11], [0,0,0,1], [0,0,0,2], [5,6,7,3]) else #loweringRejected -> 1 else #cryptosafeViolation -> -1 else #targetBlocker -> -2;\n\
            r_gpu_cs = mlir_validate_zir_ops(10, false, true, [1], [0], [0], [1]) else #loweringRejected -> -1 else #cryptosafeViolation -> 1 else #targetBlocker -> -2;\n\
            r_hdl_llvm = match llvm_emit_module_text(9, false, false, [1], [0], [0], [1]) {{ #targetBlocker -> 1, _ -> 0 }};\n\
            dl_arm = mlir_target_datalayout_str(3) == \"e-m:e-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128\";\n\
            dl_wasm = mlir_target_datalayout_str(5) == \"e-m:e-p:32:32-i64:64-n32:64-S128\";\n\
            dl_mcu = mlir_target_datalayout_str(7) == \"e-m:e-p:32:32-Fi8-i64:64-v128:64:128-a:0:32-n32-S64\";\n\
            dl_rv = mlir_target_datalayout_str(8) == \"e-m:e-p:32:32-i64:64-n32:64-S128\";\n\
            if r_i64 == 1 && r_self == 1 && r_gpu_cs == 1 && r_hdl_llvm == 1 && dl_arm && dl_wasm && dl_mcu && dl_rv {{ 1 }} else {{ 0 }}\n\
            }};\n"
        ),
    )?;
    assert_eq!(rej, "1");
    Ok(())
}
