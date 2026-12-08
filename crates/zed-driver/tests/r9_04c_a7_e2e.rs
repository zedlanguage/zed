//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT
//! == stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` host rpaths,
//! `live_objects() == 0`) and fail-closed driver diagnostics for `R9-04c` Bucket `A7`:
//! - `positional` as a normal identifier,
//! - Direct, UFCS, punned, mixed prefix+named, and `A8` sibling-defaulted calls,
//! - Indirect named/reordered/mixed calls through function values, lambdas, HOF
//!   parameters, struct callback fields, and `with`-updated record fields,
//! - Strict written-order evaluation parity (observable failure-atom order) on
//!   reordered indirect calls,
//! - Reordered built-in collection/scan methods (`set`, `slice`, `scan`),
//! - Name-agnostic positional rebinding and overload disambiguation by parameter name,
//! - All 6 `A7` diagnostics + struct exemption (`E_POSITIONAL_CTOR`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::arrow_names::{
    E_AMBIGUOUS_OVERLOAD, E_DUPLICATE_ARG, E_HALF_NAMED_ARROW, E_PARAM_NAME_OVERLAP_MISMATCH,
    E_POSITIONAL_AFTER_NAMED, E_UNKNOWN_ARG,
};
use zed_check::diag::E_POSITIONAL_CTOR;
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, emit_module_object,
    link_executable,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    compile_source_with_mode, format_source_verified, inspect_elf64, run_jit, verify_differential,
    verify_differential_with_mode,
};
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_04c_a7_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn assert_4way_elf(tag: &str, src: &str, mode: SyntaxMode, expected: &str) -> TestRes {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors(),
        "[{tag}/{mode:?}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit.live_objects, 0, "[{tag}] RtHeap leak");
    assert_eq!(jit.canonical, expected);

    let rep = if mode == SyntaxMode::Legacy {
        verify_differential(tag, src, &OracleConfig::default())?
    } else {
        verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?
    };
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.jit_pre_pe_canonical, expected);
    assert_eq!(rep.jit_post_pe_canonical, expected);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let res = unit.residual().ok_or("missing residual")?;
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(
        !extract_elf_symbol_records(&obj.bytes)?.is_empty()
            && extract_elf_rpaths(&obj.bytes)?.is_empty()
    );

    let tmp = TempDirGuard::new(tag)?;
    let mut lcfg = LinkConfig::new(tmp.path().join(tag));
    lcfg.strip = true;
    let linked = link_executable(&obj, &lcfg)?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] ELF size {} >= {}",
        linked.size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    let elf = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!low.contains(bad), "[{tag}] leaked compiler symbol `{sym}`");
        }
    }
    assert!(extract_elf_rpaths(&elf)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout)?.trim(), expected);
    Ok(())
}

#[test]
fn a7_direct_ufcs_indirect_builtins_and_overloads_4way_parity() -> TestRes {
    let legacy_src = r#"
struct positional { positional: int }
struct Box { op: (a: int, b: int) -> int }
FLAG = true;
Box.choose(flag: bool, alt: (a: int, b: int) -> int = sub) -> (a: int, b: int) -> int = {
    local keep = alt;
    if flag { keep } else { this.op }
};
use_box(b: Box) -> int = (b.op)(b: 0, a: 0);
staged_pick() -> (a: int, b: int) -> int = {
    local alt = (x: int, y: int) -> x + y;
    if FLAG { sub } else { alt }
};

sub(a: int, b: int) -> int = a * 10 + b;
span_calc(lo: int, hi: int = lo + 5, scale: int = hi - lo) -> int = lo * 100 + hi * 10 + scale;
apply_named(op: (a: int, b: int) -> int, x: int, y: int) -> int = op(b: y, a: x);
pick(a: int) -> int = a + 10;
pick(b: int) -> int = b + 200;

main() -> (int, int, int, int, int, int, int, int, int) = {
    local p = positional(positional: 4);
    local positional = 7;
    local direct_mix = sub(2, b: 1) + sub(b: 3, a: 4) + 5.sub(b: 6);
    local def_mix = span_calc(1, scale: 9);
    local f_val = sub;
    local lam = (a: int, b: int) -> a * 10 + b;
    local bx = Box(op: sub);
    local rec = { op: sub };
    local rec2 = rec with { op = (x: int, y: int) -> x * 100 + y };
    local indirect_vals = f_val(b: 1, a: 2) + lam(b: 3, a: 4) + apply_named(sub, 5, 6) + (bx.op)(b: 7, a: 8) + (rec2.op)(y: 9, x: 1) + bx.choose(true)(b: 0, a: 0) + use_box(bx) + staged_pick()(b: 0, a: 0);
    local rebind: (x: int, y: int) -> int = sub;
    local rebind_val = rebind(y: 3, x: 7);
    local ov_val = pick(a: 5) + pick(b: 6);
    local sel_b: (b: int) -> int = pick;
    local sel_val = sel_b(b: 8);
    local arr = [10, 20, 30, 40];
    local set_arr = arr.set(value: 99, index: 1);
    local sl = set_arr.slice(end: 3, start: 1);
    local sl_v = (sl[0] else #outOfBounds -> 0) + (sl[1] else #outOfBounds -> 0);
    local sc = [1, 2, 3].scan(f: (acc: int, v: int) -> acc + v, init: 10);
    local sc_v = sc[2];
    (positional + p.positional, direct_mix, def_mix, indirect_vals, rebind_val, ov_val, sel_val, sl_v, sc_v)
};
"#;
    assert_4way_elf(
        "a7_full_legacy",
        legacy_src,
        SyntaxMode::Legacy,
        "tuple:(int:11,int:120,int:169,int:316,int:73,int:221,int:208,int:129,int:16)",
    )?;

    // Also verify DotAssign mode + canonical formatter roundtrip.
    let dot_src = r#"
sub(a: int, b: int) -> int = a * 10 + b;
apply(op: (a: int, b: int) -> int) -> int = op(b: 2, a: 9);

main() -> (int, int) = {
  cb = sub;
  (cb(b: 3, a: 8), apply(sub))
};
"#;
    let formatted = format_source_verified("a7_dot.zed", dot_src)?;
    assert!(!formatted.formatted.is_empty());
    assert_4way_elf(
        "a7_full_dot",
        dot_src,
        SyntaxMode::DotAssign,
        "tuple:(int:83,int:92)",
    )?;
    Ok(())
}

#[test]
fn a7_indirect_reordered_eval_order_and_failure_atom_4way_parity() -> TestRes {
    // Reordered indirect call `cb(b: fail_b(flag), a: fail_a(flag))`:
    // strict written order MUST evaluate `fail_b` BEFORE `fail_a` across all 4 tiers!
    let src = r#"
fail_a(k: int) -> int | #err_a = if k == 0 { #err_a } else { k * 10 };
fail_b(k: int) -> int | #err_b = if k == 0 { #err_b } else { k + 1 };
sub(a: int, b: int) -> int = a - b;

run_indirect(k: int) -> int | #err_a | #err_b = {
    local cb = sub;
    cb(b: fail_b(k), a: fail_a(k))
};

main() -> (int, int) = (
    (run_indirect(0) else #err_b -> 2) else #err_a -> 1,
    (run_indirect(3) else #err_b -> 2) else #err_a -> 1,
);
"#;
    assert_4way_elf(
        "a7_indirect_eval_order",
        src,
        SyntaxMode::Legacy,
        "tuple:(int:2,int:26)",
    )?;
    Ok(())
}

#[test]
fn a7_tuple_destruct_local_fn_and_map_get_4way_parity() -> TestRes {
    let src = r#"
sub(a: int, b: int) -> int = a * 10 + b;
top_cb, _ = (sub, 1);

main() -> (int, int, int, int) = {
    local lsub(a: int, b: int) -> int = a * 10 + b;
    local pair: ((a: int, b: int) -> int, int) = (sub, 7);
    local (cb, tag) = pair;
    local m = Map(("k", 42));
    local mv = m.get(key: "k") else #notFound -> 0;
    (top_cb(b: 2, a: 8), cb(b: 3, a: 9) + tag, lsub(b: 4, a: 5), mv)
};
"#;
    assert_4way_elf(
        "a7_r2_tuple_local_map",
        src,
        SyntaxMode::Legacy,
        "tuple:(int:82,int:100,int:54,int:42)",
    )?;
    Ok(())
}

#[test]
fn a7_driver_fail_closed_diagnostics_for_all_six_codes_and_struct_exemption() -> TestRes {
    let cases: &[(&str, &str, &str)] = &[
        (
            "pos_after_named",
            "f(a: int, b: int) -> int = a + b;\nmain() -> int = f(a: 1, 2);\n",
            E_POSITIONAL_AFTER_NAMED,
        ),
        (
            "dup_arg",
            "f(a: int, b: int) -> int = a + b;\nmain() -> int = f(1, a: 2);\n",
            E_DUPLICATE_ARG,
        ),
        (
            "unknown_arg",
            "f(a: int, b: int) -> int = a + b;\nmain() -> int = f(z: 1, b: 2);\n",
            E_UNKNOWN_ARG,
        ),
        (
            "half_named_arrow",
            "f(cb: (a: int, int) -> int) -> int = cb(1, 2);\n",
            E_HALF_NAMED_ARROW,
        ),
        (
            "ambiguous_overload",
            "pick(a: int) -> int = a;\npick(b: int) -> int = b;\nmain() -> int = pick(1);\n",
            E_AMBIGUOUS_OVERLOAD,
        ),
        (
            "param_name_overlap",
            "sub(a: int, b: int) -> int = a - b;\ng: (b: int, a: int) -> int = sub;\n",
            E_PARAM_NAME_OVERLAP_MISMATCH,
        ),
        (
            "struct_exemption",
            "struct Pt { x: int, y: int }\nmain() -> int = Pt(1, 2).x;\n",
            E_POSITIONAL_CTOR,
        ),
    ];
    for &(tag, src, expected_code) in cases {
        let unit = compile_source_with_mode(
            &format!("{tag}.zed"),
            src,
            CompileConfig::default(),
            SyntaxMode::Legacy,
        )?;
        assert!(
            unit.has_errors()
                && unit
                    .diagnostics
                    .as_slice()
                    .iter()
                    .any(|d| d.code.as_str() == expected_code),
            "[{tag}] expected `{expected_code}`, got:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
    }
    Ok(())
}
