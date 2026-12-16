//! End-to-end 3-way differential and security regressions for BUG-01
//! (`struct ... grammar` `serializeText` choice selection) and BUG-02
//! (`@cryptosafe` inline signed 64-bit `i64` width verification).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_check::effects::E_CRYPTOSAFE_UNBOUNDED_INT;
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, compile_source_with_mode};
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, Value, eval_with_ports_and_interner};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;

const BUG01_E2E_SRC: &str = r#"
struct ChoiceGram grammar {
    tok: ("x" | "y")
}

struct NestedGram grammar {
    tok: ("a" | ("b" | "c"))
}

roundtrip_xy(inp: Utf8String) -> int {
    out = match ChoiceGram.parseText(inp) {
        #syntaxError(_) -> "",
        v -> ChoiceGram.serializeText(v),
    };
    if out == inp { 1 } else { 0 }
}

roundtrip_nested(inp: Utf8String) -> int {
    out = match NestedGram.parseText(inp) {
        #syntaxError(_) -> "",
        v -> NestedGram.serializeText(v),
    };
    if out == inp { 1 } else { 0 }
}

main() -> int =
    roundtrip_xy("x") * 10000
    + roundtrip_xy("y") * 1000
    + roundtrip_nested("a") * 100
    + roundtrip_nested("b") * 10
    + roundtrip_nested("c");
"#;

const BUG02_SAFE_SRC: &str = r#"
@cryptosafe
safe_shift(s: int[0..=62] with taint(#secret)) -> int = shl(1, s);

@cryptosafe
safe_select(
    flag: int with taint(#secret),
    a: int[-9223372036854775808..=9223372036854775807] with taint(#secret),
    b: int[-9223372036854775808..=9223372036854775807] with taint(#secret),
) -> int {
    mask = 0 - bitAnd(flag, 1);
    bitXor(b, bitAnd(bitXor(a, b), mask))
}

main() -> int {
    s0: int[0..=62] with taint(#secret) = 0;
    s10: int[0..=62] with taint(#secret) = 10;
    s62: int[0..=62] with taint(#secret) = 62;
    a: int[-9223372036854775808..=9223372036854775807] with taint(#secret) = 42;
    b: int[-9223372036854775808..=9223372036854775807] with taint(#secret) = -7;
    f: int with taint(#secret) = 1;
    v0 = safe_shift(s0);
    v10 = safe_shift(s10);
    v62 = shr(safe_shift(s62), 62);
    sel = safe_select(f, a, b);
    v0 + v10 + v62 + sel
}
"#;

fn run_3way_i64(name: &str, src: &str, expected: i64) -> TestRes {
    // 1. Reference interpreter (`zed-kernel`).
    let mut unit_off = compile_source_with_mode(
        name,
        src,
        CompileConfig {
            middle_end: MiddleEndLevel::Off,
            ..CompileConfig::default()
        },
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit_off.has_errors(),
        "{name} errors:\n{}",
        unit_off.render_diagnostics(DiagFormat::Plain)
    );
    let atoms = BuiltinAtoms::from_interner(&mut unit_off.interner);
    let elab_k = unit_off.elaborated().ok_or("missing elab")?;
    let entry = elab_k.kernel.entry.ok_or("missing kernel entry")?;
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
    let kval = eval_with_ports_and_interner(
        &elab_k.kernel.arena,
        entry,
        &mut env,
        &mut ports,
        atoms,
        EvalConfig::default(),
        &unit_off.interner,
    )
    .map_err(|e| format!("{name} kernel eval failed: {e:?}"))?;
    let k_int = match kval {
        Value::Int(ref n) => n.to_i64().ok_or("kernel result not i64")?,
        other => return Err(format!("{name} kernel returned non-int: {other:?}").into()),
    };
    assert_eq!(k_int, expected, "{name} kernel mismatch");

    // 2. Pre-PE JIT (`MiddleEndLevel::Off`) & 3. Post-PE JIT (`MiddleEndLevel::Release`).
    for (me, opt) in [
        (MiddleEndLevel::Off, OptLevel::Fast),
        (MiddleEndLevel::Release, OptLevel::Speed),
    ] {
        let unit = compile_source_with_mode(
            name,
            src,
            CompileConfig {
                middle_end: me,
                ..CompileConfig::default()
            },
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors(),
            "{name} ({me:?}) errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let elab = unit.elaborated().ok_or("missing elab")?;
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: opt,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let sym = unit.interner.get("main").ok_or("missing main")?;
        let out = jit.call_by_name_owned(sym, &mut ctx, &[])?;
        let got = out
            .as_raw_word()
            .as_int()
            .ok_or("JIT result not inline i64")?;
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0, "{name} JIT ({me:?}) heap leak");
        assert_eq!(got, expected, "{name} JIT ({me:?}) mismatch");
    }
    Ok(())
}

#[test]
fn bug01_grammar_choice_serialize_3way_parity_and_fail_closed() -> TestRes {
    run_3way_i64("bug01_choice_e2e.zed", BUG01_E2E_SRC, 11_111)
}

#[test]
fn bug02_cryptosafe_inline_i64_accepts_safe_and_rejects_bigint_shifts() -> TestRes {
    // 1. Safe boundary (`s: int[0..=62]`) + `safe_select`: passes check and 3-way parity (`1 + 1024 + 1 + 42 = 1068`).
    run_3way_i64("bug02_safe_e2e.zed", BUG02_SAFE_SRC, 1068)?;

    // 2. BUG-02 repro (`s: int[0..=100]`) and exact boundary (`s: int[0..=63]`): MUST fail closed.
    for (label, src) in [
        (
            "bug02_shift_100",
            "@cryptosafe\nf(s: int[0..=100] with taint(#secret)) -> int = shl(1, s);",
        ),
        (
            "bug02_shift_63",
            "@cryptosafe\nf(s: int[0..=63] with taint(#secret)) -> int = shl(1, s);",
        ),
    ] {
        let mut interner = Interner::new();
        let (_p, _r, typed) =
            check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
        assert!(
            typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_CRYPTOSAFE_UNBOUNDED_INT),
            "[{label}] expected {E_CRYPTOSAFE_UNBOUNDED_INT}, got {:?}",
            typed.diags.as_slice()
        );
    }
    Ok(())
}
