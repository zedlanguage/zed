#![forbid(unsafe_code)]
//! Self-hosted pure-Zed default-local / dot-exposed compiler mirror verification suite:
//! 1. File hygiene (`<= 500` LOC, `<= 110` cols, `PortCaps = []`, AST-verified idempotent
//!    formatting), 0-warning workspace compile, standalone `CheckConfig::UNIFORM_BLOCKS`,
//!    and `TraceOrderCert` `Grade::Proved` across all new `.zed` modules.
//! 2. Byte-for-byte Rust-vs-Zed canonical formatter & syntax parity (`zed-syntax`
//!    `SyntaxMode::DotAssign` vs pure-Zed `dot_assign/format.zed`, plus `bootstrap_full`
//!    `format.zed` & `dot_assign.zed` `pl: pl -> pl:` argument punning).
//! 3. Full positive/negative diagnostics matrix (`design/03-05 §5.5`), including hard
//!    fail-closed `E_DOT_EXPOSED_UNBOUND_BLOCK`, nested `if..else` trichotomy & Form 3
//!    union typing, universal loop carry-forward, `E_DUPLICATE_NEXT_STATE_ASSIGN`,
//!    `W_REDUNDANT_SELF_NEXT_ASSIGN`, and `W_UNUSED_VALUE` (`--deny-warnings`).
//! 4. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped
//!    AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`).

#[path = "r9_dot_assign_selfhost/helpers.rs"]
mod helpers;

use helpers::{
    BOOTSTRAP_FMT_FILE, COMPILER_DA_FILES, STANDALONE_DA_FILE, TestRes, alloc_byte_vec,
    assert_4way_and_elf, call_jit_ints, call_jit_string, compile_checked_unit, compile_unit_jit,
    detect_external_mode, dot_assign_pkg, link_dot_assign_src, read_rel, repo_root, strip_main,
    verify_exec_trace_order_proved, verify_zed_file_hygiene,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::JitModule;
use zed_driver::{CompiledUnit, DiagFormat, compile_workspace_file};
use zed_intern::Interner;
use zed_resolve::parse_manifest;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, format_source_canonical_with_mode};

// Diagnostic codes matching `zed/compiler/dot_assign/model.zed`.
const D_RETIRED_LOCAL: i64 = 1;
const D_TOP_DOT: i64 = 2;
const D_UNBOUND_BLOCK: i64 = 3;
const D_DOT_WILD: i64 = 4;
const D_REDUNDANT_DOT: i64 = 5;
const D_EMPTY_DOT: i64 = 6;
const D_LEAD_DOT_EXPR: i64 = 7;
const D_DOT_STATE_UPD: i64 = 8;
const D_BARE_WITH_EXP: i64 = 9;
const D_BRANCH_EXP_MISMATCH: i64 = 10;
const D_DUP_NEXT_ASSIGN: i64 = 11;
const D_MIXED_IF: i64 = 12;
const D_IF_MISSING_ELSE: i64 = 13;
const D_UNUSED_VALUE: i64 = 14;
const D_REDUNDANT_SELF_NEXT: i64 = 15;
const D_DUP_DEF: i64 = 16;
const D_BRANCH_SHAPE_MISMATCH: i64 = 17;
const D_EMPTY_BLOCK_VALUE: i64 = 19;
const D_DEAD_EFFECTLESS: i64 = 20;

struct SelfhostJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl SelfhostJit {
    fn compile() -> Result<Self, Box<dyn std::error::Error>> {
        let linked = link_dot_assign_src()?;
        let driver = format!(
            "{linked}\n\n\
             probe_check(src: [int], deny: int) -> [int] = {{\n\
                 r = da_compile_and_check(src, deny != 0);\n\
                 out: [int] = [\n\
                     r.error_count, r.warn_count, r.root_shape, r.root_ty_mask, r.exposed_count,\n\
                 ];\n\
                 loop i {{\n\
                     initial .o = out;\n\
                     while i < r.diags.len;\n\
                     o' = o.push(r.diags[i] else #outOfBounds -> -1);\n\
                 }}.o\n\
             }};\n\
             probe_fmt_out(src: [int]) -> [int] = da_format_source(src).out;\n\
             probe_fmt_meta(src: [int]) -> [int] = {{\n\
                 r1 = da_format_source(src);\n\
                 r2 = da_format_source(r1.out);\n\
                 [r1.status, r1.changed, r2.status, r2.changed]\n\
             }};\n\
             main() -> int = da_self_check();\n"
        );
        let unit = compile_checked_unit("da_selfhost_driver", &driver)?;
        let jit = compile_unit_jit(&unit)?;
        Ok(Self { unit, jit })
    }

    fn check(
        &self,
        src: &str,
        deny_warnings: bool,
    ) -> Result<(Vec<i64>, Vec<i64>), Box<dyn std::error::Error>> {
        let mut ctx = RtContext::default();
        let w = alloc_byte_vec(&mut ctx, src)?;
        let d = OwnedWord::int(i64::from(deny_warnings));
        let raw = call_jit_ints(&self.unit, &self.jit, &mut ctx, "probe_check", &[&w, &d])?;
        ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
        assert_eq!(ctx.heap.live_objects(), 0, "leaked RtHeap in probe_check");
        Ok((raw[..5].to_vec(), raw[5..].to_vec()))
    }

    fn fmt(&self, src: &str) -> Result<(String, Vec<i64>), Box<dyn std::error::Error>> {
        let mut ctx = RtContext::default();
        let w = alloc_byte_vec(&mut ctx, src)?;
        let out = call_jit_string(&self.unit, &self.jit, &mut ctx, "probe_fmt_out", &[&w])?;
        let meta = call_jit_ints(&self.unit, &self.jit, &mut ctx, "probe_fmt_meta", &[&w])?;
        ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
        assert_eq!(ctx.heap.live_objects(), 0, "leaked RtHeap in probe_fmt");
        Ok((out, meta))
    }
}

#[test]
fn selfhost_dot_assign_hygiene_manifest_uniform_check_and_trace_order() -> TestRes {
    for rel in COMPILER_DA_FILES {
        verify_zed_file_hygiene(rel, true)?;
    }
    verify_zed_file_hygiene(STANDALONE_DA_FILE, true)?;
    verify_zed_file_hygiene(BOOTSTRAP_FMT_FILE, false)?;

    let manifest = parse_manifest(FileId(0), &read_rel("zed/compiler/zed.manifest")?)
        .map_err(|e| format!("manifest parse error: {e:?}"))?;
    assert!(
        manifest.grants.is_empty(),
        "zed.manifest must hold PortCaps = []"
    );

    for rel in COMPILER_DA_FILES {
        let cw = compile_workspace_file(&repo_root().join(rel), dot_assign_pkg())?;
        assert!(
            !cw.has_errors() && cw.diagnostics.warning_count() == 0,
            "{rel} workspace errors/warnings:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
    }

    for (rel, check_call) in [
        (STANDALONE_DA_FILE, "bs_da_self_check()"),
        (BOOTSTRAP_FMT_FILE, "0"),
    ] {
        let src = read_rel(rel)?;
        let mode = detect_external_mode(&src);
        let mut interner = Interner::new();
        let (pc, rc, tc) = check_module_source_with_config(
            FileId(0),
            &src,
            &mut interner,
            CheckConfig {
                dot_assign: mode == SyntaxMode::DotAssign,
                ..CheckConfig::UNIFORM_BLOCKS
            },
        );
        assert!(
            pc.errors.is_empty() && rc.errors.is_empty() && tc.diags.is_empty(),
            "{rel} check failed: {:?} {:?} {:?}",
            pc.errors,
            rc.errors,
            tc.diags
        );
        if check_call != "0" {
            let probe = format!("{}\n\nmain() -> int = {check_call};\n", strip_main(&src));
            verify_exec_trace_order_proved(rel, &probe)?;
        }
    }

    let linked = format!(
        "{}\n\nmain() -> int = da_iter_self_check();\n",
        link_dot_assign_src()?
    );
    verify_exec_trace_order_proved("dot_assign_ws_iter", &linked)
}

#[test]
fn rust_vs_zed_syntax_and_canonical_formatter_byte_parity() -> TestRes {
    let sh = SelfhostJit::compile()?;
    let cases = [
        "local priv_fn(x: int) -> int = x + 1;\n",
        "(TOP_A, TOP_B) = (1, 2);\n",
        "{ rx, ry: rz } = { rx: 1, ry: 2 };\n",
        "top_ack = port <- 1;\n",
        "f(c: bool) -> int = if c then 1 else 2;\n",
        "f(a: bool, b: bool) -> int = if a then 1 else if b then 2 else 3;\n",
        "f(c: bool) -> int = (if c then 1 else 2) + 3;\n",
        "f(c: bool, d: bool) -> bool = (if c then true else false) || d;\n",
        "f(c: bool) -> int = if c then f() else g() else #err -> 0;\n",
        "f(c: bool) -> int = if c { 1 } else { 2 };\n",
        "f(a: int, b: int) -> int = EgStep(a: a, b: b, c: 0);\n",
        "f(o: Obj, x: int) -> int = o.then(x);\n",
        "f(p: (int, int), r: { a: int, b: int }) {\n  x = 1;\n  .y: int = x + 2;\n  .a, b = p;\n  (.c1, c2) = p;\n  .(w1, _) = p;\n  { .a, b: rb } = r;\n  .{ a: ra, b: _ } = r;\n  .ack = port <- x;\n}\n",
    ];
    for (idx, src) in cases.iter().enumerate() {
        let rust_fmt =
            format_source_canonical_with_mode(FileId(idx as u32), src, SyntaxMode::DotAssign)?;
        let (zed_fmt, meta) = sh.fmt(src)?;
        assert_eq!(meta[0], 0, "Zed format failed for `{src}`");
        assert_eq!(meta[2], 0, "Zed re-format failed for `{src}`");
        assert_eq!(meta[3], 0, "Zed format not idempotent for `{src}`");
        assert_eq!(
            zed_fmt, rust_fmt.formatted,
            "Rust-vs-Zed canonical formatter mismatch for `{src}`"
        );
    }

    // Verify `zed/bootstrap_full/compiler/format.zed` punning `pl: pl -> pl:` + idempotence.
    let bf_raw = read_rel(BOOTSTRAP_FMT_FILE)?;
    let lp = if detect_external_mode(&bf_raw) == SyntaxMode::DotAssign {
        ""
    } else {
        "local "
    };
    let bf_src = format!(
        "{}\n\n\
         probe_bf_out(src: Vec(int)) -> Vec(int) = fmt_format_canonical(src).out;\n\
         probe_bf_meta(src: Vec(int)) -> Vec(int) = {{\n\
             {lp}r1 = fmt_format_canonical(src);\n\
             {lp}r2 = fmt_format_canonical(r1.out);\n\
             [r1.status, r1.changed, r2.status, r2.changed]\n\
         }};\n\
         main() -> int = 0;\n",
        strip_main(&bf_raw)
    );
    let bf_unit = compile_checked_unit("bootstrap_fmt_pun", &bf_src)?;
    let bf_jit = compile_unit_jit(&bf_unit)?;
    let mut ctx = RtContext::default();
    let w = alloc_byte_vec(&mut ctx, "f(a: int, b: int) -> int = g(a: a, b: 1);")?;
    let bf_out = call_jit_string(&bf_unit, &bf_jit, &mut ctx, "probe_bf_out", &[&w])?;
    let bf_meta = call_jit_ints(&bf_unit, &bf_jit, &mut ctx, "probe_bf_meta", &[&w])?;
    ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(bf_out, "f(a: int, b: int) -> int = g(a:, b: 1);\n");
    assert_eq!(bf_meta, vec![0, 1, 0, 0]);
    Ok(())
}

const SYNTAX_AND_BLOCK_NEG_CASES: &[(&str, i64)] = &[
    ("f() { local x = 1; x }", D_RETIRED_LOCAL),
    ("f() { @checked local x = 1; x }", D_RETIRED_LOCAL),
    (".CONST = 1;", D_TOP_DOT),
    (".f(x: int) = x;", D_TOP_DOT),
    ("(.a, b) = pair();", D_TOP_DOT),
    ("(a, ._) = pair();", D_TOP_DOT),
    ("{ .a, b } = rec();", D_TOP_DOT),
    ("{ a: .x } = rec();", D_TOP_DOT),
    ("a, .b = pair();", D_TOP_DOT),
    ("f() { ._ = 1; }", D_DOT_WILD),
    ("f(p) { .(.a, b) = p; }", D_REDUNDANT_DOT),
    ("f(r) { .{ .a, b } = r; }", D_REDUNDANT_DOT),
    ("f(p) { .(_, _) = p; }", D_EMPTY_DOT),
    ("f(r) { .{ a: _, b: _ } = r; }", D_EMPTY_DOT),
    ("f() { x = 1; y = .x + 1; y }", D_LEAD_DOT_EXPR),
    (
        "f(c: bool) { loop i { initial x = 0; while i < 4; if c { .x' = x + 1; }; } }",
        D_DOT_STATE_UPD,
    ),
    ("f(c: bool) { if c then 1; }", D_IF_MISSING_ELSE),
    ("f(c: bool) = if c then 1 else { x = 1; x };", D_MIXED_IF),
    ("f(c: bool) = if c { 1 } else 2;", D_MIXED_IF),
    (
        "f(a: bool, b: bool) = if a then 1 else if b { 2 } else { 3 };",
        D_MIXED_IF,
    ),
    (
        "f(a: bool, b: bool) = if a { 1 } else if b then 2 else 3;",
        D_MIXED_IF,
    ),
    // Hard fail-closed `E_DOT_EXPOSED_UNBOUND_BLOCK` across all non-bindable contexts.
    ("f() { { .x = 1; }; }", D_UNBOUND_BLOCK),
    (
        "f(c: bool) { if c { .x = 1; } else { .x = 2; }; }",
        D_UNBOUND_BLOCK,
    ),
    (
        "f(k: int) { match k { 0 -> { .x = 1; }, _ -> { .x = 2; } }; }",
        D_UNBOUND_BLOCK,
    ),
    ("f() { for i in 0..<4 { .x = i; }; }", D_UNBOUND_BLOCK),
    (
        "f() { loop i { initial .x = 0; while i < 4; x' = x + 1; }; }",
        D_UNBOUND_BLOCK,
    ),
    ("f() { r = { .x = 1; return 0; }; r }", D_UNBOUND_BLOCK),
    (
        "f() { loop i { initial a = 0; while i < 4; if i == 2 { .x = 1; break; }; a' = a + 1; }; }",
        D_UNBOUND_BLOCK,
    ),
    ("f() { .x = 1; x }", D_BARE_WITH_EXP),
    (
        "f(c: bool) { .a = 1; if c { .b = 2; } else { .b = 3; } }",
        D_BARE_WITH_EXP,
    ),
    ("f() { .x = 1; x = 2; }", D_DUP_DEF),
    ("f() { r = { x = 1; }; r }", D_EMPTY_BLOCK_VALUE),
    ("f() { { x = 1; }; }", D_DEAD_EFFECTLESS),
];

#[test]
fn selfhost_syntax_and_four_form_unbound_block_matrix() -> TestRes {
    let sh = SelfhostJit::compile()?;
    for &(src, want) in SYNTAX_AND_BLOCK_NEG_CASES {
        let (hdr, diags) = sh.check(src, false)?;
        assert!(
            hdr[0] >= 1 && diags.contains(&want),
            "expected {want} for `{src}`, got {hdr:?} {diags:?}"
        );
    }
    for bad in [
        "f() { (x) = 1; }",
        "f() { (.x) = 1; }",
        "f() { .(x) = 1; }",
        "f() { () = 1; }",
    ] {
        let (hdr, _) = sh.check(bad, false)?;
        assert!(hdr[0] >= 1, "expected syntax error for `{bad}`");
    }
    Ok(())
}

#[test]
fn selfhost_if_trichotomy_and_single_write_matrix() -> TestRes {
    let sh = SelfhostJit::compile()?;
    let f2_lift = "f(c1: bool, c2: bool) { r = if c1 { s = 2; if c2 { .a = s; .b = 1; } else { .a = 3; .b = 4; } } else { .a = 5; .b = 6; }; r }";
    let (h2, d2) = sh.check(f2_lift, true)?;
    assert_eq!((h2[0], h2[1]), (0, 0), "Form 2 lift failed: {d2:?}");

    let f3_union = "f(c1: bool, c2: bool, c3: bool) { r = loop i { initial acc = 0; while i < 3; out = if c1 { if c2 { acc' = acc + 1; \"hi\" } else { false } } else if c3 { return 0; } else { 42 }; out }; r }";
    let (h3, d3) = sh.check(f3_union, true)?;
    assert_eq!((h3[0], h3[1]), (0, 0), "Form 3 union failed: {d3:?}");
    assert_eq!(
        h3[3], 7,
        "expected union int|bool|str (mask 7), got {}",
        h3[3]
    );

    let wrap_f2 = "f(c1: bool, c2: bool) { r = if c1 { (@checked if c2 { .a = 1; } else { .a = 2; }) } else { .a = 3; }; r }";
    let (hw, dw) = sh.check(wrap_f2, true)?;
    assert_eq!((hw[0], hw[1]), (0, 0), "Group/Annot unwrap failed: {dw:?}");

    for &(src, want) in &[
        ("f(c: bool) { if c { 42 }; }", D_BRANCH_SHAPE_MISMATCH),
        (
            "f(c: bool) { r = if c { .x = 1; }; r }",
            D_BRANCH_EXP_MISMATCH,
        ),
        (
            "f(c1: bool, c2: bool) { r = if c1 { if c2 { .a = 1; .b = 2; } else { .a = 3; .c = 4; } } else { .a = 5; .b = 6; }; r }",
            D_BRANCH_EXP_MISMATCH,
        ),
        (
            "f(c: bool) { r = if c { .a = 1; } else { 0 }; r }",
            D_BRANCH_SHAPE_MISMATCH,
        ),
    ] {
        let (_, ds) = sh.check(src, false)?;
        assert!(
            ds.contains(&want),
            "expected {want} for `{src}`, got {ds:?}"
        );
    }

    for ok_src in [
        "f(c: bool) { r = loop i { initial .x = 0; while i < 3; if c { x' = x + 1; }; }; r }",
        "f(k: int) { r = loop i { initial .a = 0; initial .b = 0; while i < 3; match k { 0 -> { a' = a + 1; }, _ -> { b' = b + 1; } }; }; r }",
        "f(c: bool) { r = loop i { initial .x = 0; while i < 3; if false { x' = 1; }; x' = x + 1; }; r }",
        "f(c: bool) { r = loop i { initial .x = 0; while i < 3; if c { x' = 1; break; }; x' = x + 1; }; r }",
        "f(c: bool) { r = loop i { initial .x = 0; while i < 3; if c { x = 9; x' = x; }; }; r }",
    ] {
        let (h, ds) = sh.check(ok_src, true)?;
        assert_eq!(
            (h[0], h[1]),
            (0, 0),
            "expected clean loop for `{ok_src}`, got {ds:?}"
        );
    }
    for bad_sw in [
        "f() { r = loop i { initial .x = 0; while i < 3; x' = 1; x' = 2; }; r }",
        "f(c: bool) { r = loop i { initial .x = 0; while i < 3; if c { x' = 1; }; x' = 2; }; r }",
        "f(c: bool) { r = loop i { initial .x = 0; while i < 3; v = if c { x' = 1; 1 } else { 0 }; x' = v; }; r }",
        "f() { r = loop i { initial .x = 0; while i < 3; x' = { x' = 1; 2 }; }; r }",
        "f() { r = loop i { initial .x = 0; while i < 3; x', x' = (1, 2); }; r }",
        "f() { r = loop i { initial .x = 0; while i < 3; loop j { while j < 2; x' = x + 1; }; }; r }",
        "f() { r = loop i { initial .g = 0; while i < 3; for j in 0..<2 { g[j]*.relax(); }; g' = 0; }; r }",
    ] {
        let (_, ds) = sh.check(bad_sw, false)?;
        assert!(
            ds.contains(&D_DUP_NEXT_ASSIGN),
            "expected dup next assign for `{bad_sw}`, got {ds:?}"
        );
    }
    Ok(())
}

#[test]
fn selfhost_redundant_self_assign_and_unused_value_matrix() -> TestRes {
    let sh = SelfhostJit::compile()?;
    for self_src in [
        "f() { r = loop i { initial .x = 0; while i < 3; x' = x; }; r }",
        "f() { r = loop i { initial .x = 0; while i < 3; x' = (x); }; r }",
    ] {
        let (h_warn, ds) = sh.check(self_src, false)?;
        let (h_deny, _) = sh.check(self_src, true)?;
        assert!(ds.contains(&D_REDUNDANT_SELF_NEXT) && h_warn[0] == 0 && h_deny[0] >= 1);
    }

    for ok_uv in [
        "f(c: bool) { x = 1; if c { x } else { 0 } }",
        "f() { _ = 1; _tmp = 2; m <- 3; }",
    ] {
        let (h, ds) = sh.check(ok_uv, true)?;
        assert_eq!(
            (h[0], h[1]),
            (0, 0),
            "unexpected warning for `{ok_uv}`: {ds:?}"
        );
    }
    for warn_uv in [
        "f() { x = 1; 0 }",
        "f(p) { a, b = p; a }",
        "f() { loop i { initial acc = 0; while i < 2; m <- i; }; }",
        "f(x: int) { compute(x); 0 }",
        "f() { x = 1; if false { x } else { 0 } }",
    ] {
        let (h_w, ds) = sh.check(warn_uv, false)?;
        let (h_d, _) = sh.check(warn_uv, true)?;
        assert!(
            ds.contains(&D_UNUSED_VALUE) && h_w[1] >= 1 && h_d[0] >= 1,
            "expected W_UNUSED_VALUE for `{warn_uv}`, got {h_w:?} {ds:?}"
        );
    }
    Ok(())
}

#[test]
fn selfhost_four_way_differential_parity_and_under_1mb_stripped_elf() -> TestRes {
    let linked = link_dot_assign_src()?;
    let ws_iter_src = format!("{linked}\n\nmain() -> int = da_iter_self_check();\n");
    assert_4way_and_elf("dot_assign_ws_iter_4way", &ws_iter_src, "int:1")?;

    let bs_src = read_rel(STANDALONE_DA_FILE)?;
    assert_4way_and_elf("dot_assign_bs_self_check", &bs_src, "int:1")?;

    let bf_raw = read_rel(BOOTSTRAP_FMT_FILE)?;
    let lp = if detect_external_mode(&bf_raw) == SyntaxMode::DotAssign {
        ""
    } else {
        "local "
    };
    let bf_pun_src = format!(
        "{}\n\nmain() -> int = {{\n  \
           {lp}s = [102, 40, 97, 58, 32, 105, 110, 116, 41, 32, 45, 62, 32, 105, 110, 116, \
                      32, 61, 32, 103, 40, 97, 58, 32, 97, 41, 59];\n  \
           {lp}r1 = fmt_format_canonical(s);\n  \
           {lp}r2 = fmt_format_canonical(r1.out);\n  \
           if r1.status == 0 && r1.changed == 1 && r2.status == 0 && r2.changed == 0 {{ 1 }} \
           else {{ 0 }}\n\
         }};\n",
        strip_main(&bf_raw)
    );
    assert_4way_and_elf("dot_assign_bs_fmt_pun_4way", &bf_pun_src, "int:1")?;

    // Full 10-module end-to-end `da_self_check()` verified on both Pre-PE and Post-PE JIT
    // with zero RC heap leaks (`live_objects() == 0`).
    let ws_full_src = format!("{linked}\n\nmain() -> int = da_self_check();\n");
    let full_unit = compile_checked_unit("dot_assign_ws_full", &ws_full_src)?;
    for use_residual in [false, true] {
        let cfg = zed_driver::RunConfig {
            use_residual,
            ..zed_driver::RunConfig::default()
        };
        let out = zed_driver::run_jit(&full_unit, &cfg, None)?;
        assert_eq!(
            out.canonical, "int:1",
            "da_self_check mismatch (use_residual={use_residual})"
        );
        assert_eq!(out.live_objects, 0, "da_self_check leaked RtHeap");
    }
    Ok(())
}

const ROUND2_DIAG_REGRESSIONS: &[(&str, i64, usize)] = &[
    (
        "f() { r = loop i { initial .x = 0; while i < 3; loop j { initial .y = 0; while j < 2; y' = 1; y' = 2; }; x' = 1; }; r }",
        D_DUP_NEXT_ASSIGN,
        1,
    ),
    (
        "f() { r = loop i { initial .x = 0; while i < 2; loop j { initial .y = 0; while j < 2; loop k { initial .z = 0; while k < 2; z' = z; }; y' = 1; }; x' = 1; }; r }",
        D_REDUNDANT_SELF_NEXT,
        1,
    ),
    (
        "f() { r = loop i { initial .x = 0; while i < 2; loop j { initial .y = 0; while j < 2; loop k { initial .z = 0; while k < 2; x' = 1; }; y' = 1; }; }; r }",
        D_DUP_NEXT_ASSIGN,
        1,
    ),
    (
        "f() { r = loop i { initial .x = 0; while i < 3; for j in 0..<2 { x' = x + 1; }; }; r }",
        D_DUP_NEXT_ASSIGN,
        1,
    ),
    (
        "f() { r = loop i { initial .s = 0; while i < 3; for j in 0..<2 { s' <- j; }; }; r }",
        D_DUP_NEXT_ASSIGN,
        1,
    ),
    (
        "f() { r = loop i { initial .v = 0; while i < 3; for j in 0..<2 { v*.push(1); }; }; r }",
        D_DUP_NEXT_ASSIGN,
        1,
    ),
    (
        "f() { r = loop i { initial .x = 0; initial .v = 0; while i < 3; v*.push({ x' = 1; 1 }); x' = 2; }; r }",
        D_DUP_NEXT_ASSIGN,
        1,
    ),
    ("f(r) { { .a' } = r; }", D_DOT_STATE_UPD, 1),
    ("f(r) { { ._ } = r; }", D_DOT_WILD, 1),
    ("f() { @log(\"x\") local x = 1; x }", D_RETIRED_LOCAL, 1),
    ("f() { @a @b local x = 1; x }", D_RETIRED_LOCAL, 1),
];

#[test]
fn selfhost_round2_nested_loop_for_mut_and_syntax_regressions() -> TestRes {
    let sh = SelfhostJit::compile()?;
    for &(src, want, exact_cnt) in ROUND2_DIAG_REGRESSIONS {
        let (_, ds) = sh.check(src, false)?;
        let actual = ds.iter().filter(|&&c| c == want).count();
        assert_eq!(
            actual, exact_cnt,
            "expected {exact_cnt}x diag {want} for `{src}`, got {ds:?}"
        );
    }
    let (h_bad_rec, _) = sh.check("f(r) { { .a: x } = r; x }", false)?;
    assert!(h_bad_rec[0] >= 1, "expected syntax error on `{{ .a: x }}`");

    for clean in [
        "f(v) { item = 1; v*.push(item:); }",
        "f() { m = make_port(); m <- 3; }",
        "f() { r = loop i { initial .g = 0; while i < 3; for j in 0..<2 { g[j]*.relax(); }; }; r }",
        "f() { r = loop i { initial .j = 0; while i < 3; for j in 0..<2 { j' = 1; }; }; r }",
    ] {
        let (h, ds) = sh.check(clean, true)?;
        assert_eq!((h[0], h[1]), (0, 0), "expected clean `{clean}`, got {ds:?}");
    }
    Ok(())
}

#[test]
fn selfhost_round2_bootstrap_mirror_regressions() -> TestRes {
    let bs_raw = read_rel(STANDALONE_DA_FILE)?;
    let (lp, dot) = if detect_external_mode(&bs_raw) == SyntaxMode::DotAssign {
        ("", ".")
    } else {
        ("local ", "")
    };
    let bs_drv = format!(
        "{}\n\n\
         probe_bs_verify(src: [int]) -> [int] = {{\n  \
           {lp}s = bs_da_verify_source(src, false);\n  \
           loop i {{ initial {dot}o = [s.error_count, s.warn_count]; while i < s.diags.len; \
                     o' = o.push(s.diags[i] else #outOfBounds -> 0); }}.o\n\
         }};\n\
         probe_bs_pun(src: [int]) -> [int] = bs_da_pun_named_args(src).out;\n\
         main() -> int = 0;\n",
        strip_main(&bs_raw)
    );
    let unit = compile_checked_unit("bs_da_regress", &bs_drv)?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::default();
    for clean in [
        "f() { loop i { initial x = 0; initial y = 0; x' = x + 1; y' = y + 1; } }",
        "f() { loop { initial x = 0; x' = 1; }; loop { initial x = 0; x' = 2; }; }",
    ] {
        let w = alloc_byte_vec(&mut ctx, clean)?;
        let out = call_jit_ints(&unit, &jit, &mut ctx, "probe_bs_verify", &[&w])?;
        ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
        assert_eq!(
            (out[0], out[1]),
            (0, 0),
            "expected 0 errs for `{clean}`: {out:?}"
        );
    }
    for &(bad, want) in &[
        (
            "f() { loop { initial x = 0; x' = 1; x' = 2; } }",
            D_DUP_NEXT_ASSIGN,
        ),
        ("f(c: bool) { if c then a + b; }", D_IF_MISSING_ELSE),
        ("f() { { .x = 1; }; }", D_UNBOUND_BLOCK),
    ] {
        let w = alloc_byte_vec(&mut ctx, bad)?;
        let out = call_jit_ints(&unit, &jit, &mut ctx, "probe_bs_verify", &[&w])?;
        ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
        assert!(
            out[0] >= 1 && out[2..].contains(&want),
            "expected {want} for `{bad}`: {out:?}"
        );
    }
    for &(inp, exp) in &[
        ("{ a: a, b: 1 }", "{ a: a, b: 1 }"),
        (
            "f(int: int) -> int = g(a: a, b: 1);",
            "f(int: int) -> int = g(a:, b: 1);",
        ),
    ] {
        let w = alloc_byte_vec(&mut ctx, inp)?;
        let got = call_jit_string(&unit, &jit, &mut ctx, "probe_bs_pun", &[&w])?;
        ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
        assert_eq!(got, exp, "bootstrap pun mismatch for `{inp}`");
    }
    assert_eq!(ctx.heap.live_objects(), 0, "bs_da_regress leaked RtHeap");
    Ok(())
}
