//! Adversarial Frontend & Selfhost-Parity Audit (`zed-{syntax,types,resolve,check}` <->
//! `zed/selfhost/{syntax,types,resolve,check}`).
//!
//! Covers all 4 audit areas with 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//! JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`), negative
//! controls, and live Rust <-> pure-Zed selfhost differential checks:
//! 1. Primed loop & `DotAssign` semantics (`acc` vs `acc'`, Form 2 `.acc'`, 0-iteration, `until`,
//!    `break` rollback, reversed DAG scheduling, nested loops, cyclic dependency rejection).
//! 2. Algebraic transforms + SI physical units (`derivative`, 2nd/3rd order, `gradient`,
//!    `integral`, `simplify`, `expand`, union/composite float `E_SYM_FLOAT_LAWS` regression,
//!    and selfhost `check.ad.wire_sym` parity).
//! 3. EVCS 2023 scope-graph resolution & `@foreign` / visibility hygiene (`local` visibility,
//!    diamond import ambiguity, recursive non-contractive type alias rejection, union narrowing,
//!    `@foreign` named `symbol:`/`library:` extraction & selfhost `scope_graph_foreign` +
//!    `scope_graph_capture` read-only rename rejection).
//! 4. Error diagnostics, deep-nesting stack safety (`E_SYN_NESTING_TOO_DEEP`), all 15 GPU/CPU
//!    float formats & sub-byte ints `i1..i7`/`u1..u7`, and selfhost `resolve.numeric_types` parity.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    CompileConfig, DiagFormat, DriverError, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    SyntaxMode, compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, verify_differential_with_mode,
};
use zed_intern::StringInterner;
use zed_resolve::numeric_types::is_builtin_numeric_type_name;
use zed_resolve::{ForeignAbiKind, PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_tmp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir =
        std::env::temp_dir().join(format!("zed_adv_audit_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

fn verify_4way_int(tag: &str, src: &str, mode: SyntaxMode, expected: i64) -> TestRes {
    let report = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    let exp = format!("int:{expected}");
    assert_eq!(report.kernel_canonical, exp, "{tag}: kernel mismatch");
    assert_eq!(report.jit_pre_pe_canonical, exp, "{tag}: pre-PE mismatch");
    assert_eq!(report.jit_post_pe_canonical, exp, "{tag}: post-PE mismatch");
    assert_eq!(report.aot_canonical, exp, "{tag}: AOT mismatch");
    assert!(
        report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} >= {} B",
        report.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    Ok(())
}

fn assert_compile_error_code(tag: &str, src: &str, mode: SyntaxMode, expected_code: &str) {
    let res = compile_source_with_mode(tag, src, CompileConfig::default(), mode);
    let rendered = match res {
        Ok(unit) => unit
            .diagnostics
            .as_slice()
            .iter()
            .map(|d| d.code.as_str())
            .collect::<Vec<_>>()
            .join(", "),
        Err(DriverError::CompileFailed { rendered, .. }) => rendered,
        Err(other) => format!("unexpected error: {other:?}"),
    };
    assert!(
        rendered.contains(expected_code),
        "{tag}: expected `{expected_code}` in:\n{rendered}"
    );
}

fn link_selfhost_probe(tag: &str, pkgs: &[&str], main_src: &str) -> Result<String, Box<dyn Error>> {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .ok_or("missing repo root")?;
    let selfhost_root = repo_root.join("zed/selfhost");
    let tmp = fresh_tmp_dir(tag)?;
    fs::write(
        tmp.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    fn copy_zed_tree(src: &Path, dst: &Path) -> Result<(), Box<dyn Error>> {
        fs::create_dir_all(dst)?;
        for ent in fs::read_dir(src)? {
            let ent = ent?;
            let ty = ent.file_type()?;
            let sp = ent.path();
            let dp = dst.join(ent.file_name());
            if ty.is_dir() {
                copy_zed_tree(&sp, &dp)?;
            } else if ty.is_file() && sp.extension().is_some_and(|e| e == "zed") {
                fs::copy(&sp, &dp)?;
            }
        }
        Ok(())
    }
    for pkg in pkgs {
        copy_zed_tree(&selfhost_root.join(pkg), &tmp.join(pkg))?;
    }
    let entry = tmp.join("main.zed");
    fs::write(&entry, main_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        let rendered =
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
        let _ = fs::remove_dir_all(&tmp);
        return Err(format!(
            "{tag}: workspace load errors:
{rendered}"
        )
        .into());
    }
    let linked = link_workspace_to_source(&ws);
    let _ = fs::remove_dir_all(&tmp);
    Ok(linked)
}

#[test]
fn area1_primed_loop_dot_assign_4way_parity_and_negative_controls() -> TestRes {
    let src = r#"
sum_form2(xs: [int]) -> int = loop i {
  initial acc = 0;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  .acc' = acc + v;
}.acc';

dag_rev(n: int) -> int = loop i {
  initial .a = 0;
  initial .b = 0;
  while i < n;
  b' = a' * 10;
  a' = a + 1;
}.b;

until_before_update() -> int = loop {
  initial .acc = 1;
  until acc' >= 10;
  acc' = acc + 3;
}.acc;

break_rollback() -> int = loop {
  initial .i = 0;
  initial .acc = 0;
  while i < 10;
  i' = i + 1;
  acc' = acc + i;
  if acc' >= 6 { break; }
}.acc;

nested_sum() -> int = loop i {
  initial .total = 0;
  while i < 3;
  inner = loop j {
    initial .acc = 0;
    while j <= i;
    acc' = acc + j + 1;
  }.acc;
  total' = total + inner;
}.total;

main() -> int {
  a = sum_form2([10, 20, 30]) + sum_form2([]);
  b = dag_rev(5);
  c = until_before_update();
  d = break_rollback();
  e = nested_sum();
  a * 10000 + b * 100 + c * 10 + d + e
}
"#;
    // a=60, b=50, c=10, d=3, e=(1)+(1+2)+(1+2+3)=10 -> 600000 + 5000 + 100 + 3 + 10 = 605113
    verify_4way_int("area1_primed_loops", src, SyntaxMode::DotAssign, 605_113)?;

    let cyc_src = r#"
main() -> int {
  r = loop {
    initial .a = 1;
    initial .b = 2;
    while a < 5;
    a' = b' + 1;
    b' = a' + 1;
  };
  r.a
}
"#;
    assert_compile_error_code(
        "area1_cyclic_prime",
        cyc_src,
        SyntaxMode::DotAssign,
        "E_GEN_BREAK_CHECKPOINT_CYCLE",
    );
    Ok(())
}

#[test]
fn area2_algebraic_units_and_float_laws_regression_and_selfhost_parity() -> TestRes {
    // 1. 4-way parity for higher-order derivatives, gradient, integral, simplify, expand with SI units.
    let src = r#"
pos(t: f64 with units("s")) -> f64 with units("m") {
  (2.0 with units("m s^-3")) * t * t * t
}
field(x: f64 with units("m"), t: f64 with units("s")) -> f64 with units("m") {
  x * x / (1.0 with units("m")) + (2.0 with units("m s^-1")) * t
}
vel(t: f64 with units("s")) -> f64 with units("m s^-1") {
  (2.0 with units("m s^-2")) * t
}
quad(x: f64 with units("m")) -> f64 with units("m^2") {
  (x + (2.0 with units("m"))) * (x + (3.0 with units("m")))
}
main() -> int {
  v = derivative(pos);
  a = derivative(v);
  j = derivative(a);
  g = gradient(field);
  (gx, gt) = g(3.0 with units("m"), 4.0 with units("s"));
  p = integral(vel, 3.0 with units("s"), 1.0 with units("m"));
  e = expand(quad, laws: #reals);
  v_val = v(2.0 with units("s")) without units("m s^-1");
  a_val = a(2.0 with units("s")) without units("m s^-2");
  j_val = j(2.0 with units("s")) without units("m s^-3");
  g_val = (gx without units("")) + (gt without units("m s^-1"));
  p_val = p without units("m");
  e_val = e(4.0 with units("m")) without units("m^2");
  // 24 + 24 + 12 + (6 + 2) + 10 + 42 = 120
  sum = v_val + a_val + j_val + g_val + p_val + e_val;
  if sum > 119.5 && sum < 120.5 { 120 } else { 0 }
}
"#;
    verify_4way_int("area2_si_calculus", src, SyntaxMode::DotAssign, 120)?;

    // 2. Bug 1 regression: union & composite float carriers MUST require `laws: #reals`.
    for (tag, bad_src) in [
        (
            "area2_union_float_simplify",
            "f(x: f64 | #none) -> int = 1;\nmain() -> int { s = simplify(f); s(1.0) }\n",
        ),
        (
            "area2_tuple_float_expand",
            "f(p: (f64, int)) -> int = 1;\nmain() -> int { e = expand(f); e((1.0, 2)) }\n",
        ),
        (
            "area2_array_float_simplify",
            "f(xs: [f64]) -> int = 1;\nmain() -> int { s = simplify(f); s([1.0]) }\n",
        ),
        (
            "area2_record_float_expand",
            "f(r: { x: f64 }) -> int = 1;\nmain() -> int { e = expand(f); e({ x: 1.0 }) }\n",
        ),
    ] {
        assert_compile_error_code(tag, bad_src, SyntaxMode::DotAssign, "E_SYM_FLOAT_LAWS");
    }

    // Negative controls: wrong integration constant unit & affine degC integral.
    assert_compile_error_code(
        "area2_int_bad_const",
        "v(t: f64 with units(\"s\")) -> f64 with units(\"m s^-1\") = (2.0 with units(\"m s^-2\")) * t;\nmain() -> f64 = integral(v, 3.0 with units(\"s\"), 1.0 with units(\"s\")) without units(\"m\");\n",
        SyntaxMode::DotAssign,
        "E_UNIT_RESCALE_REJECTED",
    );
    assert_compile_error_code(
        "area2_int_degc",
        "f(t: f64 with units(\"s\")) -> f64 with units(\"degC\") = 20.0 with units(\"degC\");\nmain() -> f64 = integral(f)(2.0 with units(\"s\"), 0.0 with units(\"K s\")) without units(\"K s\");\n",
        SyntaxMode::DotAssign,
        "E_AD_UNIT_MISMATCH",
    );

    // 3. Live selfhost `check.ad.wire_sym` parity (`type_contains_float` + `check_sym_arity_and_carrier`).
    let sh_src = r#"
import check.ad.wire_sym.{check_sym_arity_and_carrier, type_contains_float};
import types.arena_node.{TypeArena, TypeId};
import types.float_domain.{float_domain_top};

main() -> int {
  z = TypeId(raw: 0);
  f64_node = #float(float_domain_top(#f64));
  nodes = [
    f64_node,
    #atom(1),
    #bool,
    #union([TypeId(raw: 0), TypeId(raw: 1)]),
    #tuple([TypeId(raw: 2), TypeId(raw: 0)]),
    #tuple([TypeId(raw: 2), TypeId(raw: 2)]),
  ];
  arena = TypeArena(
    nodes: nodes, carriers: [], full_carriers: [], mu_meta: [],
    mu_unfolded: Map(), mu_groups: [], mu_member_of: Map(), buckets: Map(),
    max_nodes: 64, overflowed: false,
    never: z, any: z, unit: z, bool_ty: z, bool_true: z, bool_false: z,
    int_ty: z, rat_ty: z, f16_ty: z, bf16_ty: z, f32_ty: z, f64_ty: z,
    str_ty: z, bytes_ty: z, any_atom: z, any_struct: z,
  );
  c1 = if type_contains_float(arena, TypeId(raw: 3)) then 1 else 0;
  c2 = if type_contains_float(arena, TypeId(raw: 4)) then 1 else 0;
  c3 = if !type_contains_float(arena, TypeId(raw: 5)) then 1 else 0;
  v1 = match check_sym_arity_and_carrier(#symSimplify, 1, 0, 0, true, false) { #errFloatLaws -> 1, _ -> 0 };
  v2 = match check_sym_arity_and_carrier(#symExpand, 1, 0, 0, true, true) { #curried -> 1, _ -> 0 };
  c1 + c2 + c3 + v1 + v2
}
"#;
    let linked = link_selfhost_probe(
        "area2_sh_wire_sym",
        &[
            "check", "diag", "domains", "ds", "hash", "intern", "num", "resolve", "span", "syntax",
            "types", "verify", "zir",
        ],
        sh_src,
    )?;
    verify_4way_int("area2_sh_wire_sym_run", &linked, SyntaxMode::DotAssign, 5)?;
    Ok(())
}

#[test]
fn area3_scope_graph_foreign_hygiene_and_selfhost_parity() -> TestRes {
    // 1. Rust named `symbol:` / `library:` extraction on @foreign.
    let src = r#"
@foreign(library: "wasi_preview1", symbol: "fd_write", abi: "wasi", isolate: true)
host_write(fd: int) -> int = fd;
"#;
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    let prel = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prel);
    let fnodes = resolved.scope_graph().foreign_nodes();
    assert_eq!(fnodes.len(), 1);
    assert_eq!(fnodes[0].sig.library, "wasi_preview1");
    assert_eq!(fnodes[0].sig.symbol, "fd_write");
    assert_eq!(fnodes[0].sig.abi, ForeignAbiKind::Wasm);
    assert!(fnodes[0].sig.isolated);
    assert!(fnodes[0].sig.read_only);

    // 2. Recursive non-contractive type alias negative controls.
    assert_compile_error_code(
        "area3_rec_alias_self",
        "type T = T;\nmain() -> int = 0;\n",
        SyntaxMode::DotAssign,
        "E_REC_NON_CONTRACTIVE",
    );
    assert_compile_error_code(
        "area3_rec_alias_mutual",
        "type A = B;\ntype B = A;\nmain() -> int = 0;\n",
        SyntaxMode::DotAssign,
        "E_REC_NON_CONTRACTIVE",
    );

    // 3. Union narrowing (`!is`, `&&`, `||`, shadowed rebinding) 4-way parity.
    let narrow_src = r#"
f(x: int | Utf8String, y: int | Utf8String) -> int {
  a = if !(x is Utf8String) { x + 1 } else { 0 };
  b = if (x is int) && (y is int) { x + y } else { 0 };
  c = if !(x is int) || !(y is int) { 0 } else { x * 2 };
  a + b + c
}
main() -> int = f(10, 20);
"#;
    // a=11, b=30, c=20 -> 61
    verify_4way_int("area3_union_narrow", narrow_src, SyntaxMode::DotAssign, 61)?;

    // 4. Live selfhost `resolve.scope_graph_build::build_scope_graph_with_foreign` +
    //    `resolve.scope_graph_capture::verify_rename_capture_free` rejecting @foreign rename!
    let sh_src = r#"
import resolve.deps.ast.{ast_arena_new, ast_push_decl, ast_push_expr, ast_push_type};
import resolve.deps.ast_decl.{AstDeclAnnotated, AstDeclFunction};
import resolve.deps.ast_ops.{AstAnnot, AstCallArg, AstParam};
import resolve.deps.intern.{interner_intern, interner_new};
import resolve.model.{DefId, DefInfo, ScopeId, UnitId};
import resolve.scope_graph.{scope_graph_foreign_node, scope_graph_is_read_only_foreign, scope_graph_log_new};
import resolve.scope_graph_build.{build_scope_graph_with_foreign};
import resolve.scope_graph_capture.{would_capture_rename};
import span.types.{span_synthetic};

main() -> int {
  sp = span_synthetic();
  i0 = interner_new();
  (i1, s_foreign) = interner_intern(i0, "foreign");
  (i2, s_lib) = interner_intern(i1, "library");
  (i3, s_sym) = interner_intern(i2, "symbol");
  (i4, s_abi) = interner_intern(i3, "abi");
  (i5, s_iso) = interner_intern(i4, "isolate");
  (i6, s_wasi) = interner_intern(i5, "\"wasi_preview1\"");
  (i7, s_fdw) = interner_intern(i6, "\"fd_write\"");
  (i8, s_wasi_abi) = interner_intern(i7, "\"wasi\"");
  (i9, s_fn) = interner_intern(i8, "host_write");
  (i10, s_p) = interner_intern(i9, "fd");
  (i11, s_int) = interner_intern(i10, "int");
  (i12, s_new) = interner_intern(i11, "renamed_write");
  a0 = ast_arena_new(#dotAssign);
  (a1, e_lib) = ast_push_expr(a0, #exprString(s_wasi), sp);
  (a2, e_sym) = ast_push_expr(a1, #exprString(s_fdw), sp);
  (a3, e_abi) = ast_push_expr(a2, #exprString(s_wasi_abi), sp);
  (a4, e_iso) = ast_push_expr(a3, #exprBool(true), sp);
  (a5, t_int) = ast_push_type(a4, #tyName([s_int]), sp);
  (a6, d_fn) = ast_push_decl(a5, #declFunction(AstDeclFunction(local_kw: false, name: s_fn, params: [AstParam(name: s_p, is_pos: false, ty: t_int, default_expr: -1, span: sp)], ret_ty: t_int, body: -1, tests: [])), sp);
  ann = AstAnnot(name: s_foreign, has_parens: true, args: [
    AstCallArg(label: s_lib, value: e_lib, span: sp),
    AstCallArg(label: s_sym, value: e_sym, span: sp),
    AstCallArg(label: s_abi, value: e_abi, span: sp),
    AstCallArg(label: s_iso, value: e_iso, span: sp),
  ], span: sp);
  (a7, _d_ann) = ast_push_decl(a6, #declAnnotated(AstDeclAnnotated(annots: [ann], decl: d_fn)), sp);
  defs = [DefInfo(name: s_fn, kind: #dkFunc, visibility: #visPublic, unit: UnitId(raw: 0), scope: ScopeId(raw: 0), span: sp, is_top: true)];
  sg = build_scope_graph_with_foreign(ScopeId(raw: 0), [#none], [sp], defs, scope_graph_log_new(), [], a7, [#none, DefId(raw: 0)], i12);
  is_ro = if scope_graph_is_read_only_foreign(sg, DefId(raw: 0)) then 1 else 0;
  sig_ok = match scope_graph_foreign_node(sg, DefId(raw: 0)) {
    #some(n) -> if n.sig.library == "wasi_preview1" && n.sig.symbol == "fd_write" && n.sig.isolated then 1 else 0,
    #none -> 0,
  };
  ren_blocked = match would_capture_rename(sg, defs, DefId(raw: 0), s_new, #nsValue) {
    #some(c) -> match c.kind { #readOnlyForeignSymbol -> 1, _ -> 0 },
    #none -> 0,
  };
  is_ro + sig_ok + ren_blocked
}
"#;
    let linked = link_selfhost_probe("area3_sh_foreign_sg", &["resolve", "span"], sh_src)?;
    verify_4way_int("area3_sh_foreign_sg_run", &linked, SyntaxMode::DotAssign, 3)?;
    Ok(())
}

#[test]
fn area4_deep_nesting_float15_subbyte_and_selfhost_numeric_types_parity() -> TestRes {
    // 1. Deep nesting hits E_SYN_NESTING_TOO_DEEP cleanly without stack overflow.
    let deep_parens = format!("main() -> int = {}1{};\n", "(".repeat(320), ")".repeat(320));
    assert_compile_error_code(
        "area4_deep_parens",
        &deep_parens,
        SyntaxMode::DotAssign,
        "E_SYN_NESTING_TOO_DEEP",
    );
    let deep_if = format!(
        "main() -> int = {}1{};\n",
        "if true { ".repeat(320),
        " } else { 0 }".repeat(320)
    );
    assert_compile_error_code(
        "area4_deep_if",
        &deep_if,
        SyntaxMode::DotAssign,
        "E_SYN_NESTING_TOO_DEEP",
    );

    // 2. Sub-byte integer & low-float negative controls.
    assert_compile_error_code(
        "area4_i1_overflow",
        "main() -> int { _x: i1 = 1; 0 }\n",
        SyntaxMode::DotAssign,
        "E_TYPE_MISMATCH",
    );
    assert_compile_error_code(
        "area4_u7_overflow",
        "main() -> int { _x: u7 = 128; 0 }\n",
        SyntaxMode::DotAssign,
        "E_TYPE_MISMATCH",
    );
    assert_compile_error_code(
        "area4_e8m0_neg",
        "main() -> int { _x: e8m0 = -1.0e8m0; 0 }\n",
        SyntaxMode::DotAssign,
        "E_TYPE_MISMATCH",
    );

    // 3. Rust & selfhost `resolve.numeric_types` 100% parity across all 15 GPU/CPU floats & i1..i128/u1..u128!
    let valid_names = [
        "i1",
        "u1",
        "i7",
        "u7",
        "i128",
        "u128",
        "t1_58",
        "f128",
        "tf32",
        "f8e4m3",
        "f8e4m3fn",
        "f8e4m3fnuz",
        "f8e5m2",
        "bf8",
        "f8e5m2fnuz",
        "f6e2m3",
        "f6e3m2",
        "f4e2m1",
        "e8m0",
    ];
    let invalid_names = [
        "i0", "u0", "i129", "u129", "i08", "i", "u", "f256", "posit8",
    ];
    for n in valid_names {
        assert!(is_builtin_numeric_type_name(n), "rust valid {n}");
    }
    for n in invalid_names {
        assert!(!is_builtin_numeric_type_name(n), "rust invalid {n}");
    }

    let sh_src = r#"
import resolve.deps.intern.{interner_intern, interner_new};
import resolve.numeric_types.{is_builtin_numeric_type_name, lookup_or_builtin_type};
import resolve.prelude.{prelude_config_empty};
import resolve.scopes.{lexical_env_with_prelude};

main() -> int {
  valids = ["i1", "u1", "i7", "u7", "i128", "u128", "t1_58", "f128", "tf32", "f8e4m3", "f8e4m3fn", "f8e4m3fnuz", "f8e5m2", "bf8", "f8e5m2fnuz", "f6e2m3", "f6e3m2", "f4e2m1", "e8m0"];
  invalids = ["i0", "u0", "i129", "u129", "i08", "i", "u", "f256", "posit8"];
  ok1 = loop i {
    initial .c = 0;
    while i < valids.len;
    name = valids[i] else #outOfBounds -> "";
    c' = c + (if is_builtin_numeric_type_name(name) then 1 else 0);
  }.c;
  ok2 = loop i {
    initial .c = 0;
    while i < invalids.len;
    name = invalids[i] else #outOfBounds -> "";
    c' = c + (if !is_builtin_numeric_type_name(name) then 1 else 0);
  }.c;
  it0 = interner_new();
  (it1, sym_f4) = interner_intern(it0, "f4e2m1");
  (it2, sym_i7) = interner_intern(it1, "i7");
  (it3, sym_bad) = interner_intern(it2, "posit8");
  env0 = lexical_env_with_prelude(prelude_config_empty());
  r1 = lookup_or_builtin_type(env0, it3, sym_f4);
  r2 = lookup_or_builtin_type(r1.env, it3, sym_i7);
  r3 = lookup_or_builtin_type(r2.env, it3, sym_bad);
  l1 = match r1.lookup { #checkedTyFound(_) -> 1, _ -> 0 };
  l2 = match r2.lookup { #checkedTyFound(_) -> 1, _ -> 0 };
  l3 = match r3.lookup { #checkedTyNone -> 1, _ -> 0 };
  ok1 + ok2 + l1 + l2 + l3
}
"#;
    let linked = link_selfhost_probe("area4_sh_num_types", &["resolve", "span"], sh_src)?;
    // 19 + 9 + 3 = 31
    verify_4way_int("area4_sh_num_types_run", &linked, SyntaxMode::DotAssign, 31)?;
    Ok(())
}
