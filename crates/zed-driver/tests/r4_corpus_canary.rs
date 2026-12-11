//! End-to-end Ring-`R4` Self-Hosting Canary (`#31` Tiny Expression-Language
//! Typechecker: `31-typechecker/` multi-unit package, `group` + `#collision`
//! symbol table, recursive AST `fv`/`infer` passes, monotone lattice `fix`,
//! fact-addressed diagnostics, 4-way differential parity `< 1 MB` stripped AOT
//! ELF, and Euler-tour `RecFold` + `TerminationCert` verification).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig,
    SyntaxMode, build_workspace_aot, compile_workspace_file, format_source_with_mode,
    load_workspace_from_file, run_workspace_jit, verify_differential,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_stage::{PublishedEulerKind, compile_and_publish_rec_effects};
use zed_verify::{Grade, decode_termination_cert, verify_termination_cert};

type TestRes = Result<(), Box<dyn Error>>;

static CANARY_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempPkg(PathBuf);

impl TempPkg {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = CANARY_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r4-canary-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn write(&self, rel: &str, content: &str) -> Result<PathBuf, Box<dyn Error>> {
        let full = self.0.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&full, content)?;
        Ok(full)
    }

    fn path(&self, rel: &str) -> PathBuf {
        self.0.join(rel)
    }
}

impl Drop for TempPkg {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn corpus_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/corpus")
}

fn read_fixture(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(corpus_dir().join(rel))?)
}

fn canonical_str_array(lines: &[&str]) -> String {
    let mut out = String::from("array:[");
    for (idx, line) in lines.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push_str("str:");
        let _ = write!(out, "{line:?}");
    }
    out.push(']');
    out
}

const INT_TO_STR_ZED: &str = r#"
digit_str(d: int) -> Utf8String =
    if d == 0 { "0" } else if d == 1 { "1" } else if d == 2 { "2" }
    else if d == 3 { "3" } else if d == 4 { "4" } else if d == 5 { "5" }
    else if d == 6 { "6" } else if d == 7 { "7" } else if d == 8 { "8" }
    else { "9" };

nat_str(n: int, acc: Utf8String) -> Utf8String =
    if n < 10 { digit_str(n) ++ acc }
    else { nat_str(n div 10, digit_str(n mod 10) ++ acc) };

Utf8String(n: int) -> Utf8String =
    if n < 0 { "-" ++ nat_str(-n, "") } else { nat_str(n, "") };
"#;

#[test]
fn checked_in_corpus31_package_loads_parses_formats_and_verifies_unit_graph() -> TestRes {
    // Load the actual checked-in 3-unit `zed/corpus/31-typechecker/` package (`zed.manifest`,
    // `ast.zed`, `check.zed`, `main.zed`). Note: `main.zed` is a `// layer L6` Ring-`R5`+
    // program (`MainArgs`, `m.stdin`, `m.stdout <-` port streams, unannotated polymorphic
    // params, and `R5+` collection methods), so here we verify real package discovery,
    // 3-unit loading, zero-error parsing, fixed-point formatting, and import graph edges
    // while `corpus31_tiny_typechecker_self_hosting_canary_multi_unit_and_4way_parity`
    // executes the R4-typed 3-unit package over checked-in `31-typechecker.{in,out}` across
    // all 4 backends.
    let main_disk = corpus_dir().join("31-typechecker/main.zed");
    let dot_pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&main_disk, &dot_pkg)?;
    assert!(
        ws.package_root.is_some(),
        "expected zed/corpus/31-typechecker/zed.manifest package root"
    );
    assert_eq!(ws.units.len(), 3, "expected 3 checked-in units in #31");
    let mut unit_names: Vec<&str> = ws.units.iter().map(|u| u.dotted.as_str()).collect();
    unit_names.sort_unstable();
    assert_eq!(unit_names, vec!["ast", "check", "main"]);
    for u in &ws.units {
        assert!(
            u.parsed.errors.is_empty(),
            "parse errors in checked-in `{}`: {:?}",
            u.dotted,
            u.parsed.errors
        );
        let fmt1 = format_source_with_mode(&u.dotted, &u.source, SyntaxMode::DotAssign)?;
        let fmt2 = format_source_with_mode(&u.dotted, &fmt1.formatted, SyntaxMode::DotAssign)?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "formatter not idempotent on checked-in `{}`",
            u.dotted
        );
    }
    assert_eq!(
        ws.compile_order.len(),
        3,
        "expected acyclic 3-unit compile order for checked-in #31"
    );
    let last = *ws.compile_order.last().ok_or("empty compile order")?;
    assert_eq!(ws.units[last.index()].dotted, "main");
    Ok(())
}

#[test]
fn corpus31_tiny_typechecker_self_hosting_canary_multi_unit_and_4way_parity() -> TestRes {
    let in31 = read_fixture("31-typechecker.in")?;
    let out31 = read_fixture("31-typechecker.out")?;
    let out31_lines: Vec<&str> = out31.lines().collect();
    assert_eq!(out31_lines.len(), 20);

    let mut raw_decls = String::new();
    for (idx, line) in in31.lines().enumerate() {
        if idx > 0 {
            raw_decls.push_str(",\n        ");
        }
        let line_no = idx + 1;
        let parts: Vec<&str> = line.split_whitespace().collect();
        let name = parts.first().copied().unwrap_or("");
        let eq_ok = parts.get(1) == Some(&"=");
        let mut rpn = String::from("[");
        for (ti, tok) in parts.iter().skip(2).enumerate() {
            if ti > 0 {
                rpn.push_str(", ");
            }
            if *tok == "+" {
                rpn.push_str("#tadd");
            } else if *tok == "==" {
                rpn.push_str("#teq");
            } else if *tok == "?" {
                rpn.push_str("#tcond");
            } else if *tok == "true" {
                rpn.push_str("#tbool(true)");
            } else if *tok == "false" {
                rpn.push_str("#tbool(false)");
            } else if let Ok(n) = tok.parse::<i64>() {
                let _ = write!(rpn, "#tnum({n})");
            } else {
                let _ = write!(rpn, "#tvar({tok:?})");
            }
        }
        rpn.push(']');
        let _ = write!(raw_decls, "({line_no}, {name:?}, {eq_ok}, {rpn})");
    }

    let pkg = TempPkg::new("corpus31-tc")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    pkg.write(
        "ast.zed",
        r#"
type Tok = #tnum(int) | #tbool(bool) | #tvar(Utf8String) | #tadd | #teq | #tcond;

type Expr = #num(int)
          | #bool(bool)
          | #var(Utf8String)
          | #add(Expr, Expr)
          | #eq(Expr, Expr)
          | #cond(Expr, Expr, Expr)
          | #bad;

struct Decl { line: int, name: Utf8String, expr: Expr }

push_tok(st: [Expr], tok: Tok) -> [Expr] = match tok {
    #tadd -> {
        local n = st.len;
        local a = st[n - 2] else #outOfBounds -> #bad;
        local b = st[n - 1] else #outOfBounds -> #bad;
        local keep = max(0, n - 2);
        st.take(keep).push(#add(a, b))
    },
    #teq -> {
        local n = st.len;
        local a = st[n - 2] else #outOfBounds -> #bad;
        local b = st[n - 1] else #outOfBounds -> #bad;
        local keep = max(0, n - 2);
        st.take(keep).push(#eq(a, b))
    },
    #tcond -> {
        local n = st.len;
        local c = st[n - 3] else #outOfBounds -> #bad;
        local t = st[n - 2] else #outOfBounds -> #bad;
        local e = st[n - 1] else #outOfBounds -> #bad;
        local keep = max(0, n - 3);
        st.take(keep).push(#cond(c, t, e))
    },
    #tbool(b) -> st.push(#bool(b)),
    #tnum(n) -> st.push(#num(n)),
    #tvar(s) -> st.push(#var(s)),
};

parse_rpn(toks: [Tok], i: int, st: [Expr]) -> [Expr] =
    if i >= toks.len {
        st
    } else {
        local tk = toks[i] else #outOfBounds -> #tnum(0);
        parse_rpn(toks, i + 1, push_tok(st, tk))
    };

parse_decl(line: int, name: Utf8String, eq_ok: bool, toks: [Tok]) -> Decl = {
    local st = parse_rpn(toks, 0, []);
    local expr = if eq_ok && st.len == 1 {
        st[0] else #outOfBounds -> #bad
    } else {
        #bad
    };
    Decl(line: line, name: name, expr: expr)
};
"#,
    )?;
    pkg.write(
        "check.zed",
        r#"
import ast.{Expr};

type Ty = #int | #bool | #unknown | #error;

fv(e: Expr) -> [Utf8String] = e.fold(
    (n: #num(int) | #bool(bool) | #var(Utf8String) | #add([Utf8String], [Utf8String]) | #eq([Utf8String], [Utf8String]) | #cond([Utf8String], [Utf8String], [Utf8String]) | #bad) -> match n {
        #var(name) -> [name],
        #add(l, r) -> l ++ r,
        #eq(l, r) -> l ++ r,
        #cond(c, t, f) -> c ++ t ++ f,
        _ -> [],
    }
);

lift_ty(a: Ty, b: Ty, ok: Ty) -> Ty =
    if a == #error || b == #error { #error }
    else if a == #unknown || b == #unknown { #unknown }
    else { ok };

arith_ty(a: Ty, b: Ty) -> Ty =
    lift_ty(a, b, if a == #int && b == #int { #int } else { #error });

same_ty(a: Ty, b: Ty) -> Ty =
    lift_ty(a, b, if a == b { #bool } else { #error });

cond_ty(c: Ty, a: Ty, b: Ty) -> Ty =
    lift_ty(c, lift_ty(a, b, a), if c == #bool && a == b { a } else { #error });

infer(e: Expr, ty: Map(Utf8String, Ty)) -> Ty = match e {
    #num(_) -> #int,
    #bool(_) -> #bool,
    #var(name) -> ty[name] else #notFound -> #error,
    #add(l, r) -> arith_ty(infer(l, ty), infer(r, ty)),
    #eq(l, r) -> same_ty(infer(l, ty), infer(r, ty)),
    #cond(c, t, f) -> cond_ty(infer(c, ty), infer(t, ty), infer(f, ty)),
    #bad -> #error,
};

ty_name(t: Ty) -> Utf8String = match t {
    #int -> "int",
    #bool -> "bool",
    #unknown -> "unknown",
    _ -> "error",
};
"#,
    )?;
    let main31 = pkg.write(
        "main.zed",
        &format!(
            r#"
import ast.{{Decl, Expr, Tok, parse_decl}};
import check.{{Ty, fv, infer, ty_name}};
{INT_TO_STR_ZED}

type SymEntry = #one(Decl) | #collision((int, [int]));

build_decls(raw: [(int, Utf8String, bool, [Tok])], i: int, acc: [Decl]) -> [Decl] =
    if i >= raw.len {{
        acc
    }} else {{
        local r = raw[i] else #outOfBounds -> (0, "", false, []);
        build_decls(raw, i + 1, acc.push(parse_decl(r[0], r[1], r[2], r[3])))
    }};

rest_lines(ds: [Decl], i: int, acc: [int]) -> [int] =
    if i >= ds.len {{
        acc
    }} else {{
        local d = ds[i] else #outOfBounds -> Decl(line: 0, name: "", expr: #bad);
        rest_lines(ds, i + 1, acc.push(d.line))
    }};

fold_group(ds: [Decl]) -> SymEntry = {{
    local d0 = ds[0] else #outOfBounds -> Decl(line: 0, name: "", expr: #bad);
    if ds.len == 1 {{
        #one(d0)
    }} else {{
        #collision((d0.line, rest_lines(ds, 1, [])))
    }}
}};

build_syms(grouped: Map(Utf8String, Map(int, Decl)), ks: [Utf8String], i: int, acc: Map(Utf8String, SymEntry)) -> Map(Utf8String, SymEntry) =
    if i >= ks.len {{
        acc
    }} else {{
        local k = ks[i] else #outOfBounds -> "";
        local bucket = grouped[k] else #notFound -> Map();
        local entry = fold_group(bucket.orderedValues);
        build_syms(grouped, ks, i + 1, acc.set(k, entry))
    }};

init_ty(ks: [Utf8String], i: int, acc: Map(Utf8String, Ty)) -> Map(Utf8String, Ty) =
    if i >= ks.len {{
        acc
    }} else {{
        local k = ks[i] else #outOfBounds -> "";
        init_ty(ks, i + 1, acc.set(k, #unknown))
    }};

step_ty(syms: Map(Utf8String, SymEntry), ks: [Utf8String], ty: Map(Utf8String, Ty), i: int, next: Map(Utf8String, Ty)) -> Map(Utf8String, Ty) =
    if i >= ks.len {{
        next
    }} else {{
        local k = ks[i] else #outOfBounds -> "";
        local s = syms[k] else #notFound -> #collision((0, []));
        local t = match s {{
            #one(d) -> infer(d.expr, ty),
            _ -> #error,
        }};
        step_ty(syms, ks, ty, i + 1, next.set(k, t))
    }};

fix_ty(syms: Map(Utf8String, SymEntry), ks: [Utf8String], init: Map(Utf8String, Ty)) -> Map(Utf8String, Ty) =
    loop {{
        initial cur = init;
        local next = step_ty(syms, ks, cur, 0, Map());
        cur' = next;
        until cur' == cur;
    }}.cur;

is_bound(syms: Map(Utf8String, SymEntry), x: Utf8String) -> bool =
    if x in syms {{
        local s = syms[x] else #notFound -> #collision((0, []));
        match s {{ #one(_) -> true, _ -> false }}
    }} else {{
        false
    }};

is_clean(syms: Map(Utf8String, SymEntry), ty: Map(Utf8String, Ty), x: Utf8String) -> bool =
    if is_bound(syms, x) {{
        local t = ty[x] else #notFound -> #error;
        t != #error
    }} else {{
        false
    }};

collect_unbound(syms: Map(Utf8String, SymEntry), names: [Utf8String], i: int, acc: [Utf8String]) -> [Utf8String] =
    if i >= names.len {{
        acc
    }} else {{
        local x = names[i] else #outOfBounds -> "";
        local next = if x not in syms {{ acc.push(x) }} else {{ acc }};
        collect_unbound(syms, names, i + 1, next)
    }};

count_unclean(syms: Map(Utf8String, SymEntry), ty: Map(Utf8String, Ty), names: [Utf8String], i: int, acc: int) -> int =
    if i >= names.len {{
        acc
    }} else {{
        local x = names[i] else #outOfBounds -> "";
        local next = if is_clean(syms, ty, x) {{ acc }} else {{ acc + 1 }};
        count_unclean(syms, ty, names, i + 1, next)
    }};

join_commas(xs: [Utf8String], i: int, acc: Utf8String) -> Utf8String =
    if i >= xs.len {{
        acc
    }} else {{
        local cur = xs[i] else #outOfBounds -> "";
        local next = if i == 0 {{ cur }} else {{ "${{acc}}, ${{cur}}" }};
        join_commas(xs, i + 1, next)
    }};

note_msg(cond: bool, msg: Utf8String) -> [Utf8String] = if cond {{ [msg] }} else {{ [] }};

diags_of(syms: Map(Utf8String, SymEntry), ty: Map(Utf8String, Ty), d: Decl) -> [Utf8String] = {{
    local s = syms[d.name] else #notFound -> #collision((0, []));
    local mine = match s {{ #one(od) -> od.line == d.line, _ -> false }};
    local dup = match s {{
        #collision(c) -> note_msg(d.line != c[0], "line ${{d.line}}: duplicate ${{d.name}} (first at line ${{c[0]}})"),
        _ -> [],
    }};
    local names = fv(d.expr);
    local ub = collect_unbound(syms, names, 0, []);
    local dt = ty[d.name] else #notFound -> #error;
    local cyc = note_msg(mine && dt == #unknown, "line ${{d.line}}: ${{d.name}} is cyclic");
    local mal = note_msg(d.expr == #bad, "line ${{d.line}}: malformed ${{d.name}}");
    local typ = note_msg(mine && d.expr != #bad && dt == #error && count_unclean(syms, ty, names, 0, 0) == 0,
                   "line ${{d.line}}: type error in ${{d.name}}");
    local unb = note_msg(ub.len > 0, "line ${{d.line}}: unbound ${{join_commas(ub, 0, "")}}");
    cyc ++ dup ++ mal ++ typ ++ unb
}};

render_typings(ks: [Utf8String], ty: Map(Utf8String, Ty), i: int, acc: [Utf8String]) -> [Utf8String] =
    if i >= ks.len {{
        acc
    }} else {{
        local k = ks[i] else #outOfBounds -> "";
        local t = ty[k] else #notFound -> #error;
        render_typings(ks, ty, i + 1, acc.push("${{k}} : ${{ty_name(t)}}"))
    }};

render_all_diags(syms: Map(Utf8String, SymEntry), ty: Map(Utf8String, Ty), ds: [Decl], i: int, acc: [Utf8String]) -> [Utf8String] =
    if i >= ds.len {{
        acc
    }} else {{
        local d = ds[i] else #outOfBounds -> Decl(line: 0, name: "", expr: #bad);
        render_all_diags(syms, ty, ds, i + 1, acc ++ diags_of(syms, ty, d))
    }};

main() -> [Utf8String] = {{
    local raw = [
        {raw_decls}
    ];
    local decls = build_decls(raw, 0, []);
    local grouped = decls.group(d -> d.name);
    local ks = grouped.keys;
    local syms = build_syms(grouped, ks, 0, Map());
    local ty = fix_ty(syms, ks, init_ty(ks, 0, Map()));
    render_typings(ks, ty, 0, []) ++ render_all_diags(syms, ty, decls, 0, [])
}};
"#
        ),
    )?;

    let want31 = canonical_str_array(&out31_lines);
    let compiled_ws = compile_workspace_file(&main31, PackageConfig::default())?;
    assert!(
        !compiled_ws.has_errors(),
        "corpus31 workspace compile errors:\n{}",
        compiled_ws.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(compiled_ws.unit_count(), 3);

    // 1. Multi-unit Cranelift JIT execution (`live_objects() == 0`).
    let jit31 = run_workspace_jit(
        &main31,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(jit31.live_objects, 0);
    assert_eq!(jit31.canonical, want31);

    // 2. Stripped standalone AOT ELF (`< 1 MB`, `0` compiler symbols).
    let aot31_bin = pkg.path("corpus31_aot");
    let mut cfg31 = BuildConfig::new(aot31_bin.clone());
    cfg31.opt_level = OptLevel::Speed;
    cfg31.strip = true;
    let build31 = build_workspace_aot(&main31, PackageConfig::default(), &cfg31)?;
    assert!(build31.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf31 = fs::read(&aot31_bin)?;
    check_standalone_elf(
        &elf31,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let aot_exec = Command::new(&aot31_bin).output()?;
    assert!(aot_exec.status.success());

    // 3. Full 4-way differential oracle (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).
    let linked31 = compiled_ws
        .linked_source
        .as_deref()
        .ok_or("expected linked source for corpus31")?;
    let rep31 = verify_differential(
        "corpus31_typechecker_4way",
        linked31,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep31.kernel_canonical, rep31.jit_pre_pe_canonical);
    assert_eq!(rep31.jit_pre_pe_canonical, rep31.jit_post_pe_canonical);
    assert_eq!(rep31.jit_post_pe_canonical, rep31.aot_canonical);
    assert_eq!(rep31.aot_canonical, want31);
    assert!(rep31.max_check_executions <= 1);
    assert!(rep31.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // 4. Verify `zed-stage` publishes Euler-tour `RecFold` + `TerminationCert` (`Grade::Proved`) for AST fold!
    let ast_fold_src = r#"
type Expr = #num(int) | #add(Expr, Expr);

@total eval_expr(e: Expr) -> int {
    e.fold((n: #num(int) | #add(int, int)) -> match n {
        #num(v) -> v,
        #add(a, b) -> a + b,
    })
}
"#;
    let mut interner = Interner::new();
    let staged = compile_and_publish_rec_effects(FileId(0), ast_fold_src, &mut interner);
    assert!(staged.parsed.errors.is_empty() && !staged.typed.has_errors());
    assert!(
        staged
            .effects
            .euler_ops
            .iter()
            .any(|op| matches!(op.kind, PublishedEulerKind::RecFold { .. })),
        "expected PublishedEulerKind::RecFold for Expr.fold"
    );
    assert!(!staged.effects.sccs.is_empty());
    for scc in &staged.effects.sccs {
        let bytes = scc.encoded_cert.as_ref().ok_or("missing TerminationCert")?;
        let dec = decode_termination_cert(bytes)?;
        let rep = verify_termination_cert(&dec)?;
        assert_eq!(rep.grade, Grade::Proved);
        assert!(rep.verified_always_ends);
    }
    Ok(())
}

#[test]
fn workspace_custom_manifest_prelude_preserves_collections() -> TestRes {
    let pkg = TempPkg::new("custom-prel-collections")?;
    pkg.write(
        "zed.manifest",
        "version = \"0.1.0\";\nprelude = \"std.prel\";\n",
    )?;
    pkg.write(
        "std/prel.zed",
        "get_or_zero(m: Map(Utf8String, int), k: Utf8String) -> int = m[k] else #notFound -> 0;\n",
    )?;
    let main_path = pkg.write(
        "main.zed",
        r#"
main() -> int = {
    local m: Map(Utf8String, int) = Map().set("a", 19).set("b", 23);
    get_or_zero(m, "a") + get_or_zero(m, "b") + get_or_zero(m, "missing")
};
"#,
    )?;

    let compiled = compile_workspace_file(&main_path, PackageConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "custom prelude with Map failed:\n{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(compiled.unit_count(), 2);
    let jit = run_workspace_jit(
        &main_path,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(jit.live_objects, 0);
    assert_eq!(jit.canonical, "int:42");
    Ok(())
}
