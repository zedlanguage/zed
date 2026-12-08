//! Parse, `CanonFmt`, hygiene, Rust-vs-Zed differential, and 4-way stripped AOT ELF tests for
//! the pure-Zed port of `crates/zed-resolve` (`zed/selfhost/resolve/**`). Each differential runs
//! an in-tree probe from `zed/selfhost/resolve/tests/`; the Rust mirrors below build the same AST
//! nodes in the same order with the same names and spans (see `tests/util.zed`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, SyntaxMode, build_aot, compile_source_with_mode, kernel_to_word,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    verify_differential_with_mode, word_to_kernel,
};
use zed_intern::{StringInterner, SymId};
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::{
    ByteEntryKind, Capability, EMBEDDED_PRELUDE_EXPORT_NAMES, EMBEDDED_PRELUDE_STRUCT_NAMES,
    EMBEDDED_PRELUDE_TYPE_NAMES, EMBEDDED_PRELUDE_UNITS, ExportSummary, GrantEntry, GrantPolicy,
    GrantViolation, ImportCycleReport, ImportSpec, ImportTarget, MANIFEST_KEYS, ManifestError,
    Namespace, PackageByteEntry, PackageManifest, PinFile, PinParseError, PreludeConfig,
    ResolveError, STANDARD_PRELUDE_FUNCS, STANDARD_PRELUDE_TYPES, TypoSuggestion, UnitGrantInput,
    UnitGraph, UnitId, WorkspaceUnitInput, builtin_call_capability, canonical_import_cycles,
    check_package_grants, compute_embedded_prelude_hash, compute_export_summaries,
    compute_unit_export_address, format_dotted_path, hash_package_byte_entries, is_valid_zed_name,
    load_embedded_prelude, parse_dotted_name, parse_grants_str, parse_manifest,
    parse_strict_lowercase_hex, resolve_unit, resolve_workspace, unescape_zed_string,
};
use zed_rt::{OwnedWord, RtContext};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{
    Annot, AstArena, BinOp, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, ImportKind, IndexKey,
    Param, PushTarget, Stmt, StmtId, StructField, Type, TypeId, TypeParamDecl,
};
use zed_syntax::format_source_canonical_with_mode;

type TestRes = Result<(), Box<dyn Error>>;

/// Package directory of the port, relative to the repository root.
const RESOLVE_ROOT: &str = "zed/selfhost/resolve";

/// Number of `.zed` files in the port (top level, `deps/`, and `tests/`).
const EXPECTED_FILE_COUNT: usize = 99;

/// Banned substrings, separated by `|` (checked case-insensitively).
const BANNED_SUBSTRINGS: &str = concat!(
    "gol",
    "den|se",
    "am|leverag|guard",
    "rail|single source of tr",
    "uth|rus",
    "sian doll|todo|fixme|unimplemented|/ho",
    "me/|cla",
    "ude|anthro",
    "pic|open",
    "ai|gem",
    "ini|cod",
    "ex"
);

/// Banned whole words (checked case-insensitively at identifier boundaries).
const BANNED_WORDS: &str = "gate gates gated stub stubs placeholder positional gpt xxx";

/// Names of `tests/probe_export.zed`; the name at index `i` has `SymId(i)`.
const EXPORT_NAMES: &[&str] = &[
    "inline", "f", "a", "b", "int", "x", "Pt", "norm", "k", "y", "Box", "T", "p", "q", "sig",
    "tbl", "i", "r", "helper", "g", "lam", "z", "1", "0", "pusher", "w",
];

/// Names of `tests/probe_resolve.zed`.
const RESOLVE_NAMES: &[&str] = &[
    "int", "counter", "countr", "user", "dup", "unused", "Tpo", "1", "S", "prnt", "x", "blk",
    "sig2", "callp",
];

/// Names of `tests/probe_graph.zed`.
const GRAPH_NAMES: &[&str] = &[
    "a", "b", "c", "d", "io", "geo", "app", "read", "area", "main", "now", "int",
];

/// Grants text of the `main` of `tests/probe_manifest.zed`.
const GRANTS_SRC: &str = "geo: net, fs; geo.io: port(Files);";

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Lists every `.zed` file of the port as a path relative to [`RESOLVE_ROOT`], sorted.
fn resolve_files() -> Result<Vec<String>, Box<dyn Error>> {
    let root = repo_root().join(RESOLVE_ROOT);
    let mut out = Vec::new();
    for sub in ["", "deps/", "tests/"] {
        for ent in fs::read_dir(root.join(sub))? {
            let name = ent?.file_name();
            let name = name.to_str().ok_or("non-UTF-8 file name")?;
            if name.ends_with(".zed") {
                out.push(format!("{sub}{name}"));
            }
        }
    }
    out.sort();
    Ok(out)
}

/// Loads `RESOLVE_ROOT/rel` in place and links its workspace into one source.
fn link_in_tree(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = repo_root().join(RESOLVE_ROOT).join(rel);
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&path, &cfg)?;
    if ws.has_errors() {
        let diags = ws.diagnostics.as_slice();
        return Err(render_diagnostics(diags, &ws.sources, DiagFormat::Plain).into());
    }
    Ok(link_workspace_to_source(&ws))
}

/// Compiles linked source in `SyntaxMode::DotAssign` and asserts zero errors and warnings.
fn compile_dot(tag: &str, linked: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit =
        compile_source_with_mode(tag, linked, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile errors/warnings:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

struct JitHarness {
    unit: CompiledUnit,
    jit: JitModule,
}

impl JitHarness {
    /// JIT-compiles the in-tree probe file `RESOLVE_ROOT/rel`.
    fn compile(rel: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_dot(rel, &link_in_tree(rel)?)?;
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    /// Calls `fn_name` and asserts the runtime heap is empty afterward.
    fn call(&self, fn_name: &str, args: &[Value]) -> Result<Value, Box<dyn Error>> {
        let sym = self.unit.interner.get(fn_name).ok_or(fn_name)?;
        let mut ctx = RtContext::default();
        let mut owned: Vec<OwnedWord> = Vec::with_capacity(args.len());
        for arg in args {
            owned.push(kernel_to_word(&mut ctx, arg)?);
        }
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &refs)?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
        for w in owned {
            ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(ctx.heap.live_objects(), 0, "[{fn_name}] leaked RtHeap");
        Ok(val)
    }

    /// Calls a probe with string arguments and returns its string result.
    fn call_strs(&self, fn_name: &str, args: &[&str]) -> Result<String, Box<dyn Error>> {
        let vals: Vec<Value> = args.iter().map(|a| Value::Str((*a).to_owned())).collect();
        match &self.call(fn_name, &vals)? {
            Value::Str(s) => Ok(s.clone()),
            other => Err(format!("[{fn_name}] expected Str, got {other:?}").into()),
        }
    }
}

/// Checks one file's size, `//!` header, line width, and wording.
fn check_hygiene(rel: &str, src: &str) {
    let lines: Vec<&str> = src.lines().collect();
    assert!(
        lines.len() <= 500 && src.starts_with("//!"),
        "{rel}: > 500 lines or no `//!`"
    );
    let ident = |c: char| c.is_ascii_alphanumeric() || c == '_';
    for (i, line) in lines.iter().enumerate() {
        let (at, low) = (format!("{rel}:{}", i + 1), line.to_ascii_lowercase());
        assert!(line.chars().count() <= 110, "{at} exceeds 110 columns");
        let words: Vec<&str> = low.split(|c| !ident(c)).collect();
        let bad = BANNED_SUBSTRINGS.split('|').find(|b| low.contains(b));
        let bad = bad.or_else(|| BANNED_WORDS.split(' ').find(|b| words.contains(b)));
        assert!(bad.is_none(), "{at} contains banned {bad:?}");
        let sq = line.split_whitespace().collect::<Vec<_>>().join(" ");
        let empty_arm = sq.contains("-> {}") || sq == "{}" || sq == "{},";
        assert!(
            !sq.contains("else _ ->") && !empty_arm,
            "{at}: `else _ ->` or empty arm"
        );
    }
}

#[test]
fn selfhost_resolve_parse_canon_fmt_and_hygiene() -> TestRes {
    let files = resolve_files()?;
    assert_eq!(files.len(), EXPECTED_FILE_COUNT, "file set: {files:?}");
    for (idx, rel) in files.iter().enumerate() {
        let src = fs::read_to_string(repo_root().join(RESOLVE_ROOT).join(rel))?;
        check_hygiene(rel, &src);
        // CanonFmt parses in `SyntaxMode::DotAssign` and fails on any lex or parse error.
        let fmt =
            format_source_canonical_with_mode(FileId(idx as u32), &src, SyntaxMode::DotAssign)
                .map_err(|e| format!("{rel} CanonFmt failed: {e:?}"))?;
        assert!(
            !fmt.changed && fmt.formatted == src,
            "{rel} has CanonFmt drift"
        );
    }
    Ok(())
}

/// Span `lo..lo + 1` in file 0, as `node_span` in `tests/util.zed`.
fn node_span(lo: u32) -> Span {
    Span::new(FileId(0), BytePos(lo), BytePos(lo + 1))
}

/// Empty span `0..0` in file 0, as `sp0` in `tests/util.zed`.
fn sp0() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
}

fn rust_sp(s: Span) -> String {
    format!("{}..{}", s.start.0, s.end.0)
}

/// Interns `names` in order into a fresh interner, so `names[i]` gets `SymId(i)`.
fn intern_names(names: &[&str]) -> StringInterner {
    let mut it = StringInterner::new();
    for (i, n) in (0..).zip(names) {
        assert_eq!(it.intern(n), SymId(i), "fixture name {n:?}");
    }
    it
}

/// Mirror of `arena_from`: node `i` of each table gets ID `i` and the span at its table's base.
fn arena_from(exprs: Vec<Expr>, types: &[u32], stmts: Vec<Stmt>, decls: Vec<Decl>) -> AstArena {
    let mut a = AstArena::new();
    a.set_syntax_mode(SyntaxMode::DotAssign);
    for (lo, e) in (0..).zip(exprs) {
        a.alloc_expr(e, node_span(lo));
    }
    for (lo, t) in (300..).zip(types) {
        a.alloc_type(Type::Name(vec![SymId(*t)]), node_span(lo));
    }
    for (lo, s) in (500..).zip(stmts) {
        a.alloc_stmt(s, node_span(lo));
    }
    for (lo, d) in (800..).zip(decls) {
        a.alloc_decl(d, node_span(lo));
    }
    a
}

/// Decodes a space-separated expression table; entry `i` gets `ExprId(i)`. Codes: `n<s>` name,
/// `i<s>` integer literal, `+<l>,<r>` and `*<l>,<r>` binary, `b<stmt>,<tail>` block,
/// `c<f>[,<arg>]` call with zero or one argument, `l<p>,<body>` lambda with one parameter.
fn exprs(code: &str) -> Vec<Expr> {
    let decode = |w: &str| {
        let n: Vec<u32> = w[1..].split(',').filter_map(|x| x.parse().ok()).collect();
        let (a, b) = (n[0], n.get(1).copied().unwrap_or(0));
        let arg = |v: &u32| CallArg {
            label: None,
            value: Some(ExprId(*v)),
            span: sp0(),
        };
        let bin = |op| Expr::Binary {
            op,
            lhs: ExprId(a),
            rhs: ExprId(b),
        };
        match &w[..1] {
            "n" => Expr::Name(SymId(a)),
            "i" => Expr::Int(SymId(a)),
            "+" => bin(BinOp::Add),
            "*" => bin(BinOp::Mul),
            "b" => Expr::Block {
                stmts: vec![StmtId(a)],
                tail: Some(ExprId(b)),
            },
            "c" => Expr::Call {
                callee: ExprId(a),
                args: n[1..].iter().map(arg).collect(),
            },
            _ => Expr::Lambda {
                params: vec![prm(a, false, None)],
                body: ExprId(b),
            },
        }
    };
    code.split_whitespace().map(decode).collect()
}

fn prm(name: u32, positional: bool, ty: Option<u32>) -> Param {
    Param {
        positional,
        name: SymId(name),
        ty: ty.map(TypeId),
        default: None,
        span: sp0(),
    }
}

fn fun(local: bool, name: u32, params: Vec<Param>, ret: Option<u32>, body: u32) -> Decl {
    Decl::Function {
        local,
        name: SymId(name),
        params,
        ret_ty: ret.map(TypeId),
        body: ExprId(body),
        tests: Vec::new(),
    }
}

/// Bind targets; `None` is a wildcard.
fn targets(names: &[Option<u32>]) -> Vec<BindTarget> {
    let one = |n: &Option<u32>| n.map_or(BindTarget::Wild, |i| BindTarget::Name(SymId(i)));
    names.iter().map(one).collect()
}

/// Top-level bind (`bind` in `tests/probe_resolve.zed`).
fn bind(names: &[Option<u32>], value: u32) -> Decl {
    Decl::Bind {
        local: false,
        targets: targets(names),
        ty: None,
        value: ExprId(value),
    }
}

/// Statement `<name> = <value>` in a block.
fn bind_stmt(name: u32, value: u32) -> Stmt {
    Stmt::Bind {
        local: false,
        targets: targets(&[Some(name)]),
        ty: None,
        value: ExprId(value),
    }
}

fn signature(name: u32, ty: u32) -> Decl {
    Decl::Signature {
        local: false,
        name: SymId(name),
        ty: TypeId(ty),
    }
}

fn structure(name: u32, fields: Vec<StructField>) -> Decl {
    Decl::Struct {
        local: false,
        name: SymId(name),
        type_params: Vec::new(),
        fields,
    }
}

/// The fold of `text_checksum` in `tests/util.zed`.
fn checksum(s: &str) -> i64 {
    s.bytes()
        .fold(0, |acc, b| (acc * 31 + i64::from(b)) & 0x7FFF_FFFF)
}

/// Mirror of `export_fixture` in `tests/probe_export.zed`, one node per line as in the Zed fixture.
#[rustfmt::skip]
fn export_fixture() -> (AstArena, Vec<DeclId>) {
    let ex = exprs("n2 n3 +0,1 n5 i22 *3,4 b0,5 n8 i23 i22 n16 n17 i23 i22 i23 b1,14 n25 n18 n21 \
        c17,18 n21 l21,20");
    let fld = |n: u32, default: Option<u32>| StructField::Typed {
        local: false, name: SymId(n), ty: TypeId(0), default: default.map(ExprId), span: sp0(),
    };
    let inline = Annot { name: SymId(0), args: Vec::new(), has_parens: false, span: sp0() };
    let t_param = TypeParamDecl { positional: true, name: SymId(11), span: sp0() };
    let key = IndexKey::Bound { name: SymId(16), iter: ExprId(11), span: sp0() };
    let target = PushTarget { path: vec![SymId(15)], port: None, keys: vec![ExprId(12)] };
    let (int_ty, ab) = (Some(0), vec![prm(2, true, Some(0)), prm(3, false, Some(0))]);
    let decls = vec![
        fun(false, 1, ab, int_ty, 6),
        Decl::Annotated { annots: vec![inline], decl: DeclId(0) },
        Decl::Method {
            local: false, receiver: SymId(6), name: SymId(7), params: vec![prm(8, false, int_ty)],
            ret_ty: Some(TypeId(0)), body: ExprId(7), tests: Vec::new(),
        },
        structure(6, vec![fld(5, None), fld(9, Some(8))]),
        Decl::TypeAlias {
            local: false, name: SymId(10), type_params: vec![t_param], ty: TypeId(1),
        },
        bind(&[Some(12), None, Some(13)], 9),
        signature(14, 0),
        Decl::IndexedDef {
            local: false, name: SymId(15), keys: vec![key], value: ExprId(10),
            boundaries: Vec::new(),
        },
        Decl::Push { target, value: ExprId(13) },
        fun(false, 24, Vec::new(), int_ty, 15),
        fun(true, 18, vec![prm(25, false, int_ty)], int_ty, 16),
        fun(false, 19, vec![prm(21, false, int_ty)], int_ty, 19),
        fun(false, 20, Vec::new(), None, 21),
    ];
    let stmts = vec![bind_stmt(5, 2), Stmt::Decl(DeclId(8))];
    let top = [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12].map(DeclId).to_vec();
    (arena_from(ex, &[4, 11], stmts, decls), top)
}

/// Mirror of `probe_export`: `name:kind:hex;` per summary, then `@` and the unit address.
fn rust_probe_export() -> String {
    let (arena, top) = export_fixture();
    let it = intern_names(EXPORT_NAMES);
    let sums = compute_export_summaries(&arena, &top, &it);
    let one = |e: &ExportSummary| format!("{}:{}:{};", e.name, e.kind, e.digest.to_hex());
    let body: String = sums.iter().map(one).collect();
    let addr = compute_unit_export_address(&arena, &top, &it).to_hex();
    format!("{body}@{addr}")
}

/// Mirror of `resolve_fixture` in `tests/probe_resolve.zed`.
fn resolve_fixture() -> (AstArena, Vec<DeclId>) {
    let ex = exprs("i7 n2 i7 i7 i7 i7 b0,5 n9 n10 c7,8");
    let decls = vec![
        bind(&[Some(1)], 0),
        fun(false, 3, Vec::new(), Some(0), 1),
        bind(&[Some(4)], 2),
        bind(&[Some(4)], 3),
        fun(false, 11, Vec::new(), Some(0), 6),
        signature(12, 1),
        structure(8, Vec::new()),
        structure(8, Vec::new()),
        fun(false, 13, Vec::new(), Some(0), 9),
    ];
    let top = (0..9).map(DeclId).collect();
    (arena_from(ex, &[0, 6], vec![bind_stmt(5, 4)], decls), top)
}

/// Mirror of `render_resolve_error` in `tests/probe_resolve.zed`.
fn rust_render_resolve_error(it: &StringInterner, e: &ResolveError) -> String {
    use ResolveError as R;
    let nm = |s: &SymId| it.resolve(*s).unwrap_or("");
    let ns = |n: &Namespace| match n {
        Namespace::Value => "value",
        Namespace::Type => "type",
        Namespace::Unit => "unit",
    };
    match e {
        R::DuplicateBinding(n) => format!("dupbind:{}", nm(n)),
        R::UnboundName(n) => format!("unbound:{}", nm(n)),
        R::UnresolvedName {
            name: n,
            namespace: s,
            span,
            suggestions: sg,
        } => {
            let one = |t: &TypoSuggestion| format!("{}/{}", nm(&t.name), t.distance);
            let sg: Vec<String> = sg.iter().map(one).collect();
            let (ns, n, sp, sg) = (ns(s), nm(n), rust_sp(*span), sg.join(","));
            format!("unresolved:{ns}:{n}@{sp}[{sg}]")
        }
        R::DuplicateDef {
            name: n,
            namespace: s,
            first: a,
            second: b,
        } => format!("dupdef:{}:{}@{},{}", ns(s), nm(n), rust_sp(*a), rust_sp(*b)),
        R::UnusedBinding { name, span } => format!("unused:{}@{}", nm(name), rust_sp(*span)),
        _ => "other".to_owned(),
    }
}

/// Mirror of `probe_resolve`: each resolution error rendered and followed by `;`, in order.
fn rust_probe_resolve() -> String {
    let (arena, top) = resolve_fixture();
    let mut it = intern_names(RESOLVE_NAMES);
    let prelude = PreludeConfig::standard(&mut it);
    let unit = resolve_unit(&arena, &top, &it, &prelude);
    let render = |e| rust_render_resolve_error(&it, e) + ";";
    unit.errors.iter().map(render).collect()
}

/// Mirror of `probe_cycles` and `render_cycle`: units `a`..`d`, imports `a -> b -> c -> a` and
/// `d -> d`, each report as `ids|paths|spans|multi-or-self;`.
fn rust_probe_cycles() -> String {
    let it = &intern_names(GRAPH_NAMES);
    let mut g = UnitGraph::new();
    for i in 0..4 {
        g.add_unit(vec![SymId(i)]);
    }
    for (src, dst, lo) in [(0, 1, 10), (1, 2, 11), (2, 0, 12), (3, 3, 13)] {
        let spec = ImportSpec {
            path: vec![SymId(dst)],
            target: ImportTarget::Unit { alias: None },
            pin: None,
            span: node_span(lo),
        };
        g.add_import(UnitId(src), spec);
    }
    let render = |rep: &ImportCycleReport| {
        let ids: Vec<String> = rep.cycle.iter().map(|u| u.0.to_string()).collect();
        let dotted = |p: &Vec<SymId>| format_dotted_path(p, it);
        let paths: Vec<String> = rep.paths.iter().map(dotted).collect();
        let spans: Vec<String> = rep.edge_spans.iter().map(|s| rust_sp(*s)).collect();
        let flag = if rep.is_self_import { "self" } else { "multi" };
        let (ids, paths, spans) = (ids.join(","), paths.join(">"), spans.join(","));
        format!("{ids}|{paths}|{spans}|{flag};")
    };
    let reps = canonical_import_cycles(&g, it);
    reps.iter().map(render).collect()
}

/// Mirror of `grant_unit`: optional `import <imp>.{<item>}`, then `<name>() -> int = <callee>()`.
fn grant_unit(imp: Option<u32>, item: u32, name: u32, callee: u32) -> (AstArena, Vec<DeclId>) {
    let mut decls = Vec::new();
    if let Some(imp) = imp {
        decls.push(Decl::Import {
            path: vec![SymId(imp)],
            kind: ImportKind::Selective {
                names: vec![SymId(item)],
            },
            pin: None,
        });
    }
    decls.push(fun(false, name, Vec::new(), Some(0), 1));
    let top = (0..decls.len() as u32).map(DeclId).collect();
    let ex = exprs(&format!("n{callee} c0"));
    (arena_from(ex, &[11], Vec::new(), decls), top)
}

/// Mirror of `render_violation` in `tests/probe_graph.zed`.
fn rust_render_violation(v: &GrantViolation) -> String {
    let (chain, sp) = (v.call_chain.join(">"), rust_sp(v.span));
    let denier = v.denying_package.as_deref().unwrap_or("-");
    let (unit, path, cap, decl) = (v.unit.0, &v.unit_path, &v.capability, &v.decl_name);
    format!(
        "{unit}:{path}:{cap}:{decl}:{chain}@{sp}:{denier}:{};",
        v.suggested_grant_line
    )
}

/// Mirror of `probe_grants`: the chain `app.main -> geo.area -> io.read -> now()` across three
/// packages (`io` and `geo` are dependencies), with the root grant `<target>: clock`.
fn rust_probe_grants(target: &str, policy: GrantPolicy) -> Result<String, Box<dyn Error>> {
    let mut it = intern_names(GRAPH_NAMES);
    let prelude = PreludeConfig::standard(&mut it);
    let units = [
        grant_unit(None, 0, 7, 10),
        grant_unit(Some(4), 7, 8, 7),
        grant_unit(Some(5), 8, 9, 8),
    ];
    let (mut g, empty) = (UnitGraph::new(), PackageManifest::default());
    let paths = [["io".to_owned()], ["geo".to_owned()], ["app".to_owned()]];
    let (mut ws_in, mut inputs) = (Vec::new(), Vec::new());
    for (i, ((arena, top_decls), path)) in (0..).zip(units.iter().zip(&paths)) {
        let unit = g.add_unit(vec![SymId(4 + i)]);
        ws_in.push(WorkspaceUnitInput {
            unit,
            arena,
            top_decls,
        });
        let (own_manifest, is_dependency) = ((i < 2).then_some(&empty), i < 2);
        inputs.push(UnitGrantInput {
            unit,
            path,
            arena,
            top_decls,
            own_manifest,
            package_id: 2 - i,
            is_dependency,
            is_prelude: false,
        });
    }
    let ws = resolve_workspace(&mut g, &ws_in, &it, &prelude);
    let grant = GrantEntry {
        target: vec![target.to_owned()],
        capabilities: [Capability::Named("clock".into())].into(),
        span: sp0(),
    };
    let root = PackageManifest {
        grants: vec![grant],
        ..PackageManifest::default()
    };
    let vs = check_package_grants(UnitId(2), Some(&root), policy, &g, &ws, &inputs, &it);
    Ok(vs.iter().map(rust_render_violation).collect())
}

/// Mirror of `probe_graph`: the cycles, then the four grant cases, joined with `/`.
fn rust_probe_graph() -> Result<String, Box<dyn Error>> {
    let (deps, all) = (GrantPolicy::DependenciesOnly, GrantPolicy::AllNonPrelude);
    let mut out = rust_probe_cycles();
    for (target, policy) in [("geo", deps), ("geo", all), ("io", deps), ("io", all)] {
        out += &format!("/{}", rust_probe_grants(target, policy)?);
    }
    Ok(out)
}

#[test]
fn differential_export_hash_tags_and_unit_address() -> TestRes {
    // Per-declaration digests cover tags 0x01..0x0B, 0x20/0x21, 0xA0, and 0xE5; the unit address
    // adds 0xE1.
    let want = rust_probe_export();
    assert_eq!(want.matches(';').count(), 11, "export summaries: {want}");
    let j = JitHarness::compile("tests/probe_export.zed")?;
    assert_eq!(j.call_strs("probe_export", &[])?, want);
    Ok(())
}

#[test]
fn differential_resolution_errors_and_typo_suggestions() -> TestRes {
    let want = rust_probe_resolve();
    let parts = "unresolved:value:countr@|[counter/1]|dupdef:value:dup@|dupdef:type:S@|\
        unused:unused@|unresolved:type:Tpo@|unresolved:value:prnt@";
    for part in parts.split('|') {
        assert!(want.contains(part), "missing `{part}` in {want}");
    }
    let j = JitHarness::compile("tests/probe_resolve.zed")?;
    assert_eq!(j.call_strs("probe_resolve", &[])?, want);
    Ok(())
}

#[test]
fn differential_import_cycles_and_transitive_grant_violations() -> TestRes {
    let want = rust_probe_graph()?;
    for part in [
        "|multi;",
        "|self;",
        ":port(Clock):read:main>geo.area>io.read@",
    ] {
        assert!(want.contains(part), "missing `{part}` in {want}");
    }
    let j = JitHarness::compile("tests/probe_graph.zed")?;
    assert_eq!(j.call_strs("probe_graph", &[])?, want);
    Ok(())
}

fn opt_or_dash(v: Option<&str>) -> &str {
    v.unwrap_or("-")
}

fn rust_render_grants(entries: &[GrantEntry]) -> String {
    let mut out = String::new();
    for g in entries {
        let caps: Vec<String> = g.capabilities.iter().map(Capability::to_string).collect();
        out.push_str(&format!("{}={};", g.target.join("."), caps.join(",")));
    }
    out
}

fn rust_render_err(e: &ManifestError) -> String {
    use ManifestError as M;
    let (head, span) = match e {
        M::Syntax { .. } => return "syntax".to_owned(),
        M::NonBindDecl { span } => ("nonbind".to_owned(), span),
        M::UnknownKey {
            key,
            span,
            suggestion,
        } => (
            format!("unknown:{key}:{}", opt_or_dash(suggestion.as_deref())),
            span,
        ),
        M::DuplicateKey { key, first, second } => {
            return format!("dup:{key}@{},{}", rust_sp(*first), rust_sp(*second));
        }
        M::NonStringLiteral { key, span } => (format!("nonstr:{key}"), span),
        M::InvalidGrant { detail, span } => (format!("grant:{detail}"), span),
        M::InvalidPrelude { value, span } => (format!("prelude:{value}"), span),
        M::InvalidOption { detail, span } => (format!("option:{detail}"), span),
        M::InvalidCprefix { value, span } => (format!("cprefix:{value}"), span),
        M::InvalidLibrary { detail, span } => (format!("library:{detail}"), span),
    };
    format!("{head}@{}", rust_sp(*span))
}

/// Renders an error list as `err:` followed by `item;` for each error.
fn rust_errs<E>(errs: &[E], render: fn(&E) -> String) -> String {
    let items: String = errs.iter().map(|e| render(e) + ";").collect();
    format!("err:{items}")
}

fn rust_probe_manifest(src: &str, target: &str) -> String {
    let m = match parse_manifest(FileId(0), src) {
        Ok(m) => m,
        Err(errs) => return rust_errs(&errs, rust_render_err),
    };
    let mut libs = String::new();
    for l in &m.libraries {
        let file = l.targets.get(target).map_or("-", String::as_str);
        libs.push_str(&format!("{}[{target}]={file};", l.name));
    }
    let prelude = m.prelude.map_or_else(|| "-".into(), |p| p.join("."));
    let compiler = opt_or_dash(m.compiler.as_deref());
    let cprefix = opt_or_dash(m.cprefix.as_deref());
    let version = opt_or_dash(m.version.as_deref());
    let (options, grants) = (m.options.join(","), rust_render_grants(&m.grants));
    format!(
        "ok:prelude={prelude} compiler={compiler} options={options} cprefix={cprefix} \
         version={version} grants={grants} libs={libs}"
    )
}

/// Asserts that the one-string probe `fn_name` returns `want(item)` for every `|`-separated item;
/// a leading `|` yields the empty input.
fn check_corpus(j: &JitHarness, name: &str, items: &str, want: impl Fn(&str) -> String) -> TestRes {
    for raw in items.split('|') {
        assert_eq!(j.call_strs(name, &[raw])?, want(raw), "{name}({raw:?})");
    }
    Ok(())
}

fn ok_or_err<T, E: std::fmt::Display>(r: Result<T, E>, ok: impl Fn(T) -> String) -> String {
    r.map_or_else(|e| format!("err:{e}"), |v| format!("ok:{}", ok(v)))
}

#[test]
fn differential_manifest_grants_names_and_capabilities() -> TestRes {
    let j = JitHarness::compile("tests/probe_manifest.zed")?;
    let dotted = "|a|a.b.c|a..b|.a|a.|A.b|a.1b|a.b_c| a.b |prelude.core|a.b-c|_x.y|a b";
    check_corpus(&j, "probe_dotted", dotted, |raw| {
        ok_or_err(parse_dotted_name(raw), |segs| segs.join("|"))
    })?;
    let names = "|a|A|_a|a1|1a|a_b|ab-c|é|if|zZ9_|_";
    check_corpus(&j, "probe_name", names, |s| {
        u8::from(is_valid_zed_name(s)).to_string()
    })?;

    // `~` stands for a newline inside the triple-quoted item.
    let escapes =
        r#""abc"|"a\nb"|"\t\\\""|"""multi~line"""|"\u{1F600}"|"\q"|abc|"unterminated|""|"\r\0""#;
    check_corpus(&j, "probe_unescape", &escapes.replace('~', "\n"), |raw| {
        ok_or_err(unescape_zed_string(raw), |s| s)
    })?;
    let caps = "|stdio| fs |clock|foreign(libc)|store(db)|port(Socket)|port()|foreign(1x)|Bad|\
        store(a b)|port(Files|env";
    check_corpus(&j, "probe_capability", caps, |raw| {
        ok_or_err(Capability::parse(raw), |c| c.to_string())
    })?;

    let builtins = "print|println|eprint|eprintln|readLine|readFile|writeFile|openFile|\
        deleteFile|removeFile|mkdir|rmdir|readDir|now|wallTime|monotonicNow|systemZone|sleep|\
        clock|randomBytes|connect|listen|spawn|run|osSpawn|getEnv|envVar|Print||map";
    check_corpus(&j, "probe_builtin_cap", builtins, |name| {
        builtin_call_capability(name).map_or_else(|| "<none>".into(), |c| c.to_string())
    })?;

    let grants = format!(
        "|app: stdio|app.net: net, fs; lib: foreign(libc)|x|a: |a.b: store(db), port(Stdout)|\
         A: stdio|a: bogus(x)|a: stdio, stdio, fs| ; a: stdio ;|a..b: stdio|\
         a: clock, port(Clock), rand|geo.io: stdio; geo: clock|{GRANTS_SRC}"
    );
    check_corpus(&j, "probe_grants", &grants, |input| {
        ok_or_err(parse_grants_str(input, Span::synthetic()), |es| {
            rust_render_grants(&es)
        })
    })?;
    check_corpus(&j, "probe_grant_ops", &grants, rust_grant_ops)?;

    // `|`-separated manifest corpus; item 1 is the empty manifest.
    let manifests = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"zedr\";\n\
        options = \"selfhost, deterministic\";\n||\
        prelude = \"std.prelude\";\ngrants = \"app: stdio; app.net: port(Socket)\";\n|\
        libraries = \"m: x86_64-linux = libm.so.6, aarch64-linux = libm.so\";\ncprefix = \"geo\";|\
        verison = \"1.0.0\";\n|version = \"1\";\nversion = \"2\";\n|version = 1;\n|cprefix = \"Geo\";\n|\
        grants = \"app\";\n|prelude = \"a..b\";\n|options = \"fast,,x\";\n|\
        libraries = \"c: x86_64-linux = libc.so\";\n|f() -> int = 1;\n|version = ;\n|\
        local version = \"1\";\n|struct S { a: int }\nversion = \"1\";\n|g() -> int { 1 }\ncprefix = \"g\";|\
        options = \" fast , counting \";\nversion = \"\"\"0.2\"\"\";\n";
    for src in manifests.split('|') {
        for target in ["x86_64-linux", "riscv64-linux"] {
            let got = j.call_strs("probe_manifest", &[src, target])?;
            let want = rust_probe_manifest(src, target);
            assert_eq!(got, want, "parse_manifest({src:?}, {target})");
        }
    }
    Ok(())
}

/// Mirror of `probe_grant_ops`: the grant line adding `clock` to `geo.io`, `|`, and the number of
/// capabilities granted to unit `geo.io`; `err` when the grants do not parse.
fn rust_grant_ops(input: &str) -> String {
    let Ok(grants) = parse_grants_str(input, Span::synthetic()) else {
        return "err".to_owned();
    };
    let pm = PackageManifest {
        grants,
        ..PackageManifest::default()
    };
    let n = pm.granted_for_unit(&["geo".into(), "io".into()]).len();
    let line = pm.format_grant_addition("geo.io", &Capability::Named("clock".into()));
    format!("{line}|{n}")
}

/// Mirror of the `main` of `tests/probe_manifest.zed`.
fn rust_manifest_main() -> Result<String, Box<dyn Error>> {
    let cap = builtin_call_capability("connect").ok_or("no capability")?;
    Ok(format!("{}{cap}", rust_grant_ops(GRANTS_SRC)))
}

/// Mirror of `byte_entries()` in `tests/probe_pins.zed`.
fn rust_byte_entries() -> Vec<PackageByteEntry> {
    let e = |p: &str, kind, content: &[u8]| PackageByteEntry {
        rel_path: p.to_owned(),
        kind,
        content: content.to_vec(),
    };
    let (file, link) = (ByteEntryKind::File, ByteEntryKind::Symlink);
    vec![
        e("src/b.zed", file, &[98, 10]),
        e("src/a.zed", file, &[97]),
        e("link", link, &[115, 114, 99]),
        e("src/a.zed", link, &[]),
        e("src/a.zed", file, &[0, 255]),
        e("", file, &[]),
    ]
}

fn rust_render_pin_err(e: &PinParseError) -> String {
    use PinParseError as P;
    let (head, span) = match e {
        P::MalformedLine { line, span, detail } => (format!("malformed:{line}:{detail}"), span),
        P::InvalidDigest { line, span, raw } => (format!("digest:{line}:{raw}"), span),
        P::DuplicateEntry {
            kind,
            key,
            first_line: a,
            second_line: b,
            span,
        } => (format!("dup:{kind}:{key}:{a}:{b}"), span),
    };
    format!("{head}@{}", rust_sp(*span))
}

fn rust_probe_pins(text: &str) -> String {
    match PinFile::parse(FileId(0), text) {
        Ok(pf) => format!("ok:{}", pf.format_canonical()),
        Err(errs) => rust_errs(&errs, rust_render_pin_err),
    }
}

/// `|`-separated pin file corpus; item 2 is also the pin file of `main` in `tests/probe_pins.zed`.
fn pin_corpus() -> String {
    let (h1, h2) = ("0123456789abcdef".repeat(4), "fedcba9876543210".repeat(4));
    let up = h1.to_ascii_uppercase();
    format!(
        "|unit {h1} app.main\n|prelude {h2} prelude.core\nunit {h1} b.unit\nunit {h2} a.unit\n\
         bytes {h1} dep\n|file {h1} src/x.zed\r\nunit {h2} z\r\n|unit {h1} app\nunit {h2} app\n|\
         unit abc app\n|unit\n|bogus {h1} x\n|unit {up} app\n|\nunit {h1} a\n\n|unit  {h1} a\n|\
         unit {h1} a b\n|# comment\nunit {h1} a"
    )
}

#[test]
fn differential_pins_hex_and_byte_hashing() -> TestRes {
    let j = JitHarness::compile("tests/probe_pins.zed")?;
    check_corpus(&j, "probe_pins", &pin_corpus(), rust_probe_pins)?;

    let h1 = "0123456789abcdef".repeat(4);
    let (up, h63, zeros) = (h1.to_ascii_uppercase(), &h1[..63], "0".repeat(64));
    let hexes = format!("{h1}|{up}|{h63}|{h1}0|{h63}g||{zeros}");
    check_corpus(&j, "probe_hex", &hexes, |raw| {
        parse_strict_lowercase_hex(raw).map_or_else(|| "<none>".to_owned(), |d| d.to_hex())
    })?;

    let entries = rust_byte_entries();
    for n in 0..=entries.len() {
        let got = j.call("probe_bytes", &[Value::Int(Int::from(n as i64))])?;
        let want = Value::Str(hash_package_byte_entries(&entries[..n]).to_hex());
        assert_eq!(got, want, "hash_package_byte_entries(first {n})");
    }
    Ok(())
}

/// Mirror of `probe_pins` on its `main` inputs: all byte entries, then pin corpus item 2.
fn rust_pins_main() -> String {
    let bytes = hash_package_byte_entries(&rust_byte_entries()).to_hex();
    let pins = pin_corpus().split('|').nth(2).map(rust_probe_pins);
    format!("{bytes}{}", pins.unwrap_or_default())
}

/// Mirror of `probe_tables` in `tests/probe_prelude.zed`.
fn rust_prelude_tables() -> String {
    let unit_names: Vec<&str> = EMBEDDED_PRELUDE_UNITS.iter().map(|u| u.path[1]).collect();
    [
        STANDARD_PRELUDE_TYPES.join(","),
        STANDARD_PRELUDE_FUNCS.join(","),
        EMBEDDED_PRELUDE_TYPE_NAMES.join(","),
        EMBEDDED_PRELUDE_STRUCT_NAMES.join(","),
        EMBEDDED_PRELUDE_EXPORT_NAMES.join(","),
        MANIFEST_KEYS.join(","),
        unit_names.join(","),
    ]
    .join(";")
}

#[test]
fn differential_prelude_tables_bundle_hash_and_exported_names() -> TestRes {
    let j = JitHarness::compile("tests/probe_prelude.zed")?;
    assert_eq!(j.call_strs("probe_tables", &[])?, rust_prelude_tables());

    // The Zed loader parses through the header-only `deps/mini_parse.zed`, so per-unit export
    // addresses differ from Rust's full-parse addresses. Feed Rust's addresses into the Zed bundle
    // hash to check the framing, and compare the header-derived export name sets directly.
    let mut interner = StringInterner::new();
    let loaded = load_embedded_prelude(&mut interner, 0);
    let addrs: Vec<String> = loaded
        .units
        .iter()
        .map(|u| u.export_address.to_hex())
        .collect();
    let mut args: Vec<&str> = EMBEDDED_PRELUDE_UNITS.iter().map(|u| u.source).collect();
    let names = j.call_strs("probe_names", &args)?;
    let want_names = loaded.exported_names(&interner).join(",");
    assert_eq!(names, want_names, "exported names");
    let joined = addrs.join(",");
    args.push(&joined);
    let bundle = j.call_strs("probe_bundle", &args)?;
    assert_eq!(bundle, loaded.content_hash.to_hex(), "prelude bundle hash");
    assert_eq!(bundle, compute_embedded_prelude_hash().to_hex());
    Ok(())
}

/// Audits a stripped AOT ELF: under 1 MB, no compiler symbols, no debug bytes, no RPATH.
fn audit_stripped_elf(tag: &str, elf_bytes: &[u8]) -> TestRes {
    // `check_standalone_elf` fails on any denylisted symbol and on a size at or above the limit.
    let limit = Some(MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(elf_bytes, COMPILER_SYMBOL_DENYLIST, limit)?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] retained debug bytes");
    assert!(
        extract_elf_rpaths(elf_bytes)?.is_empty(),
        "[{tag}] unexpected RPATH/RUNPATH"
    );
    Ok(())
}

/// Runs the in-tree probe `rel` four ways (kernel, JIT before and after PE, AOT), asserts that its
/// `main` returns the checksum of the Rust rendering `want`, and audits the stripped AOT ELF.
fn assert_four_way_and_aot_under_1mb(rel: &str, want: &str) -> TestRes {
    let expected = format!("int:{}", checksum(want));
    let linked = link_in_tree(rel)?;
    let oracle = OracleConfig::default();
    let rep = verify_differential_with_mode(rel, &linked, &oracle, SyntaxMode::DotAssign)
        .map_err(|e| format!("[{rel}] {e:?}"))?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected, "[{rel}] output mismatch");
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{rel}] AOT size"
    );

    let unit = compile_dot(rel, &linked)?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected);
    assert_eq!(jit_out.live_objects, 0);

    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(rel.replace(['/', '.'], "_"));
    let built = build_aot(&unit, &BuildConfig::new(out))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    fs::remove_file(&built.binary.path)?;
    audit_stripped_elf(rel, &elf_bytes)
}

macro_rules! four_way_tests {
    ($($name:ident: $rel:literal => $want:expr;)*) => {
        $(
            #[test]
            fn $name() -> TestRes {
                assert_four_way_and_aot_under_1mb($rel, &$want)
            }
        )*
    };
}

four_way_tests! {
    four_way_import_cycles_and_stripped_aot_elf: "tests/probe_graph.zed" => rust_probe_cycles();
    four_way_manifest_and_stripped_aot_elf: "tests/probe_manifest.zed" => rust_manifest_main()?;
    four_way_pins_and_stripped_aot_elf: "tests/probe_pins.zed" => rust_pins_main();
    four_way_prelude_and_stripped_aot_elf: "tests/probe_prelude.zed" => rust_prelude_tables();
}
