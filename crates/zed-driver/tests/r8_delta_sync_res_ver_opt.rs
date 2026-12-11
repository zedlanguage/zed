//! Post-Wave-2 & post-Phase-C-audit differential parity, corner-case, 4-way stripped AOT ELF
//! (`< 1 MB`, `0` debug bytes, `0` RPATH, `0` compiler symbols, `live_objects() == 0`), and
//! fail-closed negative-control suite for the mechanical selfhost delta sync of `zed-resolve`,
//! `zed-verify`, and `zed-opt` (`zed/selfhost/{resolve,verify,opt}`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    run_workspace_jit, verify_differential_with_mode,
};
use zed_intern::{StringInterner, SymId};
use zed_num::{Int, Rat};
use zed_opt::fold_plan::Determinism;
use zed_opt::fold_plan_lower::apply_fold_plans;
use zed_opt::symbolic::{BinderAssumptions, SymArena, SymCarrier, to_zir_region_with_math};
use zed_resolve::{
    Capability, PreludeInterface, builtin_call_capability, compute_interface_integrity_digest,
    compute_unit_export_address, embedded_prelude_unit_mask, is_embedded_prelude_export,
    is_embedded_prelude_unary_func, parse_manifest, visit_code_ident_tokens,
};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{AstArena, Decl, Expr, Param, RemapBinder, RemapClause, RemapOutLevel};
use zed_verify::cost_cert::{CostExpr, CostMonomial, CostTerm};
use zed_zir::par_fold_flags::ParFoldFlags;
use zed_zir::{
    ConstVal, EdgeFact, JvpMathCatalog, JvpMathOp, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const ALL_PKGS: [&str; 9] = [
    "resolve", "opt", "verify", "zir", "span", "hash", "ds", "intern", "num",
];

struct StagedSelfhost {
    root: PathBuf,
}

impl StagedSelfhost {
    fn new(tag: &str, pkgs: &[&str]) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root =
            std::env::temp_dir().join(format!("zed-delta-sync-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
        for &pkg in pkgs {
            copy_zed_tree(&selfhost.join(pkg), &selfhost, &root)?;
        }
        Ok(Self { root })
    }

    fn write_entry(&self, name: &str, src: &str) -> Result<PathBuf, Box<dyn Error>> {
        let path = self.root.join(name);
        fs::write(&path, src)?;
        Ok(path)
    }

    fn mutate(&self, rel: &str, from: &str, to: &str) -> TestRes {
        let path = self.root.join(rel);
        let src = fs::read_to_string(&path)?;
        assert_eq!(src.matches(from).count(), 1, "{rel}: unique mutation site");
        fs::write(&path, src.replacen(from, to, 1))?;
        Ok(())
    }
}

impl Drop for StagedSelfhost {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn copy_zed_tree(dir: &Path, base: &Path, dst_root: &Path) -> TestRes {
    for ent in fs::read_dir(dir)? {
        let p = ent?.path();
        if p.is_dir() {
            copy_zed_tree(&p, base, dst_root)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            let dst = dst_root.join(p.strip_prefix(base)?);
            fs::create_dir_all(dst.parent().ok_or("no parent dir")?)?;
            fs::copy(&p, &dst)?;
        }
    }
    Ok(())
}

fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn run_staged_jit(tag: &str, pkgs: &[&str], src: &str) -> Result<String, Box<dyn Error>> {
    let ws = StagedSelfhost::new(tag, pkgs)?;
    let entry = ws.write_entry("driver.zed", src)?;
    let out = run_workspace_jit(&entry, dot_pkg_cfg(), &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "[{tag}] Perceus RC leak");
    Ok(out.surface)
}

fn assert_4way_elf(tag: &str, pkgs: &[&str], src: &str, expected: &str) -> TestRes {
    let ws = StagedSelfhost::new(tag, pkgs)?;
    let entry = ws.write_entry("four_way.zed", src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_cfg())?;
    assert!(
        !loaded.has_errors(),
        "[{tag}] load errors:\n{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "{tag}");
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical, "{tag}");
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical, "{tag}");
    assert!(rep.max_check_executions <= 1, "{tag}: check re-ran");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: >=1MB"
    );

    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile diags:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.surface, expected, "[{tag}] Rust != Pure-Zed");
    assert_eq!(jit_out.canonical, rep.aot_canonical, "[{tag}] JIT != AOT");
    assert_eq!(jit_out.live_objects, 0, "[{tag}] Perceus RC leak");

    let bin = ws.root.join("delta_sync_aot_bin");
    let built = build_aot(&unit, &BuildConfig::new(&bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(
        elf.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: ELF >=1MB"
    );
    assert_eq!(audit.debug_bytes, 0, "{tag}: debug bytes != 0");
    assert_eq!(elf.debug_bytes, 0, "{tag}: elf debug bytes != 0");
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty(), "{tag}: RPATH");
    let compiler = ["zed_syntax", "zed_check", "cranelift"];
    let bad: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| compiler.iter().any(|c| n.contains(c)))
        .collect();
    assert!(bad.is_empty(), "{tag}: compiler symbols {bad:?}");
    eprintln!(
        "[r8_delta_sync_elf] {tag}: stripped={} B debug={} B live_objects=0",
        elf.total_bytes, audit.debug_bytes
    );
    Ok(())
}

const RESOLVE_DELTA_PROBE: &str = r#"//! Differential parity probe for synced `zed/selfhost/resolve/` deltas.
import hash.digest.{digest_eq};
import resolve.deps.arr.{get_int};
import resolve.deps.ast.{ast_arena_new, ast_push_decl, ast_push_expr, ast_push_pat, ast_push_type, ast_set_decl_param_pat, ast_set_expr_param_pat};
import resolve.deps.ast_decl.{AstDeclFunction, AstDeclInterface, AstDeclSignature, AstIfaceField, AstIfaceLaw, AstStructFieldImport};
import resolve.deps.ast_expr.{AstExprLambda, AstExprMethodCall, AstExprWithFacet, AstRemapBinder, AstRemapClause, AstRemapOutLevel};
import resolve.deps.ast_ops.{AstParam};
import resolve.deps.intern.{interner_intern, interner_new};
import resolve.deps.sort.{sorted_insert_unique_int};
import resolve.deps.spelling.{matches_folded};
import resolve.export_hash.{compute_unit_export_address};
import resolve.grants_caps_base.{builtin_call_capability, port_member_capability};
import resolve.lookup.{resolve_unit};
import resolve.manifest_model.{capability_canonical, capability_display};
import resolve.manifest_parse.{parse_libraries_str};
import resolve.prelude.{prelude_config_standard};
import resolve.prelude_interface.{prelude_interface_collect_transitive_decls, prelude_interface_contains_public_export, prelude_interface_contains_public_value, prelude_interface_decode_binary, prelude_interface_encode_binary, prelude_interface_from_units, prelude_interface_integrity_digest, prelude_interface_lookup_decls, prelude_interface_verify_sources};
import resolve.prelude_scan.{CodeIdentToken, collect_code_ident_tokens};
import resolve.prelude_tables.{embedded_prelude_unit_mask, is_decl_unary_callable, is_embedded_prelude_export, is_embedded_prelude_unary_func};
import resolve.walk_r7.{is_store_descriptor_facet};
import span.types.{byte_pos_new, file_id_new, span_new, span_synthetic};

local probe_prelude_iface() -> Utf8String {
  src = "f(x: int) -> int = x + 1;\ng(y: int) -> int = f(y);\n";
  specs: [([Utf8String], Utf8String, Utf8String)] = [(["prelude", "mini"], "prelude.mini", src)];
  iface = prelude_interface_from_units(specs, 0);
  bin = prelude_interface_encode_binary(iface);
  rt_ok = match prelude_interface_decode_binary(bin) {
    #err(_) -> false,
    #ok(dec) -> match prelude_interface_verify_sources(dec, specs) {
      #ok -> prelude_interface_contains_public_value(dec, "f") && prelude_interface_contains_public_export(dec, "g")
        && prelude_interface_lookup_decls(dec, "g").len == 1 && prelude_interface_collect_transitive_decls(dec, ["g"]).len == 2
        && digest_eq(dec.content_hash, iface.content_hash),
      #err(_) -> false,
    },
  };
  tampered = bin.set(15, bitXor(get_int(bin, 15, 0), 1)) else #outOfBounds -> [];
  tamper_bad = match prelude_interface_decode_binary(tampered) { #err(#piIntegrityMismatch(_, _)) -> true, _ -> false };
  bad_magic = bin.set(0, 65) else #outOfBounds -> [];
  magic_bad = match prelude_interface_decode_binary(bad_magic) { #err(#piInvalidMagic) -> true, _ -> false };
  bad_src = match prelude_interface_verify_sources(iface, [(["prelude", "mini"], "prelude.mini", "f(x: int) = x;")]) { #err(#piSourceHashMismatch(_, _, _)) -> true, _ -> false };
  tag_hex = prelude_interface_integrity_digest(bin.slice(0, bin.len - 32)).to_hex;
  (if rt_ok then "1" else "0") ++ (if tamper_bad then "1" else "0") ++ (if magic_bad then "1" else "0")
    ++ (if bad_src then "1" else "0") ++ ":" ++ show(tag_hex.byte_len)
}

local probe_scan_tables_caps() -> Utf8String {
  src = "// cmt a\n/* /* nested b */ c */ \"str d " ++ "$" ++ "{inside_x}\" #atom_e @ann_f alpha_1 + \"\"\"triple " ++ "$" ++ "{tri_y}\"\"\"";
  toks = collect_code_ident_tokens(src);
  joined = loop i {
    initial .out = ""; while i < toks.len;
    t = toks[i] else #outOfBounds -> CodeIdentToken(ident: "", start: 0, end: 0);
    out' = if i == 0 then t.ident else out ++ "," ++ t.ident;
  }.out;
  t_ok = is_embedded_prelude_export("cos") && is_embedded_prelude_export("batched_matmul")
    && is_embedded_prelude_export("gzip") && is_embedded_prelude_export("vfsList")
    && !is_embedded_prelude_export("not_a_prelude_sym") && is_embedded_prelude_unary_func("cos")
    && is_embedded_prelude_unary_func("vfsList") && !is_embedded_prelude_unary_func("matmul");
  mask = embedded_prelude_unit_mask(["cos", "gzip", "sanitize"]);
  pmu_m = match port_member_capability("pmu") { #none -> "none", c -> capability_display(c) };
  pmu_b = match builtin_call_capability("pmu_open") { #none -> "none", c -> capability_display(c) };
  net_b = match builtin_call_capability("netTcpConnect") { #none -> "none", c -> capability_display(c) };
  can_b = capability_display(capability_canonical(#capNamed("bench")));
  dup_rej = match parse_libraries_str("foo: x86_64 = a.so; foo: x86_64 = b.so;", span_synthetic()) { #libsErr(_) -> true, #libsOk(_) -> false };
  u_ok = matches_folded("Caf\u{00E9}_Var", "caf\u{00E9}var") && !matches_folded("Caf\u{00E9}_Var", "cafvar");
  si = sorted_insert_unique_int(sorted_insert_unique_int(sorted_insert_unique_int([], 30), 10), 20);
  s_ok = si.len == 3 && get_int(si, 0, -1) == 10 && get_int(si, 1, -1) == 20 && get_int(si, 2, -1) == 30;
  joined ++ "|" ++ (if t_ok && u_ok && s_ok then "1" else "0") ++ "|" ++ show(mask) ++ "|" ++ pmu_m ++ "|"
    ++ pmu_b ++ "|" ++ net_b ++ "|" ++ can_b ++ "|" ++ (if dup_rej then "1" else "0")
}

local probe_remap_r7() -> Utf8String {
  sp = span_new(file_id_new(0), byte_pos_new(0), byte_pos_new(1));
  (it1, s_f) = interner_intern(interner_new(), "f"); (it2, s_m) = interner_intern(it1, "m");
  (it3, s_k) = interner_intern(it2, "k"); (it4, s_v) = interner_intern(it3, "v");
  (it5, s_lbl) = interner_intern(it4, "rk"); a0 = ast_arena_new(#dotAssign);
  (a1, e_m) = ast_push_expr(a0, #exprName(s_m), sp); (a2, e_k) = ast_push_expr(a1, #exprName(s_k), sp);
  (a3, e_v) = ast_push_expr(a2, #exprName(s_v), sp);
  clause = AstRemapClause(source: e_m, key_binders: [AstRemapBinder(name: s_k, span: sp)], input_tupled: false, val_binder: AstRemapBinder(name: s_v, span: sp), out_keys: [AstRemapOutLevel(label: s_lbl, expr: e_k, span: sp)], output_tupled: false, val_label: #none, out_val: e_v, reducer: -1);
  (a4, e_rm) = ast_push_expr(a3, #exprRemap(clause), sp);
  (a5, d_f) = ast_push_decl(a4, #declFunction(AstDeclFunction(local_kw: false, name: s_f, params: [AstParam(name: s_m, ty: -1, default_expr: -1, is_pos: false, span: sp)], ret_ty: -1, body: e_rm, tests: [])), sp);
  addr = compute_unit_export_address(a5, [d_f], it5);
  (it6, s_store) = interner_intern(it5, "store"); (it7, s_parse) = interner_intern(it6, "parseText");
  (it8, s_g) = interner_intern(it7, "G"); (it9, s_base) = interner_intern(it8, "Base");
  (it10, s_ext) = interner_intern(it9, "Ext"); (it11, s_op) = interner_intern(it10, "op");
  (it12, s_p) = interner_intern(it11, "p"); (it13, s_int) = interner_intern(it12, "int");
  (a6, t_int) = ast_push_type(a5, #tyName([s_int]), sp);
  (a7, d_base) = ast_push_decl(a6, #declInterface(AstDeclInterface(local_kw: false, name: s_base, type_params: [], members: [#ifField(AstIfaceField(name: s_op, ty: t_int, span: sp))])), sp);
  (a8, e_op) = ast_push_expr(a7, #exprName(s_op), sp);
  (a9, d_ext) = ast_push_decl(a8, #declInterface(AstDeclInterface(local_kw: false, name: s_ext, type_params: [], members: [#ifImport(AstStructFieldImport(path: [s_base], args: [], span: sp)), #ifLaw(AstIfaceLaw(name: s_g, params: [], body: e_op, span: sp))])), sp);
  (a10, e_g) = ast_push_expr(a9, #exprName(s_g), sp);
  (a11, e_mc) = ast_push_expr(a10, #exprMethodCall(AstExprMethodCall(receiver: e_g, method: s_parse, args: [])), sp);
  (a12, e_wf) = ast_push_expr(a11, #exprWithFacet(AstExprWithFacet(base: e_mc, facet: s_store, args: [])), sp);
  (a13, pat_p) = ast_push_pat(a12, #patName(s_p), sp); (a14, e_p) = ast_push_expr(a13, #exprName(s_p), sp);
  (a15, e_lam) = ast_push_expr(a14, #exprLambda(AstExprLambda(params: [AstParam(name: s_p, ty: t_int, default_expr: -1, is_pos: false, span: sp)], body: e_p)), sp);
  a16 = ast_set_expr_param_pat(a15, e_lam, 0, pat_p);
  (a17, d_call) = ast_push_decl(a16, #declFunction(AstDeclFunction(local_kw: false, name: s_p, params: [AstParam(name: s_k, ty: t_int, default_expr: -1, is_pos: false, span: sp)], ret_ty: -1, body: e_wf, tests: [])), sp);
  a18 = ast_set_decl_param_pat(a17, d_call, 0, pat_p);
  (a19, d_sig) = ast_push_decl(a18, #declSignature(AstDeclSignature(local_kw: false, name: s_g, ty: t_int)), sp);
  (it14, pcfg) = prelude_config_standard(it13);
  res = resolve_unit(a19, [d_f, d_base, d_ext, d_sig, d_call], it14, pcfg);
  unary_ok = is_decl_unary_callable(a19, d_f);
  addr.to_hex.slice(0, 16) ++ ":" ++ (if is_store_descriptor_facet(it14, s_store) && unary_ok then "1" else "0") ++ ":" ++ show(res.errors.len)
}

main() -> Utf8String { probe_prelude_iface() ++ ";" ++ probe_scan_tables_caps() ++ ";" ++ probe_remap_r7() }
"#;

const RESOLVE_4WAY_ELF_PROBE: &str = r#"//! Focused `< 1 MB` 4-way AOT ELF probe for synced `resolve` codec, scan, tables, and caps.
import hash.digest.{digest_zero};
import resolve.grants_caps_base.{builtin_call_capability, port_member_capability};
import resolve.manifest_model.{capability_canonical, capability_display};
import resolve.prelude_interface.{prelude_interface_integrity_digest};
import resolve.prelude_interface_codec.{decode_interface};
import resolve.prelude_interface_enc.{encode_interface};
import resolve.prelude_interface_types.{
  PreludeDeclInterface, PreludeUnitInterface, prelude_interface_assemble,
};
import resolve.prelude_scan.{collect_code_ident_tokens};
import resolve.prelude_tables.{embedded_prelude_unit_mask, is_embedded_prelude_unary_func};

main() -> Utf8String {
  u = PreludeUnitInterface(
    path: ["prelude", "mini"], dotted: "prelude.mini", source_hash: digest_zero(),
    export_address: digest_zero(), public_values: ["f"], public_types: [], public_structs: [],
    unary_funcs: ["f"], local_values: [], local_types: [],
  );
  d = PreludeDeclInterface(
    unit_idx: 0, name: "f", kind: #pdkValue, is_local: false, is_unary: true,
    span_start: 0, span_end: 5, deps: [],
  );
  iface = prelude_interface_assemble(1, digest_zero(), [u], [d]);
  bin = encode_interface(iface);
  dec_ok = match decode_interface(bin) { #ok(x) -> x.decls.len == 1, #err(_) -> false };
  tag_hex = prelude_interface_integrity_digest(bin.slice(0, bin.len - 32)).to_hex;
  toks = collect_code_ident_tokens("// c\nalpha + \"x " ++ "$" ++ "{beta}\"");
  mask = embedded_prelude_unit_mask(["cos", "gzip"]);
  cap = match builtin_call_capability("pmu_open") { #none -> "", c -> capability_display(c) };
  pm = match port_member_capability("pmu") { #none -> "", c -> capability_display(c) };
  cb = capability_display(capability_canonical(#capNamed("bench")));
  (if dec_ok && is_embedded_prelude_unary_func("cos") then "1" else "0") ++ ":" ++ tag_hex.slice(0, 12)
    ++ ":" ++ show(toks.len) ++ ":" ++ show(mask) ++ ":" ++ cap ++ ":" ++ pm ++ ":" ++ cb
}
"#;

#[test]
fn resolve_delta_sync_differential_parity_and_4way_elf() -> TestRes {
    let mini_src = "f(x: int) -> int = x + 1;\ng(y: int) -> int = f(y);\n";
    let rust_iface =
        PreludeInterface::from_units(&[(&["prelude", "mini"], "prelude.mini", mini_src)], 0);
    let rust_bin = rust_iface.encode_binary();
    let rust_tag = compute_interface_integrity_digest(&rust_bin[..rust_bin.len() - 32]);
    assert_eq!(rust_tag.to_hex().len(), 64);
    let p1 = "1111:64";

    let scan_src = "// cmt a\n/* /* nested b */ c */ \"str d ${inside_x}\" #atom_e @ann_f alpha_1 + \"\"\"triple ${tri_y}\"\"\"";
    let mut toks = Vec::new();
    visit_code_ident_tokens(scan_src, |tok, _, _| toks.push(tok.to_owned()));
    assert!(is_embedded_prelude_export("cos") && is_embedded_prelude_unary_func("vfsList"));
    let mask = embedded_prelude_unit_mask(["cos", "gzip", "sanitize"]);
    let pmu_b = builtin_call_capability("pmu_open")
        .ok_or("pmu_open")?
        .to_string();
    let net_b = builtin_call_capability("netTcpConnect")
        .ok_or("netTcpConnect")?
        .to_string();
    let can_b = Capability::Named("bench".to_owned())
        .canonical()
        .to_string();
    assert!(
        parse_manifest(
            FileId(0),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\nlibraries = \"foo: x86_64 = a.so; foo: x86_64 = b.so;\";\n",
        )
        .is_err()
    );
    let p2 = format!(
        "{}|1|{mask}|port(Pmu)|{pmu_b}|{net_b}|{can_b}|1",
        toks.join(",")
    );

    let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
    let mut it = StringInterner::new();
    let (s_f, s_m, s_k, s_v, s_lbl) = (
        it.intern("f"),
        it.intern("m"),
        it.intern("k"),
        it.intern("v"),
        it.intern("rk"),
    );
    let mut a = AstArena::new();
    a.set_syntax_mode(SyntaxMode::DotAssign);
    let (e_m, e_k, e_v) = (
        a.alloc_expr(Expr::Name(s_m), sp),
        a.alloc_expr(Expr::Name(s_k), sp),
        a.alloc_expr(Expr::Name(s_v), sp),
    );
    let e_rm = a.alloc_expr(
        Expr::Remap(RemapClause {
            source: e_m,
            key_binders: vec![RemapBinder {
                name: Some(s_k),
                span: sp,
            }],
            input_tupled: false,
            val_binder: RemapBinder {
                name: Some(s_v),
                span: sp,
            },
            out_keys: vec![RemapOutLevel {
                label: Some(s_lbl),
                expr: e_k,
                span: sp,
            }],
            output_tupled: false,
            val_label: None,
            out_val: e_v,
            reducer: None,
        }),
        sp,
    );
    let d_f = a.alloc_decl(
        Decl::Function {
            local: false,
            name: s_f,
            params: vec![Param {
                name: s_m,
                ty: None,
                default: None,
                span: sp,
            }],
            ret_ty: None,
            body: e_rm,
            tests: Vec::new(),
        },
        sp,
    );
    let rust_addr = compute_unit_export_address(&a, &[d_f], &it);
    let p3 = format!("{}:1:0", &rust_addr.to_hex()[..16]);

    let expected = format!("\"{p1};{p2};{p3}\"");
    let got = run_staged_jit(
        "resolve_delta_jit",
        &["resolve", "span", "hash"],
        RESOLVE_DELTA_PROBE,
    )?;
    assert_eq!(got, expected, "resolve JIT differential parity");

    let mut payload = Vec::new();
    payload.extend_from_slice(zed_resolve::PRELUDE_INTERFACE_MAGIC);
    payload.extend_from_slice(&zed_resolve::PRELUDE_INTERFACE_VERSION.to_le_bytes());
    payload.extend_from_slice(zed_hash::Digest::ZERO.as_bytes());
    payload.extend_from_slice(&1u32.to_le_bytes());
    let ps = |b: &mut Vec<u8>, s: &str| {
        b.extend_from_slice(&(s.len() as u32).to_le_bytes());
        b.extend_from_slice(s.as_bytes());
    };
    let psv = |b: &mut Vec<u8>, xs: &[&str]| {
        b.extend_from_slice(&(xs.len() as u32).to_le_bytes());
        xs.iter().for_each(|x| ps(b, x));
    };
    psv(&mut payload, &["prelude", "mini"]);
    ps(&mut payload, "prelude.mini");
    payload.extend_from_slice(zed_hash::Digest::ZERO.as_bytes());
    payload.extend_from_slice(zed_hash::Digest::ZERO.as_bytes());
    for tbl in [&["f"][..], &[], &[], &["f"], &[], &[]] {
        psv(&mut payload, tbl);
    }
    payload.extend_from_slice(&1u32.to_le_bytes());
    payload.extend_from_slice(&0u16.to_le_bytes());
    ps(&mut payload, "f");
    payload.extend_from_slice(&[zed_resolve::PreludeDeclKind::Value.to_tag(), 0, 1]);
    payload.extend_from_slice(&0u32.to_le_bytes());
    payload.extend_from_slice(&5u32.to_le_bytes());
    payload.extend_from_slice(&0u32.to_le_bytes());
    let rust_tag_z = compute_interface_integrity_digest(&payload);
    payload.extend_from_slice(rust_tag_z.as_bytes());
    assert!(PreludeInterface::decode_binary(&payload).is_ok());

    let elf_expected = format!(
        "\"1:{}:2:{}:port(Pmu):port(Pmu):port(Pmu)\"",
        &rust_tag_z.to_hex()[..12],
        embedded_prelude_unit_mask(["cos", "gzip"])
    );
    assert_4way_elf(
        "resolve_delta_4way",
        &["resolve", "span", "hash"],
        RESOLVE_4WAY_ELF_PROBE,
        &elf_expected,
    )
}

const VERIFY_DELTA_PROBE: &str = r#"//! Differential parity probe for synced `zed/selfhost/verify/` deltas.
import intern.interner.{sym_id};
import num.rat.{rat_is_positive};
import verify.codec_int.{rat_from_zed};
import verify.cost_cert.expr.{CostTerm, cost_expr_eval_const_u64, cost_expr_from_terms, u64_max_val};
import verify.cost_cert.expr_mono.{cost_monomial_one};
import verify.discharge.expr_ops.{pe_binary, pe_call, pe_int, pe_let, pe_var};
import verify.discharge.rung1.{run_rung1};
import verify.discharge.rung3_acyclic.{is_weakly_term_acyclic};
import verify.discharge.rung3_rewrite.{apply_one_rewrite_iter};
import verify.discharge.rung4_5.{run_rung4};
import verify.discharge.rung7_shrink.{shrink_assignment};
import verify.discharge.types.{
  HoareLoopHint, IntRangeBounds, ObligationBinder, RewriteLawSpec, SymValBinding,
};
import verify.discharge.types_ops.{discharge_config_default};
import verify.egraph_verify.cert_build.{egraph_cert_new};
import verify.egraph_verify.policy.{verify_policy_strict_default, verify_policy_with_secret_vars};
import verify.egraph_verify.replay.{verify_egraph_cert};
import verify.egraph_verify.term.{CertAcNode, CertNode, CertOpNode};
import verify.egraph_verify.types.{CertStep, JustRule};
import verify.fptaylor.interval_base.{RatInterval};
import verify.fptaylor.model.{FpInputOp, FpNode, FpTaylorDag};
import verify.fptaylor.taylor.{analyze_fptaylor_dag};
import verify.fuse_check.compact.{compact_module_with_node_map};
import verify.fuse_check.index_edits.{edit_batch_new};
import verify.par_fork_verify.spec_primitives.{is_pure_total_spec_prim};
import verify.proof_kernel.term.{LawId};
import verify.termination_error.{int_map_get, int_map_new};
import verify.termination_zir_arith.{domain_int_bounds};
import verify.termination_zir_arith_ops.{prim_allocates_heap};
import verify.termination_zir_bounds_eval.{MemberParamBound, caller_param_bounds};
import verify.termination_zir_ineq_ext.{VarTarget};
import verify.termination_zir_walk.{extract_member_facts};
import verify.trace_order_scc.{verify_recursive_scc_completeness};
import verify.trace_order_scc_rank.{child_regions_with_offsets, ctrl_fwd_inputs};
import span.types.{span_synthetic};
import zir.builder.{builder_begin_function, builder_finish, builder_new, builder_set_entry, builder_set_region_results, param_spec_new};
import zir.builder_emit.{builder_emit_const, builder_emit_prim};
import zir.facts.{DomainSummary, IntInterval, edge_fact_typed};
import zir.ir.{zir_module_new};
import zir.ir_ops.{IdSpan};
import zir.stream_ir.{StreamPlan, StreamStage};

/// Exercises all synced `zed/selfhost/verify/` deltas and returns compact summary code.
main() -> Utf8String {
  huge = cost_expr_from_terms([CostTerm(coeff: rat_from_zed(u64_max_val() + 10), monomial: cost_monomial_one())]);
  cc_ok = match cost_expr_eval_const_u64(huge) { #none -> true, #some(_) -> false };

  cfg = discharge_config_default();
  r1_res = run_rung1([ObligationBinder(var: sym_id(0), domain: #bdInt, explicit_bmc_bound: #bmcNone), ObligationBinder(var: sym_id(1), domain: #bdIntRange(IntRangeBounds(lo: 5, hi: 2)), explicit_bmc_bound: #bmcNone)], [], pe_binary(#eq, pe_var(sym_id(0)), pe_int(999)), true, cfg);
  r1_ok = match r1_res { #roProved(po) -> match po.grade { #ogCheckedExhaustive(g) -> g.checked_points == 0, _ -> false }, _ -> false };
  sx = sym_id(10); sf = sym_id(11);
  rule_let = RewriteLawSpec(id: LawId(raw: 1), binders: [sx], lhs: pe_call(sf, [pe_var(sx), pe_int(0), pe_int(0), pe_int(0), pe_int(0)]), rhs: pe_let(sx, pe_int(1), pe_binary(#add, pe_var(sx), pe_var(sx))));
  r3_acyc_ok = is_weakly_term_acyclic([rule_let]);
  rule_simp = RewriteLawSpec(id: LawId(raw: 2), binders: [sx], lhs: pe_call(sf, [pe_var(sx)]), rhs: pe_var(sx));
  r3_tup_ok = match apply_one_rewrite_iter(#tuple([pe_call(sf, [pe_int(7)])]), [rule_simp]) { #peSome(#tuple(_)) -> true, _ -> false };
  ss = sym_id(20); sreach = sym_id(21);
  until_hint = #ihHoareLoop(HoareLoopHint(state_var: ss, reach: sreach, init_expr: pe_int(0), guard: pe_binary(#ge, pe_var(ss), pe_int(5)), step_expr: pe_binary(#add, pe_var(ss), pe_int(1)), is_until: true));
  r4_until_ok = match run_rung4([ObligationBinder(var: ss, domain: #bdInt, explicit_bmc_bound: #bmcNone)], [pe_call(sreach, [pe_var(ss)])], pe_binary(#le, pe_var(ss), pe_int(5)), #ihSome(until_hint), [], cfg) { #roProved(_) -> false, _ -> true };
  sa = sym_id(30); sb = sym_id(31);
  nested_dom = #bdTuple([#bdTuple([#bdInt, #bdBool]), #bdFiniteAtoms([sa, sb])]);
  shrunk = shrink_assignment([ObligationBinder(var: sym_id(32), domain: nested_dom, explicit_bmc_bound: #bmcNone)], [SymValBinding(var: sym_id(32), val: #tuple([#tuple([#int(100), #bool(true)]), #atom(sb)]))], [], pe_binary(#eq, pe_int(0), pe_int(1)));
  r7_ok = match (shrunk.bindings[0] else #outOfBounds -> SymValBinding(var: sym_id(0), val: #int(9))).val { #tuple(outer) -> match outer[0] { #tuple(inner) -> match (inner[0], inner[1], outer[1]) { (#int(0), #bool(false), #atom(at)) -> at.raw == sa.raw, _ -> false }, _ -> false }, _ -> false };
  terms_d4: [CertNode] = [#cnVar(0), #cnOp(CertOpNode(tag: 7, args: [0])), #cnOp(CertOpNode(tag: 7, args: [1])), #cnOp(CertOpNode(tag: 7, args: [2])), #cnOp(CertOpNode(tag: 7, args: [3])), #cnConstInt(0), #cnAcMulti(CertAcNode(op: #caMul, args: [4, 5]))];
  cert_d4 = egraph_cert_new(terms_d4, 6, 5, [CertStep(lhs: 6, rhs: 5, justification: #cjRule(JustRule(rule_id: 3, forward: true, safety: #crsPublicOnly)))]);
  pol_sec = verify_policy_with_secret_vars(verify_policy_strict_default(), [0]);
  eg_sec_ok = match verify_egraph_cert(cert_d4, pol_sec) { #err(#egSecretViolation(_)) -> true, _ -> false };

  iv1 = RatInterval(lo: rat_from_zed(1), hi: rat_from_zed(2));
  dag_wide = FpTaylorDag(nodes: [
    FpNode(op: #opInput(FpInputOp(index: 0, domain: iv1)), format: #fmtF32, extra_rel_err: #none, extra_abs_err: #none),
    FpNode(op: #opNeg(0), format: #fmtF64, extra_rel_err: #none, extra_abs_err: #none),
  ]);
  dag_narrow = FpTaylorDag(nodes: [
    FpNode(op: #opInput(FpInputOp(index: 0, domain: iv1)), format: #fmtF64, extra_rel_err: #none, extra_abs_err: #none),
    FpNode(op: #opNeg(0), format: #fmtF32, extra_rel_err: #none, extra_abs_err: #none),
  ]);
  fp_ok = match (analyze_fptaylor_dag(dag_wide), analyze_fptaylor_dag(dag_narrow)) {
    (#ok(rw), #ok(rn)) -> !rat_is_positive(rw.total_abs_error) && rat_is_positive(rn.total_abs_error), _ -> false,
  };

  m_st = zir_module_new() with {
    stream_plans = [StreamPlan(
      stages: [StreamStage(id: 0, region_id: 0, scope: 0, order: #lex, effect: #pure, kind: #source(0, true))],
      outputs: [0],
    )],
  };
  fc_ok = compact_module_with_node_map(m_st, edit_batch_new(m_st)).module.stream_plans.len == 1;

  bot_dom = DomainSummary(interval: IntInterval(lo: #some(0), hi: #some(10)), congruence: #none, finite_set: #none, is_bottom: true);
  inv_dom = DomainSummary(interval: IntInterval(lo: #some(10), hi: #some(2)), congruence: #none, finite_set: #none, is_bottom: false);
  db_ok = !domain_int_bounds(bot_dom).lo.has && !domain_int_bounds(inv_dom).lo.has;
  pb_casc = caller_param_bounds(
    0, [], [VarTarget(var: 0, target: 2), VarTarget(var: 0, target: 0), VarTarget(var: 0, target: 1)],
    [MemberParamBound(member: 0, param: 0, bound: 0)], [],
  );
  neq_ok = match int_map_get(pb_casc.lbs, 0) { #notFound -> false, v -> v == 3 };

  fwd_g = ctrl_fwd_inputs(#parFork(#all, #guarded, 0, IdSpan(start: 0, len: 0)), [99, 1, 2]);
  to_ok = fwd_g.len == 2 && child_regions_with_offsets(zir_module_new(), #parBool(#and, false, IdSpan(start: 0, len: 0))).len == 0;
  alloc13 = prim_allocates_heap(#codecApply, 1) && prim_allocates_heap(#dbspApply, 1)
    && prim_allocates_heap(#keypathShow, 1) && prim_allocates_heap(#keypathOrigin, 3)
    && prim_allocates_heap(#keypathOriginShow, 1) && prim_allocates_heap(#keypathShard, 3)
    && prim_allocates_heap(#keypathEntries, 1) && prim_allocates_heap(#rtCompile, 1)
    && prim_allocates_heap(#grammarParse, 1) && prim_allocates_heap(#grammarSerialize, 1)
    && prim_allocates_heap(#grammarParseRecover, 1) && prim_allocates_heap(#storeOp, 1)
    && prim_allocates_heap(#collPatch, 3) && !prim_allocates_heap(#parFold, 2)
    && !is_pure_total_spec_prim(#keypathShow) && !is_pure_total_spec_prim(#keypathShard)
    && !is_pure_total_spec_prim(#storeOp) && !is_pure_total_spec_prim(#collPatch);
  sp0 = span_synthetic(); intf = edge_fact_typed(#int); ep: [int] = [];
  (cb1, cfid, crid, cps) = builder_begin_function(builder_new(), sym_id(50), [param_spec_new(intf)], true, sp0) else #err(_) -> (builder_new(), 0, 0, ep);
  (cb2, _, cflg) = builder_emit_const(cb1, crid, #int(32), intf, sp0) else #err(_) -> (cb1, 0, 0);
  (cb3, _, cpo) = builder_emit_prim(cb2, crid, #collPatch, [cps[0] else #outOfBounds -> 0, cps[0] else #outOfBounds -> 0, cflg], intf, sp0) else #err(_) -> (cb2, 0, 0);
  m_cp = builder_finish(builder_set_entry(builder_set_region_results(cb3, crid, [cpo]) else #err(_) -> cb3, cfid));
  mf_cp = extract_member_facts(m_cp, crid, int_map_new());
  scc_cp = match verify_recursive_scc_completeness(m_cp, []) { #ok(r) -> r.has_unresolved_indirect, #err(_) -> false };
  cp_ok = mf_cp.has_heap_alloc && mf_cp.has_combinator_op && scc_cp;

  (if cc_ok then "1" else "0") ++ (if r1_ok then "1" else "0") ++ (if r3_acyc_ok then "1" else "0")
    ++ (if r3_tup_ok then "1" else "0") ++ (if r4_until_ok then "1" else "0") ++ (if r7_ok then "1" else "0")
    ++ (if eg_sec_ok then "1" else "0") ++ (if fp_ok then "1" else "0") ++ (if fc_ok then "1" else "0")
    ++ (if db_ok then "1" else "0") ++ (if neq_ok then "1" else "0") ++ (if to_ok then "1" else "0")
    ++ (if alloc13 && cp_ok then "1" else "0")
}
"#;

const VERIFY_4WAY_ELF_PROBE: &str = r#"//! Focused `< 1 MB` 4-way AOT ELF probe for synced `verify` deltas.
import verify.codec_int.{rat_from_zed};
import verify.cost_cert.expr.{CostTerm, cost_expr_eval_const_u64, cost_expr_from_terms, u64_max_val};
import verify.cost_cert.expr_mono.{cost_monomial_one};
import verify.egraph_verify.term.{CertNode, CertOpNode};
import verify.egraph_verify.uf.{TermAnalysis, ec_uf_class_secret, ec_uf_from_analysis, ec_uf_union_checked};
import verify.termination_zir_arith.{domain_int_bounds};
import zir.facts.{DomainSummary, IntInterval};
main() -> Utf8String {
  huge = cost_expr_from_terms([CostTerm(coeff: rat_from_zed(u64_max_val() + 10), monomial: cost_monomial_one())]);
  c_ok = match cost_expr_eval_const_u64(huge) { #none -> true, #some(_) -> false };
  ts: [CertNode] = [#cnVar(0), #cnVar(1), #cnOp(CertOpNode(tag: 7, args: [0])), #cnOp(CertOpNode(tag: 7, args: [2]))];
  ta = TermAnalysis(sort: [#csInt, #csInt, #csInt, #csInt], totality: [#tfTotal, #tfTotal, #tfTotal, #tfTotal],
    secret: [#stPublic, #stSecret, #stPublic, #stPublic], float_tainted: [false, false, false, false],
    may_be_nan_or_inf: [false, false, false, false], has_wipe: [false, false, false, false]);
  uf0 = ec_uf_from_analysis(ts, ta);
  u_ok = match ec_uf_union_checked(uf0, 0, 0, 1) { #ok(u1) -> match ec_uf_class_secret(u1, 3) { #stSecret -> true, _ -> false }, #err(_) -> false };
  inv = DomainSummary(interval: IntInterval(lo: #some(10), hi: #some(2)), congruence: #none, finite_set: #none, is_bottom: false);
  d_ok = !domain_int_bounds(inv).lo.has;
  (if c_ok then "1" else "0") ++ (if u_ok then "1" else "0") ++ (if d_ok then "1" else "0")
}
"#;

#[test]
fn verify_delta_sync_differential_parity_and_4way_elf() -> TestRes {
    let huge = CostExpr::from_terms(vec![CostTerm {
        coeff: Rat::from_int(Int::from(u64::MAX).add(&Int::from(10_i64))),
        monomial: CostMonomial::one(),
    }]);
    assert_eq!(huge.eval_const_u64(), None);

    let pkgs = &["verify", "zir", "span", "hash", "ds", "intern", "num"];
    let got = run_staged_jit("verify_delta_jit", pkgs, VERIFY_DELTA_PROBE)?;
    assert_eq!(got, "\"1111111111111\"", "verify JIT differential parity");
    assert_4way_elf("verify_delta_4way", pkgs, VERIFY_4WAY_ELF_PROBE, "\"111\"")
}

const OPT_DELTA_PROBE: &str = r#"//! Differential parity probe for synced `zed/selfhost/opt/` deltas.
import intern.interner.{sym_id};
import opt.ad_opt.cleanup_pred.{has_atom_union};
import opt.egraph.cert.emit_core.{em_chain_steps_capped, em_new, em_push_step};
import opt.egraph.cert.policy.{cj_refl};
import opt.egraph.cert.types.{cert_emit_config_default};
import opt.egraph.core.{eg_new};
import opt.fold_plan_flags.{
  ParFoldFlags, par_fold_flags_decode, par_fold_flags_encode, validate_par_fold_flags,
};
import opt.fold_plan_lower.{apply_fold_plans, check_par_fold_flags, decode_par_fold_flags, encode_par_fold_flags};
import opt.hoist.region.{build_region_tree, is_fallible_kind};
import opt.laws.boundary_repr.{build_boundary_repr_reqs, subst_preserves_boundary_repr};
import opt.par_fork_plan.spec_prims.{check_spec_prim};
import opt.placement.model.{placement_config_new, placement_profile_multicore_cpu};
import opt.placement.taint.{propagate_secret_taint};
import opt.proof_catalog.ddg_unlock_types.{is_branch_grounded};
import opt.symbolic.{sym_from_zir_region_with_math, sym_new_arena, sym_to_zir_region_with_math};
import opt.symbolic.arena.{sym_exp, sym_int, sym_pow, sym_var};
import opt.symbolic.assumptions.{binder_assumptions_new};
import opt.symbolic.types.{carrier_f64, carrier_int};
import opt.vectorize.loop_plan.{plan_module_loop_vectorization_no_cert};
import opt.vectorize.types.{simd_target_avx2};
import span.types.{span_synthetic};
import zir.ad_jvp.shared.{jvp_math_catalog_new, jvp_math_catalog_register};
import zir.builder.{
  builder_begin_function, builder_create_region, builder_finish, builder_new,
  builder_set_entry, builder_set_region_results, param_spec_new,
};
import zir.builder_emit.{builder_emit_const, builder_emit_gamma, builder_emit_prim, builder_emit_theta};
import zir.ddg_rank.{value_ddg_rank_new, version_rank_default};
import zir.facts.{edge_fact_typed};
import zir.ir.{ZirModule, zir_module_new};

/// Builds a guarded `len != 0` integer array-sum `Theta` module for `apply_fold_plans`.
local build_guarded_sum_theta() -> ZirModule {
  sp = span_synthetic(); int_f = edge_fact_typed(#int); bool_f = edge_fact_typed(#bool); arr_f = edge_fact_typed(#array(#int)); empty_ps: [int] = [];
  (b1, fid, rid, ps) = builder_begin_function(builder_new(), sym_id(0), [param_spec_new(arr_f)], true, sp) else #err(_) -> (builder_new(), 0, 0, empty_ps);
  arr = ps[0] else #outOfBounds -> 0;
  (b2, _, len_v) = builder_emit_prim(b1, rid, #arrayLen, [arr], int_f, sp) else #err(_) -> (b1, 0, 0);
  (b3, _, zero_v) = builder_emit_const(b2, rid, #int(0), int_f, sp) else #err(_) -> (b2, 0, 0);
  (b4, _, pred) = builder_emit_prim(b3, rid, #ne, [len_v, zero_v], bool_f, sp) else #err(_) -> (b3, 0, 0);
  (b5, b_empty, _) = builder_create_region(b4, #gammaBranch, []) else #err(_) -> (b4, 0, empty_ps);
  b6 = builder_set_region_results(b5, b_empty, [zero_v]) else #err(_) -> b5;
  (b7, b_loop, _) = builder_create_region(b6, #gammaBranch, []) else #err(_) -> (b6, 0, empty_ps);
  (b8, tb, tp) = builder_create_region(b7, #thetaBody, [param_spec_new(int_f), param_spec_new(int_f)]) else #err(_) -> (b7, 0, empty_ps);
  t_acc = tp[0] else #outOfBounds -> 0; t_idx = tp[1] else #outOfBounds -> 0;
  (b9, _, one_v) = builder_emit_const(b8, tb, #int(1), int_f, sp) else #err(_) -> (b8, 0, 0);
  (b10, _, next_i) = builder_emit_prim(b9, tb, #add, [t_idx, one_v], int_f, sp) else #err(_) -> (b9, 0, 0);
  (b11, _, elem) = builder_emit_prim(b10, tb, #arrayGet, [arr, t_idx], int_f, sp) else #err(_) -> (b10, 0, 0);
  (b12, _, next_a) = builder_emit_prim(b11, tb, #add, [t_acc, elem], int_f, sp) else #err(_) -> (b11, 0, 0);
  (b13, _, cont) = builder_emit_prim(b12, tb, #lt, [next_i, len_v], bool_f, sp) else #err(_) -> (b12, 0, 0);
  b14 = builder_set_region_results(b13, tb, [cont, next_a, next_i]) else #err(_) -> b13;
  (b15, _, th_out) = builder_emit_theta(b14, b_loop, tb, [zero_v, zero_v], [int_f, int_f], sp) else #err(_) -> (b14, 0, empty_ps);
  b16 = builder_set_region_results(b15, b_loop, [th_out[0] else #outOfBounds -> 0]) else #err(_) -> b15;
  (b17, _, g_out) = builder_emit_gamma(b16, rid, pred, [], [b_empty, b_loop], [int_f], sp) else #err(_) -> (b16, 0, empty_ps);
  builder_finish(builder_set_entry(builder_set_region_results(b17, rid, g_out) else #err(_) -> b17, fid))
}

/// Exercises all synced `zed/selfhost/opt/` deltas and returns compact summary code.
main() -> Utf8String {
  f0 = ParFoldFlags(op: 1, policy: 0, carrier: 1, empty_returns_atom: true);
  raw0 = encode_par_fold_flags(f0);
  fl_ok = raw0 == par_fold_flags_encode(f0)
    && match decode_par_fold_flags(raw0) { #some(d) -> d.op == 1 && d.carrier == 1 && d.empty_returns_atom, #none -> false }
    && match par_fold_flags_decode(513) { #none -> true, #some(_) -> false }
    && match check_par_fold_flags(zir_module_new(), 0, 0, 0, #bitIdentical) { #invalidFoldPlan(_) -> true, _ -> false }
    && match validate_par_fold_flags(zir_module_new(), 1, 0, 0, #bitIdentical) {
      #invalidZir(_) -> false, #invalidFoldPlan(_) -> false, res -> res.changed && res.flags.carrier == 1,
    };

  m_th = build_guarded_sum_theta();
  ap_ok = match apply_fold_plans(m_th, #bitIdentical) {
    #invalidZir(_) -> false, #invalidFoldPlan(_) -> false, out -> out.report.rewritten_thetas == 1 && out.report.changed,
  };
  m_th_cs = m_th with { cryptosafe_funcs = [0] };
  ap_cs_ok = match apply_fold_plans(m_th_cs, #bitIdentical) {
    #invalidZir(_) -> false, #invalidFoldPlan(_) -> false, out -> out.report.rewritten_thetas == 0,
  };

  ad_ok = has_atom_union(#unknown) && has_atom_union(#set(#atomAny))
    && has_atom_union(#map(#int, #atomAny)) && !has_atom_union(#map(#int, #f64));

  em0 = em_new(eg_new(), [], Map(), cert_emit_config_default() with { max_chain_len = 2 });
  (em1, s0, _) = em_push_step(em0, 0, 1, cj_refl());
  (em2, s1, _) = em_push_step(em1, 1, 2, cj_refl());
  (em3, s2, _) = em_push_step(em2, 2, 3, cj_refl());
  (em4, s3, _) = em_push_step(em3, 3, 4, cj_refl());
  (em5, s4, _) = em_push_step(em4, 4, 5, cj_refl());
  (em6, top_s, _) = em_chain_steps_capped(em5, 0, 5, [s0, s1, s2, s3, s4], 2);
  eg_chain_ok = top_s >= 5 && em6.steps.len > 6;

  hoist_ok = is_fallible_kind(#prim(#prefixScan)) && is_fallible_kind(#prim(#reindex))
    && is_fallible_kind(#prim(#storeOp)) && is_fallible_kind(#prim(#rtCompile))
    && is_fallible_kind(#prim(#codecApply)) && is_fallible_kind(#prim(#dbspApply))
    && is_fallible_kind(#prim(#collPatch)) && is_fallible_kind(#prim(#keypathEntries))
    && is_fallible_kind(#prim(#grammarParse)) && is_fallible_kind(#prim(#grammarSerialize))
    && is_fallible_kind(#prim(#grammarParseRecover)) && is_fallible_kind(#prim(#parFold))
    && !is_fallible_kind(#prim(#keypathShow))
    && match check_spec_prim(zir_module_new(), 0, #collPatch) { #impureOrUnbounded -> true, _ -> false }
    && (build_region_tree(m_th_cs).in_crypto[0] else #outOfBounds -> false);

  sp_pf = span_synthetic(); if_i = edge_fact_typed(#int); af_i = edge_fact_typed(#array(#int)); ep0: [int] = [];
  (pb1, pfid, prid, pps) = builder_begin_function(builder_new(), sym_id(9), [param_spec_new(af_i)], true, sp_pf) else #err(_) -> (builder_new(), 0, 0, ep0);
  (pb2, _, pf_bad) = builder_emit_const(pb1, prid, #int(513), if_i, sp_pf) else #err(_) -> (pb1, 0, 0);
  (pb3, _, pfo_b) = builder_emit_prim(pb2, prid, #parFold, [pps[0] else #outOfBounds -> 0, pf_bad], if_i, sp_pf) else #err(_) -> (pb2, 0, 0);
  m_pf_bad = builder_finish(builder_set_entry(builder_set_region_results(pb3, prid, [pfo_b]) else #err(_) -> pb3, pfid));
  (pg1, gfid, grid, gps) = builder_begin_function(builder_new(), sym_id(10), [param_spec_new(af_i)], true, sp_pf) else #err(_) -> (builder_new(), 0, 0, ep0);
  (pg2, _, pf_auto) = builder_emit_const(pg1, grid, #int(1), if_i, sp_pf) else #err(_) -> (pg1, 0, 0);
  (pg3, _, pfo_g) = builder_emit_prim(pg2, grid, #parFold, [gps[0] else #outOfBounds -> 0, pf_auto], if_i, sp_pf) else #err(_) -> (pg2, 0, 0);
  m_pf_ok = builder_finish(builder_set_entry(builder_set_region_results(pg3, grid, [pfo_g]) else #err(_) -> pg3, gfid));
  pf_val_ok = match apply_fold_plans(m_pf_bad, #bitIdentical) { #invalidFoldPlan(_) -> true, _ -> false }
    && match apply_fold_plans(m_pf_ok, #bitIdentical) { #invalidZir(_) -> false, #invalidFoldPlan(_) -> false, out -> out.report.validated_par_folds == 1 && out.report.normalized_par_folds == 1 && out.report.changed };
  (vb1, vfid, vrid, vps) = builder_begin_function(builder_new(), sym_id(11), [param_spec_new(if_i)], true, sp_pf) else #err(_) -> (builder_new(), 0, 0, ep0);
  (vb2, vtb, vtp) = builder_create_region(vb1, #thetaBody, [param_spec_new(if_i)]) else #err(_) -> (vb1, 0, ep0);
  (vb3, _, vso) = builder_emit_prim(vb2, vtb, #storeOp, [vtp[0] else #outOfBounds -> 0, vtp[0] else #outOfBounds -> 0], if_i, sp_pf) else #err(_) -> (vb2, 0, 0);
  (vb4, _, vfl) = builder_emit_const(vb3, vtb, #bool(false), edge_fact_typed(#bool), sp_pf) else #err(_) -> (vb3, 0, 0);
  (vb6, _, vto) = builder_emit_theta(builder_set_region_results(vb4, vtb, [vfl, vso]) else #err(_) -> vb4, vrid, vtb, [vps[0] else #outOfBounds -> 0], [if_i], sp_pf) else #err(_) -> (vb4, 0, ep0);
  m_vec_st = builder_finish(builder_set_entry(builder_set_region_results(vb6, vrid, vto) else #err(_) -> vb6, vfid));
  vec_st_ok = match plan_module_loop_vectorization_no_cert(m_vec_st, simd_target_avx2(), #i64, false) {
    #invalidZir(_) -> false, #cryptosafeFloatForbidden(_) -> false, #ddgUnlock(_) -> false, #invalidVectorWidth(_) -> false,
    #nonAffineSwizzleBlocked -> false, #scalarTargetUnsupported(_) -> false, #unsupportedF64Target(_) -> false, #insufficientVectorRegisters(_) -> false,
    #missingEntity(_, _) -> false, #nonPositiveFastDivisor(_) -> false,
    plan -> plan.vectorized_loops.len == 0 && plan.rejected_loops.len == 1 && match (plan.rejected_loops[0] else #outOfBounds -> ({ theta_node: -1, body_region: -1, reason: #impureLoopBody })).reason { #unsupportedControlOp -> true, _ -> false },
  };
  em_vs = em_new(eg_new(), [], Map(), cert_emit_config_default() with { var_sort_ids = [3, 1, 2, 1], var_sort_vals = [30, 10, 20, 99] });
  vs_ok = em_vs.var_sort_ids.len == 3 && (em_vs.var_sort_vals[0] else #outOfBounds -> -1) == 10;

  breqs = build_boundary_repr_reqs(m_th);
  br_ok = breqs.len == m_th.values.len && subst_preserves_boundary_repr(m_th, breqs, 0, 0);

  m_rk = m_th_cs with { ddg_ranks = [value_ddg_rank_new(0, #none, #tier1Static, version_rank_default())] };
  pt_ok = propagate_secret_taint(m_rk, placement_config_new(placement_profile_multicore_cpu(4)))[0] else #outOfBounds -> false;

  ddg_ok = is_branch_grounded(m_th, m_th.values.len - 1);

  a0 = sym_new_arena();
  (a1, vx) = sym_var(a0, 0, carrier_int());
  (a2, c5) = sym_int(a1, 5);
  (a3, p5) = sym_pow(a2, vx, c5);
  lo5 = sym_to_zir_region_with_math(a3, p5, binder_assumptions_new(), sym_id(1), span_synthetic(), jvp_math_catalog_new());
  mul_cnt = loop i {
    initial .c = 0;
    while i < lo5.module.nodes.len;
    nd_k = match lo5.module.nodes[i] { #outOfBounds -> false, n -> match n.kind { #prim(#mul) -> true, _ -> false } };
    if nd_k { c' = c + 1; };
  }.c;
  b0 = sym_new_arena();
  (b1, fx) = sym_var(b0, 0, carrier_f64());
  (b2, ex) = sym_exp(b1, fx);
  cat = jvp_math_catalog_register(jvp_math_catalog_new(), #exp, 7);
  lo_e = sym_to_zir_region_with_math(b2, ex, binder_assumptions_new(), sym_id(2), span_synthetic(), cat);
  cat_rt = jvp_math_catalog_register(jvp_math_catalog_new(), #exp, 1);
  li_e = sym_from_zir_region_with_math(lo_e.module, 0, sym_new_arena(), cat_rt);
  sym_ok = mul_cnt == 3 && lo_e.extern_map.len == 1 && li_e.refusal.tag == 0;

  vec_ok = match plan_module_loop_vectorization_no_cert(m_th_cs, simd_target_avx2(), #f64, false) {
    #cryptosafeFloatForbidden(#f64) -> true, _ -> false,
  };

  show(raw0) ++ ":" ++ (if fl_ok then "1" else "0") ++ (if ap_ok && pf_val_ok then "1" else "0")
    ++ (if ap_cs_ok then "1" else "0") ++ (if ad_ok then "1" else "0") ++ (if eg_chain_ok && vs_ok then "1" else "0")
    ++ (if hoist_ok then "1" else "0") ++ (if br_ok then "1" else "0") ++ (if pt_ok then "1" else "0")
    ++ (if ddg_ok then "1" else "0") ++ (if sym_ok then "1" else "0") ++ (if vec_ok && vec_st_ok then "1" else "0")
}
"#;

const OPT_4WAY_ELF_PROBE: &str = r#"//! Focused `< 1 MB` 4-way AOT ELF probe for synced `opt` deltas.
import opt.ad_opt.cleanup_pred.{has_atom_union};
import opt.fold_plan_flags.{ParFoldFlags, par_fold_flags_decode, par_fold_flags_encode};
import opt.hoist.region.{is_fallible_kind};
import opt.laws.boundary_repr.{build_boundary_repr_reqs};
import opt.proof_catalog.ddg_unlock_types.{is_branch_grounded};
import zir.ir.{zir_module_new};

main() -> Utf8String {
  f = ParFoldFlags(op: 1, policy: 0, carrier: 1, empty_returns_atom: true);
  raw = par_fold_flags_encode(f);
  ok1 = match par_fold_flags_decode(raw) { #some(d) -> d.op == 1 && d.carrier == 1 && d.empty_returns_atom, #none -> false };
  ok2 = has_atom_union(#unknown) && has_atom_union(#set(#atomAny)) && !has_atom_union(#map(#int, #f64));
  ok3 = is_fallible_kind(#prim(#prefixScan)) && build_boundary_repr_reqs(zir_module_new()).len == 0 && !is_branch_grounded(zir_module_new(), 0);
  show(raw) ++ ":" ++ (if ok1 && ok2 && ok3 then "1" else "0")
}
"#;

#[test]
fn opt_delta_sync_differential_parity_and_4way_elf() -> TestRes {
    let raw0 = ParFoldFlags {
        op: 1,
        policy: 0,
        carrier: 1,
        empty_returns_atom: true,
    }
    .encode();

    let sp = Span::synthetic();
    let (int_f, bool_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(SymId(0), &[ParamSpec::new(arr_f)], true, sp)?;
    let (_, len_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], int_f.clone(), sp)?;
    let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::from(0_i64)), int_f.clone(), sp)?;
    let (_, pred) = b.emit_prim(rid, PrimOp::Ne, &[len_v, z0], bool_f.clone(), sp)?;
    let (be, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(be, &[z0])?;
    let (bl, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f.clone(), sp)?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[1], one], int_f.clone(), sp)?;
    let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[1]], int_f.clone(), sp)?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[0], el], int_f.clone(), sp)?;
    let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, len_v], bool_f, sp)?;
    b.set_region_results(tb, &[ct, na, ni])?;
    let (_, to) = b.emit_theta(bl, tb, &[z0, z0], &[int_f.clone(), int_f.clone()], sp)?;
    b.set_region_results(bl, &[to[0]])?;
    let (_, go) = b.emit_gamma(rid, pred, &[], &[be, bl], &[int_f], sp)?;
    b.set_region_results(rid, &go)?;
    b.set_entry(fid);
    let mut m_rust = b.finish();
    assert_eq!(
        apply_fold_plans(&mut m_rust, Determinism::BitIdentical)?.rewritten_thetas,
        1
    );

    let mut arena = SymArena::new();
    let vx = arena.var(0, SymCarrier::Int);
    let c5 = arena.int(Int::from(5_i64));
    let p5 = arena.pow(vx, c5);
    let (m_pow, _) = to_zir_region_with_math(
        &arena,
        p5,
        &BinderAssumptions::new(),
        SymId(1),
        sp,
        &JvpMathCatalog::new(),
    )?;
    let mul_cnt = m_pow
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, zed_zir::NodeKind::Prim(PrimOp::Mul)))
        .count();
    assert_eq!(mul_cnt, 3);

    let mut a_e = SymArena::new();
    let fx = a_e.var(0, SymCarrier::F64);
    let ex = a_e.exp(fx);
    let mut cat = JvpMathCatalog::new();
    cat.register(JvpMathOp::Exp, zed_zir::FuncId(7));
    let (_, ext_map) =
        to_zir_region_with_math(&a_e, ex, &BinderAssumptions::new(), SymId(2), sp, &cat)?;
    assert_eq!(ext_map.len(), 1);

    let pkgs = &[
        "opt", "verify", "zir", "span", "hash", "ds", "intern", "num",
    ];
    let expected = format!("\"{raw0}:11111111111\"");
    let got = run_staged_jit("opt_delta_jit", pkgs, OPT_DELTA_PROBE)?;
    assert_eq!(got, expected, "opt JIT differential parity");
    assert_4way_elf(
        "opt_delta_4way",
        pkgs,
        OPT_4WAY_ELF_PROBE,
        &format!("\"{raw0}:1\""),
    )
}

#[test]
fn negative_controls_fail_closed_mutations() -> TestRes {
    {
        let ws = StagedSelfhost::new("neg_resolve_codec", &["resolve", "span", "hash"])?;
        ws.mutate(
            "resolve/prelude_interface_codec.zed",
            "if !digest_eq(actual_tag, expected_tag)",
            "if false && !digest_eq(actual_tag, expected_tag)",
        )?;
        let entry = ws.write_entry("driver.zed", RESOLVE_DELTA_PROBE)?;
        let out = run_workspace_jit(&entry, dot_pkg_cfg(), &RunConfig::default(), None)?;
        assert_eq!(out.live_objects, 0);
        assert!(out.surface.starts_with("\"1011:"), "got {}", out.surface);
    }
    {
        let ws = StagedSelfhost::new("neg_opt_flags", &ALL_PKGS)?;
        ws.mutate(
            "opt/fold_plan_flags.zed",
            "if raw < 0 || bitAnd(raw, 511) != raw",
            "if raw < 0",
        )?;
        let entry = ws.write_entry("driver.zed", OPT_DELTA_PROBE)?;
        let out = run_workspace_jit(&entry, dot_pkg_cfg(), &RunConfig::default(), None)?;
        assert_eq!(out.live_objects, 0);
        assert!(out.surface.contains(":0"), "got {}", out.surface);
    }
    {
        let ws = StagedSelfhost::new(
            "neg_verify_cost",
            &["verify", "zir", "span", "hash", "ds", "intern", "num"],
        )?;
        ws.mutate(
            "verify/cost_cert/expr.zed",
            "if c >= 0 && c <= u64_max_val() then #some(c) else #none",
            "#some(int_to_u64_or_max(c))",
        )?;
        let entry = ws.write_entry("driver.zed", VERIFY_DELTA_PROBE)?;
        let out = run_workspace_jit(&entry, dot_pkg_cfg(), &RunConfig::default(), None)?;
        assert_eq!(out.live_objects, 0);
        assert!(out.surface.starts_with("\"0"), "got {}", out.surface);
    }
    Ok(())
}
