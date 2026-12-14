//! Rust-vs-selfhost (`zed/selfhost/resolve/`) bit-for-bit lockstep parity tests for
//! effect-only `@foreign` capability filtering, struct `law` export hashing, callable
//! `proof { ... }` trailer hashing, `@erased` parameter markers, and annotated block-level
//! `DotAssign` dot bindings.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{PackageConfig, RunConfig, SyntaxMode, run_workspace_jit};
use zed_intern::{StringInterner, SymId};
use zed_resolve::compute_unit_export_address;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{
    Annot, AstArena, BindTarget, Decl, Expr, Param, Stmt, StructField, StructLaw, Type,
};
use zed_syntax::{DotBindMeta, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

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

fn run_selfhost_resolve_probe(src: &str) -> Result<String, Box<dyn Error>> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let root = std::env::temp_dir().join(format!("zed-res-lockstep-{}-{seq}", std::process::id()));
    fs::create_dir_all(&root)?;
    fs::write(
        root.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    let selfhost = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
    for pkg in ["resolve", "span", "hash"] {
        copy_zed_tree(&selfhost.join(pkg), &selfhost, &root)?;
    }
    let entry = root.join("probe.zed");
    fs::write(&entry, src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let res = run_workspace_jit(&entry, cfg, &RunConfig::default(), None);
    let _ = fs::remove_dir_all(&root);
    let out = res?;
    assert_eq!(
        out.live_objects, 0,
        "Perceus RC leak in selfhost resolve probe"
    );
    Ok(out.surface)
}

const SELFHOST_LOCKSTEP_PROBE: &str = r#"//! Differential probe for resolve export-hash lockstep.
import resolve.deps.ast.{
  ast_arena_new, ast_mark_erased_param, ast_push_decl, ast_push_expr, ast_push_stmt, ast_push_type,
};
import resolve.deps.ast_decl.{
  AstDeclAnnotated, AstDeclBind, AstDeclFunction, AstDeclStruct, AstStructFieldTyped, AstStructLaw,
  DotBindMeta,
};
import resolve.deps.ast_expr.{AstExprBlock};
import resolve.deps.ast_ops.{AstAnnot, AstCallArg, AstParam};
import resolve.deps.intern.{interner_intern, interner_new};
import resolve.export_hash.{compute_unit_export_address};
import resolve.grants_caps_base.{collect_annot_caps};
import span.types.{byte_pos_new, file_id_new, span_new};

sp(lo: int) -> span.types.Span = span_new(file_id_new(0), byte_pos_new(lo), byte_pos_new(lo + 1));

main() -> Utf8String {
  (it0, s_int) = interner_intern(interner_new(), "int");
  (it1, s_pos) = interner_intern(it0, "Pos");
  (it2, s_x) = interner_intern(it1, "x");
  (it3, s_inv) = interner_intern(it2, "inv");
  (it4, s_f) = interner_intern(it3, "f");
  (it5, s_g) = interner_intern(it4, "g");
  (it6, s_in) = interner_intern(it5, "inline");
  (it7, s_for) = interner_intern(it6, "foreign");
  (it8, s_re) = interner_intern(it7, "readsExternal");
  (it9, s_cm) = interner_intern(it8, "commutes");
  (it10, s_all) = interner_intern(it9, "all");
  (it11, s_libc) = interner_intern(it10, "\"libc\"");

  a0 = ast_arena_new(#dotAssign);
  (a1, t_int) = ast_push_type(a0, #tyName([s_int]), sp(1));
  (a2, e_true) = ast_push_expr(a1, #exprBool(true), sp(2));
  (a3, e_x) = ast_push_expr(a2, #exprName(s_x), sp(3));
  (a4, e_all) = ast_push_expr(a3, #exprAtom(s_all), sp(4));
  (a5, e_libc) = ast_push_expr(a4, #exprString(s_libc), sp(5));

  // 1. Effect-only `@foreign(readsExternal: true, commutes: #all)` vs `@foreign("libc")`
  eff_ann = AstAnnot(
    name: s_for, has_parens: true,
    args: [
      AstCallArg(label: s_re, value: e_true, span: sp(6)),
      AstCallArg(label: s_cm, value: e_all, span: sp(7)),
    ],
    span: sp(8),
  );
  lib_ann = AstAnnot(
    name: s_for, has_parens: true,
    args: [AstCallArg(label: #none, value: e_libc, span: sp(9))],
    span: sp(10),
  );
  c_eff = collect_annot_caps(eff_ann, a5, it11, []);
  c_lib = collect_annot_caps(lib_ann, a5, it11, []);

  // 2. Struct with attached `AstStructLaw` + Function with `@erased` param, `proof` trailer,
  //    and block-nested annotated `.x = true;` dot binding.
  (a6, d_bind) = ast_push_decl(
    a5,
    #declBind(AstDeclBind(local_kw: false, targets: [#bindName(s_x)], ty: t_int, value: e_true)),
    sp(11),
  );
  a7 = a6 with {
    decl_dot_metas = a6.decl_dot_metas.set(
      d_bind,
      DotBindMeta(exposed_targets: [true], destruct: #destructPlain, ack_target: #none),
    ),
  };
  in_ann = AstAnnot(name: s_in, has_parens: false, args: [], span: sp(12));
  (a8, d_abind) = ast_push_decl(a7, #declAnnotated(AstDeclAnnotated(annots: [in_ann], decl: d_bind)), sp(13));
  (a9, st_d) = ast_push_stmt(a8, #stmtDecl(d_abind), sp(14));
  (a10, e_blk) = ast_push_expr(a9, #exprBlock(AstExprBlock(stmts: [st_d], tail: -1)), sp(15));

  p_erased = AstParam(name: s_g, is_pos: false, ty: t_int, default_expr: -1, span: sp(20));
  p_norm = AstParam(name: s_x, is_pos: false, ty: t_int, default_expr: -1, span: sp(21));
  a11 = ast_mark_erased_param(a10, sp(20));
  (a12, d_fn) = ast_push_decl(
    a11,
    #declFunction(
      AstDeclFunction(
        local_kw: false, name: s_f, params: [p_erased, p_norm], ret_ty: t_int, body: e_blk, tests: [],
      ),
    ),
    sp(22),
  );
  a13 = a12 with { decl_proofs_map = a12.decl_proofs_map.set(d_fn, [e_true]) };

  fld_x = #sfTyped(
    AstStructFieldTyped(local_kw: false, name: s_x, ty: t_int, default_expr: -1, span: sp(23)),
  );
  (a14, d_st) = ast_push_decl(
    a13,
    #declStruct(AstDeclStruct(local_kw: false, name: s_pos, type_params: [], fields: [fld_x])),
    sp(24),
  );
  slaw = AstStructLaw(name: s_inv, params: [p_norm], body: e_x, span: sp(25));
  a15 = a14 with { struct_laws_map = a14.struct_laws_map.set(d_st, [slaw]) };

  addr_full = compute_unit_export_address(a15, [d_fn, d_st], it11).to_hex;
  addr_noproof = compute_unit_export_address(a14 with { decl_proofs_map = Map() }, [d_fn, d_st], it11).to_hex;
  addr_nolaw = compute_unit_export_address(a14, [d_fn, d_st], it11).to_hex;
  addr_noerase = compute_unit_export_address(a15 with { erased_params = Set() }, [d_fn, d_st], it11).to_hex;

  // 3. Dedicated `@erased` unit matching `parse_module_with_mode("f(@erased g: int, x: int) -> int = x;\n")`.
  er0 = ast_arena_new(#dotAssign);
  (er1, t0) = ast_push_type(er0, #tyName([s_int]), sp(100));
  (er2, ex0) = ast_push_expr(er1, #exprName(s_x), sp(101));
  pe = AstParam(name: s_g, is_pos: false, ty: t0, default_expr: -1, span: sp(102));
  px = AstParam(name: s_x, is_pos: false, ty: t0, default_expr: -1, span: sp(103));
  er3 = ast_mark_erased_param(er2, sp(102));
  (er4, df_e) = ast_push_decl(
    er3,
    #declFunction(
      AstDeclFunction(local_kw: false, name: s_f, params: [pe, px], ret_ty: t0, body: ex0, tests: []),
    ),
    sp(104),
  );
  addr_erased_fn = compute_unit_export_address(er4, [df_e], it11).to_hex;

  diff_ok = addr_full != addr_noproof && addr_full != addr_nolaw && addr_full != addr_noerase;
  show(c_eff.len) ++ ":" ++ show(c_lib.len) ++ ":" ++ (if diff_ok then "1" else "0") ++ ":"
    ++ addr_noerase ++ ":" ++ addr_erased_fn
}
"#;

fn sp(lo: u32) -> Span {
    Span::new(FileId(0), BytePos(lo), BytePos(lo + 1))
}

#[test]
fn selfhost_resolve_matches_rust_on_foreign_caps_laws_proofs_erased_and_dot_binds() -> TestRes {
    let mut it = StringInterner::new();
    let s_int = it.intern("int");
    let s_pos = it.intern("Pos");
    let s_x = it.intern("x");
    let s_inv = it.intern("inv");
    let s_f = it.intern("f");
    let s_g = it.intern("g");
    let s_in = it.intern("inline");
    let _ = (
        it.intern("foreign"),
        it.intern("readsExternal"),
        it.intern("commutes"),
        it.intern("all"),
        it.intern("\"libc\""),
    );
    assert_eq!(s_in, SymId(6));

    let mut a = AstArena::new();
    a.set_syntax_mode(SyntaxMode::DotAssign);
    let t_int = a.alloc_type(Type::Name(vec![s_int]), sp(1));
    let e_true = a.alloc_expr(Expr::Bool(true), sp(2));
    let e_x = a.alloc_expr(Expr::Name(s_x), sp(3));
    let _e_all = a.alloc_expr(Expr::Atom(SymId(10)), sp(4));
    let _e_libc = a.alloc_expr(Expr::String(SymId(11)), sp(5));

    let d_bind = a.alloc_decl(
        Decl::Bind {
            local: false,
            targets: vec![BindTarget::Name(s_x)],
            ty: Some(t_int),
            value: e_true,
        },
        sp(11),
    );
    a.set_decl_dot_meta(d_bind, DotBindMeta::single(true));
    let in_ann = Annot {
        name: s_in,
        args: Vec::new(),
        has_parens: false,
        span: sp(12),
    };
    let d_abind = a.alloc_decl(
        Decl::Annotated {
            annots: vec![in_ann],
            decl: d_bind,
        },
        sp(13),
    );
    let st_d = a.alloc_stmt(Stmt::Decl(d_abind), sp(14));
    let e_blk = a.alloc_expr(
        Expr::Block {
            stmts: vec![st_d],
            tail: None,
        },
        sp(15),
    );

    let p_erased = Param {
        name: s_g,
        ty: Some(t_int),
        default: None,
        span: sp(20),
    };
    let p_norm = Param {
        name: s_x,
        ty: Some(t_int),
        default: None,
        span: sp(21),
    };
    let d_fn = a.alloc_decl(
        Decl::Function {
            local: false,
            name: s_f,
            params: vec![p_erased, p_norm],
            ret_ty: Some(t_int),
            body: e_blk,
            tests: Vec::new(),
        },
        sp(22),
    );
    a.set_decl_proofs(d_fn, vec![e_true]);

    let d_st = a.alloc_decl(
        Decl::Struct {
            local: false,
            name: s_pos,
            type_params: Vec::new(),
            fields: vec![StructField::Typed {
                local: false,
                name: s_x,
                ty: t_int,
                default: None,
                span: sp(23),
            }],
        },
        sp(24),
    );
    a.set_struct_laws(
        d_st,
        vec![StructLaw {
            insert_before: 1,
            name: s_inv,
            params: vec![p_norm],
            body: e_x,
            span: sp(25),
        }],
    );

    let rust_noerase_hex = compute_unit_export_address(&a, &[d_fn, d_st], &it).to_hex();

    let mut it_er = StringInterner::new();
    let parsed_er = parse_module_with_mode(
        FileId(0),
        "f(@erased g: int, x: int) -> int = x;\n",
        &mut it_er,
        SyntaxMode::DotAssign,
    );
    assert!(parsed_er.errors.is_empty(), "{:?}", parsed_er.errors);
    let rust_erased_fn_hex =
        compute_unit_export_address(&parsed_er.arena, &parsed_er.top_decls, &it_er).to_hex();

    let got = run_selfhost_resolve_probe(SELFHOST_LOCKSTEP_PROBE)?;
    let inner = got.trim_matches('"');
    let parts: Vec<&str> = inner.split(':').collect();
    assert_eq!(parts.len(), 5, "unexpected probe output: {got}");
    assert_eq!(parts[0], "0", "effect-only @foreign must emit 0 caps");
    assert_eq!(parts[1], "1", "@foreign(\"libc\") must emit 1 cap");
    assert_eq!(
        parts[2], "1",
        "laws, proofs, and @erased must alter selfhost hash"
    );
    assert_eq!(
        parts[3], rust_noerase_hex,
        "struct-law + proof + dot-bind Rust/Zed parity"
    );
    assert_eq!(
        parts[4], rust_erased_fn_hex,
        "@erased param Rust/Zed parity"
    );
    Ok(())
}
