//! Differentials for the public helpers of the port that the primary parse path does not call.

use zed_intern::{Interner, SymId};
use zed_span::FileId;
use zed_syntax::ast::{
    Decl, DeclId, Expr, ExprId, FloatClass, InitTarget, PatId, RefineCmpOp, RefineMeasure, SortDir,
    Stmt, StmtId,
};
use zed_syntax::{
    CompiledPeg, FloatSuffix, LEXICAL_EXTERNAL_RULES, SYNTAX_EXTERNAL_RULES, SyntaxMode,
    analyze_loop_syntax, ast_structurally_equal, check_exprs_structurally_equal,
    check_modules_structurally_equal, parse_expr, parse_module, parse_module_with_mode,
    parse_module_with_prelude, parse_peg, verify_peg,
};

/// Probe file of the diagnostic and compat differentials.
pub(super) const DIAG_PATH: &str = "zed/selfhost/syntax/tests/probe_diag.zed";

/// Probe entries in [`DIAG_PATH`].
pub(super) const DIAG_ENTRIES: &[&str] = &["probe_diags", "probe_compat"];

/// Probe file of the API differentials.
pub(super) const API_PATH: &str = "zed/selfhost/syntax/tests/probe_api.zed";

/// Probe entries; every one is called and checked by a differential test.
pub(super) const API_ENTRIES: &[&str] = &[
    "probe_api_tokens",
    "probe_api_enums",
    "probe_api_arena",
    "probe_api_loop",
    "probe_api_ast_eq",
    "probe_api_peg",
    "probe_api_peg_verify_msgs",
    "probe_api_prelude",
];

/// Mirrors `probe_api_tokens`.
pub fn tokens_text(lexemes: &[&str]) -> String {
    let out: Vec<_> = lexemes.iter().map(|s| FloatSuffix::split(s)).collect();
    format!("{out:?}")
}

/// Mirrors `probe_api_enums`.
pub fn enums_text() -> String {
    let dirs = [SortDir::Asc.as_str(), SortDir::Desc.as_str()];
    let cmps = [
        RefineCmpOp::Lt.as_str(),
        RefineCmpOp::Le.as_str(),
        RefineCmpOp::Gt.as_str(),
        RefineCmpOp::Ge.as_str(),
        RefineCmpOp::Eq.as_str(),
    ];
    let classes = [FloatClass::Finite.as_str()];
    let measures = [
        RefineMeasure::Len.as_str(),
        RefineMeasure::Card.as_str(),
        RefineMeasure::Num.as_str(),
        RefineMeasure::Den.as_str(),
    ];
    format!("({dirs:?}, {cmps:?}, {classes:?}, {measures:?})")
}

/// Mirrors `probe_api_arena`.
pub fn arena_text(src: &str, dot: bool) -> String {
    let mut it = Interner::new();
    let out = if dot {
        parse_module_with_mode(FileId(0), src, &mut it, SyntaxMode::DotAssign)
    } else {
        parse_module(FileId(0), src, &mut it)
    };
    let a = &out.arena;
    let counts = (
        a.expr_count(),
        a.type_count(),
        a.pat_count(),
        a.stmt_count(),
        a.decl_count(),
    );
    let pat_spans: Vec<_> = (0..=u32::try_from(a.pat_count()).unwrap_or(0))
        .map(|i| a.pat_span(PatId(i)))
        .collect();
    let mut call_rests = Vec::new();
    for raw in 0..u32::try_from(a.expr_count()).unwrap_or(0) {
        if let Some(Expr::Call { args, .. }) = a.expr(ExprId(raw)) {
            call_rests.push(args.iter().map(|arg| arg.is_rest()).collect::<Vec<_>>());
        }
    }
    let mut erased = Vec::new();
    for raw in 0..u32::try_from(a.decl_count()).unwrap_or(0) {
        if let Some(Decl::Function { params, .. }) = a.decl(DeclId(raw)) {
            erased.push(
                params
                    .iter()
                    .map(|p| a.is_erased_param(p))
                    .collect::<Vec<_>>(),
            );
        }
    }
    let mut stmt_info = Vec::new();
    let mut key_spans = Vec::new();
    for raw in 0..u32::try_from(a.stmt_count()).unwrap_or(0) {
        let sid = StmtId(raw);
        let ack = a.stmt_ack_target(sid).map(|(s, e)| (s.0, e));
        stmt_info.push((a.is_stmt_exposed(sid), ack));
        match a.stmt(sid) {
            Some(Stmt::IndexedDef { keys, .. }) => {
                key_spans.extend(keys.iter().map(|k| k.span()));
            }
            Some(Stmt::Initial {
                target: InitTarget::Indexed { keys, .. },
                ..
            }) => {
                key_spans.extend(keys.iter().map(|k| k.span()));
            }
            _ => {}
        }
    }
    let decl_acks: Vec<_> = (0..u32::try_from(a.decl_count()).unwrap_or(0))
        .map(|i| a.decl_ack_target(DeclId(i)).map(|(s, e)| (s.0, e)))
        .collect();
    format!(
        "({counts:?}, {pat_spans:?}, {call_rests:?}, {erased:?}, {stmt_info:?}, {decl_acks:?}, {key_spans:?})"
    )
}

/// Mirrors `probe_api_loop`.
pub fn loop_text(src: &str, dot: bool) -> String {
    let mut it = Interner::new();
    let mode = if dot {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    };
    let out = parse_module_with_mode(FileId(0), src, &mut it, mode);
    let a = &out.arena;
    let mut rows = Vec::new();
    for raw in 0..u32::try_from(a.expr_count()).unwrap_or(0) {
        let id = ExprId(raw);
        if matches!(a.expr(id), Some(Expr::Loop { .. } | Expr::For { .. })) {
            let s = analyze_loop_syntax(a, &it, id);
            let syms: Vec<(bool, bool)> = (0..it.len())
                .filter_map(SymId::from_index)
                .map(|sym| (s.has_gen_var(sym), s.is_local_hidden(sym)))
                .collect();
            let ws: Vec<_> = s.while_stops().cloned().collect();
            let us: Vec<_> = s.until_stops().cloned().collect();
            let bs: Vec<_> = s.break_stops().cloned().collect();
            rows.push((raw, s.has_stops(), ws, us, bs, syms));
        }
    }
    format!("{rows:?}")
}

/// Mirrors `probe_api_ast_eq`.
pub fn ast_eq_text(a: &str, b: &str, ea: &str, eb: &str) -> String {
    let (mut ia, mut ib) = (Interner::new(), Interner::new());
    let pa = parse_module(FileId(0), a, &mut ia);
    let pb = parse_module(FileId(0), b, &mut ib);
    let eq_bool =
        ast_structurally_equal(&pa.arena, &ia, &pa.top_decls, &pb.arena, &ib, &pb.top_decls);
    let mod_msg = check_modules_structurally_equal(
        &pa.arena,
        &ia,
        &pa.top_decls,
        &pb.arena,
        &ib,
        &pb.top_decls,
    )
    .err()
    .map(|m| m.to_string());
    let (mut iea, mut ieb) = (Interner::new(), Interner::new());
    let (aa, ida, _) = parse_expr(FileId(0), ea, &mut iea);
    let (ab, idb, _) = parse_expr(FileId(0), eb, &mut ieb);
    let expr_msg = check_exprs_structurally_equal(&aa, &iea, ida, &ab, &ieb, idb)
        .err()
        .map(|m| m.to_string());
    format!("({eq_bool:?}, {mod_msg:?}, {expr_msg:?})")
}

/// Mirrors `probe_api_peg`.
pub fn peg_text(text: &str, top: &str, input: &str) -> String {
    match parse_peg(text) {
        Err(e) => format!("ParseErr({:?})", e.to_string()),
        Ok(g) => match CompiledPeg::compile(&g) {
            Err(e) => format!("ExecErr({:?})", e.to_string()),
            Ok(c) => {
                let names: Vec<_> = (0..=u32::try_from(c.rule_count()).unwrap_or(0))
                    .map(|r| c.rule_name(zed_syntax::RuleId(r)))
                    .collect();
                match c.parse(top, input) {
                    Err(e) => format!("ExecErr({:?})", e.to_string()),
                    Ok(res) => {
                        let cnt = res.tree.node_count();
                        let kids: Vec<Vec<_>> = (0..=u32::try_from(cnt).unwrap_or(0))
                            .map(|id| res.tree.children(zed_syntax::MatchId(id)).to_vec())
                            .collect();
                        format!("({names:?}, {cnt:?}, {kids:?})")
                    }
                }
            }
        },
    }
}

/// Mirrors `probe_api_peg_verify_msgs`.
pub fn peg_verify_msgs_text(text: &str, lexical: bool) -> String {
    let ext = if lexical {
        LEXICAL_EXTERNAL_RULES
    } else {
        SYNTAX_EXTERNAL_RULES
    };
    let msgs: Vec<String> = match parse_peg(text) {
        Err(e) => vec![e.to_string()],
        Ok(g) => match verify_peg(&g, ext) {
            Ok(_) => Vec::new(),
            Err(errs) => errs.iter().map(ToString::to_string).collect(),
        },
    };
    format!("{msgs:?}")
}

/// Mirrors `probe_api_prelude`.
pub fn prelude_text(src: &str, prelude_off: i64, dot: bool) -> String {
    let mut it = Interner::new();
    let mode = if dot {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    };
    let start = u32::try_from(prelude_off).ok();
    let out = parse_module_with_prelude(FileId(0), src, &mut it, mode, start);
    let linked = out.arena.linked_prelude_start();
    format!("({linked:?}, {out:?}, {:?})", it.len())
}
