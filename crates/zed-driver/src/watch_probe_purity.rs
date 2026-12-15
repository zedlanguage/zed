//! Purity verification (AST + ZIR), lexical comment scanning, JIT probe invocation,
//! and lossless `test { ... }` row splicing for [`crate::watch_probe`].

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_codegen::JitModule;
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, CallArg, Decl, Expr, ExprId, Stmt};
use zed_syntax::token::{Keyword, TokenKind};
use zed_syntax::{SyntaxMode, lex, parse_expr_with_mode, parse_module_with_mode};
use zed_zir::{ApplyTarget, FuncId, NodeKind, Purity, RegionId, ZirModule};

use crate::agent_ast_walk::{WalkItem, push_decl_children, push_expr_children, push_stmt_children};
use crate::agent_handles::unwrap_annotated;
use crate::pipeline::CompiledUnit;
use crate::value_codec::{format_word_canonical, format_word_surface};
use crate::watch_probe::{PromotedTestRow, WatchProbeError, WatchProbeSite};

pub(crate) fn advance_lexical_state(bytes: &[u8], block_depth: &mut usize, in_triple: &mut bool) {
    let mut i = 0usize;
    while i < bytes.len() {
        if *in_triple {
            if bytes.get(i..i + 3) == Some(b"\"\"\"") {
                *in_triple = false;
                i += 3;
            } else {
                i += if bytes[i] == b'\\' { 2 } else { 1 };
            }
            continue;
        }
        if *block_depth > 0 {
            if bytes.get(i..i + 2) == Some(b"/*") {
                *block_depth += 1;
                i += 2;
            } else if bytes.get(i..i + 2) == Some(b"*/") {
                *block_depth -= 1;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if bytes.get(i..i + 2) == Some(b"//") {
            return;
        }
        if bytes.get(i..i + 2) == Some(b"/*") {
            *block_depth += 1;
            i += 2;
        } else if bytes.get(i..i + 3) == Some(b"\"\"\"") {
            *in_triple = true;
            i += 3;
        } else if bytes[i] == b'"' {
            i = skip_single_line_string(bytes, i + 1);
        } else {
            i += 1;
        }
    }
}

fn skip_single_line_string(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i += 2;
        } else if bytes[i] == b'"' {
            return i + 1;
        } else {
            i += 1;
        }
    }
    i
}

pub(crate) fn invoke_probe_jit(
    jit: &JitModule,
    unit: &CompiledUnit,
    sym: SymId,
    line: usize,
) -> Result<(String, String), WatchProbeError> {
    let limits = zed_rt::MainLimits {
        max_steps: Some(1_000_000),
        max_wall_ns: Some(2_000_000_000),
        max_heap_bytes: Some(64 * 1024 * 1024),
        max_stack_depth: Some(DEFAULT_STACK_LIMIT),
    };
    let mut rt = RtContext::with_main_limits(limits);
    rt.set_ports(Box::new(zed_rt::StdPortHost::new(
        zed_rt::PortCaps::deny_all(),
    )));
    let owned =
        jit.call_by_name_owned(sym, &mut rt, &[])
            .map_err(|e| WatchProbeError::EvalError {
                line,
                detail: e.to_string(),
            })?;
    finalize_probe_result(&mut rt, owned, &unit.interner, line)
}

fn finalize_probe_result(
    rt: &mut RtContext,
    owned: OwnedWord,
    interner: &Interner,
    line: usize,
) -> Result<(String, String), WatchProbeError> {
    let (surface, canonical) = owned
        .as_ref(&rt.heap)
        .map(|w| {
            (
                format_word_surface(rt, w, interner),
                format_word_canonical(rt, w),
            )
        })
        .map_err(|e| WatchProbeError::EvalError {
            line,
            detail: e.to_string(),
        })?;
    if let Err(e) = rt.heap.release(owned) {
        return Err(WatchProbeError::EvalError {
            line,
            detail: e.error.to_string(),
        });
    }
    if rt.heap.live_objects() != 0 {
        return Err(WatchProbeError::EvalError {
            line,
            detail: format!("heap leak: {} live object(s)", rt.heap.live_objects()),
        });
    }
    Ok((surface, canonical))
}

/// Deterministically promotes a pure watch probe `//> f(args...)` and its observed
/// result into a `test { ... }` row attached to top-level function `f`.
pub fn promote_probe_to_test_row(
    source: &str,
    site: &WatchProbeSite,
    observed_value: &str,
    mode: SyntaxMode,
) -> Result<PromotedTestRow, WatchProbeError> {
    let mut expr_interner = Interner::new();
    let (expr_arena, root, errs) =
        parse_expr_with_mode(FileId(0), &site.expr, &mut expr_interner, mode);
    if !errs.is_empty() {
        return Err(WatchProbeError::NotPromotable {
            line: site.line,
            reason: "probe expression did not parse".to_owned(),
        });
    }
    let Some(Expr::Call { callee, args }) = expr_arena.expr(root) else {
        return Err(WatchProbeError::NotPromotable {
            line: site.line,
            reason: "only direct top-level function calls `f(args...)` can be promoted".to_owned(),
        });
    };
    let Some(Expr::Name(fn_sym)) = expr_arena.expr(*callee) else {
        return Err(WatchProbeError::NotPromotable {
            line: site.line,
            reason: "callee must be a top-level function identifier".to_owned(),
        });
    };
    let target_fn = expr_interner.resolve_or_empty(*fn_sym).to_owned();
    let row_text = format!(
        "{} -> {observed_value},",
        format_promoted_args(&site.expr, &expr_arena, args)
    );
    let test_block_text = format!("test {{\n    {row_text}\n}}");
    let mut mod_interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), source, &mut mod_interner, mode);
    let found = parsed.top_decls.iter().find_map(|&did| {
        let inner = unwrap_annotated(&parsed.arena, did);
        match parsed.arena.decl(inner) {
            Some(Decl::Function { name, tests, .. })
                if mod_interner.resolve_or_empty(*name) == target_fn =>
            {
                Some((parsed.arena.decl_span(did)?, !tests.is_empty()))
            }
            _ => None,
        }
    });
    let Some((decl_span, has_tests)) = found else {
        return Err(WatchProbeError::NotPromotable {
            line: site.line,
            reason: format!("function `{target_fn}` is not declared at top level"),
        });
    };
    let patched_source =
        splice_promoted_row(source, decl_span, has_tests, site.line_span, &row_text);
    Ok(PromotedTestRow {
        target_fn,
        row_text,
        test_block_text,
        patched_source,
    })
}

fn format_promoted_args(expr_src: &str, arena: &AstArena, args: &[CallArg]) -> String {
    let parts: Vec<&str> = args
        .iter()
        .filter_map(|a| {
            let sp = a.value.and_then(|v| arena.expr_span(v)).unwrap_or(a.span);
            expr_src.get(sp.start.as_usize()..sp.end.as_usize())
        })
        .map(str::trim)
        .collect();
    match parts.as_slice() {
        [] => "()".to_owned(),
        [only] => (*only).to_owned(),
        many => format!("({})", many.join(", ")),
    }
}

pub(crate) fn splice_promoted_row(
    source: &str,
    decl_span: Span,
    has_existing_tests: bool,
    probe_span: (usize, usize),
    row_text: &str,
) -> String {
    let ds = decl_span.start.as_usize();
    let de = decl_span.end.as_usize().min(source.len());
    let decl_slice = &source[ds..de];
    let trimmed = decl_slice.trim_end();
    let trim_end_abs = ds + trimmed.len();
    let (edit_s, edit_e, ins_text) =
        if has_existing_tests && let Some(close_rel) = find_last_test_block_close(decl_slice) {
            let pos = ds + close_rel;
            let prefix = if source[..pos].ends_with('\n') {
                ""
            } else {
                "\n"
            };
            (pos, pos, format!("{prefix}    {row_text}\n"))
        } else if trimmed.ends_with(';') {
            (
                trim_end_abs - 1,
                trim_end_abs,
                format!(" test {{\n    {row_text}\n}}"),
            )
        } else {
            (
                trim_end_abs,
                trim_end_abs,
                format!(" test {{\n    {row_text}\n}}"),
            )
        };
    let mut edits = vec![
        (edit_s, edit_e, ins_text),
        (probe_span.0, probe_span.1, String::new()),
    ];
    edits.sort_by_key(|e| (e.0, e.1));
    crate::workspace_fs::apply_non_overlapping_edits(source, edits)
}

fn find_last_test_block_close(decl_slice: &str) -> Option<usize> {
    let mut interner = Interner::new();
    let Ok(toks) = lex(FileId(0), decl_slice, &mut interner) else {
        return None;
    };
    let mut last_close: Option<usize> = None;
    let mut i = 0usize;
    while i + 1 < toks.len() {
        if toks[i].kind == TokenKind::Kw(Keyword::Test) && toks[i + 1].kind == TokenKind::LBrace {
            let mut depth = 1usize;
            let mut j = i + 2;
            while j < toks.len() {
                match toks[j].kind {
                    TokenKind::LBrace => depth += 1,
                    TokenKind::RBrace => {
                        depth -= 1;
                        if depth == 0 {
                            last_close = Some(toks[j].span.start.as_usize());
                            i = j;
                            break;
                        }
                    }
                    _ => {}
                }
                j += 1;
            }
        }
        i += 1;
    }
    last_close
}

pub(crate) fn zir_func_is_impure(module: &ZirModule, root: FuncId) -> bool {
    let mut visited_funcs: BTreeSet<FuncId> = BTreeSet::new();
    let mut func_work = vec![root];
    let mut region_work: Vec<RegionId> = Vec::new();
    while let Some(fid) = func_work.pop() {
        if !visited_funcs.insert(fid) {
            continue;
        }
        if module.is_foreign_import(fid) {
            return true;
        }
        let Some(func) = module.funcs.get(fid) else {
            continue;
        };
        region_work.push(func.body);
        while let Some(rid) = region_work.pop() {
            let Some(reg) = module.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                if node_is_impure(module, nid, &mut func_work, &mut region_work) {
                    return true;
                }
            }
        }
    }
    false
}

fn node_is_impure(
    module: &ZirModule,
    nid: zed_zir::NodeId,
    func_work: &mut Vec<FuncId>,
    region_work: &mut Vec<RegionId>,
) -> bool {
    let Some(node) = module.nodes.get(nid) else {
        return false;
    };
    if matches!(node.kind, NodeKind::PortCall { .. }) {
        return true;
    }
    if module.node_outputs(nid).unwrap_or(&[]).iter().any(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity == Purity::Impure)
    }) {
        return true;
    }
    match node.kind {
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => func_work.push(callee),
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => region_work.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            if let Some(bs) = module.gamma_branches(branches) {
                region_work.extend_from_slice(bs);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            region_work.push(body);
            if let Some(aslice) = module.else_arms(arms) {
                region_work.extend(aslice.iter().map(|a| a.handler));
            }
            region_work.extend(default_arm);
        }
        _ => {}
    }
    false
}

pub(crate) fn expr_uses_impure_builtin_ast(
    arena: &AstArena,
    root: ExprId,
    interner: &Interner,
) -> bool {
    let mut work = vec![WalkItem::Expr(root)];
    while let Some(item) = work.pop() {
        match item {
            WalkItem::Expr(eid) => {
                if let Some(Expr::Call { callee, .. }) = arena.expr(eid)
                    && let Some(Expr::Name(sym)) = arena.expr(*callee)
                    && matches!(
                        interner.resolve_or_empty(*sym),
                        "print"
                            | "now"
                            | "wallTime"
                            | "randomBytes"
                            | "spawn"
                            | "run"
                            | "connect"
                            | "listen"
                    )
                {
                    return true;
                }
                push_expr_children(arena, eid, &mut work);
            }
            WalkItem::Stmt(sid) => {
                if matches!(arena.stmt(sid), Some(Stmt::Push { .. })) {
                    return true;
                }
                push_stmt_children(arena, sid, &mut work);
            }
            WalkItem::Decl(did) => push_decl_children(arena, did, &mut work),
        }
    }
    false
}

#[cfg(test)]
#[path = "watch_probe_purity_tests.rs"]
mod tests;
