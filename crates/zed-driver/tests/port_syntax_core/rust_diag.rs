//! Rust halves of the diagnostic and compatibility-arena differentials (`probe_diag.zed`).

use zed_intern::{Interner, SymId};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::compat::{self, BinOp, Decl, Expr};
use zed_syntax::diag::{SyntaxDiag, SyntaxRepair, SyntaxRepairSafety};
use zed_syntax::{SyntaxMode, parse_module_with_mode, syntax_errors_to_diags};

/// Fixed 6-byte UTF-8 text of three 2-byte scalars, matching `probe_edge_text` in `probe_diag.zed`.
const PROBE_EDGE_TEXT: &str = "\u{E9}\u{E9}\u{E9}";

/// Applies [r] to [src] and formats the result to match `probe_apply`.
fn apply_debug(r: &SyntaxRepair, src: &str) -> String {
    match r.apply(src) {
        Ok(text) => format!("{text:?}"),
        Err(err) => {
            let msg = err.to_string();
            format!("({err:?}, {msg:?})")
        }
    }
}

/// Runs [r] against [src] and [`PROBE_EDGE_TEXT`], matching `probe_run`.
fn run_debug(r: &SyntaxRepair, src: &str) -> String {
    let a = apply_debug(r, src);
    let b = apply_debug(r, PROBE_EDGE_TEXT);
    let tier = r.safety.as_str();
    let is_def = r.safety == SyntaxRepairSafety::default();
    format!("({a}, {b}, {tier:?}, {is_def})")
}

/// Runs every repair of [d] plus one combined repair of all edits, matching `probe_runs`.
fn runs_debug(d: &SyntaxDiag, src: &str) -> String {
    let mut parts = Vec::with_capacity(d.repairs.len() + 1);
    let mut all_edits = Vec::new();
    for r in &d.repairs {
        parts.push(run_debug(r, src));
        all_edits.extend(r.edits.iter().cloned());
    }
    if !d.repairs.is_empty() {
        let combined = SyntaxRepair::multi("all", all_edits);
        parts.push(run_debug(&combined, src));
    }
    format!("[{}]", parts.join(", "))
}

/// Mirrors `probe_diags`.
pub fn diags_text(src: &str, mode: SyntaxMode) -> String {
    let mut it = Interner::new();
    let out = parse_module_with_mode(FileId(0), src, &mut it, mode);
    let diags = syntax_errors_to_diags(&out.errors);
    let mut rows = Vec::with_capacity(diags.len());
    for d in &diags {
        let prim = d.primary_span();
        let runs = runs_debug(d, src);
        rows.push(format!("({d:?}, {prim:?}, {runs})"));
    }
    format!("[{}]", rows.join(", "))
}

/// Mirrors `probe_compat`.
pub fn compat_text(x: i64, y: i64, k: u32) -> String {
    let span = |a: u32, b: u32| Span::new(FileId(0), BytePos(a), BytePos(b));
    let ops = [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Div];
    let op = ops[usize::try_from(k % 4).unwrap_or(0)];
    let mut a = compat::AstArena::new();
    let e0 = a.alloc_expr(Expr::Int(x), span(0, 1));
    let e1 = a.alloc_expr(Expr::Int(y), span(1, 2));
    let e2 = a.alloc_expr(
        Expr::Binary {
            op,
            lhs: e0,
            rhs: e1,
        },
        span(2, 3),
    );
    let e3 = a.alloc_expr(Expr::Name(SymId(k)), span(3, 4));
    let e4 = a.alloc_expr(Expr::Atom(SymId(k + 1)), span(4, 5));
    let e5 = a.alloc_expr(Expr::Bool(x < y), span(5, 6));
    let d0 = a.alloc_decl(Decl {
        name: SymId(k),
        body: e2,
        span: span(0, 6),
    });
    let d1 = a.alloc_decl(Decl {
        name: SymId(k + 1),
        body: e5,
        span: Span::synthetic(),
    });
    let ids = [0u32, 1, 2, 3, 4, 5, 6, 99];
    let es: Vec<_> = ids.iter().map(|&i| a.expr(compat::ExprId(i))).collect();
    let ss: Vec<_> = ids
        .iter()
        .map(|&i| a.expr_span(compat::ExprId(i)))
        .collect();
    let decls = a.decls();
    format!(
        "({:?}, {:?}, {es:?}, {ss:?}, {decls:?})",
        [e0, e1, e2, e3, e4, e5],
        [d0, d1]
    )
}

/// Mirrors `four_way_diag_checksum`.
pub fn diag_compat_checksum(src: &str) -> i64 {
    const P: i64 = 1_000_000_007;
    let mut acc = 0i64;
    let mut fold = |v: i64| acc = (acc * 31 + v) % P;
    let len = |n: usize| i64::try_from(n).unwrap_or(i64::MAX);
    let f0 = FileId(0);
    let sp_tok = Span::new(f0, BytePos(8), BytePos(9));
    let sp_open = Span::new(f0, BytePos(1), BytePos(2));
    let sp_eof = Span::new(f0, BytePos(10), BytePos(10));
    let e1 = zed_syntax::SyntaxError::UnexpectedToken {
        expected: ";",
        found: "x".to_owned(),
        span: sp_tok,
    };
    let e2 = zed_syntax::SyntaxError::UnclosedDelimiter {
        open: "(",
        close: ")",
        open_span: sp_open,
        span: sp_eof,
    };
    let diags = syntax_errors_to_diags(&[e2.clone(), e1, e2]);
    fold(len(diags.len()));
    for d in &diags {
        match d.primary_span() {
            None => fold(0),
            Some(sp) => {
                fold(i64::from(sp.start.0));
                fold(i64::from(sp.end.0));
            }
        }
        let r0 = d
            .repairs
            .first()
            .cloned()
            .unwrap_or_else(|| SyntaxRepair::multi("", Vec::new()));
        let rep_len = match r0.apply(src) {
            Err(zed_syntax::RepairApplyError::OutOfBounds { .. }) => 1,
            Err(zed_syntax::RepairApplyError::InvalidUtf8Boundary { .. }) => 2,
            Err(zed_syntax::RepairApplyError::OverlappingEdits { .. }) => 3,
            Ok(edited) => len(edited.len()) + 10,
        };
        fold(len(d.headline.len()));
        fold(rep_len);
    }
    let mut a = compat::AstArena::new();
    let ex0 = a.alloc_expr(Expr::Int(7), sp_open);
    let ex1 = a.alloc_expr(Expr::Int(11), sp_tok);
    let ex2 = a.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: ex0,
            rhs: ex1,
        },
        sp_eof,
    );
    let _ = a.alloc_decl(Decl {
        name: SymId(0),
        body: ex2,
        span: sp_open,
    });
    fold(len(a.decls().len()));
    acc
}
