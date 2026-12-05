//! Strictly iterative canonical binary encoder and `Domain::Cert` BLAKE3 digest
//! for [`ProofTerm`] (`KIND_PROOF_TERM = 7`).

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::SymId;

use crate::cert::CERT_FORMAT_VERSION;
use crate::cert_codec::{CERT_MAGIC, domain_tag};
use crate::cert_error::CertError;
use crate::codec::{Reader, Writer};
use crate::linear::{FarkasCert, FarkasStep, LinearIneq, LinearProblem};
use crate::proof_kernel::decode::read_proof_term;
use crate::proof_kernel::hash::{binop_tag, unop_tag};
use crate::proof_kernel::{
    CaseDomain, ChainKind, EvalDomain, PathStep, ProofExpr, ProofPath, ProofTerm, ProofVal,
    RewriteDir,
};

/// Kind tag of an encoded [`ProofTerm`] inside `b"ZEDVCERT"`.
pub const KIND_PROOF_TERM: u8 = 7;
/// Framed `Domain::Cert` BLAKE3 domain-separation tag for [`ProofTerm`].
pub const PROOF_TERM_HASH_TAG: &str = "zed.verify.proof_kernel.term.v1";

/// Computes the canonical framed `Domain::Cert` BLAKE3-256 digest of `term`.
#[must_use]
pub fn proof_term_digest(term: &ProofTerm) -> Digest {
    let mut w = Writer::default();
    write_proof_term(&mut w, term);
    let payload = w.into_bytes();
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(PROOF_TERM_HASH_TAG);
    h.write_bytes(&payload);
    h.finish()
}

/// Encodes `term` into its unique canonical binary byte string (strictly iterative).
#[must_use]
pub fn encode_proof_term(term: &ProofTerm) -> Vec<u8> {
    let mut w = Writer::default();
    w.raw(&CERT_MAGIC);
    w.raw(&CERT_FORMAT_VERSION.to_le_bytes());
    w.tag(KIND_PROOF_TERM);
    write_proof_term(&mut w, term);
    w.into_bytes()
}

/// Decodes a canonical [`ProofTerm`] byte string strictly iteratively with full
/// anti-OOM bounds checking.
///
/// # Errors
/// Returns [`CertError`] on bad magic, unsupported version, wrong kind,
/// truncation, invalid tags, invalid UTF-8, non-canonical varints/integers,
/// declared lengths exceeding input, or trailing bytes.
pub fn decode_proof_term(bytes: &[u8]) -> Result<ProofTerm, CertError> {
    let mut r = Reader::new(bytes);
    if r.take(CERT_MAGIC.len())? != CERT_MAGIC {
        return Err(CertError::BadMagic);
    }
    let ver = r.take(2)?;
    let found = u16::from_le_bytes([ver[0], ver[1]]);
    if found != CERT_FORMAT_VERSION {
        return Err(CertError::UnsupportedVersion { found });
    }
    let kind = r.byte()?;
    if kind != KIND_PROOF_TERM {
        return Err(CertError::WrongKind {
            expected: KIND_PROOF_TERM,
            found: kind,
        });
    }
    let term = read_proof_term(&mut r)?;
    r.finish()?;
    Ok(term)
}

enum EncodeItem<'a> {
    Term(&'a ProofTerm),
    Expr(&'a ProofExpr),
    Val(&'a ProofVal),
}

fn write_proof_term(w: &mut Writer, root: &ProofTerm) {
    let mut stack = vec![EncodeItem::Term(root)];
    while let Some(item) = stack.pop() {
        match item {
            EncodeItem::Term(term) => write_term_node(w, term, &mut stack),
            EncodeItem::Expr(expr) => write_expr_node(w, expr, &mut stack),
            EncodeItem::Val(val) => write_val_node(w, val, &mut stack),
        }
    }
}

fn write_term_node<'a>(w: &mut Writer, term: &'a ProofTerm, stack: &mut Vec<EncodeItem<'a>>) {
    match term {
        ProofTerm::Eval {
            domains,
            max_points,
        } => write_eval_node(w, domains, *max_points),
        ProofTerm::Domain {
            var_map,
            problem,
            cert,
        } => {
            w.tag(1);
            write_syms(w, var_map);
            write_linear_problem(w, problem);
            write_farkas_cert(w, cert);
        }
        ProofTerm::Rewrite {
            rule,
            direction,
            at,
            bindings,
        } => write_rewrite_node(w, *rule, *direction, at, bindings),
        ProofTerm::Chain {
            kind,
            claims,
            steps,
        } => write_chain_node(w, *kind, claims, steps, stack),
        ProofTerm::Cases { on, domain, arms } => write_cases_node(w, on, domain, arms, stack),
        ProofTerm::Induction { on, base, step } => {
            w.tag(5);
            w.u32v(on.raw());
            stack.push(EncodeItem::Term(step));
            stack.push(EncodeItem::Term(base));
        }
        ProofTerm::Use { rule, args } => {
            w.tag(6);
            w.u32v(rule.0);
            w.count(args.len());
            for a in args {
                write_expr_iter(w, a);
            }
        }
        ProofTerm::Implies { assume, then } => {
            w.tag(7);
            write_expr_iter(w, assume);
            stack.push(EncodeItem::Term(then));
        }
        ProofTerm::Reflect {
            sound,
            formula,
            formula_digest,
        } => {
            w.tag(8);
            w.u32v(sound.0);
            w.digest(formula_digest);
            stack.push(EncodeItem::Expr(formula));
        }
        ProofTerm::Assume { why } => {
            w.tag(9);
            w.count(why.len());
            w.raw(why.as_bytes());
        }
    }
}

fn write_eval_node(w: &mut Writer, domains: &[crate::proof_kernel::EvalBinding], max_points: u32) {
    w.tag(0);
    w.u32v(max_points);
    w.count(domains.len());
    for b in domains {
        w.u32v(b.var.raw());
        write_eval_domain(w, &b.domain);
    }
}

fn write_rewrite_node(
    w: &mut Writer,
    rule: crate::proof_kernel::LawId,
    direction: RewriteDir,
    at: &ProofPath,
    bindings: &[(SymId, ProofExpr)],
) {
    w.tag(2);
    w.u32v(rule.0);
    w.tag(match direction {
        RewriteDir::LeftToRight => 0,
        RewriteDir::RightToLeft => 1,
    });
    write_path(w, at);
    w.count(bindings.len());
    for (sym, expr) in bindings {
        w.u32v(sym.raw());
        write_expr_iter(w, expr);
    }
}

fn write_chain_node<'a>(
    w: &mut Writer,
    kind: ChainKind,
    claims: &[ProofExpr],
    steps: &'a [ProofTerm],
    stack: &mut Vec<EncodeItem<'a>>,
) {
    w.tag(3);
    w.tag(match kind {
        ChainKind::Equality => 0,
        ChainKind::Implication => 1,
    });
    w.count(claims.len());
    for c in claims {
        write_expr_iter(w, c);
    }
    w.count(steps.len());
    for s in steps.iter().rev() {
        stack.push(EncodeItem::Term(s));
    }
}

fn write_cases_node<'a>(
    w: &mut Writer,
    on: &ProofExpr,
    domain: &CaseDomain,
    arms: &'a [crate::proof_kernel::CaseArm],
    stack: &mut Vec<EncodeItem<'a>>,
) {
    w.tag(4);
    write_expr_iter(w, on);
    write_case_domain(w, domain);
    w.count(arms.len());
    for arm in arms.iter().rev() {
        stack.push(EncodeItem::Term(&arm.proof));
        stack.push(EncodeItem::Val(&arm.value));
    }
}

fn write_expr_iter(w: &mut Writer, root: &ProofExpr) {
    let mut stack = vec![EncodeItem::Expr(root)];
    while let Some(item) = stack.pop() {
        match item {
            EncodeItem::Expr(e) => write_expr_node(w, e, &mut stack),
            EncodeItem::Val(v) => write_val_node(w, v, &mut stack),
            EncodeItem::Term(_) => {}
        }
    }
}

fn write_val_iter(w: &mut Writer, root: &ProofVal) {
    let mut stack = vec![EncodeItem::Val(root)];
    while let Some(item) = stack.pop() {
        if let EncodeItem::Val(v) = item {
            write_val_node(w, v, &mut stack);
        }
    }
}

fn write_val_node<'a>(w: &mut Writer, val: &'a ProofVal, stack: &mut Vec<EncodeItem<'a>>) {
    match val {
        ProofVal::Bool(b) => {
            w.tag(0);
            w.tag(u8::from(*b));
        }
        ProofVal::Int(n) => {
            w.tag(1);
            w.int(n);
        }
        ProofVal::Atom(a) => {
            w.tag(2);
            w.u32v(a.raw());
        }
        ProofVal::Tuple(xs) => {
            w.tag(3);
            w.count(xs.len());
            for x in xs.iter().rev() {
                stack.push(EncodeItem::Val(x));
            }
        }
    }
}

fn write_expr_node<'a>(w: &mut Writer, expr: &'a ProofExpr, stack: &mut Vec<EncodeItem<'a>>) {
    match expr {
        ProofExpr::Val(v) => {
            w.tag(0);
            stack.push(EncodeItem::Val(v));
        }
        ProofExpr::Var(sym) => {
            w.tag(1);
            w.u32v(sym.raw());
        }
        ProofExpr::Unary { op, arg } => {
            w.tag(2);
            w.tag(unop_tag(*op));
            stack.push(EncodeItem::Expr(arg));
        }
        ProofExpr::Binary { op, lhs, rhs } => {
            w.tag(3);
            w.tag(binop_tag(*op));
            stack.push(EncodeItem::Expr(rhs));
            stack.push(EncodeItem::Expr(lhs));
        }
        ProofExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            w.tag(4);
            stack.push(EncodeItem::Expr(else_branch));
            stack.push(EncodeItem::Expr(then_branch));
            stack.push(EncodeItem::Expr(cond));
        }
        ProofExpr::Tuple(elems) => {
            w.tag(5);
            w.count(elems.len());
            for e in elems.iter().rev() {
                stack.push(EncodeItem::Expr(e));
            }
        }
        ProofExpr::Call { func, args } => {
            w.tag(6);
            w.u32v(func.raw());
            w.count(args.len());
            for a in args.iter().rev() {
                stack.push(EncodeItem::Expr(a));
            }
        }
        ProofExpr::Let { name, value, body } => {
            w.tag(7);
            w.u32v(name.raw());
            stack.push(EncodeItem::Expr(body));
            stack.push(EncodeItem::Expr(value));
        }
    }
}

fn write_eval_domain(w: &mut Writer, dom: &EvalDomain) {
    match dom {
        EvalDomain::Bool => w.tag(0),
        EvalDomain::IntRange { lo, hi } => {
            w.tag(1);
            w.int(lo);
            w.int(hi);
        }
        EvalDomain::FiniteVals(vals) => {
            w.tag(2);
            w.count(vals.len());
            for v in vals {
                write_val_iter(w, v);
            }
        }
    }
}

fn write_case_domain(w: &mut Writer, dom: &CaseDomain) {
    match dom {
        CaseDomain::Bool => w.tag(0),
        CaseDomain::FiniteAtoms(atoms) => {
            w.tag(1);
            write_syms(w, atoms);
        }
        CaseDomain::IntRange { lo, hi } => {
            w.tag(2);
            w.int(lo);
            w.int(hi);
        }
    }
}

fn write_path(w: &mut Writer, path: &ProofPath) {
    w.count(path.0.len());
    for &step in &path.0 {
        match step {
            PathStep::UnaryArg => w.tag(0),
            PathStep::BinaryLhs => w.tag(1),
            PathStep::BinaryRhs => w.tag(2),
            PathStep::IfCond => w.tag(3),
            PathStep::IfThen => w.tag(4),
            PathStep::IfElse => w.tag(5),
            PathStep::TupleElem(i) => {
                w.tag(6);
                w.u32v(i);
            }
            PathStep::CallArg(i) => {
                w.tag(7);
                w.u32v(i);
            }
            PathStep::LetValue => w.tag(8),
            PathStep::LetBody => w.tag(9),
        }
    }
}

fn write_syms(w: &mut Writer, syms: &[SymId]) {
    w.count(syms.len());
    for &s in syms {
        w.u32v(s.raw());
    }
}

fn write_linear_ineq(w: &mut Writer, row: &LinearIneq) {
    w.count(row.terms.len());
    for t in &row.terms {
        w.u32v(t.var);
        w.int(&t.coeff);
    }
    w.int(&row.bound);
}

fn write_linear_problem(w: &mut Writer, problem: &LinearProblem) {
    w.count(problem.domains.len());
    for &d in &problem.domains {
        w.tag(domain_tag(d));
    }
    w.count(problem.premises.len());
    for p in &problem.premises {
        write_linear_ineq(w, p);
    }
    match &problem.goal {
        None => w.tag(0),
        Some(g) => {
            w.tag(1);
            write_linear_ineq(w, g);
        }
    }
}

fn write_farkas_cert(w: &mut Writer, cert: &FarkasCert) {
    w.count(cert.steps.len());
    for s in &cert.steps {
        match s {
            FarkasStep::Premise(id) => {
                w.tag(0);
                w.u32v(*id);
            }
            FarkasStep::NegatedGoal => w.tag(1),
            FarkasStep::Combine(c) => {
                w.tag(2);
                w.int(&c.w1);
                w.u32v(c.r1);
                w.int(&c.w2);
                w.u32v(c.r2);
                match &c.divisor {
                    None => w.tag(0),
                    Some(d) => {
                        w.tag(1);
                        w.int(d);
                    }
                }
            }
        }
    }
}
