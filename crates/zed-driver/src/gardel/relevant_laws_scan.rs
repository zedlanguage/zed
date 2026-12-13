//! AST annotation, signature, type-facet, and expression body law scanners for
//! `relevant_laws` (`<= 500` LOC split from `relevant_laws.rs`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_intern::Interner;
use zed_syntax::ast::{Annot, AstArena, BinOp, Expr, ExprId, Param, Stmt, Type as AstType, TypeId};
use zed_syntax::format_type;

use super::compat_diff::port_name_from_field;
use super::compat_diff_types::lower_ast_compat_type;
use super::relevant_laws::{LawCategory, RelevantLaw};
use crate::agent_ast_walk::{WalkItem, push_expr_children, push_stmt_children};

pub(super) fn add(
    out: &mut BTreeSet<RelevantLaw>,
    category: LawCategory,
    id: &str,
    name: &str,
    formula: &str,
    source: &str,
) {
    out.insert(RelevantLaw {
        category,
        id: id.to_owned(),
        name: name.to_owned(),
        formula: formula.to_owned(),
        source: source.to_owned(),
    });
}

pub(super) fn analyze_annots(
    annots: &[Annot],
    interner: &Interner,
    out: &mut BTreeSet<RelevantLaw>,
) {
    for a in annots {
        match interner.resolve(a.name).unwrap_or("") {
            "cryptosafe" => {
                add(
                    out,
                    LawCategory::Security,
                    "security.cryptosafe_const_time",
                    "ConstantTimeExecution",
                    "no #secret-dependent branches, table indices, or variable-time division",
                    "annotation:@cryptosafe",
                );
                add(
                    out,
                    LawCategory::Security,
                    "security.cryptosafe_no_foreign_leak",
                    "NoSecretForeignLeak",
                    "#secret values cannot cross @foreign without explicit @declassify",
                    "annotation:@cryptosafe",
                );
            }
            "idempotent" => add(
                out,
                LawCategory::Algebraic,
                "algebraic.idempotence",
                "Idempotence",
                "f(f(x)) == f(x)",
                "annotation:@idempotent",
            ),
            "pure" => add(
                out,
                LawCategory::Algebraic,
                "algebraic.referential_transparency",
                "ReferentialTransparency",
                "f(x) depends solely on explicit arguments",
                "annotation:@pure",
            ),
            "foreign" => add(
                out,
                LawCategory::Security,
                "security.foreign_boundary",
                "UntrustedForeignBoundary",
                "return value validated at FFI wrapper before entering proven Zed code",
                "annotation:@foreign",
            ),
            _ => {}
        }
    }
}

pub(super) fn analyze_sig(
    ast: &AstArena,
    params: &[Param],
    ret_ty: Option<TypeId>,
    interner: &Interner,
    ports: &mut BTreeSet<String>,
    iface_laws: &BTreeMap<String, Vec<(String, String)>>,
    out: &mut BTreeSet<RelevantLaw>,
) {
    for p in params {
        if let Some(tid) = p.ty {
            if format_type(ast, interner, tid) == "MainArgs" {
                ports.insert("MainArgs".to_owned());
            }
            inspect_type(
                ast,
                tid,
                interner.resolve_or_empty(p.name),
                false,
                interner,
                iface_laws,
                out,
            );
        }
    }
    if let Some(rt) = ret_ty {
        inspect_type(ast, rt, "result", true, interner, iface_laws, out);
    }
}

pub(super) fn inspect_type(
    ast: &AstArena,
    root: TypeId,
    label: &str,
    is_return: bool,
    interner: &Interner,
    iface_laws: &BTreeMap<String, Vec<(String, String)>>,
    out: &mut BTreeSet<RelevantLaw>,
) {
    let (_, atoms) = lower_ast_compat_type(ast, root, interner).split_union();
    if is_return && !atoms.is_empty() {
        let list: Vec<String> = atoms.iter().map(|a| format!("#{a}")).collect();
        add(
            out,
            LawCategory::Refinement,
            "refinement.failure_as_data",
            "FailureAsData",
            &format!("callers must handle failure union {}", list.join(" | ")),
            "signature",
        );
    }
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        inspect_type_facets(ast, tid, label, interner, out);
        match ast.ty(tid) {
            Some(AstType::Range { .. }) => {
                let (id, name, role) = if is_return {
                    (
                        "refinement.return_domain",
                        "ReturnDomainGuarantee",
                        "post-condition",
                    )
                } else {
                    (
                        "refinement.param_domain",
                        "ParamDomainGuard",
                        "pre-condition",
                    )
                };
                add(
                    out,
                    LawCategory::Refinement,
                    id,
                    name,
                    &format!(
                        "{role}: `{label}` satisfies `{}`",
                        format_type(ast, interner, tid)
                    ),
                    "signature",
                );
            }
            Some(AstType::Name(path)) => {
                if let Some(head) = path.last().and_then(|&s| interner.resolve(s))
                    && let Some(laws) = iface_laws.get(head)
                {
                    for (ln, body) in laws {
                        add(
                            out,
                            LawCategory::Algebraic,
                            &format!("interface.{head}.{ln}"),
                            ln,
                            body,
                            &format!("interface:{head}"),
                        );
                    }
                }
            }
            Some(AstType::Or(xs) | AstType::And(xs) | AstType::Tuple(xs)) => {
                stack.extend(xs.iter().copied());
            }
            Some(AstType::Array(inner) | AstType::Not(inner)) => stack.push(*inner),
            _ => {}
        }
    }
}

fn inspect_type_facets(
    ast: &AstArena,
    tid: TypeId,
    label: &str,
    interner: &Interner,
    out: &mut BTreeSet<RelevantLaw>,
) {
    for f in ast.type_facets(tid).unwrap_or(&[]) {
        match interner.resolve(f.facet).unwrap_or("") {
            "secret" | "taint" => add(
                out,
                LawCategory::Security,
                "security.secret_taint_confinement",
                "SecretTaintConfinement",
                &format!("`{label}` carries security taint requiring sanitization"),
                "signature",
            ),
            "mustConsume" | "consumes" => add(
                out,
                LawCategory::Security,
                "security.linear_resource",
                "LinearResourceObligation",
                &format!("`{label}` must be consumed exactly once"),
                "signature",
            ),
            _ => {}
        }
    }
}

pub(super) fn scan_expr(
    ast: &AstArena,
    root: ExprId,
    interner: &Interner,
    ports: &mut BTreeSet<String>,
    out: &mut BTreeSet<RelevantLaw>,
) {
    let mut stack = vec![WalkItem::Expr(root)];
    while let Some(item) = stack.pop() {
        match item {
            WalkItem::Expr(eid) => {
                match ast.expr(eid) {
                    Some(Expr::Binary { op, .. }) => record_binop(*op, out),
                    Some(Expr::Index { .. }) => add(
                        out,
                        LawCategory::Refinement,
                        "refinement.in_bounds_index",
                        "InBoundsIndex",
                        "collection index requires bounds proof or #outOfBounds handling",
                        "body",
                    ),
                    Some(Expr::Field { field, .. }) => {
                        if let Some(p) = port_name_from_field(interner.resolve_or_empty(*field)) {
                            ports.insert(p.to_owned());
                        }
                    }
                    _ => {}
                }
                push_expr_children(ast, eid, &mut stack);
            }
            WalkItem::Stmt(sid) => {
                if let Some(Stmt::Push { target, .. }) = ast.stmt(sid) {
                    if let Some(ps) = target.port
                        && let Some(p) = port_name_from_field(interner.resolve_or_empty(ps))
                    {
                        ports.insert(p.to_owned());
                    }
                    for &seg in &target.path {
                        if let Some(p) = port_name_from_field(interner.resolve_or_empty(seg)) {
                            ports.insert(p.to_owned());
                        }
                    }
                }
                push_stmt_children(ast, sid, &mut stack);
            }
            WalkItem::Decl(_) => {}
        }
    }
}

fn record_binop(op: BinOp, out: &mut BTreeSet<RelevantLaw>) {
    match op {
        BinOp::Add => {
            add(
                out,
                LawCategory::Algebraic,
                "algebraic.add_comm",
                "AddCommutative",
                "a + b == b + a",
                "body",
            );
            add(
                out,
                LawCategory::Algebraic,
                "algebraic.add_assoc",
                "AddAssociative",
                "(a + b) + c == a + (b + c)",
                "body",
            );
        }
        BinOp::Mul => {
            add(
                out,
                LawCategory::Algebraic,
                "algebraic.mul_comm",
                "MulCommutative",
                "a * b == b * a",
                "body",
            );
            add(
                out,
                LawCategory::Algebraic,
                "algebraic.mul_assoc",
                "MulAssociative",
                "(a * b) * c == a * (b * c)",
                "body",
            );
        }
        BinOp::Div | BinOp::Mod => add(
            out,
            LawCategory::Refinement,
            "refinement.nonzero_divisor",
            "NonZeroDivisor",
            "divisor must be proven != 0 or #divByZero handled",
            "body",
        ),
        BinOp::And | BinOp::Or => add(
            out,
            LawCategory::Algebraic,
            "algebraic.boolean_lattice",
            "BooleanLattice",
            "boolean &&/|| obey associativity, idempotence, and De Morgan laws",
            "body",
        ),
        BinOp::Eq | BinOp::Ne => add(
            out,
            LawCategory::Algebraic,
            "algebraic.eq_equivalence",
            "EquivalenceRelation",
            "equality is reflexive, symmetric, and transitive",
            "body",
        ),
        _ => {}
    }
}

pub(super) fn finalize_ports(
    ports: &BTreeSet<String>,
    annots: &[Annot],
    interner: &Interner,
    src: &str,
    out: &mut BTreeSet<RelevantLaw>,
) {
    let is_f = annots
        .iter()
        .any(|a| interner.resolve(a.name) == Some("foreign"));
    if ports.is_empty() && !is_f {
        add(
            out,
            LawCategory::Algebraic,
            "algebraic.referential_transparency",
            "ReferentialTransparency",
            "pure evaluation produces identical output for equal inputs",
            src,
        );
        add(
            out,
            LawCategory::Security,
            "security.zero_ambient_authority",
            "ZeroAmbientAuthority",
            "PortCaps = [] (zero external port capabilities required)",
            src,
        );
    } else if !ports.is_empty() {
        let list: Vec<&str> = ports.iter().map(String::as_str).collect();
        add(
            out,
            LawCategory::Security,
            "security.port_confinement",
            "PortCapabilityConfinement",
            &format!("confined strictly to ports [{}]", list.join(", ")),
            src,
        );
    }
}
