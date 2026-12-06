//! Operator notation elaboration (`design/04-01 §8.1(4)`) and theory morphisms
//! (`design/04-01 §8.2(4)`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::Span;

use super::error::TheoryError;
use super::expr_rename::{alpha_equiv_law, morphism_arrows_compatible, rename_law};
use super::model::{ExpandedTheory, TheoryId};
use super::registry::{TheoryRegistry, sym_str};

/// Surface operator or numeric literal elaborated against an in-scope theory parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TheorySurfaceOp {
    /// `+` -> `add` (requires commutativity law on `add`).
    Add,
    /// Binary `-` -> `sub`.
    Sub,
    /// Unary `-` -> `neg`.
    Neg,
    /// `*` -> `mul`.
    Mul,
    /// `/` -> `mul(a, inv(b))` (requires commutativity law on `mul` and `inv` op).
    Div,
    /// `<=` -> `le`.
    Le,
    /// `<` -> `lt`.
    Lt,
    /// `0` -> `zero`.
    LitZero,
    /// `1` -> `one`.
    LitOne,
    /// Natural literal `n` -> `ofNat(M, n)`.
    LitNat(u64),
}

impl TheorySurfaceOp {
    /// Canonical Zed surface operator token string.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Neg => "unary -",
            Self::Mul => "*",
            Self::Div => "/",
            Self::Le => "<=",
            Self::Lt => "<",
            Self::LitZero => "0",
            Self::LitOne => "1",
            Self::LitNat(_) => "nat",
        }
    }

    const fn required_fields(self) -> &'static [&'static str] {
        match self {
            Self::Add => &["add"],
            Self::Sub => &["sub"],
            Self::Neg => &["neg"],
            Self::Mul => &["mul"],
            Self::Div => &["mul", "inv"],
            Self::Le => &["le"],
            Self::Lt => &["lt"],
            Self::LitZero => &["zero"],
            Self::LitOne => &["one"],
            Self::LitNat(_) => &["ofNat"],
        }
    }
}

/// An in-scope theory parameter binding `(param_name: Theory(carrier))`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TheoryParamBinding {
    /// Parameter binder name (e.g. `mon`, `ring`, `field`).
    pub param_name: SymId,
    /// Bound theory identifier.
    pub theory: TheoryId,
    /// Carrier type variable or concrete carrier symbol.
    pub carrier: SymId,
    /// `true` iff the bound carrier has refuted built-in axioms (e.g. `f64`).
    pub carrier_has_refuted_axioms: bool,
}

/// Result of elaborating a surface operator against in-scope theory parameters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElaboratedTheoryOp {
    /// Selected theory parameter binding.
    pub param_name: SymId,
    /// Selected theory identifier.
    pub theory: TheoryId,
    /// Elaborated method call sequence (e.g. `["mul", "inv"]` for `/`).
    pub target_fields: Vec<&'static str>,
}

/// Elaborates `op` on `carrier` against in-scope `params`, enforcing all four
/// normative rules of `design/04-01 §8.1(4)`.
///
/// # Errors
/// Returns a [`TheoryError`] with verified repair options on ambiguity or rule violation.
pub fn elaborate_theory_op(
    registry: &TheoryRegistry,
    params: &[TheoryParamBinding],
    carrier: SymId,
    op: TheorySurfaceOp,
    span: Span,
    interner: &Interner,
) -> Result<ElaboratedTheoryOp, TheoryError> {
    let fields = op.required_fields();
    let mut matches: Vec<(&TheoryParamBinding, &ExpandedTheory)> = Vec::new();
    for binding in params {
        if binding.carrier != carrier {
            continue;
        }
        let Some(exp) = registry.expanded(binding.theory) else {
            continue;
        };
        let has_all = fields.iter().all(|req| {
            exp.ops
                .iter()
                .any(|o| interner.resolve(o.name) == Some(*req))
        });
        if has_all {
            matches.push((binding, exp));
        }
    }
    if matches.is_empty() {
        return Err(TheoryError::MissingMember {
            model: sym_str(interner, carrier).to_owned(),
            theory: "in-scope theory".to_owned(),
            kind: "operation",
            member: fields.join("/"),
            span,
        });
    }
    if matches.len() > 1 {
        let first = sym_str(interner, matches[0].0.param_name).to_owned();
        let second = sym_str(interner, matches[1].0.param_name).to_owned();
        return Err(TheoryError::AmbiguousTheoryOp {
            op: op.as_str(),
            field: fields[0].to_owned(),
            first,
            second,
            span,
        });
    }
    let (binding, exp) = matches[0];
    let tname = sym_str(interner, exp.name);
    if exp.has_inv_op && binding.carrier_has_refuted_axioms {
        return Err(TheoryError::RefutedCarrierForInv {
            theory: tname.to_owned(),
            carrier: sym_str(interner, carrier).to_owned(),
            span,
        });
    }
    if op == TheorySurfaceOp::Add && !exp.has_commutative_add {
        return Err(TheoryError::OpRequiresCommutativity {
            op: "+",
            theory: tname.to_owned(),
            required_op: "add",
            span,
        });
    }
    if op == TheorySurfaceOp::Div && !exp.has_commutative_mul {
        return Err(TheoryError::OpRequiresCommutativity {
            op: "/",
            theory: tname.to_owned(),
            required_op: "mul",
            span,
        });
    }
    Ok(ElaboratedTheoryOp {
        param_name: binding.param_name,
        theory: binding.theory,
        target_fields: fields.to_vec(),
    })
}

/// Specification of a theory morphism `f(src: SourceTheory(T)) -> TargetTheory(T)`
/// (`design/04-01 §8.2(4)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TheoryMorphismSpec {
    /// Morphism function name (e.g. `additive`, `multiplicative`, `dual`).
    pub name: SymId,
    /// Source theory identifier.
    pub source: TheoryId,
    /// Target theory identifier.
    pub target: TheoryId,
    /// Mapping `(target_op_name, source_op_name)` covering every target operation.
    pub op_map: Vec<(SymId, SymId)>,
    /// Mapping `(target_law_name, source_law_name)` transporting every target law.
    pub law_transport: Vec<(SymId, SymId)>,
    /// Declaration span.
    pub span: Span,
}

/// Verified theory morphism allowing theorems proved over `target` to transport
/// once across every model of `source` without per-model re-verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedMorphism {
    /// Source theory interface-pinned digest.
    pub source_interface_digest: Digest,
    /// Target theory interface-pinned digest.
    pub target_interface_digest: Digest,
    /// Canonical morphism digest (depends strictly on interfaces & mappings).
    pub morphism_digest: Digest,
}

/// Validates that `morphism` maps every required operation and transports every
/// required law of `morphism.target` cleanly from `morphism.source`.
///
/// # Errors
/// Returns all [`TheoryError::InvalidMorphism`] violations.
pub fn check_theory_morphism(
    registry: &TheoryRegistry,
    morphism: &TheoryMorphismSpec,
    interner: &Interner,
) -> Result<VerifiedMorphism, Vec<TheoryError>> {
    let mname = sym_str(interner, morphism.name);
    let (Some(src), Some(dst)) = (
        registry.expanded(morphism.source),
        registry.expanded(morphism.target),
    ) else {
        return Err(vec![TheoryError::InvalidMorphism {
            morphism: mname.to_owned(),
            source_theory: format!("{:?}", morphism.source),
            target_theory: format!("{:?}", morphism.target),
            detail: "source or target theory is not registered".to_owned(),
            span: morphism.span,
        }]);
    };
    let sname = sym_str(interner, src.name);
    let dname = sym_str(interner, dst.name);
    let mut errs = Vec::new();
    let op_map: FastHashMap<SymId, SymId> = morphism.op_map.iter().copied().collect();
    check_morphism_ops(
        src, dst, morphism, &op_map, mname, sname, dname, interner, &mut errs,
    );
    check_morphism_preds(src, dst, morphism, mname, sname, dname, interner, &mut errs);
    check_morphism_laws(
        src, dst, morphism, &op_map, mname, sname, dname, interner, &mut errs,
    );
    if !errs.is_empty() {
        return Err(errs);
    }
    let morphism_digest = compute_morphism_digest(
        mname,
        src.interface_digest,
        dst.interface_digest,
        &morphism.op_map,
        &morphism.law_transport,
        interner,
    );
    Ok(VerifiedMorphism {
        source_interface_digest: src.interface_digest,
        target_interface_digest: dst.interface_digest,
        morphism_digest,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks operation mappings, arities, and partial-arrow guards of a theory morphism"
)]
fn check_morphism_ops(
    src: &ExpandedTheory,
    dst: &ExpandedTheory,
    morphism: &TheoryMorphismSpec,
    op_map: &FastHashMap<SymId, SymId>,
    mname: &str,
    sname: &str,
    dname: &str,
    interner: &Interner,
    errs: &mut Vec<TheoryError>,
) {
    for dst_op in &dst.ops {
        let Some(&src_op_sym) = op_map.get(&dst_op.name) else {
            errs.push(TheoryError::InvalidMorphism {
                morphism: mname.to_owned(),
                source_theory: sname.to_owned(),
                target_theory: dname.to_owned(),
                detail: format!(
                    "target operation `{}` has no source mapping",
                    sym_str(interner, dst_op.name)
                ),
                span: morphism.span,
            });
            continue;
        };
        let Some(&src_idx) = src.op_index.get(&src_op_sym) else {
            errs.push(TheoryError::InvalidMorphism {
                morphism: mname.to_owned(),
                source_theory: sname.to_owned(),
                target_theory: dname.to_owned(),
                detail: format!(
                    "mapped source operation `{}` does not exist in `{sname}`",
                    sym_str(interner, src_op_sym)
                ),
                span: morphism.span,
            });
            continue;
        };
        let src_op = &src.ops[src_idx];
        if src_op.arity != dst_op.arity {
            errs.push(TheoryError::InvalidMorphism {
                morphism: mname.to_owned(),
                source_theory: sname.to_owned(),
                target_theory: dname.to_owned(),
                detail: format!(
                    "arity mismatch for target op `{}` (expected {}, source has {})",
                    sym_str(interner, dst_op.name),
                    dst_op.arity,
                    src_op.arity
                ),
                span: morphism.span,
            });
        } else if !morphism_arrows_compatible(&src_op.arrows, &dst_op.arrows, op_map) {
            errs.push(TheoryError::InvalidMorphism {
                morphism: mname.to_owned(),
                source_theory: sname.to_owned(),
                target_theory: dname.to_owned(),
                detail: format!(
                    "arrow/guard signature mismatch for target op `{}` mapped to `{}`",
                    sym_str(interner, dst_op.name),
                    sym_str(interner, src_op_sym)
                ),
                span: morphism.span,
            });
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks `@erased` predicate compatibility across a theory morphism"
)]
fn check_morphism_preds(
    src: &ExpandedTheory,
    dst: &ExpandedTheory,
    morphism: &TheoryMorphismSpec,
    mname: &str,
    sname: &str,
    dname: &str,
    interner: &Interner,
    errs: &mut Vec<TheoryError>,
) {
    let src_preds: FastHashMap<SymId, (u16, Digest)> = src
        .erased_predicates
        .iter()
        .map(|p| (p.name, (p.arity, p.signature_digest)))
        .collect();
    for dp in &dst.erased_predicates {
        match src_preds.get(&dp.name) {
            Some(&(arity, sig)) if arity == dp.arity && sig == dp.signature_digest => {}
            _ => errs.push(TheoryError::InvalidMorphism {
                morphism: mname.to_owned(),
                source_theory: sname.to_owned(),
                target_theory: dname.to_owned(),
                detail: format!(
                    "target `@erased` predicate `{}` is missing or incompatible in `{sname}`",
                    sym_str(interner, dp.name)
                ),
                span: morphism.span,
            }),
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "verifies op-renamed alpha-equivalence of transported theory laws"
)]
fn check_morphism_laws(
    src: &ExpandedTheory,
    dst: &ExpandedTheory,
    morphism: &TheoryMorphismSpec,
    op_map: &FastHashMap<SymId, SymId>,
    mname: &str,
    sname: &str,
    dname: &str,
    interner: &Interner,
    errs: &mut Vec<TheoryError>,
) {
    let law_map: FastHashMap<SymId, SymId> = morphism.law_transport.iter().copied().collect();
    for dst_law in &dst.laws {
        let Some(&src_law_sym) = law_map.get(&dst_law.name) else {
            errs.push(TheoryError::InvalidMorphism {
                morphism: mname.to_owned(),
                source_theory: sname.to_owned(),
                target_theory: dname.to_owned(),
                detail: format!(
                    "target law `{}` is not transported from `{sname}`",
                    sym_str(interner, dst_law.name)
                ),
                span: morphism.span,
            });
            continue;
        };
        let Some(&src_idx) = src.law_index.get(&src_law_sym) else {
            errs.push(TheoryError::InvalidMorphism {
                morphism: mname.to_owned(),
                source_theory: sname.to_owned(),
                target_theory: dname.to_owned(),
                detail: format!(
                    "source law `{}` does not exist in `{sname}`",
                    sym_str(interner, src_law_sym)
                ),
                span: morphism.span,
            });
            continue;
        };
        let renamed_dst = rename_law(dst_law, op_map, None);
        if !alpha_equiv_law(&src.laws[src_idx], &renamed_dst) {
            errs.push(TheoryError::InvalidMorphism {
                morphism: mname.to_owned(),
                source_theory: sname.to_owned(),
                target_theory: dname.to_owned(),
                detail: format!(
                    "source law `{}` does not match op-renamed target law `{}`",
                    sym_str(interner, src_law_sym),
                    sym_str(interner, dst_law.name)
                ),
                span: morphism.span,
            });
        }
    }
}

fn compute_morphism_digest(
    name: &str,
    src_dig: Digest,
    dst_dig: Digest,
    op_map: &[(SymId, SymId)],
    law_map: &[(SymId, SymId)],
    interner: &Interner,
) -> Digest {
    let mut h = Hasher::new(Domain::Type);
    h.write_str("zed.check.theories.morphism.v1");
    h.write_str(name);
    h.write_digest(src_dig);
    h.write_digest(dst_dig);
    let mut ops: Vec<(&str, &str)> = op_map
        .iter()
        .map(|&(d, s)| (sym_str(interner, d), sym_str(interner, s)))
        .collect();
    ops.sort_unstable();
    h.write_u64(ops.len() as u64);
    for (d, s) in ops {
        h.write_str(d);
        h.write_str(s);
    }
    let mut laws: Vec<(&str, &str)> = law_map
        .iter()
        .map(|&(d, s)| (sym_str(interner, d), sym_str(interner, s)))
        .collect();
    laws.sort_unstable();
    h.write_u64(laws.len() as u64);
    for (d, s) in laws {
        h.write_str(d);
        h.write_str(s);
    }
    h.finish()
}
