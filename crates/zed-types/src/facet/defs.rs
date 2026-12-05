//! Canonical content-addressed `Facet(E, V)` and `Reduction(E, R, V)`
//! descriptors (`design/04-04 §2.2`).

#![forbid(unsafe_code)]

use zed_hash::Hasher;

use super::{
    FacetError, FacetId, FacetKind, FacetTarget, FiniteLattice, PrintedForm, ReductionId,
    TransferClass,
};

const DOMAIN_FACET_DEF: &str = "zed.facet.def.v1";
const DOMAIN_REDUCTION_DEF: &str = "zed.facet.reduction.v1";

/// Result-type transformation applied by an evaluation-attached facet (`design/04-04 §2.3.1`).
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TypeChangeKind {
    /// Identity transformation `t -> t` (default).
    #[default]
    Identity,
    /// Unions a failure/effect atom onto the result type (e.g., `@timeout(d): T -> T | #timeout`).
    UnionAtom(String),
}

impl TypeChangeKind {
    fn write_hash(&self, h: &mut Hasher) {
        match self {
            Self::Identity => h.write_tag(0),
            Self::UnionAtom(atom) => {
                h.write_tag(1);
                h.write_str(atom);
            }
        }
    }
}

/// Construction input for [`FacetDef::new`].
#[derive(Clone, Debug)]
pub struct FacetDefInput {
    /// Canonical facet name (e.g. `"units"`, `"taint"`, `"parity"`).
    pub name: String,
    /// Normative facet kind (`#semantic`, `#evidence`, or `#hint`).
    pub kind: FacetKind,
    /// Propagation transfer class (`design/04-04 §2.5`).
    pub transfer_class: TransferClass,
    /// Backing finite lattice `Lattice(E)`.
    pub lattice: FiniteLattice,
    /// Whether a concretization predicate `holds: (E, V) -> bool` is provided.
    pub has_holds: bool,
    /// Canonical diagnostic/formatter printing form.
    pub printed_form: PrintedForm,
    /// Allowed attachment target categories.
    pub targets: FacetTarget,
    /// Evaluation-attached result type transform (`typeChange`).
    pub type_change: TypeChangeKind,
    /// Whether `without name(args)` is permitted on values carrying this facet.
    pub removable: bool,
    /// Whether multiple facts of this facet combine as an unordered set.
    pub repeatable: bool,
}

/// Canonical validated descriptor for a `Facet(E, V)` definition (`design/04-04 §2.2`).
///
/// Enforces all structural invariants at construction time:
/// - `has_holds == (kind == FacetKind::Evidence)`
/// - `!(repeatable && removable)`
/// - `!targets.is_empty()`
/// - all nine [`FiniteLattice::verify_laws`] hold.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FacetDef {
    /// Canonical content-addressed identifier derived from all structural fields.
    pub id: FacetId,
    /// Canonical facet name.
    pub name: String,
    /// Normative facet kind.
    pub kind: FacetKind,
    /// Propagation transfer class.
    pub transfer_class: TransferClass,
    /// Validated finite lattice `Lattice(E)`.
    pub lattice: FiniteLattice,
    /// Whether `holds` is present (always equals `kind == FacetKind::Evidence`).
    pub has_holds: bool,
    /// Canonical printed spelling (`#annotation` or `#with`).
    pub printed_form: PrintedForm,
    /// Allowed target category bitmask.
    pub targets: FacetTarget,
    /// Evaluation-attached result type transformation.
    pub type_change: TypeChangeKind,
    /// Whether `without` removal is permitted.
    pub removable: bool,
    /// Whether repeated facts form an unordered set.
    pub repeatable: bool,
}

impl FacetDef {
    /// Validates invariants and lattice laws, returning a content-addressed [`FacetDef`].
    pub fn new(input: FacetDefInput) -> Result<Self, FacetError> {
        let expected_holds = input.kind == FacetKind::Evidence;
        if input.has_holds != expected_holds {
            return Err(FacetError::InvalidHoldsContract {
                name: input.name,
                kind: input.kind,
                has_holds: input.has_holds,
            });
        }
        if input.repeatable && input.removable {
            return Err(FacetError::RepeatableAndRemovable { name: input.name });
        }
        if input.targets.is_empty() {
            return Err(FacetError::EmptyTargets { name: input.name });
        }
        input.lattice.verify_laws()?;
        Ok(Self::from_validated(input))
    }

    pub(crate) fn from_validated(input: FacetDefInput) -> Self {
        let id = compute_facet_id(&input);
        Self {
            id,
            name: input.name,
            kind: input.kind,
            transfer_class: input.transfer_class,
            lattice: input.lattice,
            has_holds: input.has_holds,
            printed_form: input.printed_form,
            targets: input.targets,
            type_change: input.type_change,
            removable: input.removable,
            repeatable: input.repeatable,
        }
    }

    /// Returns `true` iff this facet enters runtime/semantic value equality (`design/04-04 §2.1`).
    #[must_use]
    pub fn enters_value_equality(&self) -> bool {
        self.kind.enters_value_equality(self.name == "order")
    }
}

fn compute_facet_id(input: &FacetDefInput) -> FacetId {
    let mut h = Hasher::with_domain(DOMAIN_FACET_DEF);
    h.write_str(&input.name);
    h.write_u8(input.kind as u8);
    h.write_u8(input.transfer_class as u8);
    input.lattice.write_canonical_hash(&mut h);
    h.write_bool(input.has_holds);
    h.write_u8(input.printed_form as u8);
    h.write_u8(input.targets.bits());
    input.type_change.write_hash(&mut h);
    h.write_bool(input.removable);
    h.write_bool(input.repeatable);
    FacetId(h.finish())
}

/// Construction input for [`ReductionDef::new`].
#[derive(Clone, Debug)]
pub struct ReductionDefInput {
    /// Human-readable reduction name (e.g. `"parity_from_sign"`).
    pub name: String,
    /// Target facet `of: Facet(E, V)` refined by this reduction.
    pub of: FacetId,
    /// Source facet `from: Facet(R, V)` supplying extra knowledge.
    pub from: FacetId,
    /// Cardinality of `E` (`of.lattice.len()`).
    pub of_len: u16,
    /// Cardinality of `R` (`from.lattice.len()`).
    pub from_len: u16,
    /// Row-major `of_len * from_len` reduction table mapping `(e, r) -> reduce(e, r) in E`.
    pub table: Vec<u16>,
}

/// Canonical content-addressed `Reduction(E, R, V)` descriptor (`design/04-04 §2.2`).
///
/// Its [`ReductionId`] is derived deterministically from `(name, of, from, of_len, from_len, table)`
/// and defines the global canonical reduction execution order across the entire program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReductionDef {
    /// Canonical content-addressed identifier defining deterministic reduction order.
    pub id: ReductionId,
    /// Human-readable reduction name.
    pub name: String,
    /// Target facet id (`of`).
    pub of: FacetId,
    /// Source facet id (`from`).
    pub from: FacetId,
    /// Number of elements in `of`'s lattice.
    pub of_len: u16,
    /// Number of elements in `from`'s lattice.
    pub from_len: u16,
    /// Flat row-major `of_len * from_len` map `(e, r) -> E`.
    pub table: Vec<u16>,
}

impl ReductionDef {
    /// Validates table dimensions and bounds and computes the canonical [`ReductionId`].
    pub fn new(input: ReductionDefInput) -> Result<Self, FacetError> {
        let e_n = usize::from(input.of_len);
        let r_n = usize::from(input.from_len);
        if e_n == 0 || r_n == 0 {
            return Err(FacetError::ReductionDomainMismatch {
                name: input.name,
                detail: "reduction lattice dimensions must be non-zero".to_owned(),
            });
        }
        let expected = e_n.saturating_mul(r_n);
        if input.table.len() != expected {
            return Err(FacetError::ReductionDomainMismatch {
                name: input.name,
                detail: format!(
                    "expected {expected} table entries ({e_n}x{r_n}), got {}",
                    input.table.len()
                ),
            });
        }
        for &out in &input.table {
            if usize::from(out) >= e_n {
                return Err(FacetError::ReductionDomainMismatch {
                    name: input.name,
                    detail: format!("output element {out} out of range 0..{e_n}"),
                });
            }
        }
        let id = compute_reduction_id(&input);
        Ok(Self {
            id,
            name: input.name,
            of: input.of,
            from: input.from,
            of_len: input.of_len,
            from_len: input.from_len,
            table: input.table,
        })
    }

    /// Evaluates `reduce(e, r)` in `O(1)` without allocating.
    #[must_use]
    pub fn apply(&self, e: u16, r: u16) -> Option<u16> {
        if e >= self.of_len || r >= self.from_len {
            return None;
        }
        let idx = usize::from(e) * usize::from(self.from_len) + usize::from(r);
        self.table.get(idx).copied()
    }
}

fn compute_reduction_id(input: &ReductionDefInput) -> ReductionId {
    let mut h = Hasher::with_domain(DOMAIN_REDUCTION_DEF);
    h.write_str(&input.name);
    h.write_digest(input.of.digest());
    h.write_digest(input.from.digest());
    h.write_u32(u32::from(input.of_len));
    h.write_u32(u32::from(input.from_len));
    h.write_slice(&input.table, |hh, &v| hh.write_u32(u32::from(v)));
    ReductionId(h.finish())
}
