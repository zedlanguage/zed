//! Complete table of the 25 normative prelude facets (`design/04-04 §2.3`–`§2.5`, `design/05-09 §2`).

#![forbid(unsafe_code)]

use super::{
    FacetDef, FacetDefInput, FacetKind, FacetTarget, FiniteLattice, PrintedForm, TransferClass,
    TypeChangeKind,
};

/// Exact normative count of prelude facets in `design/04-04 §2.4` + `design/05-09 §2`.
pub const PRELUDE_FACET_COUNT: usize = 25;

struct PreludeRow {
    name: &'static str,
    kind: FacetKind,
    transfer_class: TransferClass,
    removable: bool,
    printed_form: PrintedForm,
    targets: FacetTarget,
    lattice_kind: PreludeLatticeKind,
}

#[derive(Clone, Copy)]
enum PreludeLatticeKind {
    Trivial,
    Taint,
    Inexact,
    Precision,
    Endian,
    Layout,
    EvidenceFlag,
}

const PRELUDE_ROWS: [PreludeRow; PRELUDE_FACET_COUNT] = [
    // Quantity (2) — ONLY `units`, `names`, `order` set `removable: true` (§2.3.5)
    PreludeRow {
        name: "units",
        kind: FacetKind::Semantic,
        transfer_class: TransferClass::Quantity,
        removable: true,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE.union(FacetTarget::TYPE),
        lattice_kind: PreludeLatticeKind::Trivial,
    },
    PreludeRow {
        name: "assumedUnits",
        kind: FacetKind::Semantic,
        transfer_class: TransferClass::Quantity,
        removable: false,
        printed_form: PrintedForm::With,
        targets: FacetTarget::TYPE,
        lattice_kind: PreludeLatticeKind::Trivial,
    },
    // Flow (4)
    PreludeRow {
        name: "taint",
        kind: FacetKind::Semantic,
        transfer_class: TransferClass::Flow,
        removable: false,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE
            .union(FacetTarget::TYPE)
            .union(FacetTarget::FUNCTION)
            .union(FacetTarget::PORT),
        lattice_kind: PreludeLatticeKind::Taint,
    },
    PreludeRow {
        name: "inexact",
        kind: FacetKind::Semantic,
        transfer_class: TransferClass::Flow,
        removable: false,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE.union(FacetTarget::TYPE),
        lattice_kind: PreludeLatticeKind::Inexact,
    },
    PreludeRow {
        name: "precision",
        kind: FacetKind::Semantic,
        transfer_class: TransferClass::Flow,
        removable: false,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE.union(FacetTarget::TYPE),
        lattice_kind: PreludeLatticeKind::Precision,
    },
    PreludeRow {
        name: "mustConsume",
        kind: FacetKind::Semantic,
        transfer_class: TransferClass::Flow,
        removable: false,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE
            .union(FacetTarget::TYPE)
            .union(FacetTarget::PORT),
        lattice_kind: PreludeLatticeKind::Trivial,
    },
    // Level (2) — both `order` and `names` set `removable: true`
    PreludeRow {
        name: "order",
        kind: FacetKind::Semantic,
        transfer_class: TransferClass::Level,
        removable: true,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE.union(FacetTarget::TYPE),
        lattice_kind: PreludeLatticeKind::Trivial,
    },
    PreludeRow {
        name: "names",
        kind: FacetKind::Hint,
        transfer_class: TransferClass::Level,
        removable: true,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE.union(FacetTarget::TYPE),
        lattice_kind: PreludeLatticeKind::Trivial,
    },
    // Representation (5)
    PreludeRow {
        name: "reducer",
        kind: FacetKind::Semantic,
        transfer_class: TransferClass::Representation,
        removable: false,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE.union(FacetTarget::TYPE),
        lattice_kind: PreludeLatticeKind::Trivial,
    },
    PreludeRow {
        name: "bits",
        kind: FacetKind::Semantic,
        transfer_class: TransferClass::Representation,
        removable: false,
        printed_form: PrintedForm::With,
        targets: FacetTarget::TYPE.union(FacetTarget::DECL),
        lattice_kind: PreludeLatticeKind::Trivial,
    },
    PreludeRow {
        name: "endian",
        kind: FacetKind::Semantic,
        transfer_class: TransferClass::Representation,
        removable: false,
        printed_form: PrintedForm::With,
        targets: FacetTarget::TYPE.union(FacetTarget::DECL),
        lattice_kind: PreludeLatticeKind::Endian,
    },
    PreludeRow {
        name: "layout",
        kind: FacetKind::Hint,
        transfer_class: TransferClass::Representation,
        removable: false,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE
            .union(FacetTarget::TYPE)
            .union(FacetTarget::DECL),
        lattice_kind: PreludeLatticeKind::Layout,
    },
    PreludeRow {
        name: "store",
        kind: FacetKind::Hint,
        transfer_class: TransferClass::Representation,
        removable: false,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE
            .union(FacetTarget::TYPE)
            .union(FacetTarget::DECL),
        lattice_kind: PreludeLatticeKind::Trivial,
    },
    // Evidence (5)
    PreludeRow {
        name: "associative",
        kind: FacetKind::Evidence,
        transfer_class: TransferClass::EvidenceHint,
        removable: false,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::FUNCTION.union(FacetTarget::VALUE),
        lattice_kind: PreludeLatticeKind::EvidenceFlag,
    },
    PreludeRow {
        name: "commutative",
        kind: FacetKind::Evidence,
        transfer_class: TransferClass::EvidenceHint,
        removable: false,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::FUNCTION.union(FacetTarget::VALUE),
        lattice_kind: PreludeLatticeKind::EvidenceFlag,
    },
    PreludeRow {
        name: "idempotent",
        kind: FacetKind::Evidence,
        transfer_class: TransferClass::EvidenceHint,
        removable: false,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::FUNCTION.union(FacetTarget::VALUE),
        lattice_kind: PreludeLatticeKind::EvidenceFlag,
    },
    PreludeRow {
        name: "idempotentWrite",
        kind: FacetKind::Evidence,
        transfer_class: TransferClass::EvidenceHint,
        removable: false,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::FUNCTION
            .union(FacetTarget::EVAL)
            .union(FacetTarget::PORT)
            .union(FacetTarget::VALUE)
            .union(FacetTarget::DECL),
        lattice_kind: PreludeLatticeKind::EvidenceFlag,
    },
    PreludeRow {
        name: "injective",
        kind: FacetKind::Evidence,
        transfer_class: TransferClass::EvidenceHint,
        removable: false,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::FUNCTION.union(FacetTarget::VALUE),
        lattice_kind: PreludeLatticeKind::EvidenceFlag,
    },
    // Hints (7)
    PreludeRow {
        name: "cost",
        kind: FacetKind::Hint,
        transfer_class: TransferClass::EvidenceHint,
        removable: false,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::FUNCTION.union(FacetTarget::EVAL),
        lattice_kind: PreludeLatticeKind::Trivial,
    },
    PreludeRow {
        name: "fused",
        kind: FacetKind::Hint,
        transfer_class: TransferClass::EvidenceHint,
        removable: false,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::FUNCTION
            .union(FacetTarget::EVAL)
            .union(FacetTarget::VALUE),
        lattice_kind: PreludeLatticeKind::Trivial,
    },
    PreludeRow {
        name: "memoized",
        kind: FacetKind::Hint,
        transfer_class: TransferClass::EvidenceHint,
        removable: false,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::FUNCTION.union(FacetTarget::DECL),
        lattice_kind: PreludeLatticeKind::Trivial,
    },
    PreludeRow {
        name: "memoizationArena",
        kind: FacetKind::Hint,
        transfer_class: TransferClass::EvidenceHint,
        removable: false,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::FUNCTION
            .union(FacetTarget::EVAL)
            .union(FacetTarget::DECL),
        lattice_kind: PreludeLatticeKind::Trivial,
    },
    PreludeRow {
        name: "noalloc",
        kind: FacetKind::Hint,
        transfer_class: TransferClass::EvidenceHint,
        removable: false,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::FUNCTION.union(FacetTarget::EVAL),
        lattice_kind: PreludeLatticeKind::Trivial,
    },
    PreludeRow {
        name: "preallocated",
        kind: FacetKind::Hint,
        transfer_class: TransferClass::EvidenceHint,
        removable: false,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::FUNCTION.union(FacetTarget::EVAL),
        lattice_kind: PreludeLatticeKind::Trivial,
    },
    PreludeRow {
        name: "stack",
        kind: FacetKind::Hint,
        transfer_class: TransferClass::EvidenceHint,
        removable: false,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::FUNCTION
            .union(FacetTarget::EVAL)
            .union(FacetTarget::DECL),
        lattice_kind: PreludeLatticeKind::Trivial,
    },
];

fn build_prelude_lattice(kind: PreludeLatticeKind) -> FiniteLattice {
    match kind {
        PreludeLatticeKind::Trivial => FiniteLattice::trivial("top"),
        PreludeLatticeKind::Taint => FiniteLattice::chain_infallible(&["clean", "untrusted"]),
        PreludeLatticeKind::Inexact => FiniteLattice::chain_infallible(&["exact", "inexact"]),
        PreludeLatticeKind::Precision => {
            FiniteLattice::chain_infallible(&["exact", "f64", "f32", "f16", "unknown"])
        }
        PreludeLatticeKind::Endian => FiniteLattice::flat_infallible(&["little", "big"], "any"),
        PreludeLatticeKind::Layout => {
            FiniteLattice::flat_infallible(&["rowMajor", "colMajor", "packed"], "any")
        }
        PreludeLatticeKind::EvidenceFlag => FiniteLattice::chain_infallible(&["holds", "unknown"]),
    }
}

/// Constructs all 25 canonical prelude [`FacetDef`] entries (`design/04-04 §2.4`, `design/05-09 §2`).
#[must_use]
pub fn prelude_facet_defs() -> Vec<FacetDef> {
    let mut out = Vec::with_capacity(PRELUDE_FACET_COUNT);
    for row in &PRELUDE_ROWS {
        let input = FacetDefInput {
            name: row.name.to_owned(),
            kind: row.kind,
            transfer_class: row.transfer_class,
            lattice: build_prelude_lattice(row.lattice_kind),
            has_holds: row.kind == FacetKind::Evidence,
            printed_form: row.printed_form,
            targets: row.targets,
            type_change: TypeChangeKind::Identity,
            removable: row.removable,
            repeatable: false,
        };
        out.push(FacetDef::from_validated(input));
    }
    out
}
