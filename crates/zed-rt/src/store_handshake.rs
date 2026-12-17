//! `O(|pinned| + |live|)` startup catalog bidirectional-subtyping handshake
//! (`design/03-06 §6.8`, `R5-01a/resilience`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::port_policy::splitmix64;
use crate::port_types::CommitStrength;
use crate::store_schema::{StoreAccessMode, StoreColumn, StoreError, StoreKind, StoreSchema};

/// Verified outcome of [`verify_catalog_handshake`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CatalogHandshakeReport {
    /// Pinned schema name.
    pub schema_name: String,
    /// Fingerprint of the pinned program schema's checked columns.
    pub pinned_fingerprint: u64,
    /// Fingerprint of the live catalog's full schema.
    pub live_fingerprint: u64,
    /// Number of program read columns verified under `StoreRow <: ProgramRow`.
    pub checked_read_columns: usize,
    /// Number of required live columns verified under `ProgramRow <: StoreRequiredCols`.
    pub checked_required_write_columns: usize,
}

/// Performs the `O(|pinned| + |live|)` startup catalog handshake verifying
/// bidirectional subtyping (`StoreRow <: ProgramRow` and, in `ReadWrite` mode,
/// `ProgramRow <: StoreRequiredCols`) (`design/03-06 §6.8`).
///
/// Uses a single linear two-iterator sorted merge over both schemas' `BTreeMap`
/// column tables with zero nested scans.
pub fn verify_catalog_handshake(
    pinned_program: &StoreSchema,
    live_catalog: &StoreSchema,
    mode: StoreAccessMode,
    used_columns: Option<&[&str]>,
) -> Result<CatalogHandshakeReport, StoreError> {
    if pinned_program.kind() != live_catalog.kind() {
        return Err(StoreError::ContractMismatch {
            detail: format!(
                "store kind mismatch: program expects {:?}, live catalog is {:?}",
                pinned_program.kind(),
                live_catalog.kind()
            ),
        });
    }
    if commit_strength_rank(live_catalog.commit_strength())
        < commit_strength_rank(pinned_program.commit_strength())
    {
        return Err(StoreError::ContractMismatch {
            detail: format!(
                "commit strength downgrade: program requires #{}, live catalog provides #{}",
                pinned_program.commit_strength().atom_name(),
                live_catalog.commit_strength().atom_name()
            ),
        });
    }
    if pinned_program.primary_key_cols() != live_catalog.primary_key_cols() {
        return Err(StoreError::ContractMismatch {
            detail: format!(
                "primary key mismatch: program {:?} vs live {:?}",
                pinned_program.primary_key_cols(),
                live_catalog.primary_key_cols()
            ),
        });
    }
    let used_filter: Option<BTreeSet<&str>> = match used_columns {
        Some(cols) => {
            let mut set = BTreeSet::new();
            for &name in cols {
                if !pinned_program.columns().contains_key(name) {
                    return Err(StoreError::ContractMismatch {
                        detail: format!("used column `{name}` missing from pinned program schema"),
                    });
                }
                set.insert(name);
            }
            Some(set)
        }
        None => None,
    };

    let (checked_read, checked_req_write) =
        merge_check_columns(pinned_program, live_catalog, mode, used_filter.as_ref())?;
    let pinned_fingerprint = compute_schema_fingerprint(
        pinned_program.kind(),
        pinned_program.columns(),
        used_filter.as_ref(),
    );
    Ok(CatalogHandshakeReport {
        schema_name: pinned_program.name().to_owned(),
        pinned_fingerprint,
        live_fingerprint: live_catalog.fingerprint(),
        checked_read_columns: checked_read,
        checked_required_write_columns: checked_req_write,
    })
}

fn merge_check_columns(
    pinned: &StoreSchema,
    live: &StoreSchema,
    mode: StoreAccessMode,
    used: Option<&BTreeSet<&str>>,
) -> Result<(usize, usize), StoreError> {
    let mut p_iter = pinned.columns().iter().peekable();
    let mut l_iter = live.columns().iter().peekable();
    let mut checked_read = 0usize;
    let mut checked_req_write = 0usize;

    loop {
        let ord = match (p_iter.peek(), l_iter.peek()) {
            (Some((pk, _)), Some((lk, _))) => pk.cmp(lk),
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            (None, None) => break,
        };
        match ord {
            Ordering::Equal => {
                if let (Some((name, pcol)), Some((_, lcol))) = (p_iter.next(), l_iter.next()) {
                    if used.is_none_or(|s| s.contains(name.as_str())) {
                        check_read_compat(name, pcol, lcol)?;
                        checked_read += 1;
                    }
                    if matches!(mode, StoreAccessMode::ReadWrite) {
                        check_write_compat(name, pcol, lcol)?;
                        if lcol.is_required_for_write() {
                            checked_req_write += 1;
                        }
                    }
                }
            }
            Ordering::Less => {
                if let Some((name, _)) = p_iter.next()
                    && (matches!(mode, StoreAccessMode::ReadWrite)
                        || used.is_none_or(|s| s.contains(name.as_str())))
                {
                    return Err(StoreError::ContractMismatch {
                        detail: format!("program column `{name}` missing from live catalog"),
                    });
                }
            }
            Ordering::Greater => {
                if let Some((name, lcol)) = l_iter.next()
                    && matches!(mode, StoreAccessMode::ReadWrite)
                    && lcol.is_required_for_write()
                {
                    return Err(StoreError::ContractMismatch {
                        detail: format!(
                            "live required NOT NULL column `{name}` (no default) missing from program schema"
                        ),
                    });
                }
            }
        }
    }
    Ok((checked_read, checked_req_write))
}

const fn commit_strength_rank(commit: CommitStrength) -> u8 {
    match commit {
        CommitStrength::Raw => 0,
        CommitStrength::Idempotent => 1,
        CommitStrength::Transactional => 2,
    }
}

fn check_read_compat(name: &str, pcol: &StoreColumn, lcol: &StoreColumn) -> Result<(), StoreError> {
    if !lcol.col_type.is_subtype_of(pcol.col_type) {
        return Err(StoreError::ContractMismatch {
            detail: format!(
                "read type mismatch on `{name}`: live {:?} is not a subtype of program {:?}",
                lcol.col_type, pcol.col_type
            ),
        });
    }
    if lcol.nullable && !pcol.nullable {
        return Err(StoreError::ContractMismatch {
            detail: format!(
                "nullability mismatch on `{name}`: live is NULLABLE but program requires NOT NULL"
            ),
        });
    }
    if pcol.unique && !lcol.unique {
        return Err(StoreError::ContractMismatch {
            detail: format!(
                "unique constraint missing on `{name}`: program requires UNIQUE \
                 but live catalog is non-unique"
            ),
        });
    }
    Ok(())
}

fn check_write_compat(
    name: &str,
    pcol: &StoreColumn,
    lcol: &StoreColumn,
) -> Result<(), StoreError> {
    if !pcol.col_type.is_subtype_of(lcol.col_type) {
        return Err(StoreError::ContractMismatch {
            detail: format!(
                "write type mismatch on `{name}`: program {:?} is not a subtype of live {:?}",
                pcol.col_type, lcol.col_type
            ),
        });
    }
    if lcol.is_required_for_write() && !pcol.is_required_for_write() {
        return Err(StoreError::ContractMismatch {
            detail: format!(
                "write requirement mismatch on `{name}`: live is NOT NULL without default, \
                 but program allows omission or NULL"
            ),
        });
    }
    if pcol.nullable && !lcol.nullable {
        return Err(StoreError::ContractMismatch {
            detail: format!(
                "write nullability mismatch on `{name}`: program allows NULL but live is NOT NULL"
            ),
        });
    }
    if pcol.unique && !lcol.unique {
        return Err(StoreError::ContractMismatch {
            detail: format!(
                "write unique constraint missing on `{name}`: program requires UNIQUE \
                 but live catalog is non-unique"
            ),
        });
    }
    if lcol.unique && !pcol.unique {
        return Err(StoreError::ContractMismatch {
            detail: format!(
                "write unique constraint mismatch on `{name}`: live catalog enforces UNIQUE \
                 but program omits it"
            ),
        });
    }
    Ok(())
}

pub(crate) fn compute_schema_fingerprint(
    kind: StoreKind,
    columns: &BTreeMap<String, StoreColumn>,
    used: Option<&BTreeSet<&str>>,
) -> u64 {
    let mut h = splitmix64(match kind {
        StoreKind::Postgres => 0x5047_5351_0001,
        StoreKind::File => 0x4649_4C45_0002,
        StoreKind::Kv => 0x4B56_5354_0003,
    });
    for (name, col) in columns {
        if used.is_some_and(|s| !s.contains(name.as_str())) {
            continue;
        }
        h = splitmix64(h ^ (name.len() as u64));
        for &b in name.as_bytes() {
            h = splitmix64(h ^ u64::from(b));
        }
        let flags = u64::from(col.nullable)
            | (u64::from(col.has_default) << 1)
            | (u64::from(col.primary_key) << 2)
            | (u64::from(col.unique) << 3);
        h = splitmix64(h ^ col.col_type.discriminant_tag() ^ (flags << 48));
    }
    h
}
