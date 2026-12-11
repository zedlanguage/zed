//! Schema and migration plan string-literal parsers for
//! [`super::schema_check`] and [`super::extract_literal_schema`].

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::ports::PortCommitStrength;
use crate::store_schema::{
    MigrationMode, MigrationPlan, MigrationStep, MigrationTransformKind, StoreBackendKind,
    StoreColumnSpec, StoreFieldType, UniqueIndexSpec, VersionedStoreSchema,
};

/// Parses a schema spec string using read-only `Interner` lookup (skipping
/// unreferenced columns for row-type inference during typing).
pub(crate) fn parse_schema_spec_str(
    spec: &str,
    span: Span,
    interner: &Interner,
) -> Result<VersionedStoreSchema, String> {
    parse_schema_spec_with(spec, span, &mut |s| interner.get(s))
}

/// Parses a schema spec string interning all column and index names.
pub(crate) fn parse_schema_spec_str_mut(
    spec: &str,
    span: Span,
    interner: &mut Interner,
) -> Result<VersionedStoreSchema, String> {
    parse_schema_spec_with(spec, span, &mut |s| Some(interner.intern(s)))
}

fn parse_schema_spec_with(
    spec: &str,
    span: Span,
    intern: &mut dyn FnMut(&str) -> Option<SymId>,
) -> Result<VersionedStoreSchema, String> {
    let (main_part, uniq_part) = match spec.split_once('|') {
        Some((m, u)) => (m, Some(u)),
        None => (spec, None),
    };
    let mut parts = main_part.splitn(5, ':');
    let ver_raw = parts.next().unwrap_or("");
    let version = ver_raw
        .strip_prefix('v')
        .unwrap_or(ver_raw)
        .parse::<u64>()
        .map_err(|_| "invalid schema version".to_owned())?;
    let name_str = parts
        .next()
        .ok_or_else(|| "missing store name".to_owned())?;
    let kind = match parts
        .next()
        .ok_or_else(|| "missing store kind".to_owned())?
    {
        "file" => StoreBackendKind::File,
        "kv" => StoreBackendKind::Kv,
        "postgres" => StoreBackendKind::Postgres,
        other => return Err(format!("unknown store backend kind `{other}`")),
    };
    let commit_strength = match parts
        .next()
        .ok_or_else(|| "missing commit strength".to_owned())?
    {
        "transactional" => PortCommitStrength::Transactional,
        "idempotent" => PortCommitStrength::Idempotent,
        "raw" => PortCommitStrength::Raw,
        other => return Err(format!("unknown commit strength `{other}`")),
    };
    let cols_raw = parts
        .next()
        .ok_or_else(|| "missing column specs".to_owned())?;
    let columns = parse_schema_columns(cols_raw, span, intern)?;
    let unique_indexes = match uniq_part {
        Some(uraw) => parse_schema_uniques(uraw, span, intern)?,
        None => Vec::new(),
    };
    let name_sym = intern(name_str).unwrap_or(SymId(0));
    Ok(VersionedStoreSchema {
        name: name_sym,
        version,
        kind,
        commit_strength,
        schema_artifact: format!("schema/{name_str}.zdb"),
        columns,
        unique_indexes,
        span,
    })
}

fn parse_schema_columns(
    cols_raw: &str,
    span: Span,
    intern: &mut dyn FnMut(&str) -> Option<SymId>,
) -> Result<Vec<StoreColumnSpec>, String> {
    let mut columns = Vec::new();
    for item in cols_raw.split(',') {
        let t = item.trim();
        if t.is_empty() {
            continue;
        }
        let (cname, rest) = t
            .split_once('=')
            .ok_or_else(|| "column spec requires `name=type`".to_owned())?;
        let mut flags = rest.split('!');
        let ty_s = flags.next().unwrap_or("").trim();
        let fty = parse_field_type(ty_s)?;
        let Some(csym) = intern(cname.trim()) else {
            continue;
        };
        let mut col = StoreColumnSpec::new(csym, fty, span);
        for fl in flags {
            match fl.trim() {
                "pk" => col = col.primary_key(),
                "uniq" | "unique" => col = col.unique(),
                "null" | "nullable" => col = col.nullable(),
                "default" => col = col.with_default(),
                other => return Err(format!("unknown column flag `{other}`")),
            }
        }
        columns.push(col);
    }
    Ok(columns)
}

fn parse_schema_uniques(
    uraw: &str,
    span: Span,
    intern: &mut dyn FnMut(&str) -> Option<SymId>,
) -> Result<Vec<UniqueIndexSpec>, String> {
    let mut unique_indexes = Vec::new();
    for entry in uraw.split(';') {
        let et = entry.trim();
        if et.is_empty() {
            continue;
        }
        let body = et
            .strip_prefix("uniq:")
            .ok_or_else(|| "expected `uniq:name=c1+c2`".to_owned())?;
        let (iname, cstr) = body
            .split_once('=')
            .ok_or_else(|| "unique index requires `name=c1+c2`".to_owned())?;
        let Some(isym) = intern(iname.trim()) else {
            continue;
        };
        let mut icols = Vec::new();
        for cn in cstr.split('+') {
            let c = cn.trim();
            if !c.is_empty()
                && let Some(s) = intern(c)
            {
                icols.push(s);
            }
        }
        unique_indexes.push(UniqueIndexSpec {
            name: isym,
            columns: icols,
            span,
        });
    }
    Ok(unique_indexes)
}

fn parse_field_type(s: &str) -> Result<StoreFieldType, String> {
    match s {
        "bool" => Ok(StoreFieldType::Bool),
        "int" => Ok(StoreFieldType::Int),
        "i32" | "int32" => Ok(StoreFieldType::Int32),
        "i64" | "int64" => Ok(StoreFieldType::Int64),
        "f64" => Ok(StoreFieldType::F64),
        "str" | "utf8" => Ok(StoreFieldType::Utf8String { max_len: None }),
        "bytes" => Ok(StoreFieldType::Bytes { max_len: None }),
        "ts" | "timestamp" => Ok(StoreFieldType::Timestamp),
        _ => {
            if let Some(inner) = s.strip_prefix("str(").and_then(|r| r.strip_suffix(')')) {
                let n = inner
                    .parse::<u32>()
                    .map_err(|_| "invalid str(N)".to_owned())?;
                Ok(StoreFieldType::Utf8String { max_len: Some(n) })
            } else if let Some(inner) = s.strip_prefix("bytes(").and_then(|r| r.strip_suffix(')')) {
                let n = inner
                    .parse::<u32>()
                    .map_err(|_| "invalid bytes(N)".to_owned())?;
                Ok(StoreFieldType::Bytes { max_len: Some(n) })
            } else {
                Err(format!("unknown column type `{s}`"))
            }
        }
    }
}

/// Parses a semicolon-separated static migration plan specification string.
pub(crate) fn parse_migration_plan_static(
    from_version: u64,
    to_version: u64,
    spec: &str,
    span: Span,
    interner: &mut Interner,
) -> Result<MigrationPlan, String> {
    let mut steps = Vec::new();
    for part in spec.split(';') {
        let t = part.trim();
        if t.is_empty() {
            continue;
        }
        let kind = parse_migration_step(t, interner)?;
        steps.push(MigrationStep { kind, span });
    }
    Ok(MigrationPlan {
        from_version,
        to_version,
        mode: MigrationMode::StrictLossless,
        steps,
        span,
    })
}

fn parse_migration_step(
    t: &str,
    interner: &mut Interner,
) -> Result<MigrationTransformKind, String> {
    if let Some(rest) = t.strip_prefix("convert:") {
        let (cols, tf) = rest
            .split_once(':')
            .ok_or_else(|| "convert requires `from->to:transform`".to_owned())?;
        let (from, to) = cols
            .split_once("->")
            .ok_or_else(|| "convert requires `from->to`".to_owned())?;
        let tf_s = tf.trim();
        if tf_s.starts_with("coalesce(") {
            Ok(MigrationTransformKind::CoalesceNull {
                column: interner.intern(to.trim()),
                transform_name: interner.intern(tf_s),
            })
        } else {
            let lossless = matches!(tf_s, "identity" | "int_to_utf8" | "bool_to_int");
            Ok(MigrationTransformKind::ConvertType {
                from_col: interner.intern(from.trim()),
                to_col: interner.intern(to.trim()),
                lossless,
                transform_name: interner.intern(tf_s),
            })
        }
    } else if let Some(rest) = t.strip_prefix("backfill:") {
        let (to, _) = rest
            .split_once('=')
            .ok_or_else(|| "backfill requires `col=value`".to_owned())?;
        Ok(MigrationTransformKind::BackfillRequired {
            to_col: interner.intern(to.trim()),
            source_cols: Vec::new(),
            transform_name: interner.intern("backfill"),
        })
    } else if let Some(rest) = t.strip_prefix("rename:") {
        let (from, to) = rest
            .split_once("->")
            .ok_or_else(|| "rename requires `from->to`".to_owned())?;
        Ok(MigrationTransformKind::Rename {
            from_col: interner.intern(from.trim()),
            to_col: interner.intern(to.trim()),
        })
    } else if let Some(rest) = t.strip_prefix("drop:") {
        let (col, archive) = match rest.split_once("->") {
            Some((c, a)) => (c.trim(), Some(interner.intern(a.trim()))),
            None => (rest.trim(), None),
        };
        Ok(MigrationTransformKind::DropWithTransform {
            from_col: interner.intern(col),
            archive_col: archive,
            lossless: archive.is_some(),
            transform_name: interner.intern("drop"),
        })
    } else if let Some(rest) = t.strip_prefix("unique:") {
        Ok(MigrationTransformKind::DeduplicateUnique {
            index_name: interner.intern(rest.trim()),
            transform_name: interner.intern("unique"),
        })
    } else {
        Err(format!("unknown migration step `{t}`"))
    }
}

#[cfg(test)]
#[path = "spec_parse_tests.rs"]
mod tests;
