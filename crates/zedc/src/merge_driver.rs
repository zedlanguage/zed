//! Canonical declaration-level Git 3-way semantic merge driver
//! (`zedc merge-driver <base> <ours> <theirs> [-o <output>]`) (`R9-04c` `A9`, `design/06-01 §1.1`).

#![forbid(unsafe_code)]

use std::path::PathBuf;

use anyhow::{Result, bail};
use clap::Args;
use zed_driver::{JsonWriter, SyntaxMode};
use zed_hash::{FxHashMap, FxHashSet};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_syntax::format::format_source_canonical_with_mode;

use crate::commands::{read_source, write_bytes};

/// CLI arguments for `zedc merge-driver`.
#[derive(Debug, Args)]
pub(crate) struct MergeDriverArgs {
    /// Common ancestor `.zed` file (`%O`).
    pub(crate) base: PathBuf,
    /// Current branch `.zed` file (`%A`, overwritten in place unless `-o` is given).
    pub(crate) ours: PathBuf,
    /// Incoming branch `.zed` file (`%B`).
    pub(crate) theirs: PathBuf,
    /// Optional explicit output file path (defaults to `<ours>`).
    #[arg(short = 'o', long = "output")]
    pub(crate) output: Option<PathBuf>,
    /// Emit deterministic JSON summary instead of plain text.
    #[arg(long)]
    pub(crate) json: bool,
    /// Parse using `SyntaxMode::DotAssign`.
    #[arg(long)]
    pub(crate) dot_assign: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct MergeResult {
    pub(crate) merged_text: String,
    pub(crate) conflicts: usize,
    pub(crate) merged_decls: usize,
}

/// Executes `zedc merge-driver <base> <ours> <theirs> [-o <out>] [--json]`.
pub(crate) fn cmd_merge_driver(args: MergeDriverArgs) -> Result<String> {
    let (_, base_src) = read_source(&args.base)?;
    let (_, ours_src) = read_source(&args.ours)?;
    let (_, theirs_src) = read_source(&args.theirs)?;
    let mode = if args.dot_assign {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    };
    let result = merge_three_way_sources(&base_src, &ours_src, &theirs_src, mode)?;
    let dest = args.output.unwrap_or(args.ours);
    write_bytes(&dest, result.merged_text.as_bytes())?;
    if args.json {
        let mut w = JsonWriter::with_capacity(256);
        w.begin_obj();
        w.field_str("schema", "zedc.merge_driver.v1");
        w.field_str("output", &dest.display().to_string());
        w.field_u64("merged_decls", result.merged_decls as u64);
        w.field_u64("conflicts", result.conflicts as u64);
        w.field_bool("clean", result.conflicts == 0);
        w.end_obj();
        let text = w.finish();
        if result.conflicts > 0 {
            bail!("{text}");
        }
        return Ok(text);
    }
    if result.conflicts > 0 {
        bail!(
            "merge conflict in {}: {} conflicting declaration(s)",
            dest.display(),
            result.conflicts
        );
    }
    Ok(format!(
        "merged {} cleanly ({} declaration(s), 0 conflicts)",
        dest.display(),
        result.merged_decls
    ))
}

/// Performs deterministic linear-time declaration-level 3-way structural merge.
pub(crate) fn merge_three_way_sources(
    base_src: &str,
    ours_src: &str,
    theirs_src: &str,
    mode: SyntaxMode,
) -> Result<MergeResult> {
    let (base_order, base_map) = parse_decl_map(base_src, mode)?;
    let (ours_order, ours_map) = parse_decl_map(ours_src, mode)?;
    let (theirs_order, theirs_map) = parse_decl_map(theirs_src, mode)?;

    let mut ordered_keys = Vec::new();
    let mut seen: FxHashSet<String> = FxHashSet::default();
    for key in base_order.into_iter().chain(ours_order).chain(theirs_order) {
        if seen.insert(key.clone()) {
            ordered_keys.push(key);
        }
    }

    let mut chunks = Vec::with_capacity(ordered_keys.len());
    let mut conflicts = 0usize;
    for key in &ordered_keys {
        let b = base_map.get(key).map(String::as_str);
        let o = ours_map.get(key).map(String::as_str);
        let t = theirs_map.get(key).map(String::as_str);
        match (b, o, t) {
            (_, Some(ov), Some(tv)) if ov == tv => chunks.push(ov.to_owned()),
            (Some(bv), Some(ov), Some(tv)) if ov == bv => chunks.push(tv.to_owned()),
            (Some(bv), Some(ov), Some(tv)) if tv == bv => chunks.push(ov.to_owned()),
            (None, Some(ov), None) => chunks.push(ov.to_owned()),
            (None, None, Some(tv)) => chunks.push(tv.to_owned()),
            (Some(bv), Some(ov), None) if ov != bv => {
                conflicts += 1;
                chunks.push(format_conflict(ov, ""));
            }
            (Some(bv), None, Some(tv)) if tv != bv => {
                conflicts += 1;
                chunks.push(format_conflict("", tv));
            }
            (Some(_), Some(_), None) | (Some(_), None, Some(_)) | (_, None, None) => {}
            (_, Some(ov), Some(tv)) => {
                conflicts += 1;
                chunks.push(format_conflict(ov, tv));
            }
        }
    }
    let joined = format!("{}\n", chunks.join("\n\n"));
    let merged_text = if conflicts == 0 {
        format_source_canonical_with_mode(FileId(0), &joined, mode)
            .map_or(joined, |fmt| fmt.formatted)
    } else {
        joined
    };
    Ok(MergeResult {
        merged_text,
        conflicts,
        merged_decls: chunks.len(),
    })
}

fn format_conflict(ours: &str, theirs: &str) -> String {
    format!("<<<<<<< ours\n{ours}\n=======\n{theirs}\n>>>>>>> theirs")
}

fn parse_decl_map(
    source: &str,
    mode: SyntaxMode,
) -> Result<(Vec<String>, FxHashMap<String, String>)> {
    let mut interner = Interner::new();
    let parsed = zed_syntax::parse_module_with_mode(FileId(0), source, &mut interner, mode);
    if !parsed.errors.is_empty() {
        bail!(
            "cannot structurally merge file with {} parse error(s)",
            parsed.errors.len()
        );
    }
    // Canonicalize before declaration slicing so pure formatting/whitespace
    // noise never triggers spurious 3-way merge conflicts.
    let canonical = format_source_canonical_with_mode(FileId(0), source, mode)
        .map_or_else(|_| source.to_owned(), |fmt| fmt.formatted);
    let mut canon_interner = Interner::new();
    let canon_parsed =
        zed_syntax::parse_module_with_mode(FileId(0), &canonical, &mut canon_interner, mode);
    let (src_text, active_parsed, active_interner) = if canon_parsed.errors.is_empty() {
        (canonical.as_str(), canon_parsed, canon_interner)
    } else {
        (source, parsed, interner)
    };
    let mut order = Vec::with_capacity(active_parsed.top_decls.len());
    let mut map: FxHashMap<String, String> = FxHashMap::default();
    for (idx, &raw) in active_parsed.top_decls.iter().enumerate() {
        let Some(sp) = active_parsed.arena.decl_span(raw) else {
            continue;
        };
        let lo = sp.start.as_usize().min(src_text.len());
        let hi = sp.end.as_usize().min(src_text.len());
        if lo >= hi {
            continue;
        }
        let key = decl_merge_key(&active_parsed.arena, raw, &active_interner, idx);
        let text = src_text[lo..hi].trim().to_owned();
        if !map.contains_key(&key) {
            order.push(key.clone());
        }
        map.insert(key, text);
    }
    Ok((order, map))
}

fn decl_merge_key(ast: &AstArena, mut id: DeclId, interner: &Interner, idx: usize) -> String {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    match ast.decl(id) {
        Some(Decl::Function { name, .. }) => format!("fn:{}", interner.resolve_or_empty(*name)),
        Some(Decl::Method { receiver, name, .. }) => format!(
            "method:{}.{}",
            interner.resolve_or_empty(*receiver),
            interner.resolve_or_empty(*name)
        ),
        Some(Decl::Struct { name, .. }) => format!("struct:{}", interner.resolve_or_empty(*name)),
        Some(Decl::TypeAlias { name, .. }) => format!("type:{}", interner.resolve_or_empty(*name)),
        _ => format!("decl:{idx}"),
    }
}
