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
    let mode = crate::syntax_mode_flag(args.dot_assign);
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
    let has_hdr = base_map.contains_key(HEADER_KEY)
        || ours_map.contains_key(HEADER_KEY)
        || theirs_map.contains_key(HEADER_KEY);
    let has_trl = base_map.contains_key(TRAILER_KEY)
        || ours_map.contains_key(TRAILER_KEY)
        || theirs_map.contains_key(TRAILER_KEY);
    if has_hdr && seen.insert(HEADER_KEY.to_owned()) {
        ordered_keys.push(HEADER_KEY.to_owned());
    }
    for key in base_order.into_iter().chain(ours_order).chain(theirs_order) {
        if key != HEADER_KEY && key != TRAILER_KEY && seen.insert(key.clone()) {
            ordered_keys.push(key);
        }
    }
    if has_trl && seen.insert(TRAILER_KEY.to_owned()) {
        ordered_keys.push(TRAILER_KEY.to_owned());
    }

    let mut chunks = Vec::with_capacity(ordered_keys.len());
    let mut conflicts = 0usize;
    let mut merged_decls = 0usize;
    for key in &ordered_keys {
        let b = base_map.get(key).map(String::as_str);
        let o = ours_map.get(key).map(String::as_str);
        let t = theirs_map.get(key).map(String::as_str);
        let is_decl = key != HEADER_KEY && key != TRAILER_KEY;
        let prev_len = chunks.len();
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
        if is_decl && chunks.len() > prev_len {
            merged_decls += 1;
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
        merged_decls,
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
    let canonical = match format_source_canonical_with_mode(FileId(0), source, mode) {
        Ok(fmt) => fmt.formatted,
        Err(_) => source.to_owned(),
    };
    let mut canon_interner = Interner::new();
    let canon_parsed =
        zed_syntax::parse_module_with_mode(FileId(0), &canonical, &mut canon_interner, mode);
    let (src_text, active_parsed, active_interner) = if canon_parsed.errors.is_empty() {
        (canonical.as_str(), canon_parsed, canon_interner)
    } else {
        (source, parsed, interner)
    };
    let mut order = Vec::with_capacity(active_parsed.top_decls.len() + 2);
    let mut map: FxHashMap<String, String> = FxHashMap::default();
    let mut prev_end = 0usize;
    for (idx, &raw) in active_parsed.top_decls.iter().enumerate() {
        let Some(sp) = active_parsed.arena.decl_span(raw) else {
            continue;
        };
        let lo = sp.start.as_usize().min(src_text.len());
        let hi = sp.end.as_usize().min(src_text.len());
        if lo >= hi {
            continue;
        }
        let gap = &src_text[prev_end.min(lo)..lo];
        let lead = if idx == 0 {
            let (hdr, attached) = split_leading_header_trivia(gap);
            if !hdr.is_empty() {
                order.push(HEADER_KEY.to_owned());
                map.insert(HEADER_KEY.to_owned(), hdr.to_owned());
            }
            attached
        } else {
            gap.trim()
        };
        let key = decl_merge_key(&active_parsed.arena, raw, &active_interner, idx);
        let body = src_text[lo..hi].trim();
        let text = if lead.is_empty() {
            body.to_owned()
        } else {
            format!("{lead}\n{body}")
        };
        if !map.contains_key(&key) {
            order.push(key.clone());
        }
        map.insert(key, text);
        prev_end = hi;
    }
    let tail = src_text[prev_end.min(src_text.len())..].trim();
    if !tail.is_empty() {
        order.push(TRAILER_KEY.to_owned());
        map.insert(TRAILER_KEY.to_owned(), tail.to_owned());
    }
    Ok((order, map))
}

const HEADER_KEY: &str = "__header__";
const TRAILER_KEY: &str = "__trailer__";

fn split_leading_header_trivia(gap: &str) -> (&str, &str) {
    if let Some(pos) = gap.rfind("\n\n") {
        (gap[..pos].trim(), gap[pos + 2..].trim())
    } else {
        let trimmed = gap.trim();
        if trimmed.starts_with("//!") {
            (trimmed, "")
        } else {
            ("", trimmed)
        }
    }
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
        Some(Decl::Import { path, .. }) if !path.is_empty() => {
            let joined = path
                .iter()
                .map(|s| interner.resolve_or_empty(*s))
                .collect::<Vec<_>>()
                .join(".");
            format!("import:{joined}")
        }
        _ => format!("decl:{idx}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preserves_header_doc_comments_trailing_comments_and_keys_imports_by_path() {
        let base = concat!(
            "//! Module header.\n\n",
            "/// Docs for a.\na(x: int) -> int = x + 1;\n\n",
            "/// Docs for b.\nb(x: int) -> int = x + 2;\n\n",
            "// trailing note\n",
        );
        let ours = concat!(
            "//! Module header.\n\nimport foo.bar;\n\n",
            "/// Updated docs for a.\na(x: int) -> int = x + 1;\n\n",
            "/// Docs for b.\nb(x: int) -> int = x + 2;\n\n",
            "// trailing note\n",
        );
        let theirs = concat!(
            "//! Module header.\n\nimport baz.qux;\n\n",
            "/// Docs for a.\na(x: int) -> int = x + 1;\n\n",
            "/// Docs for b.\nb(x: int) -> int = x + 20;\n\n",
            "// trailing note\n",
        );
        let res = merge_three_way_sources(base, ours, theirs, SyntaxMode::DotAssign).unwrap();
        assert_eq!(res.conflicts, 0);
        assert_eq!(res.merged_decls, 4);
        assert!(res.merged_text.contains("//! Module header."));
        assert!(res.merged_text.contains("/// Updated docs for a."));
        assert!(res.merged_text.contains("/// Docs for b."));
        assert!(res.merged_text.contains("import foo.bar;"));
        assert!(res.merged_text.contains("import baz.qux;"));
        assert!(res.merged_text.contains("// trailing note"));
    }

    #[test]
    fn conflicting_doc_comment_or_header_fails_closed() {
        let base = "//! Header v0\n\n/// Old doc\nf(x: int) -> int = x;\n";
        let ours = "//! Header v1-ours\n\n/// Ours doc\nf(x: int) -> int = x;\n";
        let theirs = "//! Header v1-theirs\n\n/// Theirs doc\nf(x: int) -> int = x;\n";
        let res = merge_three_way_sources(base, ours, theirs, SyntaxMode::DotAssign).unwrap();
        assert_eq!(res.conflicts, 2);
        assert!(res.merged_text.contains("<<<<<<< ours"));
        assert!(res.merged_text.contains("Ours doc"));
        assert!(res.merged_text.contains("Theirs doc"));
    }

    #[test]
    fn merges_methods_single_header_and_cli_driver() {
        let base = "//! Direct header
struct Pt { x: int }
Pt.get(self) -> int = self.x;
";
        let ours = "//! Direct header
struct Pt { x: int }
Pt.get(self) -> int = self.x + 1;
";
        let theirs = "//! Direct header
struct Pt { x: int }
Pt.get(self) -> int = self.x;
type Num = int;
";
        let res = merge_three_way_sources(base, ours, theirs, SyntaxMode::DotAssign).unwrap();
        assert_eq!(res.conflicts, 0);
        assert!(res.merged_text.contains("//! Direct header"));
        assert!(res.merged_text.contains("self.x + 1"));
        assert!(res.merged_text.contains("type Num = int;"));
    }
}
