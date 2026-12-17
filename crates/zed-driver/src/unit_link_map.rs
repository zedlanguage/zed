//! Multi-unit linked-source origin mapping (`LinkedSpanMap`) translating
//! synthetic linked offsets back to original unit files for diagnostics,
//! `--fix-plan`, and DWARF5 line tables.

use zed_diag::{DiagBag, DiagDoc, RepairOption};
use zed_resolve::{Resolution, UnitResolution};
use zed_span::{BytePos, FileId, SourceMap, Span};
use zed_syntax::ast::{AstArena, Expr, ExprId, Pat, PatId, Type, TypeId};
use zed_zir::ZirModule;

use crate::pipeline::CompiledUnit;
use crate::unit_link::LinkAccum;
use crate::unit_link_ufcs::{
    FieldUfcsCandidate, LinkCtx, find_member_ident_span, resolution_has_unary_def,
    resolve_mangled_or_shim_cached, resolve_mangled_target,
};
use crate::workspace_fs::push_valid_edit;
use crate::workspace_loader::LoadedWorkspace;

/// Contiguous byte range inside linked source mapped back to its original unit span.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LinkedSegment {
    pub(crate) linked_start: usize,
    pub(crate) linked_end: usize,
    pub(crate) orig_file: FileId,
    pub(crate) orig_start: usize,
    pub(crate) orig_end: usize,
    pub(crate) is_edit: bool,
}

/// Sorted, non-overlapping origin map translating linked-module byte spans back
/// to original multi-unit [`FileId`] and byte ranges in `O(log S)` time.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkedSpanMap {
    linked_file: FileId,
    segments: Vec<LinkedSegment>,
}

impl Default for LinkedSpanMap {
    fn default() -> Self {
        Self::new()
    }
}

impl LinkedSpanMap {
    /// Creates an empty origin map.
    #[must_use]
    pub fn new() -> Self {
        Self {
            linked_file: FileId(0),
            segments: Vec::new(),
        }
    }

    pub(crate) fn push_segment(&mut self, seg: LinkedSegment) {
        if seg.linked_start < seg.linked_end {
            self.segments.push(seg);
        }
    }

    /// Maps a linked-source [`Span`] belonging to the compiled synthetic file
    /// back to its originating file span, returning `None` when unmapped (e.g.
    /// synthetic or embedded prelude spans).
    #[must_use]
    pub(crate) fn remap_linked_span(&self, span: Span) -> Option<Span> {
        self.remap_span(span, self.linked_file)
    }

    /// Maps a linked-source [`Span`] belonging to the compiled synthetic file
    /// back to its originating file span, returning `span` unchanged when unmapped.
    #[must_use]
    pub(crate) fn map_linked_span(&self, span: Span) -> Span {
        self.remap_linked_span(span).unwrap_or(span)
    }

    /// Maps a linked-source [`Span`] belonging to `linked_file` back to its
    /// originating multi-unit file and byte range, or `None` if synthetic/unmapped.
    #[must_use]
    pub fn remap_span(&self, span: Span, linked_file: FileId) -> Option<Span> {
        if span.is_synthetic() || span.file != linked_file || self.segments.is_empty() {
            return None;
        }
        let s = span.start.as_usize();
        let e = span.end.as_usize();
        let start_seg = self.find_segment(s)?;
        let orig_s = map_pos_in_seg(start_seg, s, false);
        let orig_e = if e <= s {
            orig_s
        } else if let Some(end_seg) = self.find_segment(e.saturating_sub(1))
            && end_seg.orig_file == start_seg.orig_file
        {
            map_pos_in_seg(end_seg, e, true).max(orig_s)
        } else {
            start_seg.orig_end.max(orig_s)
        };
        let s32 = u32::try_from(orig_s).ok()?;
        let e32 = u32::try_from(orig_e).ok()?;
        Some(Span::new(start_seg.orig_file, BytePos(s32), BytePos(e32)))
    }

    fn find_segment(&self, pos: usize) -> Option<&LinkedSegment> {
        let idx = self.segments.partition_point(|seg| seg.linked_end <= pos);
        let seg = self.segments.get(idx)?;
        (seg.linked_start <= pos && pos < seg.linked_end).then_some(seg)
    }

    /// Remaps every span in `doc` (primary, secondary labels, and safe repairs)
    /// and demangles internal linker prefixes in user-facing diagnostic prose.
    #[must_use]
    pub fn remap_diag(&self, doc: &DiagDoc, linked_file: FileId) -> DiagDoc {
        let mut out = doc.clone();
        out.headline = demangle_linker_text(&out.headline);
        for label in &mut out.labels {
            label.span = self
                .remap_span(label.span, linked_file)
                .unwrap_or_else(Span::synthetic);
            label.message = demangle_linker_text(&label.message);
        }
        for step in &mut out.derivation {
            if let Some(sp) = step.span {
                step.span = self.remap_span(sp, linked_file);
            }
            step.message = demangle_linker_text(&step.message);
        }
        for note in &mut out.notes {
            *note = demangle_linker_text(note);
        }
        out.repairs = doc
            .repairs
            .iter()
            .filter_map(|opt| self.remap_repair(opt, linked_file))
            .collect();
        out
    }

    fn remap_repair(&self, opt: &RepairOption, linked_file: FileId) -> Option<RepairOption> {
        let mut remapped = opt.clone();
        remapped.description = demangle_linker_text(&remapped.description);
        for edit in &mut remapped.edits {
            if edit.replacement.contains("__zed_u") || edit.replacement.contains("__zed_ov") {
                return None;
            }
            edit.span = self.remap_span(edit.span, linked_file)?;
        }
        Some(remapped)
    }
}

fn map_pos_in_seg(seg: &LinkedSegment, pos: usize, is_end: bool) -> usize {
    if seg.is_edit {
        if is_end { seg.orig_end } else { seg.orig_start }
    } else {
        let delta = pos.saturating_sub(seg.linked_start);
        seg.orig_start.saturating_add(delta).min(seg.orig_end)
    }
}

/// Strips synthetic `__zed_u<id>_(pub|loc)_` and `__zed_ov<id>_` linker prefixes
/// from diagnostic messages so errors report surface identifiers.
#[must_use]
pub(crate) fn demangle_linker_text(text: &str) -> String {
    if !text.contains("__zed_") {
        return text.to_owned();
    }
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(skip) = match_linker_prefix(&text[i..]) {
            i += skip;
            continue;
        }
        if let Some(ch) = text[i..].chars().next() {
            out.push(ch);
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    out
}

fn match_linker_prefix(tail: &str) -> Option<usize> {
    if let Some(rest) = tail.strip_prefix("__zed_u") {
        let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
        if digits > 0 {
            let after = &rest[digits..];
            if after.starts_with("_pub_") || after.starts_with("_loc_") {
                return Some("__zed_u".len() + digits + 5);
            }
        }
    }
    if let Some(rest) = tail.strip_prefix("__zed_ov") {
        let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
        if digits > 0 && rest[digits..].starts_with('_') {
            return Some("__zed_ov".len() + digits + 1);
        }
    }
    None
}

/// Remaps diagnostics, ZIR spans, and `SourceMap` on a linked [`CompiledUnit`]
/// back to the multi-unit [`LoadedWorkspace`] original files and byte offsets.
pub(crate) fn remap_compiled_unit_spans(
    span_map: &mut LinkedSpanMap,
    ws: &LoadedWorkspace,
    unit: &mut CompiledUnit,
) {
    let mut new_sources = SourceMap::new();
    for sf in ws.sources.files() {
        let _ = new_sources.add_file_raw(sf.name(), sf.text());
    }
    let entry_file_id = ws.units.get(ws.entry_unit.index()).map(|e| e.file_id);
    remap_compiled_unit_spans_with_sources(span_map, new_sources, entry_file_id, unit);
}

pub(crate) fn remap_compiled_unit_spans_with_sources(
    span_map: &mut LinkedSpanMap,
    sources: SourceMap,
    entry_file_id: Option<FileId>,
    unit: &mut CompiledUnit,
) {
    let linked_file = unit.file_id;
    span_map.linked_file = linked_file;
    let mut remapped_diags = DiagBag::new();
    for doc in unit.diagnostics.as_slice() {
        remapped_diags.push(span_map.remap_diag(doc, linked_file));
    }
    remapped_diags.sort_and_dedup();
    unit.diagnostics = remapped_diags;
    if let Some(elab) = &mut unit.staged.elaborated {
        remap_zir_module_spans(span_map, linked_file, &mut elab.module);
    }
    if let Some(res) = &mut unit.staged.residual {
        remap_zir_module_spans(span_map, linked_file, &mut res.residual_module);
    }
    unit.sources = sources;
    if let Some(fid) = entry_file_id {
        unit.file_id = fid;
    }
}

fn remap_zir_module_spans(span_map: &LinkedSpanMap, linked_file: FileId, module: &mut ZirModule) {
    for (_, fdef) in module.funcs.iter_enumerated_mut() {
        if let Some(orig) = span_map.remap_span(fdef.span, linked_file) {
            fdef.span = orig;
        }
    }
    for sp in &mut module.node_spans {
        if let Some(orig) = span_map.remap_span(*sp, linked_file) {
            *sp = orig;
        }
    }
}

/// Sorted `(orig_start, orig_end, out_start, out_end, is_edit)` edit run entry.
pub(crate) type AppliedRun = (usize, usize, usize, usize, bool);

/// Applies non-overlapping edits to `source`, returning the rewritten string,
/// mapped probe positions, and sorted edit runs for origin tracking.
pub(crate) fn apply_edits_tracked(
    source: &str,
    mut edits: Vec<(usize, usize, String)>,
    probes: &[usize],
) -> (String, Vec<usize>, Vec<AppliedRun>) {
    edits.sort_by_key(|e| (e.0, e.1));
    let mut runs: Vec<AppliedRun> = Vec::with_capacity(edits.len() * 2 + 1);
    let mut applied: Vec<(usize, usize, usize)> = Vec::with_capacity(edits.len());
    let mut out = String::with_capacity(source.len() + 64);
    let mut cursor = 0usize;
    for (s, e, rep) in edits {
        if s >= cursor
            && e <= source.len()
            && s <= e
            && source.is_char_boundary(s)
            && source.is_char_boundary(e)
        {
            if s > cursor {
                let os = out.len();
                out.push_str(&source[cursor..s]);
                runs.push((cursor, s, os, out.len(), false));
            }
            let os = out.len();
            out.push_str(&rep);
            if !rep.is_empty() {
                runs.push((s, e, os, out.len(), true));
            }
            applied.push((s, e, rep.len()));
            cursor = e;
        }
    }
    if cursor < source.len() {
        let os = out.len();
        out.push_str(&source[cursor..]);
        runs.push((cursor, source.len(), os, out.len(), false));
    }

    let mapped = if probes.is_empty() {
        Vec::new()
    } else {
        let mut prefix: Vec<(usize, isize)> = Vec::with_capacity(applied.len());
        let mut running = 0isize;
        for &(s, e, rlen) in &applied {
            running += isize::try_from(rlen).unwrap_or(0)
                - isize::try_from(e.saturating_sub(s)).unwrap_or(0);
            prefix.push((e, running));
        }
        probes
            .iter()
            .map(|&p| {
                let count = prefix.partition_point(|&(e, _)| e <= p);
                let delta = if count == 0 { 0 } else { prefix[count - 1].1 };
                let shifted = isize::try_from(p).unwrap_or(0).saturating_add(delta);
                usize::try_from(shifted).unwrap_or(0)
            })
            .collect()
    };
    (out, mapped, runs)
}

/// Records trimmed segments from one rewritten unit into `span_map`.
pub(crate) fn record_unit_segments(
    runs: &[AppliedRun],
    orig_file: FileId,
    leading_trim: usize,
    trimmed_len: usize,
    base_offset: usize,
    span_map: &mut LinkedSpanMap,
) {
    let trim_end = leading_trim.saturating_add(trimmed_len);
    for &(orig_s, orig_e, out_s, out_e, is_edit) in runs {
        let clipped_s = out_s.max(leading_trim);
        let clipped_e = out_e.min(trim_end);
        if clipped_s >= clipped_e {
            continue;
        }
        let (seg_orig_s, seg_orig_e) = if is_edit {
            (orig_s, orig_e)
        } else {
            let ds = clipped_s - out_s;
            let de = clipped_e - out_s;
            (orig_s + ds, (orig_s + de).min(orig_e))
        };
        span_map.push_segment(LinkedSegment {
            linked_start: base_offset + (clipped_s - leading_trim),
            linked_end: base_offset + (clipped_e - leading_trim),
            orig_file,
            orig_start: seg_orig_s,
            orig_end: seg_orig_e,
            is_edit,
        });
    }
}

/// Expands punned record fields (`{ x: }`) and punned call arguments (`f(x:)`)
/// when the punned variable resolves to a mangled cross-unit target.
pub(crate) fn collect_pun_edits(
    eid: ExprId,
    source: &str,
    arena: &AstArena,
    unit_res: &UnitResolution,
    ctx: &LinkCtx<'_>,
    accum: &mut LinkAccum,
    edits: &mut Vec<(usize, usize, String)>,
) {
    match arena.expr(eid) {
        Some(Expr::Record(fields)) => {
            for (idx, field) in fields.iter().enumerate() {
                if field.value.is_none()
                    && let Some(res) = unit_res.record_field_pun_resolution(eid, idx)
                    && let Some(target) = resolve_mangled_or_shim_cached(
                        res,
                        ctx,
                        &mut accum.shims,
                        &mut accum.used_names,
                        &mut accum.chain_cache,
                    )
                {
                    let name = ctx.interner.resolve_or_empty(field.name);
                    push_valid_edit(
                        source,
                        field.span.start.as_usize(),
                        field.span.end.as_usize(),
                        format!("{name}: {target}"),
                        edits,
                    );
                }
            }
        }
        Some(Expr::Call { args, .. } | Expr::MethodCall { args, .. }) => {
            for (idx, arg) in args.iter().enumerate() {
                if arg.value.is_none()
                    && let Some(lbl) = arg.label
                    && let Some(res) = unit_res.call_arg_pun_resolution(eid, idx)
                    && let Some(target) = resolve_mangled_or_shim_cached(
                        res,
                        ctx,
                        &mut accum.shims,
                        &mut accum.used_names,
                        &mut accum.chain_cache,
                    )
                {
                    let name = ctx.interner.resolve_or_empty(lbl);
                    push_valid_edit(
                        source,
                        arg.span.start.as_usize(),
                        arg.span.end.as_usize(),
                        format!("{name}: {target}"),
                        edits,
                    );
                }
            }
        }
        _ => {}
    }
}

/// Collects mangled type-name and pattern-constructor rewrites for one unit.
pub(crate) fn collect_type_and_pat_edits(
    source: &str,
    arena: &AstArena,
    unit_res: &UnitResolution,
    ctx: &LinkCtx<'_>,
    edits: &mut Vec<(usize, usize, String)>,
) {
    for raw in 0..u32::try_from(arena.type_count()).unwrap_or(u32::MAX) {
        let tid = TypeId(raw);
        let (Some(target), Some(span)) = (
            unit_res
                .type_resolution(tid)
                .and_then(|r| resolve_mangled_target(r, ctx.resolved, ctx.mangled)),
            arena.type_span(tid),
        ) else {
            continue;
        };
        let (s, e) = (span.start.as_usize(), span.end.as_usize());
        if matches!(arena.ty(tid), Some(Type::Name(_))) {
            push_valid_edit(source, s, e, target, edits);
        } else if matches!(arena.ty(tid), Some(Type::Apply { .. }))
            && let Some(paren_rel) = source.get(s..e).and_then(|sl| sl.find('('))
        {
            push_valid_edit(source, s, s + paren_rel, target, edits);
        }
    }
    for raw in 0..u32::try_from(arena.pat_count()).unwrap_or(u32::MAX) {
        let pid = PatId(raw);
        if matches!(arena.pat(pid), Some(Pat::Ctor { .. }))
            && let Some(target) = unit_res
                .pat_resolution(pid)
                .and_then(|r| resolve_mangled_target(r, ctx.resolved, ctx.mangled))
            && let Some(span) = arena.pat_span(pid)
        {
            let (s, e) = (span.start.as_usize(), span.end.as_usize());
            if let Some(paren_rel) = source.get(s..e).and_then(|sl| sl.find('(')) {
                push_valid_edit(source, s, s + paren_rel, target, edits);
            }
        }
    }
}

/// Collects a direct unit-qualified field edit or queues a UFCS field rewrite
/// candidate when `receiver.field` targets a unary mangled definition.
#[expect(
    clippy::too_many_arguments,
    reason = "field UFCS candidate collection shares unit resolution and source span bounds"
)]
pub(crate) fn collect_field_link_edit(
    source: &str,
    arena: &AstArena,
    unit_res: &UnitResolution,
    ctx: &LinkCtx<'_>,
    draft_idx: usize,
    receiver: ExprId,
    field: zed_intern::SymId,
    bounds: (usize, usize),
    res: &Resolution,
    target: String,
    edits: &mut Vec<(usize, usize, String)>,
    field_cands: &mut Vec<FieldUfcsCandidate>,
) {
    let (s, e) = bounds;
    if matches!(
        unit_res.expr_resolution(receiver),
        Some(Resolution::UnitQual(_))
    ) {
        push_valid_edit(source, s, e, target, edits);
    } else if resolution_has_unary_def(res, ctx.resolved, ctx.unary_mangled)
        && let Some((start, end)) =
            find_member_ident_span(source, arena, receiver, e, field, ctx.interner)
    {
        field_cands.push(FieldUfcsCandidate {
            unit_idx: draft_idx,
            expr_end: e,
            ident_start: start,
            ident_end: end,
            orig: ctx.interner.resolve_or_empty(field).to_owned(),
            target,
        });
    }
}
