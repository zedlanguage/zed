//! Flat-arena iterative stream cursor construction over lazy families
//!
use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession};
use crate::family::LazyFamilyNode;
use crate::value::{FamilyId, IntRange, Value};
use crate::value_ord::{
    canonical_sorted_entries, canonical_value_cmp, map_has_symbol_key, value_has_symbol,
};

#[derive(Clone, Copy, Debug)]
pub(crate) struct CursorId(pub(crate) usize);

#[derive(Clone, Debug)]
pub(crate) struct BTreeCursorState {
    pub(crate) fid: FamilyId,
    pub(crate) last_key: Option<Value>,
    pub(crate) chunk: Vec<(Value, Value)>,
    pub(crate) batch_cap: usize,
    pub(crate) exhausted: bool,
}

impl BTreeCursorState {
    pub(crate) const fn new(fid: FamilyId) -> Self {
        Self {
            fid,
            last_key: None,
            chunk: Vec::new(),
            batch_cap: 1,
            exhausted: false,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) enum CursorNode {
    Concrete(BTreeCursorState),
    ReindexCached(BTreeCursorState),
    OwnedMap {
        entries: Vec<(Value, Value)>,
        pos: usize,
    },
    Range {
        range: IntRange,
        offset: usize,
    },
    Fam {
        fam_id: FamilyId,
        domain: CursorId,
    },
    Map {
        map_id: FamilyId,
        source: CursorId,
    },
    Discard {
        disc_id: FamilyId,
        source: CursorId,
    },
    Take {
        source: CursorId,
        remaining: usize,
    },
    Drop {
        source: CursorId,
        skipped: bool,
        skip: usize,
    },
    Slice {
        source: CursorId,
        started: bool,
        start: usize,
        remaining: usize,
    },
    Gen {
        gen_id: FamilyId,
        next_idx: usize,
    },
    ActiveFix {
        fix_id: FamilyId,
        domain: CursorId,
    },
}

/// Demand-driven cursor yielding `(key, value)` entries in canonical key order.
///
/// Backed by a flat `Vec` arena so construction, advancement, and `Drop` use
/// `O(1)` OS stack space even for 50,000+ chained lazy views.
#[derive(Clone, Debug)]
pub(crate) struct StreamCursor {
    pub(crate) nodes: Vec<CursorNode>,
    pub(crate) root: CursorId,
}

impl StreamCursor {
    fn single(node: CursorNode) -> Self {
        Self {
            nodes: vec![node],
            root: CursorId(0),
        }
    }

    fn empty() -> Self {
        Self::single(CursorNode::OwnedMap {
            entries: Vec::new(),
            pos: 0,
        })
    }
}

enum OpenWrap {
    Fam(FamilyId),
    Map(FamilyId),
    Discard(FamilyId),
    Take(usize),
    Drop(usize),
    Slice(usize, usize),
    ActiveFix(FamilyId),
}

enum CursorOpen {
    Ready(CursorNode),
    Fam(FamilyId),
    Map(FamilyId),
    Discard(FamilyId),
    Take(FamilyId, usize),
    Drop(FamilyId, usize),
    Slice(FamilyId, usize, usize),
    Reindex,
    ActiveFix(Option<FamilyId>),
    Fix,
}

fn assemble_cursor_arena(leaf: CursorNode, wraps: Vec<OpenWrap>) -> StreamCursor {
    let mut nodes = Vec::with_capacity(wraps.len() + 1);
    nodes.push(leaf);
    let mut child = CursorId(0);
    for wrap in wraps.into_iter().rev() {
        let next_node = match wrap {
            OpenWrap::Fam(fam_id) => CursorNode::Fam {
                fam_id,
                domain: child,
            },
            OpenWrap::Map(map_id) => CursorNode::Map {
                map_id,
                source: child,
            },
            OpenWrap::Discard(disc_id) => CursorNode::Discard {
                disc_id,
                source: child,
            },
            OpenWrap::Take(remaining) => CursorNode::Take {
                source: child,
                remaining,
            },
            OpenWrap::Drop(skip) => CursorNode::Drop {
                source: child,
                skipped: false,
                skip,
            },
            OpenWrap::Slice(start, remaining) => CursorNode::Slice {
                source: child,
                started: false,
                start,
                remaining,
            },
            OpenWrap::ActiveFix(fix_id) => CursorNode::ActiveFix {
                fix_id,
                domain: child,
            },
        };
        child = CursorId(nodes.len());
        nodes.push(next_node);
    }
    StreamCursor { nodes, root: child }
}

impl EvalSession<'_, '_> {
    pub(crate) fn open_cursor(&mut self, mut fid: FamilyId) -> Result<StreamCursor, EvalBreak> {
        let mut wraps: Vec<OpenWrap> = Vec::new();
        let leaf = loop {
            let Some(kind) = self.classify_cursor_open(fid) else {
                return Ok(StreamCursor::empty());
            };
            match kind {
                CursorOpen::Ready(node) => break node,
                CursorOpen::Fam(domain) => {
                    wraps.push(OpenWrap::Fam(fid));
                    fid = domain;
                }
                CursorOpen::Map(source) => {
                    wraps.push(OpenWrap::Map(fid));
                    fid = source;
                }
                CursorOpen::Discard(source) => {
                    wraps.push(OpenWrap::Discard(fid));
                    fid = source;
                }
                CursorOpen::Take(source, limit) => {
                    if limit == 0 {
                        return Ok(StreamCursor::empty());
                    }
                    wraps.push(OpenWrap::Take(limit));
                    fid = source;
                }
                CursorOpen::Drop(source, skip) => {
                    wraps.push(OpenWrap::Drop(skip));
                    fid = source;
                }
                CursorOpen::Slice(source, start, end) => {
                    let remaining = end.saturating_sub(start);
                    if remaining == 0 {
                        return Ok(StreamCursor::empty());
                    }
                    wraps.push(OpenWrap::Slice(start, remaining));
                    fid = source;
                }
                CursorOpen::Reindex => break self.open_reindex_cursor_node(fid)?,
                CursorOpen::ActiveFix(domain) => {
                    let Some(dom_id) = domain else {
                        return Err(KernelError::UnboundedFamily("fix").into());
                    };
                    wraps.push(OpenWrap::ActiveFix(fid));
                    fid = dom_id;
                }
                CursorOpen::Fix => break self.open_fix_cursor_node(fid)?,
            }
        };
        Ok(assemble_cursor_arena(leaf, wraps))
    }

    fn open_reindex_cursor_node(&mut self, fid: FamilyId) -> Result<CursorNode, EvalBreak> {
        self.ensure_reindex_materialized(fid)?;
        if let Some(interner) = self.interner
            && let Some(LazyFamilyNode::Reindex {
                materialized: Some(entries),
                ..
            }) = self.families.get(fid)
            && map_has_symbol_key(entries)
        {
            return Ok(CursorNode::OwnedMap {
                entries: canonical_sorted_entries(entries, interner),
                pos: 0,
            });
        }
        Ok(CursorNode::ReindexCached(BTreeCursorState::new(fid)))
    }

    fn open_fix_cursor_node(&mut self, fid: FamilyId) -> Result<CursorNode, EvalBreak> {
        let map = self.materialize_definedness_fix(fid)?;
        let entries = if let Some(interner) = self.interner
            && map_has_symbol_key(&map)
        {
            canonical_sorted_entries(&map, interner)
        } else {
            map.into_iter().collect()
        };
        Ok(CursorNode::OwnedMap { entries, pos: 0 })
    }

    fn classify_cursor_open(&self, fid: FamilyId) -> Option<CursorOpen> {
        Some(match self.families.get(fid)? {
            LazyFamilyNode::Concrete { entries, .. } => {
                if let Some(interner) = self.interner
                    && map_has_symbol_key(entries)
                {
                    CursorOpen::Ready(CursorNode::OwnedMap {
                        entries: canonical_sorted_entries(entries, interner),
                        pos: 0,
                    })
                } else {
                    CursorOpen::Ready(CursorNode::Concrete(BTreeCursorState::new(fid)))
                }
            }
            LazyFamilyNode::PMap { root } => {
                let mut entries = self.families.pmaps.to_entries(*root);
                if let Some(interner) = self.interner
                    && entries.iter().any(|(k, _)| value_has_symbol(k))
                {
                    entries.sort_by(|a, b| canonical_value_cmp(&a.0, &b.0, interner));
                }
                CursorOpen::Ready(CursorNode::OwnedMap { entries, pos: 0 })
            }
            LazyFamilyNode::PVec { .. } | LazyFamilyNode::PBytes { .. } => return None,
            LazyFamilyNode::Range(r) => CursorOpen::Ready(CursorNode::Range {
                range: r.clone(),
                offset: 0,
            }),
            LazyFamilyNode::Fam { domain, .. } => CursorOpen::Fam(*domain),
            LazyFamilyNode::Map { source, .. } => CursorOpen::Map(*source),
            LazyFamilyNode::Discard { source, .. } => CursorOpen::Discard(*source),
            LazyFamilyNode::Take { source, limit } => CursorOpen::Take(*source, *limit),
            LazyFamilyNode::Drop { source, skip } => CursorOpen::Drop(*source, *skip),
            LazyFamilyNode::Slice { source, start, end } => {
                CursorOpen::Slice(*source, *start, *end)
            }
            LazyFamilyNode::Gen { .. } => CursorOpen::Ready(CursorNode::Gen {
                gen_id: fid,
                next_idx: 0,
            }),
            LazyFamilyNode::Reindex { .. } => CursorOpen::Reindex,
            LazyFamilyNode::DefinednessFix { domain, .. } => {
                if self.is_fix_active(fid) {
                    CursorOpen::ActiveFix(*domain)
                } else {
                    CursorOpen::Fix
                }
            }
        })
    }
}
