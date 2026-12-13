//! `O(depth + log R)` zero-allocation capture-avoiding rename verification
//! backed by [`crate::scope_graph::ScopeGraph`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::{BytePos, Span};

use crate::model::{DefId, DefInfo, DefKind, Namespace, ScopeId, ScopeKind};
use crate::scope_graph::{
    CaptureConflictKind, RenameCaptureConflict, ScopeGraphView, SymRefEntry, def_namespace,
};

impl<'a> ScopeGraphView<'a> {
    /// `O(depth + log R)` zero-allocation capture-avoiding rename verification
    /// checking same-scope collision, downward shadowing, and upward capture
    /// without re-parsing.
    #[must_use]
    pub fn would_capture_rename(
        &self,
        scope_id: ScopeId,
        target_def: DefId,
        new_name: SymId,
    ) -> Option<RenameCaptureConflict> {
        let target_info = self.defs.get(target_def)?;
        if target_info.name == new_name {
            return None;
        }
        if self.is_read_only_foreign(target_def) {
            return Some(RenameCaptureConflict {
                kind: CaptureConflictKind::ReadOnlyForeignSymbol,
                conflict_scope: target_info.scope,
                conflict_def: Some(target_def),
                conflict_span: target_info.span,
            });
        }
        if let DefKind::Field { owner } = target_info.kind {
            return self.check_struct_field_collision(owner, target_def, new_name);
        }
        let ns = def_namespace(target_info.kind);
        let def_scope = target_info.scope;
        let def_tin = *self.graph.tin.get(def_scope.index())?;
        let def_tout = *self.graph.tout.get(def_scope.index())?;

        self.check_same_scope_collision(def_scope, target_def, target_info, ns, new_name)
            .or_else(|| {
                self.check_upward_shadow_path(
                    scope_id, def_scope, def_tin, def_tout, target_def, ns, new_name,
                )
            })
            .or_else(|| {
                self.check_downward_shadow_subtree(
                    def_tin,
                    def_tout,
                    target_def,
                    target_info,
                    ns,
                    new_name,
                )
            })
            .or_else(|| {
                self.check_upward_outer_ref_capture(
                    def_scope,
                    def_tin,
                    def_tout,
                    target_info,
                    ns,
                    new_name,
                )
            })
    }

    fn check_struct_field_collision(
        &self,
        owner: DefId,
        target_def: DefId,
        new_name: SymId,
    ) -> Option<RenameCaptureConflict> {
        let &(existing_def, existing_span) = self.graph.struct_fields.get(&(owner, new_name))?;
        (existing_def != target_def).then_some(RenameCaptureConflict {
            kind: CaptureConflictKind::SameScopeCollision,
            conflict_scope: self.graph.root_scope,
            conflict_def: Some(existing_def),
            conflict_span: existing_span,
        })
    }

    fn check_same_scope_collision(
        &self,
        def_scope: ScopeId,
        target_def: DefId,
        target_info: &DefInfo,
        ns: Namespace,
        new_name: SymId,
    ) -> Option<RenameCaptureConflict> {
        let slot = self.graph.scope_bindings.get(&(def_scope, ns, new_name))?;
        for &existing_def in self.slot_defs(*slot) {
            if existing_def == target_def {
                continue;
            }
            let Some(ex_info) = self.defs.get(existing_def) else {
                continue;
            };
            if let (DefKind::Method { receiver: r1 }, DefKind::Method { receiver: r2 }) =
                (target_info.kind, ex_info.kind)
                && r1 != r2
            {
                continue;
            }
            return Some(RenameCaptureConflict {
                kind: CaptureConflictKind::SameScopeCollision,
                conflict_scope: def_scope,
                conflict_def: Some(existing_def),
                conflict_span: ex_info.span,
            });
        }
        None
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "zero-allocation scope-chain walk receives pre-fetched Euler bounds"
    )]
    fn check_upward_shadow_path(
        &self,
        scope_id: ScopeId,
        def_scope: ScopeId,
        def_tin: u32,
        def_tout: u32,
        target_def: DefId,
        ns: Namespace,
        new_name: SymId,
    ) -> Option<RenameCaptureConflict> {
        let mut cur = Some(scope_id);
        while let Some(sid) = cur {
            if sid == def_scope {
                break;
            }
            let s_tin = self.graph.tin.get(sid.index()).copied().unwrap_or(0);
            if s_tin <= def_tin || s_tin > def_tout {
                break;
            }
            if let Some(slot) = self.graph.scope_bindings.get(&(sid, ns, new_name))
                && let Some(&conflict_def) =
                    self.slot_defs(*slot).iter().find(|&&d| d != target_def)
            {
                let conflict_span = self
                    .defs
                    .get(conflict_def)
                    .map_or_else(Span::synthetic, |d| d.span);
                return Some(RenameCaptureConflict {
                    kind: CaptureConflictKind::ShadowedByInner,
                    conflict_scope: sid,
                    conflict_def: Some(conflict_def),
                    conflict_span,
                });
            }
            cur = self.parent(sid);
        }
        None
    }

    fn check_downward_shadow_subtree(
        &self,
        def_tin: u32,
        def_tout: u32,
        target_def: DefId,
        target_info: &DefInfo,
        ns: Namespace,
        new_name: SymId,
    ) -> Option<RenameCaptureConflict> {
        let bindings = self.graph.bindings_by_sym.get(&(ns, new_name))?;
        let idx = bindings.partition_point(|&(t, _, _)| t <= def_tin);
        for &(inner_tin, inner_scope, inner_def) in &bindings[idx..] {
            if inner_tin > def_tout {
                break;
            }
            let inner_tout = self
                .graph
                .tout
                .get(inner_scope.index())
                .copied()
                .unwrap_or(inner_tin);
            let ref_hit = has_tin_in_range(
                self.graph.refs_by_def.get(&target_def),
                inner_tin,
                inner_tout,
            ) || (target_info.kind.is_overloadable()
                && has_sym_ref_in_range(
                    self.graph.refs_by_sym.get(&(ns, target_info.name)),
                    inner_tin,
                    inner_tout,
                ));
            if ref_hit {
                let conflict_span = self
                    .defs
                    .get(inner_def)
                    .map_or_else(Span::synthetic, |d| d.span);
                return Some(RenameCaptureConflict {
                    kind: CaptureConflictKind::ShadowedByInner,
                    conflict_scope: inner_scope,
                    conflict_def: Some(inner_def),
                    conflict_span,
                });
            }
        }
        None
    }

    fn check_upward_outer_ref_capture(
        &self,
        def_scope: ScopeId,
        def_tin: u32,
        def_tout: u32,
        target_info: &DefInfo,
        ns: Namespace,
        new_name: SymId,
    ) -> Option<RenameCaptureConflict> {
        let parent_scope = self.parent(def_scope)?;
        let outer_vis = self.lookup_in_scope(parent_scope, ns, new_name)?;
        let refs = self.graph.refs_by_sym.get(&(ns, new_name))?;
        let sequential_local = matches!(target_info.kind, DefKind::Local)
            && self.scope_kind(def_scope) == Some(ScopeKind::Block);
        let min_byte = target_info.span.start.0;
        let idx = refs.partition_point(|r| r.ref_tin < def_tin);
        for r in &refs[idx..] {
            if r.ref_tin > def_tout {
                break;
            }
            if (def_tin..=def_tout).contains(&r.target_tin)
                || (sequential_local && r.ref_byte < min_byte)
            {
                continue;
            }
            return Some(RenameCaptureConflict {
                kind: CaptureConflictKind::CapturesOuterRef,
                conflict_scope: def_scope,
                conflict_def: Some(outer_vis.def_id),
                conflict_span: Span::new(
                    target_info.span.file,
                    BytePos(r.ref_byte),
                    BytePos(r.ref_byte),
                ),
            });
        }
        None
    }
}

fn has_tin_in_range(tins: Option<&Vec<u32>>, lo: u32, hi: u32) -> bool {
    let Some(v) = tins else {
        return false;
    };
    let idx = v.partition_point(|&t| t < lo);
    v.get(idx).is_some_and(|&t| t <= hi)
}

fn has_sym_ref_in_range(refs: Option<&Vec<SymRefEntry>>, lo: u32, hi: u32) -> bool {
    let Some(v) = refs else {
        return false;
    };
    let idx = v.partition_point(|r| r.ref_tin < lo);
    v.get(idx).is_some_and(|r| r.ref_tin <= hi)
}

#[cfg(test)]
mod tests {
    use zed_ds::Arena;
    use zed_intern::SymId;
    use zed_span::{BytePos, FileId, Span};

    use crate::model::{
        DefInfo, DefKind, Namespace, Resolution, Scope, ScopeId, ScopeKind, UnitId, Visibility,
    };
    use crate::scope_graph::{
        CaptureConflictKind, ScopeEdgeKind, ScopeGraph, ScopeImportEdge, ScopeRefRecord,
        ScopeUnitAliasEdge,
    };
    use crate::scope_graph_build::build_scope_graph;

    #[test]
    fn scope_graph_handles_empty_overlapping_spans_and_capture_edge_cases() {
        let empty_defs = Arena::new();
        let empty_scopes = Arena::new();
        let empty_sg = build_scope_graph(ScopeId(0), &empty_defs, &empty_scopes, &[], &[], &[]);
        assert_eq!(
            empty_sg.view(&empty_defs, &empty_scopes).scope_at_offset(5),
            ScopeId(0)
        );

        // Overlapping synthetic scope spans trigger exact `build_overlapping_segments_sweep` fallback.
        let mut scopes = Arena::new();
        let mut defs = Arena::new();
        let f = FileId(0);
        let root = scopes.push(Scope {
            parent: None,
            kind: ScopeKind::Unit,
            unit: UnitId(0),
            span: Span::synthetic(),
            defs: Vec::new(),
        });
        let s1 = scopes.push(Scope {
            parent: Some(root),
            kind: ScopeKind::Block,
            unit: UnitId(0),
            span: Span::new(f, BytePos(10), BytePos(30)),
            defs: Vec::new(),
        });
        let s2 = scopes.push(Scope {
            parent: Some(root),
            kind: ScopeKind::Block,
            unit: UnitId(0),
            span: Span::new(f, BytePos(20), BytePos(40)),
            defs: Vec::new(),
        });
        let d_a = defs.push(DefInfo {
            name: SymId(1),
            kind: DefKind::Method {
                receiver: SymId(10),
            },
            visibility: Visibility::Public,
            unit: UnitId(0),
            scope: root,
            span: Span::new(f, BytePos(1), BytePos(5)),
            is_top: true,
        });
        let d_b = defs.push(DefInfo {
            name: SymId(2),
            kind: DefKind::Method {
                receiver: SymId(11),
            },
            visibility: Visibility::Public,
            unit: UnitId(0),
            scope: root,
            span: Span::new(f, BytePos(6), BytePos(9)),
            is_top: true,
        });
        let d_loc = defs.push(DefInfo {
            name: SymId(3),
            kind: DefKind::Local,
            visibility: Visibility::Local,
            unit: UnitId(0),
            scope: s1,
            span: Span::new(f, BytePos(20), BytePos(25)),
            is_top: false,
        });
        let d_outer = defs.push(DefInfo {
            name: SymId(4),
            kind: DefKind::Value,
            visibility: Visibility::Public,
            unit: UnitId(0),
            scope: root,
            span: Span::new(f, BytePos(0), BytePos(1)),
            is_top: true,
        });
        let d_a2 = defs.push(DefInfo {
            name: SymId(1),
            kind: DefKind::Method {
                receiver: SymId(12),
            },
            visibility: Visibility::Public,
            unit: UnitId(0),
            scope: root,
            span: Span::new(f, BytePos(5), BytePos(6)),
            is_top: true,
        });
        let d_loc2 = defs.push(DefInfo {
            name: SymId(3),
            kind: DefKind::Local,
            visibility: Visibility::Local,
            unit: UnitId(0),
            scope: s2,
            span: Span::new(f, BytePos(31), BytePos(33)),
            is_top: false,
        });
        scopes
            .get_mut(root)
            .expect("root")
            .defs
            .extend([d_a, d_a2, d_b, d_outer]);
        scopes.get_mut(s1).expect("s1").defs.push(d_loc);
        scopes.get_mut(s2).expect("s2").defs.push(d_loc2);

        let imp_edges = vec![
            ScopeImportEdge {
                scope: root,
                edge: ScopeEdgeKind::Wildcard,
                namespace: Namespace::Value,
                name: SymId(5),
                def_id: d_outer,
            },
            ScopeImportEdge {
                scope: root,
                edge: ScopeEdgeKind::Import,
                namespace: Namespace::Value,
                name: SymId(5),
                def_id: d_outer,
            },
        ];
        let aliases = vec![ScopeUnitAliasEdge {
            scope: root,
            alias: SymId(9),
            unit: UnitId(1),
        }];
        let refs = vec![
            ScopeRefRecord {
                scope: s1,
                name: SymId(4),
                namespace: Namespace::Value,
                byte_offset: 12, // strictly BEFORE `d_loc` (20) -> sequential local rename safe!
                resolution: Resolution::Single(d_outer),
            },
            ScopeRefRecord {
                scope: s2,
                name: SymId(4),
                namespace: Namespace::Value,
                byte_offset: 34, // in sibling scope `s2` -> hits `r.ref_tin > def_tout` break!
                resolution: Resolution::Single(d_outer),
            },
            ScopeRefRecord {
                scope: s1,
                name: SymId(9),
                namespace: Namespace::Unit,
                byte_offset: 15,
                resolution: Resolution::UnitQual(UnitId(1)),
            },
        ];
        let sg = build_scope_graph(root, &defs, &scopes, &imp_edges, &aliases, &refs);
        let view = sg.view(&defs, &scopes);
        assert_eq!(view.scope_at_offset(5), root);
        assert_eq!(view.scope_at_offset(15), s1);
        assert_eq!(view.scope_at_offset(25), s2);
        assert_eq!(view.scope_at_offset(35), s2);
        assert_eq!(view.scope_at_offset(45), root);
        assert_eq!(view.unit_aliases_in_scope(s1), vec![(SymId(9), UnitId(1))]);
        // No-op rename returns None.
        assert!(view.would_capture_rename(root, d_a, SymId(1)).is_none());
        // Distinct-receiver methods do not collide; renaming d_a -> SymId(2) skips self & checks d_b.
        assert!(view.would_capture_rename(root, d_a, SymId(2)).is_none());
        assert!(view.would_capture_rename(root, d_a, SymId(3)).is_none());
        assert!(view.would_capture_rename(root, d_b, SymId(1)).is_none());
        // Sibling scope `s2` checking `d_loc` in `s1` hits non-descendant break & `inner_tin > def_tout` break.
        assert!(view.would_capture_rename(s2, d_loc, SymId(3)).is_none());
        assert!(view.would_capture_rename(s1, d_loc, SymId(4)).is_none());
        assert!(view.would_capture_rename(s1, d_loc, SymId(99)).is_none());
        // Verify default ScopeGraph is safe.
        assert_eq!(ScopeGraph::default().view(&defs, &scopes).scope_count(), 0);
        // Verify CaptureConflictKind labels.
        assert!(!CaptureConflictKind::SameScopeCollision.as_str().is_empty());
        assert!(!CaptureConflictKind::ShadowedByInner.as_str().is_empty());
        assert!(!CaptureConflictKind::CapturesOuterRef.as_str().is_empty());
    }
}

#[cfg(test)]
#[path = "scope_graph_capture_audit_tests.rs"]
mod audit_tests;
