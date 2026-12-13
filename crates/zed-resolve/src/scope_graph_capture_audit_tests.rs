use zed_ds::Arena;
use zed_intern::SymId;
use zed_span::{BytePos, FileId, Span};

use crate::scope_graph::{ScopeImportEdge, ScopeRefRecord};
use crate::scope_graph_build::build_scope_graph;
use crate::{
    CaptureConflictKind, DefInfo, DefKind, Namespace, OverloadSetId, Resolution, Scope,
    ScopeEdgeKind, ScopeKind, UnitId, Visibility,
};

#[test]
fn would_capture_rename_detects_imported_ref_with_later_euler_tin() {
    let (mut scopes, mut defs) = (Arena::new(), Arena::new());
    let (f0, f1) = (FileId(0), FileId(1));
    let mk = |parent, kind, unit, f| Scope {
        parent,
        kind,
        unit,
        span: Span::new(f, BytePos(0), BytePos(50)),
        defs: Vec::new(),
    };
    let root = scopes.push(mk(None, ScopeKind::Prelude, UnitId(0), f0));
    let unit_a = scopes.push(mk(Some(root), ScopeKind::Unit, UnitId(0), f0));
    let blk = scopes.push(mk(Some(unit_a), ScopeKind::Block, UnitId(0), f0));
    let unit_b = scopes.push(mk(Some(root), ScopeKind::Unit, UnitId(1), f1));
    let d_x = defs.push(DefInfo {
        name: SymId(1),
        kind: DefKind::Local,
        visibility: Visibility::Local,
        unit: UnitId(0),
        scope: blk,
        span: Span::new(f0, BytePos(12), BytePos(13)),
        is_top: false,
    });
    let d_foo = defs.push(DefInfo {
        name: SymId(2),
        kind: DefKind::Value,
        visibility: Visibility::Public,
        unit: UnitId(1),
        scope: unit_b,
        span: Span::new(f1, BytePos(0), BytePos(3)),
        is_top: true,
    });
    scopes.get_mut(blk).expect("blk").defs.push(d_x);
    scopes.get_mut(unit_b).expect("unit_b").defs.push(d_foo);
    let imp = [ScopeImportEdge {
        scope: unit_a,
        edge: ScopeEdgeKind::Import,
        namespace: Namespace::Value,
        name: SymId(2),
        def_id: d_foo,
    }];
    let refs = [ScopeRefRecord {
        scope: blk,
        name: SymId(2),
        namespace: Namespace::Value,
        byte_offset: 25,
        resolution: Resolution::Single(d_foo),
    }];
    let sg = build_scope_graph(root, &defs, &scopes, &imp, &[], &refs);
    let conflict = sg
        .view(&defs, &scopes)
        .would_capture_rename(blk, d_x, SymId(2));
    assert!(
        matches!(conflict, Some(c) if c.kind == CaptureConflictKind::CapturesOuterRef),
        "renaming local `x` to imported `foo` must detect CapturesOuterRef, got {conflict:?}"
    );
}

#[test]
fn would_capture_rename_covers_field_same_scope_upward_and_downward_shadow_paths() {
    let (mut scopes, mut defs) = (Arena::new(), Arena::new());
    let f = FileId(0);
    let mk = |parent, kind, start, end| Scope {
        parent,
        kind,
        unit: UnitId(0),
        span: Span::new(f, BytePos(start), BytePos(end)),
        defs: Vec::new(),
    };
    let root = scopes.push(mk(None, ScopeKind::Unit, 0, 200));
    let outer = scopes.push(mk(Some(root), ScopeKind::Block, 10, 150));
    let inner = scopes.push(mk(Some(outer), ScopeKind::Block, 30, 100));

    let def = |name, kind, scope, pos| DefInfo {
        name: SymId(name),
        kind,
        visibility: Visibility::Public,
        unit: UnitId(0),
        scope,
        span: Span::new(f, BytePos(pos), BytePos(pos + 2)),
        is_top: scope == root,
    };
    let d_struct = defs.push(def(1, DefKind::Type, root, 1));
    let d_f1 = defs.push(def(2, DefKind::Field { owner: d_struct }, root, 3));
    let d_f2 = defs.push(def(3, DefKind::Field { owner: d_struct }, root, 5));
    let d_v1 = defs.push(def(10, DefKind::Value, outer, 12));
    let d_v2 = defs.push(def(11, DefKind::Value, outer, 15));
    let d_fn = defs.push(def(12, DefKind::Func, outer, 18));
    let d_inner = defs.push(def(13, DefKind::Local, inner, 35));
    let d_inner_ov = defs.push(def(14, DefKind::Local, inner, 40));

    scopes
        .get_mut(root)
        .expect("root")
        .defs
        .extend([d_struct, d_f1, d_f2]);
    scopes
        .get_mut(outer)
        .expect("outer")
        .defs
        .extend([d_v1, d_v2, d_fn]);
    scopes
        .get_mut(inner)
        .expect("inner")
        .defs
        .extend([d_inner, d_inner_ov]);

    let refs = [
        // Direct ref to `d_v1` inside `inner` -> downward shadow when renaming `d_v1 -> 13`
        ScopeRefRecord {
            scope: inner,
            name: SymId(10),
            namespace: Namespace::Value,
            byte_offset: 50,
            resolution: Resolution::Single(d_v1),
        },
        // Overload-group ref to `SymId(12)` (`d_fn`) inside `inner` -> downward shadow via sym refs
        ScopeRefRecord {
            scope: inner,
            name: SymId(12),
            namespace: Namespace::Value,
            byte_offset: 60,
            resolution: Resolution::Overload(OverloadSetId(0)),
        },
        // Ref to `d_v2` in `outer` (same scope, target_tin inside def_tin..=def_tout)
        ScopeRefRecord {
            scope: inner,
            name: SymId(11),
            namespace: Namespace::Value,
            byte_offset: 70,
            resolution: Resolution::Single(d_v2),
        },
    ];
    let sg = build_scope_graph(root, &defs, &scopes, &[], &[], &refs);
    let view = sg.view(&defs, &scopes);

    // 1. Struct field collision & non-collision
    assert!(matches!(
        view.would_capture_rename(root, d_f1, SymId(3)),
        Some(c) if c.kind == CaptureConflictKind::SameScopeCollision
    ));
    assert!(view.would_capture_rename(root, d_f1, SymId(99)).is_none());

    // 2. Same-scope value collision (`d_v1 -> 11` collides with `d_v2`)
    assert!(matches!(
        view.would_capture_rename(outer, d_v1, SymId(11)),
        Some(c) if c.kind == CaptureConflictKind::SameScopeCollision
    ));

    // 3. Upward shadow path (`d_v1` queried from `inner` renamed to `13`, bound in `inner`)
    assert!(matches!(
        view.would_capture_rename(inner, d_v1, SymId(13)),
        Some(c) if c.kind == CaptureConflictKind::ShadowedByInner && c.conflict_scope == inner
    ));

    // 4. Downward shadow subtree via `refs_by_def` (`d_v1` queried from `outer` renamed to `13`)
    assert!(matches!(
        view.would_capture_rename(outer, d_v1, SymId(13)),
        Some(c) if c.kind == CaptureConflictKind::ShadowedByInner && c.conflict_scope == inner
    ));

    // 5. Downward shadow subtree via overloadable `refs_by_sym` (`d_fn` queried from `outer` -> `14`)
    assert!(matches!(
        view.would_capture_rename(outer, d_fn, SymId(14)),
        Some(c) if c.kind == CaptureConflictKind::ShadowedByInner && c.conflict_scope == inner
    ));
}
