use zed_ds::Arena;
use zed_intern::SymId;
use zed_span::{BytePos, FileId, Span};

use crate::scope_graph::{ScopeImportEdge, ScopeRefRecord};
use crate::scope_graph_build::build_scope_graph;
use crate::{
    CaptureConflictKind, DefInfo, DefKind, Namespace, Resolution, Scope, ScopeEdgeKind, ScopeKind,
    UnitId, Visibility,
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
