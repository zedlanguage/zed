//! Wave 2 coverage tests for `zed-resolve` (`walk_remap.rs`, `imports_walk.rs`,
//! `walk_r7.rs`, `export_hash_refs.rs`, `grants_scan.rs`, `walk_expr.rs`).

use zed_intern::Interner;
use zed_resolve::{
    PreludeConfig, compute_export_summaries, extract_all_imports_from_ast, resolve_unit,
    scan_unit_direct_capabilities,
};
use zed_span::FileId;
use zed_syntax::parse_module;

#[test]
fn resolve_remap_r7_imports_export_hash_grants_and_walk_expr() {
    // Valid Zed surface syntax (no `fn` / `let` keywords; `assert!(parsed.errors.is_empty())` verifies!).
    let src = r#"
import std.io;

struct Pkt grammar { "ok" }

interface Ring {
    x: int,
    law refl(a: int) = a == a
}

law top_law(a: int) = a == a proof { true }

proof top_proof { true }

local helper(x: int) -> int = x + 1;

exercise_all(m: int, p: Pkt, b: int, out: int) -> int = {
    k = helper(m);
    r1 = m as (k1, k2) -> v into (a: k1, b: k2) -> val: v >< +;
    r2 = m as _ -> _ into 1 -> 2;
    r3 = m as x -> y into x -> y + k;
    p1 = Pkt.parseText("ok");
    p2 = Pkt.parseTextRecovering("ok");
    p3 = Pkt.parseBytes(b);
    p4 = Pkt.serializeText(p);
    p5 = Pkt.serializeBytes(p);
    p6 = (m + 1).parseText("ok");
    p7 = m.parseText("ok");
    p8 = UnknownTyp.parseText("ok");
    st = p with store(file: "a.db") with commit(sync) with commitMode(wal) with check(strict);
    nf = p with otherFacet(k);
    wo1 = nf without otherFacet;
    wo2 = nf without otherFacet(k, m:);
    ann = @tag(k) (k + 1);
    tq = target::has_intrinsic;
    @inline
    local nested_ann(z: int) -> int = z + k;
    emit out[k] <- r1;
    emit r2;
    _ = (r3, p1, p2, p3, p4, p5, p6, p7, p8, st, wo1, wo2, ann, tq, nested_ann(k));
    k
};
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );

    // 1. resolve_unit -> covers walk_remap::push_remap, walk_r7::*, walk_expr::*
    let prelude = PreludeConfig::default();
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(!resolved.defs.is_empty());

    // 2. extract_all_imports_from_ast -> covers imports_walk::*
    let imports = extract_all_imports_from_ast(&parsed.arena, &parsed.top_decls);
    assert!(!imports.is_empty());

    // 3. compute_export_summaries -> covers walk_remap::hash_remap_expr + push_ref_remap, export_hash_refs::*
    let summaries = compute_export_summaries(&parsed.arena, &parsed.top_decls, &interner);
    assert!(!summaries.is_empty());

    // 4. scan_unit_direct_capabilities -> covers grants_scan::*
    let _caps = scan_unit_direct_capabilities(&parsed.arena, &parsed.top_decls, &interner);
}

#[test]
fn resolve_nested_imports_in_interface_law_proof_and_emit() {
    let src = r#"
interface Spec {
    x: int,
    law L(a: int) = {
        import a.b;
        a == a
    }
}

law TopLaw(a: int) = {
    import c.d;
    a == a
} proof {
    import e.f;
    true
}

proof TopProof {
    import g.h;
    true
}

f(x: int, out: int) -> int = {
    emit out[{ import i.j; 0 }] <- x;
    y = x without foo({ import k.l; 1 });
    z = x as a -> b into a -> b >< combine;
    _ = (y, z);
    0
};
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    let imports = extract_all_imports_from_ast(&parsed.arena, &parsed.top_decls);
    assert!(
        imports.len() >= 6,
        "expected >= 6 nested imports, got {}",
        imports.len()
    );

    let summaries = compute_export_summaries(&parsed.arena, &parsed.top_decls, &interner);
    assert!(!summaries.is_empty());

    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    assert!(!resolved.defs.is_empty());
    let _ = scan_unit_direct_capabilities(&parsed.arena, &parsed.top_decls, &interner);
}

#[test]
fn resolve_local_helper_refs_covers_walk_remap_and_export_hash_refs() {
    // `export_hash_refs` + `walk_remap::push_ref_remap` run on `local` declarations
    // during `compute_local_helper_hashes` inside `compute_export_summaries`!
    let src = r#"
local interface LocalIface {
    x: int,
    law l_refl(a: int) = a == a
}

local law local_law(a: int) = a == a proof { true }

local proof local_proof { true }

local base_val = 42;

local helper_rich(m: int, out: int) -> int = {
    local_k = base_val;
    r1 = m as (k1, k2) -> v into (a: k1, b: k2) -> val: v >< +;
    r2 = m as _ -> _ into 1 -> 2;
    w1 = m without tag(local_k, out:);
    a1 = @inline(local_k) (local_k + 1);
    emit out[local_k] <- r1;
    _ = (r2, w1, a1);
    local_k
};

pub_entry(m: int, out: int) -> int = helper_rich(m, out);
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    let summaries = compute_export_summaries(&parsed.arena, &parsed.top_decls, &interner);
    assert!(!summaries.is_empty());
}
