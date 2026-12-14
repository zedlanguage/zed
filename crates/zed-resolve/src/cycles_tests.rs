//! Unit tests for segment-wise cycle-root and edge ordering in [`super`].

use zed_intern::StringInterner;
use zed_span::Span;

use super::canonical_import_cycles;
use crate::units::{ImportSpec, ImportTarget, UnitGraph};

#[test]
fn canonical_import_cycles_compares_path_segments_when_segment_has_trailing_prime() {
    // ASCII `'` (`0x27`) sorts BEFORE `.` (`0x2E`), so dot-joined string comparison
    // would wrongly order `"a'.b" < "a.c"`, whereas segment-vector comparison orders
    // `["a", "c"] < ["a'", "b"]` because `"a" < "a'"` at segment 0!
    let build = |primed_first: bool| {
        let mut it = StringInterner::new();
        let p_primed = vec![it.intern("a'"), it.intern("b")];
        let p_plain = vec![it.intern("a"), it.intern("c")];
        let mut g = UnitGraph::new();
        let (u_primed, u_plain) = if primed_first {
            let u0 = g.add_unit(p_primed.clone());
            let u1 = g.add_unit(p_plain.clone());
            (u0, u1)
        } else {
            let u1 = g.add_unit(p_plain.clone());
            let u0 = g.add_unit(p_primed.clone());
            (u0, u1)
        };
        g.add_import(
            u_primed,
            ImportSpec {
                path: p_plain.clone(),
                target: ImportTarget::Unit { alias: None },
                pin: None,
                span: Span::synthetic(),
            },
        );
        g.add_import(
            u_plain,
            ImportSpec {
                path: p_primed,
                target: ImportTarget::Unit { alias: None },
                pin: None,
                span: Span::synthetic(),
            },
        );
        let reps = canonical_import_cycles(&g, &it);
        assert_eq!(reps.len(), 1);
        reps[0].format_chain(&it)
    };

    assert_eq!(build(true), "a.c -> a'.b -> a.c");
    assert_eq!(build(false), "a.c -> a'.b -> a.c");
}
