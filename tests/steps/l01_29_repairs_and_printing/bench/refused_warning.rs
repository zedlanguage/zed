//! `zedc test` on `n` refused questions, at `n` and `8n` (`refused_warning.rs`).

use zed_tests::scaling;

use crate::refused_warning::{
    many_placed_refusals, many_refusals, placed_refusals, refusals, unit,
};

/// A function with `n` bound values and `n` reads in the scope of a refused test, whose two
/// questions are placed at the test (DESIGN.md 5944; until FAIL-main-refused-warning-placement
/// the lazy-only placement put one at each value and read): checking it is within n log n.
#[test]
fn many_placed_refusals_scale() {
    let n = 800;
    let files = scaling::inputs(n, |m| {
        unit("scale", &format!("placed{m}.zed"), &many_placed_refusals(m))
    });
    scaling::check(
        "zedc test on n values and n reads under a refused test",
        n,
        |m| placed_refusals(&files[&m], m),
    );
}

/// A unit of `n` refused questions, one in each function: checking, placing and printing
/// together are within n log n. The files are written before the timing.
#[test]
fn many_refusals_scale() {
    let n = 800;
    let files = scaling::inputs(n, |m| unit("scale", &format!("{m}.zed"), &many_refusals(m)));
    scaling::check("zedc test on a unit of n refused questions", n, |m| {
        refusals(&files[&m], m);
    });
}
