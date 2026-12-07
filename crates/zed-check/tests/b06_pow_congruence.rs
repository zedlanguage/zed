//! End-to-end `zed-check` regressions for `IntDomain::pow` congruence
//! preservation (`ops.rs`) and `FastHashSet`-deduplicated numeric descent
//! constraint tightening (`descent/numeric.rs`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::check_module_source;
use zed_domains::{Congruence, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::FileId;
use zed_types::TypeNode;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn pow_with_singleton_u32_exponent_preserves_congruence_and_interval() -> TestRes {
    let src = "\
pow_cong(k: int[0..=2]) = (4 * k + 1) ^ 2;
pow_range(k: int[0..=2], e: int[0..=3]) = (4 * k + 1) ^ e;
";
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty(), "parse errors: {:?}", p.errors);
    assert!(r.errors.is_empty(), "resolve errors: {:?}", r.errors);
    assert!(!t.has_errors(), "type errors: {:?}", t.diags.as_slice());

    let mut found_cong_pow = false;
    let mut found_range_pow = false;
    for (_, &ty) in t.expr_types.iter() {
        if let Some(TypeNode::Int(dom)) = t.arena.get(ty) {
            if dom.interval() == &Interval::from_i64(1, 81)
                && dom.congruence() == &Congruence::new(Int::from(4), Int::one())
            {
                found_cong_pow = true;
            }
            if dom.interval() == &Interval::from_i64(1, 729) {
                found_range_pow = true;
            }
        }
    }
    assert!(
        found_cong_pow,
        "expected `(4 * k + 1) ^ 2` to synthesize interval [1, 81] and congruence 1 (mod 4)"
    );
    assert!(
        found_range_pow,
        "expected `(4 * k + 1) ^ e` fallback to synthesize interval [1, 729]"
    );
    Ok(())
}

#[test]
fn numeric_descent_ne_and_div_dedup_proves_termination() -> TestRes {
    let src = "\
halve(n: int[0..=100]) -> int =
    if n != 0 {
        local h = n div 2;
        1 + halve(h)
    } else {
        0
    };
";
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty(), "parse errors: {:?}", p.errors);
    assert!(r.errors.is_empty(), "resolve errors: {:?}", r.errors);
    assert!(
        !t.has_errors(),
        "expected `halve` descent proof with ne/div tightening to succeed, got: {:?}",
        t.diags.as_slice()
    );
    Ok(())
}
