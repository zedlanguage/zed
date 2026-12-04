#![forbid(unsafe_code)]
//! Export-hash regression tests verifying distinct domain-separation tags for
//! `{}` (`DisplayExpr::Empty`) vs `x with { a = 1 }` (`Expr::With`) and full
//! alpha-hash coverage across refactored statement, member, and data helpers.

use std::collections::BTreeSet;
use std::error::Error;

use zed_hash::Digest;
use zed_intern::StringInterner;
use zed_resolve::compute_unit_export_address;
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn hash_unit(src: &str) -> Result<Digest, String> {
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    if !parsed.errors.is_empty() {
        return Err(format!("unexpected parse errors: {:?}", parsed.errors));
    }
    Ok(compute_unit_export_address(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
    ))
}

#[test]
fn empty_display_and_record_with_produce_distinct_export_hashes() -> TestRes {
    let h_empty = hash_unit("pub_val() = {};")?;
    let h_with_1 = hash_unit("pub_val(x: { a: int }) = x with { a = 1 };")?;
    let h_with_2 = hash_unit("pub_val(x: { a: int }) = x with { a = 2 };")?;
    let h_set = hash_unit("pub_val() = { 1 };")?;
    let h_map = hash_unit("pub_val() = { 1 -> 2 };")?;
    let h_rec = hash_unit("pub_val(a: int) = { b: 2, a: };")?;

    let all = [h_empty, h_with_1, h_with_2, h_set, h_map, h_rec];
    let unique: BTreeSet<Digest> = all.into_iter().collect();
    assert_eq!(
        unique.len(),
        all.len(),
        "every distinct display/record/with construct must yield a distinct export hash"
    );

    // Alpha-renaming local binder `x` -> `y` inside `Expr::With` preserves exact export hash.
    let h_with_loc_a = hash_unit("pub_val() = { x = { a: 0 }; x with { a = 1 } };")?;
    let h_with_loc_b = hash_unit("pub_val() = { y = { a: 0 }; y with { a = 1 } };")?;
    assert_eq!(h_with_loc_a, h_with_loc_b);
    Ok(())
}

#[test]
fn export_hash_covers_refactored_stmt_member_and_control_helpers() -> TestRes {
    let rich_a = r#"
import pkg.sub as u;
local helper(k: int) -> int = k + 1;
pub_fn(xs: [int], p: { x: int }, flag: bool) {
    local a: int = helper(1);
    b, _ = (a, 2);
    w = loop t {
        initial s = 0;
        while t < 3;
        s' = s + b;
        if flag { break; };
        until s' > 10;
    };
    arr[i in 0..<2] = i + 1 with arr[-1] = 0;
    out = [1, 2];
    out[0] <- 3;
    m1 = u.call(1);
    m2 = xs.len();
    m3 = xs*.push(1);
    f1 = u.val;
    f2 = p.x;
    f3 = p?.x;
    chk = p is { x: int };
    rng = 0..<10;
    lam = (positional z: int = 1) -> if flag { z } else { m1 + m2 + f1 + f2 };
    if flag { return (w, arr, out, m3, f3, chk, rng, lam(2)) with bound(2); };
    (w, arr, out, m3, f3, chk, rng, lam(2))
}
"#;
    let rich_b = rich_a.replace("s + b", "s + b + 1");
    let ha = hash_unit(rich_a)?;
    let hb = hash_unit(&rich_b)?;
    assert_ne!(ha, hb);
    assert_eq!(ha, hash_unit(rich_a)?);
    Ok(())
}
