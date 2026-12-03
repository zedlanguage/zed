//! Canonical `#errs` set-payload normalization for 4-way differential oracle
//! comparisons (`R5-01b`).
//!
//! When an entry point's return type does not uniquely fix `Set` vs `Map`
//! wire tags (e.g. `Any` or `#errs(Any)`), `zed-kernel`'s untyped family
//! serializer formats `#errs` atom sets as `atom:<id>(map:{atom:X=>atom:X,...})`
//! while JIT and AOT print `atom:<id>(set:{atom:X,...})`. Normalizing non-empty
//! identity atom maps inside `#errs(...)` to `set:{...}` lets the oracle compare
//! kernel and JIT `#errs` payloads strictly while leaving genuine non-identity
//! map payloads (`#errs({ #e1 -> 99 })`) untouched.

/// Rewrites non-empty identity atom-map `#errs` payloads from `map:{k=>k,...}`
/// to `set:{k,...}` bottom-up (innermost first) for canonical parity comparison.
#[must_use]
pub(super) fn normalize_errs_set_canonical(canon: &str, errs_id: u32) -> String {
    let needle = format!("atom:{errs_id}(map:{{");
    let mut cur = canon.to_owned();
    let mut limit = cur.len();
    while let Some(pos) = cur[..limit].rfind(&needle) {
        limit = pos;
        if let Some((end, keys)) = parse_errs_identity_map(&cur, pos + needle.len()) {
            cur.replace_range(pos..=end, &format!("atom:{errs_id}(set:{{{keys}}})"));
        }
    }
    cur
}

fn parse_errs_identity_map(s: &str, start: usize) -> Option<(usize, String)> {
    let (bytes, mut out, mut seg, mut arrow) = (s.as_bytes(), String::new(), start, None);
    let (mut depth, mut in_str, mut esc, mut i) = (0usize, false, false, start);
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            in_str = esc || b != b'"';
            esc = !esc && b == b'\\';
        } else if b == b'"' {
            in_str = true;
        } else if matches!(b, b'(' | b'[' | b'{') {
            depth += 1;
        } else if depth > 0 && matches!(b, b')' | b']' | b'}') {
            depth -= 1;
        } else if depth == 0 && b == b'=' && bytes.get(i + 1) == Some(&b'>') {
            arrow = Some(i);
            i += 2;
            continue;
        } else if depth == 0 && matches!(b, b',' | b'}') {
            if b == b'}' && i == start {
                return None;
            }
            let eq = arrow.take()?;
            let (lhs, rhs) = (&s[seg..eq], &s[eq + 2..i]);
            if lhs != rhs || !lhs.starts_with("atom:") {
                return None;
            }
            if !out.is_empty() {
                out.push(',');
            }
            out.push_str(lhs);
            if b == b'}' {
                return (bytes.get(i + 1) == Some(&b')')).then_some((i + 1, out));
            }
            seg = i + 1;
        }
        i += 1;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalizes_nested_identity_atom_maps_and_preserves_non_set_payloads() {
        assert_eq!(
            normalize_errs_set_canonical(
                "atom:9(map:{atom:1=>atom:1,atom:2(\"a\\\"}\")=>atom:2(\"a\\\"}\")})",
                9
            ),
            "atom:9(set:{atom:1,atom:2(\"a\\\"}\")})"
        );
        assert_eq!(
            normalize_errs_set_canonical(
                "atom:9(map:{atom:9(map:{atom:3=>atom:3})=>atom:9(map:{atom:3=>atom:3})})",
                9
            ),
            "atom:9(set:{atom:9(set:{atom:3})})"
        );
        assert_eq!(
            normalize_errs_set_canonical("atom:9(map:{atom:1=>int:99})", 9),
            "atom:9(map:{atom:1=>int:99})"
        );
        assert_eq!(
            normalize_errs_set_canonical("atom:9(map:{int:99=>int:99})", 9),
            "atom:9(map:{int:99=>int:99})"
        );
        assert_eq!(
            normalize_errs_set_canonical("atom:9(map:{})", 9),
            "atom:9(map:{})"
        );
        assert!(parse_errs_identity_map("unterminated", 0).is_none());
    }
}
