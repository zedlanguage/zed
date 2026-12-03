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
/// to `set:{k,...}` bottom-up (innermost first) for canonical parity comparison,
/// using a quote-aware token-boundary scan so string literals containing
/// `"atom:<id>(map:{...})"` are never rewritten.
#[must_use]
pub(super) fn normalize_errs_set_canonical(canon: &str, errs_id: u32) -> String {
    let needle = format!("atom:{errs_id}(map:{{");
    let starts = collect_errs_map_starts(canon, &needle);
    if starts.is_empty() {
        return canon.to_owned();
    }
    let mut cur = canon.to_owned();
    for pos in starts.into_iter().rev() {
        if let Some((end, keys)) = parse_errs_identity_map(&cur, pos + needle.len()) {
            cur.replace_range(pos..=end, &format!("atom:{errs_id}(set:{{{keys}}})"));
        }
    }
    cur
}

fn collect_errs_map_starts(canon: &str, needle: &str) -> Vec<usize> {
    let bytes = canon.as_bytes();
    let nbytes = needle.as_bytes();
    let mut starts = Vec::new();
    let (mut in_str, mut esc, mut i) = (false, false, 0usize);
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            in_str = esc || b != b'"';
            esc = !esc && b == b'\\';
            i += 1;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        let at_boundary = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
        if at_boundary && bytes[i..].starts_with(nbytes) {
            starts.push(i);
            i += nbytes.len();
            continue;
        }
        i += 1;
    }
    starts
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

    #[test]
    fn preserves_string_literals_escaped_quotes_and_non_boundary_tokens() {
        // Ordinary string literal containing exact canonical `#errs` map syntax stays untouched.
        let plain_str = "str:\"atom:8(map:{atom:1=>atom:1})\"";
        assert_eq!(normalize_errs_set_canonical(plain_str, 8), plain_str);

        // Escaped quotes inside string literals must not terminate string mode early.
        let escaped_q = "str:\"prefix \\\"atom:8(map:{atom:1=>atom:1})\\\" suffix\"";
        assert_eq!(normalize_errs_set_canonical(escaped_q, 8), escaped_q);

        // Escaped backslash immediately before closing quote DOES end the string literal,
        // so a real `#errs` payload following it in a tuple is normalized.
        let escaped_bs = "tuple:(str:\"tail\\\\\",atom:8(map:{atom:1=>atom:1}))";
        assert_eq!(
            normalize_errs_set_canonical(escaped_bs, 8),
            "tuple:(str:\"tail\\\\\",atom:8(set:{atom:1}))"
        );

        // Mixed tuple: string element untouched, real `#errs` element normalized.
        let mixed = "tuple:(str:\"atom:8(map:{atom:1=>atom:1})\",atom:8(map:{atom:2=>atom:2}))";
        assert_eq!(
            normalize_errs_set_canonical(mixed, 8),
            "tuple:(str:\"atom:8(map:{atom:1=>atom:1})\",atom:8(set:{atom:2}))"
        );

        // Identifier-adjacent non-boundary substring stays untouched.
        let non_bound = "my_atom:8(map:{atom:1=>atom:1})";
        assert_eq!(normalize_errs_set_canonical(non_bound, 8), non_bound);
    }
}
