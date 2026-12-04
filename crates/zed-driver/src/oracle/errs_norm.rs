//! Canonical `#errs` set-payload normalization for 4-way differential oracle
//! comparisons (`R5-01b`).
//!
//! When an entry point's return type does not uniquely fix `Set` vs `Map`
//! wire tags (e.g. `Any` or `#errs(Any)`), `zed-kernel`'s untyped family
//! serializer formats `#errs` atom sets as `atom:<id>(map:{atom:X=>atom:X,...})`
//! while JIT and AOT print `atom:<id>(set:{atom:X,...})`. Normalizing non-empty
//! identity atom maps inside `#errs(...)` to `set:{...}` in a single `O(n)`
//! explicit-stack pass lets the oracle compare kernel and JIT `#errs` payloads
//! strictly while leaving genuine non-identity map payloads untouched.

struct ErrsFrame {
    map_pos: usize,
    body_start: usize,
    depth: usize,
    entry_start: usize,
    arrow_pos: Option<usize>,
    valid: bool,
    lhs_ranges: Vec<(usize, usize)>,
}

/// Rewrites non-empty identity atom-map `#errs` payloads from `map:{k=>k,...}`
/// to `set:{k,...}` bottom-up (innermost first) in a single `O(n)` pass,
/// using a quote-aware token-boundary scan so string literals containing
/// `"atom:<id>(map:{...})"` are never rewritten and multi-byte UTF-8 is preserved.
#[must_use]
pub fn normalize_errs_set_canonical(canon: &str, errs_id: u32) -> String {
    let needle = format!("atom:{errs_id}(map:{{");
    let set_prefix = format!("atom:{errs_id}(set:{{");
    let bytes = canon.as_bytes();
    let nbytes = needle.as_bytes();
    let mut out = String::with_capacity(canon.len());
    let mut stack: Vec<ErrsFrame> = Vec::new();
    let (mut in_str, mut esc, mut i) = (false, false, 0usize);

    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b < 0x80 {
                out.push(b as char);
                in_str = esc || b != b'"';
                esc = !esc && b == b'\\';
                i += 1;
            } else {
                esc = false;
                i += push_utf8_char(canon, i, &mut out);
            }
            continue;
        }
        if b == b'"' {
            out.push('"');
            in_str = true;
            i += 1;
            continue;
        }
        let at_boundary = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
        if at_boundary && bytes[i..].starts_with(nbytes) {
            let map_pos = out.len();
            out.push_str(&needle);
            let body_start = out.len();
            stack.push(ErrsFrame {
                map_pos,
                body_start,
                depth: 0,
                entry_start: body_start,
                arrow_pos: None,
                valid: true,
                lhs_ranges: Vec::new(),
            });
            i += nbytes.len();
            continue;
        }
        if !stack.is_empty() {
            step_errs_frame_byte(canon, bytes, &mut i, &mut out, &mut stack, &set_prefix);
        } else {
            i += push_utf8_char(canon, i, &mut out);
        }
    }
    out
}

fn step_errs_frame_byte(
    canon: &str,
    bytes: &[u8],
    i: &mut usize,
    out: &mut String,
    stack: &mut Vec<ErrsFrame>,
    set_prefix: &str,
) {
    let b = bytes[*i];
    let Some(top) = stack.last_mut() else {
        return;
    };
    if matches!(b, b'(' | b'[' | b'{') {
        top.depth += 1;
        out.push(b as char);
        *i += 1;
    } else if top.depth > 0 && matches!(b, b')' | b']' | b'}') {
        top.depth -= 1;
        out.push(b as char);
        *i += 1;
    } else if top.depth == 0 && b == b'=' && bytes.get(*i + 1) == Some(&b'>') {
        record_arrow(top, out);
        out.push_str("=>");
        *i += 2;
    } else if top.depth == 0 && b == b',' {
        record_entry(top, out);
        out.push(',');
        top.entry_start = out.len();
        *i += 1;
    } else if top.depth == 0 && b == b'}' {
        if let Some(mut frame) = stack.pop() {
            finish_errs_frame(&mut frame, out, bytes, i, set_prefix, stack.last_mut());
        }
    } else if top.depth == 0 && matches!(b, b')' | b']') {
        top.valid = false;
        out.push(b as char);
        *i += 1;
    } else {
        *i += push_utf8_char(canon, *i, out);
    }
}

pub(super) fn push_utf8_char(s: &str, i: usize, out: &mut String) -> usize {
    if let Some(ch) = s[i..].chars().next() {
        out.push(ch);
        ch.len_utf8()
    } else {
        1
    }
}

#[derive(Clone, Copy)]
enum AnyFrame {
    Plain,
    Arr,
    Set(usize),
}

/// Normalizes container wire tags inside an ambiguous (`Any` / untyped) canonical
/// value (`array:[...]` -> `tuple:(...)`, `set:{k,...}` -> `map:{k=>k,...}`)
/// while preserving multi-byte UTF-8 characters losslessly.
#[must_use]
pub fn normalize_any_canon(s: &str) -> String {
    let bytes = s.as_bytes();
    let (mut out, mut stack) = (String::with_capacity(s.len() + 16), Vec::new());
    let (mut i, mut in_str, mut esc) = (0usize, false, false);
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b < 0x80 {
                out.push(b as char);
                in_str = esc || b != b'"';
                esc = !esc && b == b'\\';
                i += 1;
            } else {
                esc = false;
                i += push_utf8_char(s, i, &mut out);
            }
            continue;
        }
        let mut step = 1usize;
        if b == b'"' {
            out.push('"');
            in_str = true;
        } else if bytes[i..].starts_with(b"array:[") {
            out.push_str("tuple:(");
            stack.push(AnyFrame::Arr);
            step = 7;
        } else if bytes[i..].starts_with(b"set:{}") {
            out.push_str("map:{}");
            step = 6;
        } else if bytes[i..].starts_with(b"set:{") {
            out.push_str("map:{");
            stack.push(AnyFrame::Set(out.len()));
            step = 5;
        } else if matches!(b, b'(' | b'[' | b'{') {
            out.push(b as char);
            stack.push(AnyFrame::Plain);
        } else if let (b',', Some(AnyFrame::Set(st))) = (b, stack.last_mut()) {
            let item = out[*st..].to_owned();
            out.push_str("=>");
            out.push_str(&item);
            out.push(',');
            *st = out.len();
        } else if matches!(b, b')' | b']' | b'}') {
            match stack.pop() {
                Some(AnyFrame::Arr) => out.push(')'),
                Some(AnyFrame::Set(st)) => {
                    let item = out[st..].to_owned();
                    out.push_str("=>");
                    out.push_str(&item);
                    out.push('}');
                }
                _ => out.push(b as char),
            }
        } else {
            step = push_utf8_char(s, i, &mut out);
        }
        i += step;
    }
    out
}

fn record_arrow(frame: &mut ErrsFrame, out: &str) {
    if !frame.valid {
        return;
    }
    if frame.arrow_pos.is_some() || !out[frame.entry_start..].starts_with("atom:") {
        frame.valid = false;
        return;
    }
    frame.arrow_pos = Some(out.len());
}

fn record_entry(frame: &mut ErrsFrame, out: &str) {
    if !frame.valid {
        return;
    }
    let Some(eq) = frame.arrow_pos.take() else {
        frame.valid = false;
        return;
    };
    let lhs = &out[frame.entry_start..eq];
    let rhs = &out[eq + 2..];
    if lhs == rhs {
        frame.lhs_ranges.push((frame.entry_start, eq));
    } else {
        frame.valid = false;
    }
}

fn finish_errs_frame(
    frame: &mut ErrsFrame,
    out: &mut String,
    bytes: &[u8],
    i: &mut usize,
    set_prefix: &str,
    parent: Option<&mut ErrsFrame>,
) {
    if frame.valid {
        if out.len() == frame.body_start {
            frame.valid = false;
        } else {
            record_entry(frame, out);
        }
    }
    let has_close_paren = bytes.get(*i + 1) == Some(&b')');
    if frame.valid && has_close_paren {
        let kept_cap: usize =
            frame.lhs_ranges.iter().map(|(s, e)| e - s).sum::<usize>() + frame.lhs_ranges.len();
        let mut kept = String::with_capacity(kept_cap);
        for (idx, &(s, e)) in frame.lhs_ranges.iter().enumerate() {
            if idx > 0 {
                kept.push(',');
            }
            kept.push_str(&out[s..e]);
        }
        out.truncate(frame.map_pos);
        out.push_str(set_prefix);
        out.push_str(&kept);
        out.push_str("})");
        *i += 2;
    } else if has_close_paren {
        out.push_str("})");
        *i += 2;
    } else {
        out.push('}');
        if let Some(p) = parent {
            p.depth += 1;
        }
        *i += 1;
    }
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
            normalize_errs_set_canonical("atom:9(map:{atom:1=>atom:9(map:{atom:2=>atom:2})})", 9),
            "atom:9(map:{atom:1=>atom:9(set:{atom:2})})"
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
        assert_eq!(
            normalize_errs_set_canonical("atom:9(map:{atom:1=>atom:1=>atom:1})", 9),
            "atom:9(map:{atom:1=>atom:1=>atom:1})"
        );
        assert_eq!(
            normalize_errs_set_canonical("atom:9(map:{atom:1,atom:2=>atom:2})", 9),
            "atom:9(map:{atom:1,atom:2=>atom:2})"
        );
        assert_eq!(
            normalize_errs_set_canonical("atom:9(map:{atom:1=>atom:1}", 9),
            "atom:9(map:{atom:1=>atom:1}"
        );
        assert_eq!(
            normalize_errs_set_canonical("atom:9(map:{atom:1=>atom:9(map:{atom:2=>atom:2}})", 9),
            "atom:9(map:{atom:1=>atom:9(map:{atom:2=>atom:2}})"
        );
        assert_eq!(
            normalize_errs_set_canonical("atom:9(map:{atom:1])})", 9),
            "atom:9(map:{atom:1])})"
        );
        assert_eq!(
            normalize_errs_set_canonical("atom:9(map:{atom:1=>atom:1", 9),
            "atom:9(map:{atom:1=>atom:1"
        );
    }

    #[test]
    fn preserves_string_literals_escaped_quotes_utf8_and_non_boundary_tokens() {
        let plain_str = "str:\"atom:8(map:{atom:1=>atom:1})\"";
        assert_eq!(normalize_errs_set_canonical(plain_str, 8), plain_str);

        let escaped_q = "str:\"prefix \\\"atom:8(map:{atom:1=>atom:1})\\\" suffix\"";
        assert_eq!(normalize_errs_set_canonical(escaped_q, 8), escaped_q);

        let utf8_str = "atom:8(map:{atom:1(str:\"café日本語\")=>atom:1(str:\"café日本語\")})";
        assert_eq!(
            normalize_errs_set_canonical(utf8_str, 8),
            "atom:8(set:{atom:1(str:\"café日本語\")})"
        );

        let escaped_bs = "tuple:(str:\"tail\\\\\",atom:8(map:{atom:1=>atom:1}))";
        assert_eq!(
            normalize_errs_set_canonical(escaped_bs, 8),
            "tuple:(str:\"tail\\\\\",atom:8(set:{atom:1}))"
        );

        let mixed = "tuple:(str:\"atom:8(map:{atom:1=>atom:1})\",atom:8(map:{atom:2=>atom:2}))";
        assert_eq!(
            normalize_errs_set_canonical(mixed, 8),
            "tuple:(str:\"atom:8(map:{atom:1=>atom:1})\",atom:8(set:{atom:2}))"
        );

        let non_bound = "my_atom:8(map:{atom:1=>atom:1})";
        assert_eq!(normalize_errs_set_canonical(non_bound, 8), non_bound);
    }
}
