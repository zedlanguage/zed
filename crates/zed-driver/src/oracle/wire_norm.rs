//! Per-path type-directed canonical wire normalization for 4-way differential
//! oracle parity (`R7-A02` + `R7-O-N1`).
//!
//! Only sub-values sitting at ambiguous type positions (`Any` or unions mixing
//! `Array`/`Tuple` or `Set`/`Map`) normalize container tags; exact sibling
//! positions (such as `#errs(Map(#e, #e))` next to `Any`) retain their wire
//! tags strictly so forged container tags are rejected with `OracleMismatch`.

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_types::{TypeArena, TypeId};

use super::errs_norm::{normalize_any_canon, normalize_errs_set_canonical};
use crate::value_codec_typed::{
    FamilyKind, SeqKind, classify_family_type, classify_seq_type, lookup_atom_payload_ty,
    lookup_record_field_ty, type_contains_any,
};

enum NormFrame {
    Tuple {
        elems: Vec<Option<TypeId>>,
        idx: usize,
        close: u8,
    },
    Uniform {
        elem_ty: Option<TypeId>,
        close: u8,
    },
    Map {
        key_ty: Option<TypeId>,
        val_ty: Option<TypeId>,
    },
    Record {
        rec_ty: Option<TypeId>,
    },
}

struct WireNorm<'a> {
    canon: &'a str,
    bytes: &'a [u8],
    i: usize,
    cur_ty: Option<TypeId>,
    arena: &'a TypeArena,
    errs_id: u32,
    seq_arities: FastHashMap<usize, usize>,
    frames: Vec<NormFrame>,
    out: String,
}

/// Normalizes ONLY sub-values of `canon` whose static position in `ret_ty` is
/// ambiguous (`Any` or mixed `Array|Tuple` / `Set|Map`), leaving all exact
/// sibling subtrees verbatim in a single iterative `O(n)` pass.
#[must_use]
pub(super) fn normalize_canonical_typed(
    canon: &str,
    ret_ty: Option<TypeId>,
    arena: &TypeArena,
    errs_id: u32,
) -> String {
    if type_contains_any(ret_ty, arena) {
        return normalize_ambiguous_slice(canon, errs_id);
    }
    let bytes = canon.as_bytes();
    let mut norm = WireNorm {
        canon,
        bytes,
        i: 0,
        cur_ty: ret_ty,
        arena,
        errs_id,
        seq_arities: compute_seq_arities(bytes),
        frames: Vec::new(),
        out: String::with_capacity(canon.len() + 16),
    };
    while norm.i < norm.bytes.len() {
        if !norm.step_value() && !norm.advance_after_value() {
            break;
        }
    }
    norm.out
}

fn normalize_ambiguous_slice(slice: &str, errs_id: u32) -> String {
    let errs_done = normalize_errs_set_canonical(slice, errs_id);
    normalize_any_canon(&errs_done)
}

impl WireNorm<'_> {
    fn step_value(&mut self) -> bool {
        if type_contains_any(self.cur_ty, self.arena) {
            return self.emit_ambiguous_value();
        }
        let tail = &self.bytes[self.i..];
        if tail.starts_with(b"tuple:(") || tail.starts_with(b"array:[") {
            return self.enter_seq();
        }
        if tail.starts_with(b"set:{") || tail.starts_with(b"map:{") {
            return self.enter_family();
        }
        if tail.starts_with(b"record:{") {
            return self.enter_record();
        }
        if let Some((atom_id, open_end)) = parse_atom_open(self.bytes, self.i) {
            return self.enter_atom(atom_id, open_end);
        }
        let end = scan_value_end(self.bytes, self.i);
        self.out.push_str(&self.canon[self.i..end]);
        self.i = end;
        false
    }

    fn emit_ambiguous_value(&mut self) -> bool {
        let end = scan_value_end(self.bytes, self.i);
        let norm = normalize_ambiguous_slice(&self.canon[self.i..end], self.errs_id);
        self.out.push_str(&norm);
        self.i = end;
        false
    }

    fn enter_seq(&mut self) -> bool {
        let is_arr = self.bytes[self.i..].starts_with(b"array:[");
        let close = if is_arr { b']' } else { b')' };
        let exact_len = self.seq_arities.get(&(self.i + 6)).copied();
        match classify_seq_type(self.cur_ty, exact_len, self.arena) {
            SeqKind::Ambiguous => self.emit_ambiguous_value(),
            SeqKind::Array(elem_ty) => {
                self.out.push_str(&self.canon[self.i..self.i + 7]);
                self.i += 7;
                if self.bytes.get(self.i) == Some(&close) {
                    self.out.push(close as char);
                    self.i += 1;
                    return false;
                }
                self.frames.push(NormFrame::Uniform { elem_ty, close });
                self.cur_ty = elem_ty;
                true
            }
            SeqKind::Tuple(elems) => {
                self.out.push_str(&self.canon[self.i..self.i + 7]);
                self.i += 7;
                if self.bytes.get(self.i) == Some(&close) {
                    self.out.push(close as char);
                    self.i += 1;
                    return false;
                }
                self.cur_ty = elems.first().copied().flatten();
                self.frames.push(NormFrame::Tuple {
                    elems,
                    idx: 0,
                    close,
                });
                true
            }
        }
    }

    fn enter_family(&mut self) -> bool {
        let is_set = self.bytes[self.i..].starts_with(b"set:{");
        match classify_family_type(self.cur_ty, self.arena) {
            FamilyKind::Ambiguous => self.emit_ambiguous_value(),
            FamilyKind::Set(elem_ty) => {
                self.out.push_str(&self.canon[self.i..self.i + 5]);
                self.i += 5;
                if self.bytes.get(self.i) == Some(&b'}') {
                    self.out.push('}');
                    self.i += 1;
                    return false;
                }
                self.push_family_frame(is_set, elem_ty, elem_ty);
                true
            }
            FamilyKind::Map(key_ty, val_ty) => {
                self.out.push_str(&self.canon[self.i..self.i + 5]);
                self.i += 5;
                if self.bytes.get(self.i) == Some(&b'}') {
                    self.out.push('}');
                    self.i += 1;
                    return false;
                }
                self.push_family_frame(is_set, key_ty, val_ty);
                true
            }
        }
    }

    fn push_family_frame(&mut self, is_set: bool, key_ty: Option<TypeId>, val_ty: Option<TypeId>) {
        if is_set {
            self.frames.push(NormFrame::Uniform {
                elem_ty: key_ty,
                close: b'}',
            });
        } else {
            self.frames.push(NormFrame::Map { key_ty, val_ty });
        }
        self.cur_ty = key_ty;
    }

    fn enter_record(&mut self) -> bool {
        self.out.push_str("record:{");
        self.i += 8;
        if self.bytes.get(self.i) == Some(&b'}') {
            self.out.push('}');
            self.i += 1;
            return false;
        }
        let rec_ty = self.cur_ty;
        self.frames.push(NormFrame::Record { rec_ty });
        self.cur_ty = self.consume_record_field_key(rec_ty);
        true
    }

    fn enter_atom(&mut self, atom_id: u32, open_end: usize) -> bool {
        self.out.push_str(&self.canon[self.i..open_end]);
        self.i = open_end;
        if self.bytes.get(self.i) == Some(&b')') {
            self.out.push(')');
            self.i += 1;
            return false;
        }
        let pty = self
            .cur_ty
            .and_then(|t| lookup_atom_payload_ty(self.arena, t, SymId(atom_id)));
        let arity = self.seq_arities.get(&(open_end - 1)).copied().unwrap_or(1);
        if arity >= 2 {
            if let SeqKind::Tuple(elems) = classify_seq_type(pty, Some(arity), self.arena) {
                self.cur_ty = elems.first().copied().flatten();
                self.frames.push(NormFrame::Tuple {
                    elems,
                    idx: 0,
                    close: b')',
                });
                return true;
            }
            self.frames.push(NormFrame::Uniform {
                elem_ty: None,
                close: b')',
            });
            self.cur_ty = None;
            return true;
        }
        self.frames.push(NormFrame::Uniform {
            elem_ty: pty,
            close: b')',
        });
        self.cur_ty = pty;
        true
    }

    fn advance_after_value(&mut self) -> bool {
        while let Some(top) = self.frames.pop() {
            let next = self.bytes.get(self.i).copied();
            if let Some(cont) = self.step_frame_delimiter(top, next) {
                return cont;
            }
        }
        if self.i < self.bytes.len() {
            self.out.push_str(&self.canon[self.i..]);
            self.i = self.bytes.len();
        }
        false
    }

    fn step_frame_delimiter(&mut self, frame: NormFrame, next: Option<u8>) -> Option<bool> {
        match frame {
            NormFrame::Tuple { elems, idx, close } => {
                self.step_tuple_delim(elems, idx, close, next)
            }
            NormFrame::Uniform { elem_ty, close } => match next {
                Some(b',') => {
                    self.out.push(',');
                    self.i += 1;
                    self.cur_ty = elem_ty;
                    self.frames.push(NormFrame::Uniform { elem_ty, close });
                    Some(true)
                }
                Some(b) if b == close => {
                    self.out.push(close as char);
                    self.i += 1;
                    None
                }
                _ => Some(self.flush_tail()),
            },
            NormFrame::Map { key_ty, val_ty } => self.step_map_delim(key_ty, val_ty, next),
            NormFrame::Record { rec_ty } => match next {
                Some(b',') => {
                    self.out.push(',');
                    self.i += 1;
                    self.cur_ty = self.consume_record_field_key(rec_ty);
                    self.frames.push(NormFrame::Record { rec_ty });
                    Some(true)
                }
                Some(b'}') => {
                    self.out.push('}');
                    self.i += 1;
                    None
                }
                _ => Some(self.flush_tail()),
            },
        }
    }

    fn step_tuple_delim(
        &mut self,
        elems: Vec<Option<TypeId>>,
        idx: usize,
        close: u8,
        next: Option<u8>,
    ) -> Option<bool> {
        match next {
            Some(b',') => {
                self.out.push(',');
                self.i += 1;
                let next_idx = idx + 1;
                self.cur_ty = elems.get(next_idx).copied().flatten();
                self.frames.push(NormFrame::Tuple {
                    elems,
                    idx: next_idx,
                    close,
                });
                Some(true)
            }
            Some(b) if b == close => {
                self.out.push(close as char);
                self.i += 1;
                None
            }
            _ => Some(self.flush_tail()),
        }
    }

    fn step_map_delim(
        &mut self,
        key_ty: Option<TypeId>,
        val_ty: Option<TypeId>,
        next: Option<u8>,
    ) -> Option<bool> {
        if next == Some(b'=') && self.bytes.get(self.i + 1) == Some(&b'>') {
            self.out.push_str("=>");
            self.i += 2;
            self.cur_ty = val_ty;
            self.frames.push(NormFrame::Map { key_ty, val_ty });
            Some(true)
        } else if next == Some(b',') {
            self.out.push(',');
            self.i += 1;
            self.cur_ty = key_ty;
            self.frames.push(NormFrame::Map { key_ty, val_ty });
            Some(true)
        } else if next == Some(b'}') {
            self.out.push('}');
            self.i += 1;
            None
        } else {
            Some(self.flush_tail())
        }
    }

    fn flush_tail(&mut self) -> bool {
        self.out.push_str(&self.canon[self.i..]);
        self.i = self.canon.len();
        false
    }

    fn consume_record_field_key(&mut self, rec_ty: Option<TypeId>) -> Option<TypeId> {
        let start = self.i;
        while self.i < self.bytes.len() && self.bytes[self.i].is_ascii_digit() {
            self.i += 1;
        }
        let sym_id = self.canon[start..self.i].parse::<u32>().ok();
        if self.bytes.get(self.i) == Some(&b'=') {
            self.i += 1;
        }
        self.out.push_str(&self.canon[start..self.i]);
        rec_ty.and_then(|t| lookup_record_field_ty(self.arena, t, SymId(sym_id?)))
    }
}

enum ScanFrame {
    Seq {
        open_pos: usize,
        commas: usize,
        non_empty: bool,
    },
    Other,
}

fn mark_non_empty(stack: &mut [ScanFrame]) {
    if let Some(ScanFrame::Seq { non_empty, .. }) = stack.last_mut() {
        *non_empty = true;
    }
}

fn compute_seq_arities(bytes: &[u8]) -> FastHashMap<usize, usize> {
    let mut arities = FastHashMap::default();
    let mut stack = Vec::new();
    let (mut in_str, mut esc) = (false, false);
    for (idx, &b) in bytes.iter().enumerate() {
        if in_str {
            in_str = esc || b != b'"';
            esc = !esc && b == b'\\';
            continue;
        }
        match b {
            b'"' => {
                mark_non_empty(&mut stack);
                in_str = true;
            }
            b'(' | b'[' => {
                mark_non_empty(&mut stack);
                stack.push(ScanFrame::Seq {
                    open_pos: idx,
                    commas: 0,
                    non_empty: false,
                });
            }
            b'{' => {
                mark_non_empty(&mut stack);
                stack.push(ScanFrame::Other);
            }
            b',' => {
                if let Some(ScanFrame::Seq {
                    commas, non_empty, ..
                }) = stack.last_mut()
                {
                    *commas += 1;
                    *non_empty = true;
                }
            }
            b')' | b']' | b'}' => {
                if let Some(ScanFrame::Seq {
                    open_pos,
                    commas,
                    non_empty,
                }) = stack.pop()
                {
                    arities.insert(open_pos, if non_empty { commas + 1 } else { 0 });
                }
            }
            _ => mark_non_empty(&mut stack),
        }
    }
    arities
}

fn parse_atom_open(bytes: &[u8], start: usize) -> Option<(u32, usize)> {
    if !bytes[start..].starts_with(b"atom:") {
        return None;
    }
    let mut i = start + 5;
    let dstart = i;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    if i == dstart || bytes.get(i) != Some(&b'(') {
        return None;
    }
    let id = std::str::from_utf8(&bytes[dstart..i]).ok()?.parse().ok()?;
    Some((id, i + 1))
}

fn scan_value_end(bytes: &[u8], start: usize) -> usize {
    let (mut i, mut depth, mut in_str, mut esc) = (start, 0usize, false, false);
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
        } else if matches!(b, b'(' | b'[' | b'{') {
            depth += 1;
        } else if matches!(b, b')' | b']' | b'}') {
            if depth == 0 {
                return i;
            }
            depth -= 1;
        } else if depth == 0 && (b == b',' || (b == b'=' && bytes.get(i + 1) == Some(&b'>'))) {
            return i;
        }
        i += 1;
    }
    bytes.len()
}
