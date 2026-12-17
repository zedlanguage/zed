//! Order-sensitive subsequence (`O(n + m)` KMP), splitting, windowing, chunking,
//! and pair helpers for [`crate::term::Prim::CollPartWin`] (`design/03-03 §3.4.1`, Wave Q3).

use std::cmp::Ordering;

use zed_num::Int;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession};
use crate::term::Prim;
use crate::value::Value;

/// Builds the Knuth-Morris-Pratt longest-proper-prefix-suffix (LPS) table in `O(m)` time.
pub(crate) fn kmp_lps<T, F>(pat: &[T], eq: F) -> Vec<usize>
where
    F: Fn(&T, &T) -> bool,
{
    let m = pat.len();
    let mut lps = vec![0usize; m];
    let mut len = 0usize;
    let mut i = 1usize;
    while i < m {
        if eq(&pat[i], &pat[len]) {
            len += 1;
            lps[i] = len;
            i += 1;
        } else if len != 0 {
            len = lps[len - 1];
        } else {
            lps[i] = 0;
            i += 1;
        }
    }
    lps
}

/// Finds the first occurrence of `pat` in `hay[start..]` in guaranteed `O(n + m)` time
/// using KMP (zero quadratic worst-case even on `aaaa...ab` inputs).
pub(crate) fn kmp_find_from<T, F>(
    hay: &[T],
    pat: &[T],
    lps: &[usize],
    start: usize,
    eq: F,
) -> Option<usize>
where
    F: Fn(&T, &T) -> bool,
{
    let n = hay.len();
    let m = pat.len();
    if m == 0 {
        return (start <= n).then_some(start);
    }
    if start >= n || m > n - start {
        return None;
    }
    let mut i = start;
    let mut j = 0usize;
    while i < n {
        if eq(&hay[i], &pat[j]) {
            i += 1;
            j += 1;
            if j == m {
                return Some(i - m);
            }
        } else if j != 0 {
            j = lps[j - 1];
        } else {
            i += 1;
        }
    }
    None
}

impl EvalSession<'_, '_> {
    pub(crate) fn extract_bytes_vec(&self, val: &Value) -> Option<Vec<u8>> {
        match val {
            Value::Bytes(bs) => Some(bs.clone()),
            Value::Lazy(fid) => self
                .families
                .pbytes_root(*fid)
                .map(|r| self.families.pbytes.to_vec(r)),
            _ => None,
        }
    }

    pub(crate) fn eval_cpw_subseq(
        &mut self,
        mode: i64,
        recv: Value,
        arg: Value,
    ) -> Result<EvalOutcome, EvalBreak> {
        use crate::coll_part_win_prims::{
            CONTAINS_SUBSEQ, ENDS_WITH, INDEX_OF_SUBSEQ, STARTS_WITH,
        };
        let prim = Prim::CollPartWin;
        if let (Value::Str(h), Value::Str(p)) = (&recv, &arg) {
            return Ok(EvalOutcome::Value(self.eval_str_subseq(mode, h, p)));
        }
        if let (Some(h), Some(p)) = (self.extract_bytes_vec(&recv), self.extract_bytes_vec(&arg)) {
            return Ok(EvalOutcome::Value(self.eval_bytes_subseq(mode, &h, &p)));
        }
        let h_kv = self.extract_ordered_kv(prim, "subseq", recv)?;
        let p_kv = self.extract_ordered_kv(prim, "subseq", arg)?;
        let h: Vec<Value> = h_kv.into_iter().map(|(_, v)| v).collect();
        let p: Vec<Value> = p_kv.into_iter().map(|(_, v)| v).collect();
        let eq = |a: &Value, b: &Value| self.cmp_keys(a, b) == Ordering::Equal;
        let out = match mode {
            STARTS_WITH => {
                Value::Bool(h.len() >= p.len() && p.iter().enumerate().all(|(i, x)| eq(&h[i], x)))
            }
            ENDS_WITH => Value::Bool(
                h.len() >= p.len()
                    && p.iter()
                        .enumerate()
                        .all(|(i, x)| eq(&h[h.len() - p.len() + i], x)),
            ),
            CONTAINS_SUBSEQ => {
                let lps = kmp_lps(&p, eq);
                Value::Bool(kmp_find_from(&h, &p, &lps, 0, eq).is_some())
            }
            INDEX_OF_SUBSEQ => {
                let lps = kmp_lps(&p, eq);
                match kmp_find_from(&h, &p, &lps, 0, eq) {
                    Some(idx) => Value::Int(Int::from(i64::try_from(idx).unwrap_or(i64::MAX))),
                    None => Value::atom(self.atoms.none),
                }
            }
            _ => return Err(KernelError::TypeMismatch { prim }.into()),
        };
        Ok(EvalOutcome::Value(out))
    }

    fn eval_bytes_subseq(&self, mode: i64, h: &[u8], p: &[u8]) -> Value {
        use crate::coll_part_win_prims::{
            CONTAINS_SUBSEQ, ENDS_WITH, INDEX_OF_SUBSEQ, STARTS_WITH,
        };
        match mode {
            STARTS_WITH => Value::Bool(h.starts_with(p)),
            ENDS_WITH => Value::Bool(h.ends_with(p)),
            CONTAINS_SUBSEQ => {
                let lps = kmp_lps(p, |a, b| a == b);
                Value::Bool(kmp_find_from(h, p, &lps, 0, |a, b| a == b).is_some())
            }
            INDEX_OF_SUBSEQ => {
                let lps = kmp_lps(p, |a, b| a == b);
                match kmp_find_from(h, p, &lps, 0, |a, b| a == b) {
                    Some(idx) => Value::Int(Int::from(i64::try_from(idx).unwrap_or(i64::MAX))),
                    None => Value::atom(self.atoms.none),
                }
            }
            _ => Value::Bool(false),
        }
    }

    fn eval_str_subseq(&self, mode: i64, h: &str, p: &str) -> Value {
        use crate::coll_part_win_prims::{
            CONTAINS_SUBSEQ, ENDS_WITH, INDEX_OF_SUBSEQ, STARTS_WITH,
        };
        let hb = h.as_bytes();
        let pb = p.as_bytes();
        match mode {
            STARTS_WITH => Value::Bool(hb.starts_with(pb)),
            ENDS_WITH => Value::Bool(hb.ends_with(pb)),
            CONTAINS_SUBSEQ => {
                let lps = kmp_lps(pb, |a, b| a == b);
                Value::Bool(kmp_find_from(hb, pb, &lps, 0, |a, b| a == b).is_some())
            }
            INDEX_OF_SUBSEQ => {
                let lps = kmp_lps(pb, |a, b| a == b);
                match kmp_find_from(hb, pb, &lps, 0, |a, b| a == b) {
                    Some(idx) => Value::Int(Int::from(i64::try_from(idx).unwrap_or(i64::MAX))),
                    None => Value::atom(self.atoms.none),
                }
            }
            _ => Value::Bool(false),
        }
    }

    pub(crate) fn eval_cpw_split_by(
        &mut self,
        is_subseq: bool,
        recv: Value,
        sep: Value,
    ) -> Result<EvalOutcome, EvalBreak> {
        let prim = Prim::CollPartWin;
        if let Some(bs) = self.extract_bytes_vec(&recv) {
            return self.eval_bytes_split_by(is_subseq, &bs, sep);
        }
        let elems: Vec<Value> = self
            .extract_ordered_kv(prim, "splitBy", recv)?
            .into_iter()
            .map(|(_, v)| v)
            .collect();
        if !is_subseq {
            let mut parts: Vec<Value> = Vec::new();
            let mut cur: Vec<Value> = Vec::new();
            for el in elems {
                if self.cmp_keys(&el, &sep) == Ordering::Equal {
                    parts.push(self.make_pvec(std::mem::take(&mut cur)));
                } else {
                    cur.push(el);
                }
            }
            parts.push(self.make_pvec(cur));
            return Ok(EvalOutcome::Value(self.make_pvec(parts)));
        }
        let pat: Vec<Value> = self
            .extract_ordered_kv(prim, "splitBy", sep)?
            .into_iter()
            .map(|(_, v)| v)
            .collect();
        if pat.is_empty() {
            let single = self.make_pvec(elems);
            return Ok(EvalOutcome::Value(self.make_pvec(vec![single])));
        }
        let mut ranges: Vec<(usize, usize)> = Vec::new();
        {
            let eq = |a: &Value, b: &Value| self.cmp_keys(a, b) == Ordering::Equal;
            let lps = kmp_lps(&pat, eq);
            let mut pos = 0usize;
            while let Some(idx) = kmp_find_from(&elems, &pat, &lps, pos, eq) {
                ranges.push((pos, idx));
                pos = idx + pat.len();
            }
            ranges.push((pos, elems.len()));
        }
        let mut parts: Vec<Value> = Vec::with_capacity(ranges.len());
        for (lo, hi) in ranges {
            parts.push(self.make_pvec(elems[lo..hi].to_vec()));
        }
        Ok(EvalOutcome::Value(self.make_pvec(parts)))
    }

    fn eval_bytes_split_by(
        &mut self,
        is_subseq: bool,
        bs: &[u8],
        sep: Value,
    ) -> Result<EvalOutcome, EvalBreak> {
        let prim = Prim::CollPartWin;
        let mut parts: Vec<Value> = Vec::new();
        if !is_subseq {
            let Value::Int(ref n) = sep else {
                return Err(KernelError::TypeMismatch { prim }.into());
            };
            let target = u8::try_from(n.to_i64().unwrap_or(-1))
                .map_err(|_| KernelError::TypeMismatch { prim })?;
            let mut start = 0usize;
            for (i, &b) in bs.iter().enumerate() {
                if b == target {
                    parts.push(Value::Bytes(bs[start..i].to_vec()));
                    start = i + 1;
                }
            }
            parts.push(Value::Bytes(bs[start..].to_vec()));
            return Ok(EvalOutcome::Value(self.make_pvec(parts)));
        }
        let Some(pat) = self.extract_bytes_vec(&sep) else {
            return Err(KernelError::TypeMismatch { prim }.into());
        };
        if pat.is_empty() {
            return Ok(EvalOutcome::Value(
                self.make_pvec(vec![Value::Bytes(bs.to_vec())]),
            ));
        }
        let lps = kmp_lps(&pat, |a, b| a == b);
        let mut pos = 0usize;
        while let Some(idx) = kmp_find_from(bs, &pat, &lps, pos, |a, b| a == b) {
            parts.push(Value::Bytes(bs[pos..idx].to_vec()));
            pos = idx + pat.len();
        }
        parts.push(Value::Bytes(bs[pos..].to_vec()));
        Ok(EvalOutcome::Value(self.make_pvec(parts)))
    }

    pub(crate) fn eval_cpw_windows_chunks(
        &mut self,
        mode: i64,
        recv: Value,
        size_val: Option<Value>,
    ) -> Result<EvalOutcome, EvalBreak> {
        use crate::coll_part_win_prims::{CHUNKS, CHUNKS_EXACT, PAIRS, WINDOWS};
        let prim = Prim::CollPartWin;
        if mode == PAIRS {
            let elems: Vec<Value> = if let Some(bs) = self.extract_bytes_vec(&recv) {
                bs.into_iter()
                    .map(|b| Value::Int(Int::from(i64::from(b))))
                    .collect()
            } else {
                self.extract_ordered_kv(prim, "pairs", recv)?
                    .into_iter()
                    .map(|(_, v)| v)
                    .collect()
            };
            let mut out = Vec::with_capacity(elems.len().saturating_sub(1));
            for w in elems.windows(2) {
                out.push(Value::Tuple(vec![w[0].clone(), w[1].clone()]));
            }
            return Ok(EvalOutcome::Value(self.make_pvec(out)));
        }
        let sz_v = size_val.ok_or(KernelError::TypeMismatch { prim })?;
        let Value::Int(ref n) = sz_v else {
            return Err(KernelError::TypeMismatch { prim }.into());
        };
        let k = usize::try_from(n.to_i64().unwrap_or(0)).unwrap_or(0);
        if k == 0 {
            return Ok(EvalOutcome::Value(Value::atom(self.atoms.invalid)));
        }
        if let Some(bs) = self.extract_bytes_vec(&recv) {
            return Ok(EvalOutcome::Value(self.eval_bytes_win_chunks(mode, &bs, k)));
        }
        let elems: Vec<Value> = self
            .extract_ordered_kv(prim, "windows", recv)?
            .into_iter()
            .map(|(_, v)| v)
            .collect();
        let out = match mode {
            WINDOWS => {
                let mut res = Vec::new();
                if elems.len() >= k {
                    for i in 0..=(elems.len() - k) {
                        res.push(self.make_pvec(elems[i..i + k].to_vec()));
                    }
                }
                self.make_pvec(res)
            }
            CHUNKS => {
                let mut res = Vec::new();
                let mut i = 0usize;
                while i < elems.len() {
                    let end = (i + k).min(elems.len());
                    res.push(self.make_pvec(elems[i..end].to_vec()));
                    i = end;
                }
                self.make_pvec(res)
            }
            CHUNKS_EXACT => {
                let mut res = Vec::new();
                let full = (elems.len() / k) * k;
                let mut i = 0usize;
                while i < full {
                    res.push(self.make_pvec(elems[i..i + k].to_vec()));
                    i += k;
                }
                let rem = self.make_pvec(elems[full..].to_vec());
                Value::Tuple(vec![self.make_pvec(res), rem])
            }
            _ => return Err(KernelError::TypeMismatch { prim }.into()),
        };
        Ok(EvalOutcome::Value(out))
    }

    fn eval_bytes_win_chunks(&mut self, mode: i64, bs: &[u8], k: usize) -> Value {
        use crate::coll_part_win_prims::{CHUNKS, CHUNKS_EXACT, WINDOWS};
        match mode {
            WINDOWS => {
                let mut res = Vec::new();
                if bs.len() >= k {
                    for i in 0..=(bs.len() - k) {
                        res.push(Value::Bytes(bs[i..i + k].to_vec()));
                    }
                }
                self.make_pvec(res)
            }
            CHUNKS => {
                let mut res = Vec::new();
                let mut i = 0usize;
                while i < bs.len() {
                    let end = (i + k).min(bs.len());
                    res.push(Value::Bytes(bs[i..end].to_vec()));
                    i = end;
                }
                self.make_pvec(res)
            }
            CHUNKS_EXACT => {
                let mut res = Vec::new();
                let full = (bs.len() / k) * k;
                let mut i = 0usize;
                while i < full {
                    res.push(Value::Bytes(bs[i..i + k].to_vec()));
                    i += k;
                }
                Value::Tuple(vec![self.make_pvec(res), Value::Bytes(bs[full..].to_vec())])
            }
            _ => self.make_pvec(Vec::new()),
        }
    }
}
