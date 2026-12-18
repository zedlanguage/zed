//! Table-packing helpers for branchless `select` CMOV chains (`SelectScalar`,
//! `SelectWord`) and zero-relocation `.rodata` constant LUTs (`Scalar8`,
//! `BoxedWord16`, `Utf8Str`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;

use crate::abi_map::ValRepr;

use super::lut::{LutConst, LutTable, lut_const_to_word, scalar_kind_and_bits};

fn intern_str_entry<'a>(
    s: &'a str,
    blob: &mut Vec<u8>,
    dedup: &mut FastHashMap<&'a str, u64>,
) -> Option<u64> {
    if let Some(&d) = dedup.get(s) {
        return Some(d);
    }
    let _ = blob
        .len()
        .checked_add(s.len())
        .and_then(|end| u32::try_from(end).ok())?;
    let desc = ((blob.len() as u64) << 32) | (s.len() as u64);
    blob.extend_from_slice(s.as_bytes());
    dedup.insert(s, desc);
    Some(desc)
}

fn fill_u64_table(
    span: usize,
    lo: i64,
    default_bits: u64,
    cases: &[(i64, usize)],
    arm_bits: &[u64],
) -> Vec<u8> {
    let mut table = Vec::with_capacity(span * 8);
    for _ in 0..span {
        table.extend_from_slice(&default_bits.to_le_bytes());
    }
    for &(k, idx) in cases {
        let off = ((i128::from(k) - i128::from(lo)) as usize) * 8;
        table[off..off + 8].copy_from_slice(&arm_bits[idx].to_le_bytes());
    }
    table
}

pub(super) fn build_select_table(
    cases: &[(i64, usize)],
    arm_consts: &[Option<LutConst>],
    default_const: &LutConst,
    out_repr: ValRepr,
) -> Option<LutTable> {
    if let Some((def_kind, def_bits)) = scalar_kind_and_bits(default_const)
        && cases.iter().all(|&(_, i)| {
            arm_consts[i]
                .as_ref()
                .and_then(scalar_kind_and_bits)
                .is_some_and(|(k, _)| k == def_kind)
        })
    {
        let sel_cases = cases
            .iter()
            .map(|&(k, i)| {
                let bits = arm_consts[i]
                    .as_ref()
                    .and_then(scalar_kind_and_bits)
                    .map_or(def_bits, |(_, b)| b);
                (k, bits)
            })
            .collect();
        return Some(LutTable::SelectScalar {
            kind: def_kind,
            cases: sel_cases,
            default_bits: def_bits,
        });
    }
    let (default_tag, default_payload) = (out_repr == ValRepr::BoxedWord)
        .then(|| lut_const_to_word(default_const))
        .flatten()?;
    let sel_cases = cases
        .iter()
        .map(|&(k, i)| {
            let (t, p) = arm_consts[i]
                .as_ref()
                .map_or(Some((default_tag, default_payload)), lut_const_to_word)?;
            Some((k, t, p))
        })
        .collect::<Option<Vec<_>>>()?;
    Some(LutTable::SelectWord {
        cases: sel_cases,
        default_tag,
        default_payload,
    })
}

fn build_boxed_word16_table(
    cases: &[(i64, usize)],
    lo: i64,
    span: usize,
    arm_consts: &[Option<LutConst>],
    default_const: &LutConst,
    out_repr: ValRepr,
) -> Option<LutTable> {
    let (default_tag, default_payload) = (out_repr == ValRepr::BoxedWord)
        .then(|| lut_const_to_word(default_const))
        .flatten()?;
    let arm_words: Vec<(u64, u64)> = arm_consts
        .iter()
        .map(|c| {
            c.as_ref()
                .map_or(Some((default_tag, default_payload)), lut_const_to_word)
        })
        .collect::<Option<Vec<_>>>()?;
    let mut table = Vec::with_capacity(span * 16);
    for _ in 0..span {
        table.extend_from_slice(&default_tag.to_le_bytes());
        table.extend_from_slice(&default_payload.to_le_bytes());
    }
    for &(k, idx) in cases {
        let (t, p) = arm_words[idx];
        let off = ((i128::from(k) - i128::from(lo)) as usize) * 16;
        table[off..off + 8].copy_from_slice(&t.to_le_bytes());
        table[off + 8..off + 16].copy_from_slice(&p.to_le_bytes());
    }
    Some(LutTable::BoxedWord16 {
        table,
        default_tag,
        default_payload,
    })
}

pub(super) fn build_lut_table(
    cases: &[(i64, usize)],
    lo: i64,
    span: usize,
    arm_consts: &[Option<LutConst>],
    default_const: &LutConst,
    out_repr: ValRepr,
) -> Option<LutTable> {
    if out_repr == ValRepr::BoxedWord
        && let LutConst::Str(def_s) = default_const
        && cases
            .iter()
            .all(|&(_, i)| arm_consts[i].as_ref().and_then(LutConst::as_str).is_some())
    {
        let (mut blob, mut dedup) = (Vec::new(), FastHashMap::default());
        let default_desc = intern_str_entry(def_s, &mut blob, &mut dedup)?;
        let arm_descs: Vec<u64> = arm_consts
            .iter()
            .map(|c| {
                c.as_ref()
                    .and_then(LutConst::as_str)
                    .map_or(Some(default_desc), |s| {
                        intern_str_entry(s, &mut blob, &mut dedup)
                    })
            })
            .collect::<Option<Vec<_>>>()?;
        let table = fill_u64_table(span, lo, default_desc, cases, &arm_descs);
        return Some(LutTable::Utf8Str {
            table,
            blob,
            default_desc,
        });
    }
    if let Some((def_kind, def_bits)) = scalar_kind_and_bits(default_const)
        && cases.iter().all(|&(_, i)| {
            arm_consts[i]
                .as_ref()
                .and_then(scalar_kind_and_bits)
                .is_some_and(|(k, _)| k == def_kind)
        })
    {
        let arm_bits: Vec<u64> = arm_consts
            .iter()
            .map(|c| {
                c.as_ref()
                    .and_then(scalar_kind_and_bits)
                    .map_or(def_bits, |(_, b)| b)
            })
            .collect();
        let table = fill_u64_table(span, lo, def_bits, cases, &arm_bits);
        return Some(LutTable::Scalar8 {
            kind: def_kind,
            table,
            default_bits: def_bits,
        });
    }
    build_boxed_word16_table(cases, lo, span, arm_consts, default_const, out_repr)
}
