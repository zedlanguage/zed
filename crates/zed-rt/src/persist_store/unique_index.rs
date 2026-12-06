//! Deterministic `O(1)` open-addressed lookup table for unique-index tuples
//! (`R7-03b/persist-store`).
//!
//! Uses a fixed-seed SplitMix64/FNV-1a hash over canonical [`StoreValue`]
//! slices with backward-shift linear-probing deletion (zero tombstones, zero
//! `unsafe`, zero non-deterministic `RandomState`, never iterated in
//! order-sensitive paths).

#![forbid(unsafe_code)]

use crate::store_schema::{StoreRow, StoreValue};

use super::schema::UniqueIndexDef;

const INITIAL_CAP: usize = 16;

#[derive(Clone, Debug)]
struct IndexSlot {
    hash: u64,
    key: Vec<StoreValue>,
    owner: String,
}

/// Deterministic `O(1)` lookup-only map from unique-index value tuples to primary keys.
#[derive(Clone, Debug, Default)]
pub(crate) struct UniqueIndexMap {
    slots: Vec<Option<IndexSlot>>,
    len: usize,
}

impl UniqueIndexMap {
    pub(crate) fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }

    /// Looks up the owning primary key for `key` in `O(1)` expected time.
    pub(crate) fn get(&self, key: &[StoreValue]) -> Option<&str> {
        if self.len == 0 {
            return None;
        }
        let hash = hash_tuple(key);
        let mask = self.slots.len() - 1;
        let mut idx = (hash as usize) & mask;
        loop {
            match &self.slots[idx] {
                Some(slot) if slot.hash == hash && slot.key.as_slice() == key => {
                    return Some(slot.owner.as_str());
                }
                Some(_) => idx = (idx + 1) & mask,
                None => return None,
            }
        }
    }

    /// Inserts `(key, owner)` iff `key` is vacant; returns `Err(existing_owner)` on collision.
    pub(crate) fn insert_if_vacant(
        &mut self,
        key: Vec<StoreValue>,
        owner: String,
    ) -> Result<(), String> {
        self.ensure_capacity_for_insert();
        let hash = hash_tuple(&key);
        let mask = self.slots.len() - 1;
        let mut idx = (hash as usize) & mask;
        loop {
            match &self.slots[idx] {
                Some(slot) if slot.hash == hash && slot.key == key => {
                    return Err(slot.owner.clone());
                }
                Some(_) => idx = (idx + 1) & mask,
                None => {
                    self.slots[idx] = Some(IndexSlot { hash, key, owner });
                    self.len += 1;
                    return Ok(());
                }
            }
        }
    }

    /// Inserts or updates `(key, owner)` in `O(1)` amortized time.
    pub(crate) fn insert(&mut self, key: Vec<StoreValue>, owner: String) {
        self.ensure_capacity_for_insert();
        let hash = hash_tuple(&key);
        let mask = self.slots.len() - 1;
        let mut idx = (hash as usize) & mask;
        loop {
            match &mut self.slots[idx] {
                Some(slot) if slot.hash == hash && slot.key == key => {
                    slot.owner = owner;
                    return;
                }
                Some(_) => idx = (idx + 1) & mask,
                slot @ None => {
                    *slot = Some(IndexSlot { hash, key, owner });
                    self.len += 1;
                    return;
                }
            }
        }
    }

    /// Removes `key` using backward-shift deletion (zero tombstones, `O(1)` expected time).
    pub(crate) fn remove(&mut self, key: &[StoreValue]) {
        if self.len == 0 {
            return;
        }
        let hash = hash_tuple(key);
        let mask = self.slots.len() - 1;
        let mut idx = (hash as usize) & mask;
        loop {
            match &self.slots[idx] {
                Some(slot) if slot.hash == hash && slot.key.as_slice() == key => break,
                Some(_) => idx = (idx + 1) & mask,
                None => return,
            }
        }
        self.slots[idx] = None;
        self.len -= 1;
        let mut hole = idx;
        let mut probe = (hole + 1) & mask;
        while let Some(slot) = &self.slots[probe] {
            let home = (slot.hash as usize) & mask;
            if probe.wrapping_sub(home) & mask >= probe.wrapping_sub(hole) & mask {
                self.slots.swap(hole, probe);
                hole = probe;
            }
            probe = (probe + 1) & mask;
        }
    }

    fn ensure_capacity_for_insert(&mut self) {
        if self.slots.is_empty() {
            self.slots = vec![None; INITIAL_CAP];
            return;
        }
        if (self.len + 1) * 8 > self.slots.len() * 5 {
            let new_cap = self.slots.len() * 2;
            let mask = new_cap - 1;
            let mut next: Vec<Option<IndexSlot>> = vec![None; new_cap];
            for entry in self.slots.drain(..).flatten() {
                let mut idx = (entry.hash as usize) & mask;
                while next[idx].is_some() {
                    idx = (idx + 1) & mask;
                }
                next[idx] = Some(entry);
            }
            self.slots = next;
        }
    }
}

fn hash_tuple(vals: &[StoreValue]) -> u64 {
    let mut h = 0x517c_c1b7_2722_0a95u64 ^ (vals.len() as u64);
    for val in vals {
        h = mix64(h ^ hash_value(val));
    }
    h
}

fn hash_value(val: &StoreValue) -> u64 {
    match val {
        StoreValue::Null => 0x11,
        StoreValue::Bool(b) => 0x21 ^ u64::from(*b),
        StoreValue::Int(n) => mix64(0x31 ^ (*n as u64)),
        StoreValue::F64(f) => mix64(0x41 ^ *f),
        StoreValue::Utf8(s) => hash_bytes(0x51, s.as_bytes()),
        StoreValue::Bytes(b) => hash_bytes(0x61, b),
        StoreValue::Timestamp(t) => mix64(0x71 ^ (*t as u64)),
    }
}

fn hash_bytes(tag: u64, bytes: &[u8]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64 ^ tag ^ (bytes.len() as u64);
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    mix64(h)
}

const fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Extracts a non-null unique index key tuple from `row`.
///
/// Follows SQL/store NULL-distinct semantics: if any column in `columns` is
/// absent or `StoreValue::Null`, returns `None` so multiple NULL tuples never collide.
pub(crate) fn extract_index_tuple(row: &StoreRow, columns: &[String]) -> Option<Vec<StoreValue>> {
    let mut tuple = Vec::with_capacity(columns.len());
    for col in columns {
        let val = row.get(col)?;
        if val.is_null() {
            return None;
        }
        tuple.push(val.clone());
    }
    Some(tuple)
}

pub(crate) fn remove_row_from_indexes(
    indexes: &[UniqueIndexDef],
    maps: &mut [UniqueIndexMap],
    row: &StoreRow,
) {
    for (pos, def) in indexes.iter().enumerate() {
        if let Some(tuple) = extract_index_tuple(row, &def.columns) {
            maps[pos].remove(&tuple);
        }
    }
}

pub(crate) fn insert_row_into_indexes(
    indexes: &[UniqueIndexDef],
    maps: &mut [UniqueIndexMap],
    key: &str,
    row: &StoreRow,
) {
    for (pos, def) in indexes.iter().enumerate() {
        if let Some(tuple) = extract_index_tuple(row, &def.columns) {
            maps[pos].insert(tuple, key.to_owned());
        }
    }
}

pub(crate) fn insert_pre_tuples(
    maps: &mut [UniqueIndexMap],
    key: &str,
    tuples: Vec<Option<Vec<StoreValue>>>,
) {
    for (pos, tuple) in tuples.into_iter().enumerate() {
        if let Some(t) = tuple {
            maps[pos].insert(t, key.to_owned());
        }
    }
}
