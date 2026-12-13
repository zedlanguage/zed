//! Leaf payload and container emitters for [`ArenaEncoder`] (`design/05-06 §9.3`).

#![forbid(unsafe_code)]

use crate::owned::WordRef;

use super::codec::{ArenaKind, ArenaNode, FfiArenaError};
use super::encode::{ArenaEncoder, EncTask};

impl<'a> ArenaEncoder<'a> {
    fn emit_leaf_bytes(
        &mut self,
        heap_key: Option<u64>,
        kind: ArenaKind,
        flags: u8,
        meta: u32,
        bytes: &[u8],
        emitted: &mut Vec<u32>,
    ) -> Result<(), FfiArenaError> {
        let trailing_nul = kind == ArenaKind::Str;
        let extra = bytes.len().saturating_add(usize::from(trailing_nul));
        self.check_byte_budget(extra)?;
        let off = self.payload.len() as u64;
        self.payload.extend_from_slice(bytes);
        if trailing_nul {
            self.payload.push(0);
        }
        let id = self.push_node(
            ArenaNode {
                kind,
                flags,
                aux: 0,
                meta,
                data_a: off,
                data_b: 0,
            },
            heap_key,
        )?;
        emitted.push(id);
        Ok(())
    }

    pub(super) fn emit_str_opt(
        &mut self,
        heap_key: Option<u64>,
        text: &str,
        emitted: &mut Vec<u32>,
    ) -> Result<(), FfiArenaError> {
        self.emit_leaf_bytes(
            heap_key,
            ArenaKind::Str,
            0,
            text.len() as u32,
            text.as_bytes(),
            emitted,
        )
    }

    pub(super) fn emit_str(
        &mut self,
        heap_key: u64,
        text: &str,
        emitted: &mut Vec<u32>,
    ) -> Result<(), FfiArenaError> {
        self.emit_str_opt(Some(heap_key), text, emitted)
    }

    pub(super) fn emit_bytes_opt(
        &mut self,
        heap_key: Option<u64>,
        bytes: &[u8],
        emitted: &mut Vec<u32>,
    ) -> Result<(), FfiArenaError> {
        self.emit_leaf_bytes(
            heap_key,
            ArenaKind::Bytes,
            0,
            bytes.len() as u32,
            bytes,
            emitted,
        )
    }

    pub(super) fn emit_bytes(
        &mut self,
        heap_key: u64,
        bytes: &[u8],
        emitted: &mut Vec<u32>,
    ) -> Result<(), FfiArenaError> {
        self.emit_bytes_opt(Some(heap_key), bytes, emitted)
    }

    pub(super) fn emit_bigint(
        &mut self,
        heap_key: u64,
        sign: i8,
        limbs: &[u64],
        emitted: &mut Vec<u32>,
    ) -> Result<(), FfiArenaError> {
        self.check_children_budget(limbs.len())?;
        let flags = match sign.cmp(&0) {
            std::cmp::Ordering::Equal => 0u8,
            std::cmp::Ordering::Greater => 1u8,
            std::cmp::Ordering::Less => 2u8,
        };
        let mut raw = Vec::with_capacity(limbs.len().saturating_mul(8));
        for &limb in limbs {
            raw.extend_from_slice(&limb.to_le_bytes());
        }
        self.emit_leaf_bytes(
            Some(heap_key),
            ArenaKind::BigInt,
            flags,
            limbs.len() as u32,
            &raw,
            emitted,
        )
    }

    pub(super) fn emit_range(
        &mut self,
        heap_key: u64,
        start: i64,
        end: i64,
        step: i64,
        flags: u8,
        emitted: &mut Vec<u32>,
    ) -> Result<(), FfiArenaError> {
        let mut raw = [0u8; 24];
        raw[0..8].copy_from_slice(&start.to_le_bytes());
        raw[8..16].copy_from_slice(&end.to_le_bytes());
        raw[16..24].copy_from_slice(&step.to_le_bytes());
        self.emit_leaf_bytes(Some(heap_key), ArenaKind::Range, flags, 24, &raw, emitted)
    }

    pub(super) fn schedule_seq(
        &self,
        heap_key: u64,
        kind: ArenaKind,
        items: Vec<WordRef<'a>>,
        depth: usize,
        stack: &mut Vec<EncTask<'a>>,
    ) -> Result<(), FfiArenaError> {
        self.check_children_budget(items.len())?;
        stack.push(EncTask::EmitContainer {
            heap_key,
            kind,
            child_count: items.len(),
            atom_id: 0,
            record_syms: Vec::new(),
        });
        for item in items.into_iter().rev() {
            stack.push(EncTask::Visit {
                word: item,
                depth: depth + 1,
            });
        }
        Ok(())
    }

    pub(super) fn schedule_pmap(
        &self,
        heap_key: u64,
        entries: Vec<(WordRef<'a>, WordRef<'a>)>,
        depth: usize,
        stack: &mut Vec<EncTask<'a>>,
    ) -> Result<(), FfiArenaError> {
        self.check_children_budget(entries.len())?;
        stack.push(EncTask::EmitContainer {
            heap_key,
            kind: ArenaKind::PMap,
            child_count: entries.len().saturating_mul(2),
            atom_id: 0,
            record_syms: Vec::new(),
        });
        for (k, v) in entries.into_iter().rev() {
            stack.push(EncTask::Visit {
                word: v,
                depth: depth + 1,
            });
            stack.push(EncTask::Visit {
                word: k,
                depth: depth + 1,
            });
        }
        Ok(())
    }

    pub(super) fn schedule_record(
        &self,
        heap_key: u64,
        fields: Vec<(u32, WordRef<'a>)>,
        depth: usize,
        stack: &mut Vec<EncTask<'a>>,
    ) -> Result<(), FfiArenaError> {
        self.check_children_budget(fields.len())?;
        let syms: Vec<u32> = fields.iter().map(|&(sym, _)| sym).collect();
        stack.push(EncTask::EmitContainer {
            heap_key,
            kind: ArenaKind::Record,
            child_count: fields.len(),
            atom_id: 0,
            record_syms: syms,
        });
        for (_, val) in fields.into_iter().rev() {
            stack.push(EncTask::Visit {
                word: val,
                depth: depth + 1,
            });
        }
        Ok(())
    }

    pub(super) fn emit_container(
        &mut self,
        heap_key: u64,
        kind: ArenaKind,
        child_count: usize,
        atom_id: u32,
        record_syms: &[u32],
        emitted: &mut Vec<u32>,
    ) -> Result<(), FfiArenaError> {
        let start = emitted.len().saturating_sub(child_count);
        if kind == ArenaKind::AtomPayload {
            let child_id = emitted.pop().unwrap_or(0);
            let id = self.push_node(
                ArenaNode {
                    kind,
                    flags: 0,
                    aux: 0,
                    meta: atom_id,
                    data_a: u64::from(child_id),
                    data_b: 0,
                },
                Some(heap_key),
            )?;
            emitted.push(id);
            return Ok(());
        }
        let off = self.payload.len() as u64;
        let meta = if kind == ArenaKind::Record {
            self.check_byte_budget(record_syms.len().saturating_mul(8))?;
            for (&sym, &cid) in record_syms.iter().zip(&emitted[start..]) {
                self.payload.extend_from_slice(&sym.to_le_bytes());
                self.payload.extend_from_slice(&cid.to_le_bytes());
            }
            record_syms.len() as u32
        } else {
            self.check_byte_budget(child_count.saturating_mul(4))?;
            for &cid in &emitted[start..] {
                self.payload.extend_from_slice(&cid.to_le_bytes());
            }
            if kind == ArenaKind::PMap {
                (child_count / 2) as u32
            } else {
                child_count as u32
            }
        };
        emitted.truncate(start);
        let id = self.push_node(
            ArenaNode {
                kind,
                flags: 0,
                aux: 0,
                meta,
                data_a: off,
                data_b: 0,
            },
            Some(heap_key),
        )?;
        emitted.push(id);
        Ok(())
    }
}
