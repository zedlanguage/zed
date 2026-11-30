//! Versioned binary encoder and bounds-checked anti-OOM decoder for [`ZirModule::keypaths`].

use zed_intern::SymId;

use crate::codec_bin::{SymEncoder, write_const_val};
use crate::codec_bin_dec::read_const_val;
use crate::codec_bin_dec_reader::BinReader;
use crate::codec_bin_nodes::{write_len, write_opt_u32, write_span, write_u32, write_u64};
use crate::error::CodecError;
use crate::ir::{ConstVal, ValueId, ZirModule};
use crate::keypath::{KeyPath, KeyStep, LineageTransform, OriginDescriptor, ValueKeyPath};

/// Records all symbols referenced by `module.keypaths` into `syms`.
pub(crate) fn collect_keypath_syms(module: &ZirModule, syms: &mut SymEncoder) {
    if module.keypaths.is_empty() {
        return;
    }
    for kp in &module.keypaths {
        if let Some(label) = kp.origin.label() {
            syms.record(label);
        }
        for step in kp.keypath.as_slice() {
            match step {
                KeyStep::Field(sym) | KeyStep::ConstKey(ConstVal::Atom(sym)) => syms.record(*sym),
                _ => {}
            }
        }
    }
}

/// Appends the binary keypaths section to `out`.
pub(crate) fn write_keypaths(out: &mut Vec<u8>, module: &ZirModule, syms: &SymEncoder) {
    write_len(out, module.keypaths.len());
    for kp in &module.keypaths {
        write_u32(out, kp.value.0);
        write_opt_u32(out, kp.source.map(|v| v.0));
        write_transform(out, &kp.transform);
        let steps = kp.keypath.as_slice();
        write_len(out, steps.len());
        for step in steps {
            write_step(out, step, syms);
        }
        write_opt_u32(out, kp.origin.label().map(|s| syms.lookup(s)));
        write_span(out, kp.origin.span());
    }
}

pub(crate) fn write_transform(out: &mut Vec<u8>, transform: &LineageTransform) {
    match transform {
        LineageTransform::Root => out.push(0),
        LineageTransform::Preserve => out.push(1),
        LineageTransform::Widen => out.push(2),
        LineageTransform::Repack(perm) => {
            out.push(3);
            write_len(out, perm.len());
            for &idx in perm {
                write_u32(out, idx);
            }
        }
        LineageTransform::Truncate { kept_levels } => {
            out.push(4);
            write_u32(out, *kept_levels);
        }
        LineageTransform::GenStep => out.push(5),
    }
}

fn write_step(out: &mut Vec<u8>, step: &KeyStep, syms: &SymEncoder) {
    match step {
        KeyStep::ConstKey(val) => {
            out.push(0);
            write_const_val(out, val, syms);
        }
        KeyStep::DynamicKey(vid) => {
            out.push(1);
            write_u32(out, vid.0);
        }
        KeyStep::Rank(rank) => {
            out.push(2);
            write_u64(out, *rank);
        }
        KeyStep::Gen(step_idx) => {
            out.push(3);
            out.extend_from_slice(&step_idx.to_le_bytes());
        }
        KeyStep::Wave { epoch, coords } => {
            out.push(4);
            write_u64(out, *epoch);
            write_len(out, coords.len());
            for &c in coords {
                write_u64(out, c);
            }
        }
        KeyStep::Field(sym) => {
            out.push(5);
            write_u32(out, syms.lookup(*sym));
        }
        KeyStep::SiteRank(rank) => {
            out.push(6);
            write_u32(out, *rank);
        }
        KeyStep::SeqKey(idx) => {
            out.push(7);
            write_u64(out, *idx);
        }
    }
}

/// Decodes the bounds-checked binary keypaths section into `module.keypaths`.
pub(crate) fn read_keypaths(
    r: &mut BinReader<'_>,
    syms: &[SymId],
    module: &mut ZirModule,
) -> Result<(), CodecError> {
    let count = r.read_count(12)?;
    module.keypaths.reserve(count);
    for _ in 0..count {
        let value = ValueId(r.read_u32()?);
        let source = r.read_opt_u32()?.map(ValueId);
        let transform = read_transform(r)?;
        let step_count = r.read_count(2)?;
        let mut steps = Vec::with_capacity(step_count);
        for _ in 0..step_count {
            steps.push(read_step(r, syms)?);
        }
        let label = match r.read_opt_u32()? {
            None => None,
            Some(idx) => Some(syms.get(idx as usize).copied().ok_or_else(|| {
                CodecError::SymbolOutOfBounds {
                    offset: r.pos.saturating_sub(4),
                    index: idx,
                    table_len: syms.len(),
                }
            })?),
        };
        let span = r.read_span()?;
        module.keypaths.push(ValueKeyPath {
            value,
            source,
            transform,
            keypath: KeyPath::from_steps(steps),
            origin: OriginDescriptor::new(label, span),
        });
    }
    Ok(())
}

pub(crate) fn read_transform(r: &mut BinReader<'_>) -> Result<LineageTransform, CodecError> {
    let offset = r.pos;
    match r.read_u8()? {
        0 => Ok(LineageTransform::Root),
        1 => Ok(LineageTransform::Preserve),
        2 => Ok(LineageTransform::Widen),
        3 => {
            let len = r.read_count(4)?;
            let mut perm = Vec::with_capacity(len);
            for _ in 0..len {
                perm.push(r.read_u32()?);
            }
            Ok(LineageTransform::Repack(perm))
        }
        4 => Ok(LineageTransform::Truncate {
            kept_levels: r.read_u32()?,
        }),
        5 => Ok(LineageTransform::GenStep),
        tag => Err(CodecError::UnknownTag {
            offset,
            what: "lineage_transform",
            tag,
        }),
    }
}

fn read_step(r: &mut BinReader<'_>, syms: &[SymId]) -> Result<KeyStep, CodecError> {
    let offset = r.pos;
    match r.read_u8()? {
        0 => Ok(KeyStep::ConstKey(read_const_val(r, syms)?)),
        1 => Ok(KeyStep::DynamicKey(ValueId(r.read_u32()?))),
        2 => Ok(KeyStep::Rank(r.read_u64()?)),
        3 => Ok(KeyStep::Gen(r.read_i64()?)),
        4 => {
            let epoch = r.read_u64()?;
            let len = r.read_count(8)?;
            let mut coords = Vec::with_capacity(len);
            for _ in 0..len {
                coords.push(r.read_u64()?);
            }
            Ok(KeyStep::Wave { epoch, coords })
        }
        5 => Ok(KeyStep::Field(r.read_sym(syms)?)),
        6 => Ok(KeyStep::SiteRank(r.read_u32()?)),
        7 => Ok(KeyStep::SeqKey(r.read_u64()?)),
        tag => Err(CodecError::UnknownTag {
            offset,
            what: "key_step",
            tag,
        }),
    }
}
