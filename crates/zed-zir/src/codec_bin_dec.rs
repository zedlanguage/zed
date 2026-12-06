//! Bounds-checked, anti-OOM iterative binary decoder for [`ZirModule`].

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Rat};

use crate::codec_bin::{
    BINARY_FLAGS_DDG_RANKS, BINARY_FLAGS_KEYPATHS, BINARY_FLAGS_PAR_FORK, BINARY_FLAGS_PLANS,
    BINARY_FLAGS_REMAPS, BINARY_MAGIC, BINARY_VERSION,
};
use crate::codec_bin_dec_nodes::{read_funcs, read_nodes, read_regions};
use crate::codec_bin_dec_reader::{BinReader, read_type};
use crate::ddg_codec::{read_attached_plans, read_ddg_ranks};
use crate::error::CodecError;
use crate::facts::{
    AliasClass, Congruence, CostHint, DomainSummary, EdgeFact, FactAddress, IntInterval, Purity,
};
use crate::ir::{ConstVal, FuncId, NodeId, RegionId, ValueDef, ValueOrigin, ZirModule};
use crate::keypath_codec::read_keypaths;
use crate::remap_codec::read_remaps;
use crate::validate::validate_module;

pub(crate) fn decode_binary_impl(
    bytes: &[u8],
    interner: &mut Interner,
) -> Result<ZirModule, CodecError> {
    let mut r = BinReader::new(bytes);
    let magic = r.read_slice(4)?;
    if magic != BINARY_MAGIC {
        return Err(CodecError::InvalidMagic);
    }
    let version = r.read_u16()?;
    if version != BINARY_VERSION {
        return Err(CodecError::UnsupportedVersion { version });
    }
    let flags = r.read_u16()?;
    let known_flags = BINARY_FLAGS_KEYPATHS
        | BINARY_FLAGS_REMAPS
        | BINARY_FLAGS_DDG_RANKS
        | BINARY_FLAGS_PLANS
        | BINARY_FLAGS_PAR_FORK;
    if (flags & !known_flags) != 0 {
        return Err(CodecError::UnsupportedFlags { flags });
    }

    let syms = read_sym_table(&mut r, interner)?;
    let mut module = ZirModule::new();
    module.entry = r.read_opt_u32()?.map(FuncId);

    read_consts(&mut r, &syms, &mut module)?;
    read_values(&mut r, &syms, &mut module)?;
    read_nodes(&mut r, &syms, &mut module)?;
    read_regions(&mut r, &mut module)?;
    read_funcs(&mut r, &syms, &mut module)?;
    if (flags & BINARY_FLAGS_KEYPATHS) != 0 {
        read_keypaths(&mut r, &syms, &mut module)?;
    }
    if (flags & BINARY_FLAGS_REMAPS) != 0 {
        read_remaps(&mut r, &syms, &mut module)?;
    }
    if (flags & BINARY_FLAGS_DDG_RANKS) != 0 {
        read_ddg_ranks(&mut r, &mut module)?;
    }
    if (flags & BINARY_FLAGS_PLANS) != 0 {
        read_attached_plans(&mut r, interner, &mut module)?;
    }
    if (flags & BINARY_FLAGS_PAR_FORK) != 0 {
        crate::par_fork_codec::read_par_fork_section_bin(&mut r, &mut module)?;
    }

    if r.remaining() != 0 {
        return Err(CodecError::TrailingBytes {
            remaining: r.remaining(),
        });
    }
    validate_module(&module)?;
    Ok(module)
}

fn read_sym_table(
    r: &mut BinReader<'_>,
    interner: &mut Interner,
) -> Result<Vec<SymId>, CodecError> {
    let count = r.read_count(4)?;
    let mut syms = Vec::with_capacity(count);
    for _ in 0..count {
        let text = r.read_str()?;
        syms.push(interner.intern(text));
    }
    Ok(syms)
}

fn read_consts(
    r: &mut BinReader<'_>,
    syms: &[SymId],
    module: &mut ZirModule,
) -> Result<(), CodecError> {
    let count = r.read_count(1)?;
    for _ in 0..count {
        module.consts.push(read_const_val(r, syms)?);
    }
    Ok(())
}

pub(crate) fn read_const_val(
    r: &mut BinReader<'_>,
    syms: &[SymId],
) -> Result<ConstVal, CodecError> {
    let offset = r.pos;
    match r.read_u8()? {
        0 => Ok(ConstVal::Unit),
        1 => Ok(ConstVal::Bool(r.read_bool()?)),
        2 => Ok(ConstVal::Int(r.read_int()?)),
        3 => {
            let num = r.read_int()?;
            let den = r.read_int()?;
            let rat =
                Rat::new(num, den).map_err(|_| CodecError::InvalidRatDenominator { offset })?;
            Ok(ConstVal::Rat(rat))
        }
        4 => Ok(ConstVal::F64(CanonF64::from_bits(r.read_u64()?))),
        5 => Ok(ConstVal::F32(CanonF32::from_bits(r.read_u32()?))),
        6 => Ok(ConstVal::Str(r.read_str()?.to_owned())),
        7 => {
            let len = r.read_count(1)?;
            Ok(ConstVal::Bytes(r.read_slice(len)?.to_vec()))
        }
        8 => Ok(ConstVal::Atom(r.read_sym(syms)?)),
        tag => Err(CodecError::UnknownTag {
            offset,
            what: "const",
            tag,
        }),
    }
}

fn read_values(
    r: &mut BinReader<'_>,
    syms: &[SymId],
    module: &mut ZirModule,
) -> Result<(), CodecError> {
    let count = r.read_count(15)?;
    for _ in 0..count {
        let region = RegionId(r.read_u32()?);
        let origin_off = r.pos;
        let origin = match r.read_u8()? {
            0 => ValueOrigin::RegionParam {
                region: RegionId(r.read_u32()?),
                index: r.read_u32()?,
            },
            1 => ValueOrigin::NodeOutput {
                node: NodeId(r.read_u32()?),
                index: r.read_u32()?,
            },
            tag => {
                return Err(CodecError::UnknownTag {
                    offset: origin_off,
                    what: "value_origin",
                    tag,
                });
            }
        };
        let name = match r.read_opt_u32()? {
            None => None,
            Some(idx) => Some(syms.get(idx as usize).copied().ok_or_else(|| {
                CodecError::SymbolOutOfBounds {
                    offset: r.pos.saturating_sub(4),
                    index: idx,
                    table_len: syms.len(),
                }
            })?),
        };
        let fact = read_edge_fact(r, syms)?;
        module.values.push(ValueDef {
            region,
            origin,
            name,
        });
        module.edge_facts.push(fact);
    }
    Ok(())
}

fn read_edge_fact(r: &mut BinReader<'_>, syms: &[SymId]) -> Result<EdgeFact, CodecError> {
    let ty = read_type(r, syms)?;
    let dom_off = r.pos;
    let domain = match r.read_u8()? {
        0 => None,
        1 => Some(read_domain(r)?),
        tag => {
            return Err(CodecError::UnknownTag {
                offset: dom_off,
                what: "opt_domain",
                tag,
            });
        }
    };
    let alias_off = r.pos;
    let alias = match r.read_u8()? {
        0 => AliasClass::Unknown,
        1 => AliasClass::Unique,
        2 => AliasClass::Shared,
        3 => AliasClass::Borrowed,
        4 => AliasClass::Region(RegionId(r.read_u32()?)),
        tag => {
            return Err(CodecError::UnknownTag {
                offset: alias_off,
                what: "alias",
                tag,
            });
        }
    };
    let purity_off = r.pos;
    let purity = match r.read_u8()? {
        0 => Purity::Pure,
        1 => Purity::ReadOnly,
        2 => Purity::Impure,
        tag => {
            return Err(CodecError::UnknownTag {
                offset: purity_off,
                what: "purity",
                tag,
            });
        }
    };
    let cost = read_cost_hint(r)?;
    let addr_off = r.pos;
    let fact_addr = match r.read_u8()? {
        0 => None,
        1 => {
            let slice = r.read_slice(32)?;
            let mut raw = [0u8; 32];
            raw.copy_from_slice(slice);
            Some(FactAddress(Digest::from_bytes(raw)))
        }
        tag => {
            return Err(CodecError::UnknownTag {
                offset: addr_off,
                what: "fact_addr",
                tag,
            });
        }
    };
    Ok(EdgeFact {
        ty,
        domain,
        alias,
        purity,
        cost,
        fact_addr,
    })
}

fn read_cost_hint(r: &mut BinReader<'_>) -> Result<CostHint, CodecError> {
    let cost_off = r.pos;
    match r.read_u8()? {
        0 => Ok(CostHint::Unknown),
        1 => Ok(CostHint::Constant(r.read_u64()?)),
        2 => Ok(CostHint::Linear),
        3 => Ok(CostHint::LinearLog),
        4 => Ok(CostHint::Bounded {
            work: r.read_u64()?,
            alloc_bytes: r.read_u64()?,
        }),
        5 => {
            let work_lb = r.read_u64()?;
            let work_ub = r.read_u64()?;
            let depth_ub = r.read_u64()?;
            let alloc_bytes_ub = r.read_u64()?;
            let super_constant = r.read_bool()?;
            if work_lb > work_ub || depth_ub > work_ub {
                return Err(CodecError::UnknownTag {
                    offset: cost_off,
                    what: "cost work_lb/depth_ub > work_ub",
                    tag: 5,
                });
            }
            Ok(CostHint::WorkSpan {
                work_lb,
                work_ub,
                depth_ub,
                alloc_bytes_ub,
                super_constant,
            })
        }
        tag => Err(CodecError::UnknownTag {
            offset: cost_off,
            what: "cost",
            tag,
        }),
    }
}

fn read_domain(r: &mut BinReader<'_>) -> Result<DomainSummary, CodecError> {
    let is_bottom = r.read_bool()?;
    let iv_off = r.pos;
    let interval = match r.read_u8()? {
        0 => None,
        1 => Some(IntInterval {
            lo: r.read_opt_int()?,
            hi: r.read_opt_int()?,
        }),
        tag => {
            return Err(CodecError::UnknownTag {
                offset: iv_off,
                what: "opt_interval",
                tag,
            });
        }
    };
    let cong_off = r.pos;
    let congruence = match r.read_u8()? {
        0 => None,
        1 => Some(Congruence {
            rem: r.read_int()?,
            modulus: r.read_int()?,
        }),
        tag => {
            return Err(CodecError::UnknownTag {
                offset: cong_off,
                what: "opt_congruence",
                tag,
            });
        }
    };
    let set_off = r.pos;
    let finite_set = match r.read_u8()? {
        0 => None,
        1 => {
            let count = r.read_count(2)?;
            let mut items = Vec::with_capacity(count);
            for _ in 0..count {
                items.push(r.read_int()?);
            }
            Some(items)
        }
        tag => {
            return Err(CodecError::UnknownTag {
                offset: set_off,
                what: "opt_finite_set",
                tag,
            });
        }
    };
    Ok(DomainSummary {
        interval,
        congruence,
        finite_set,
        is_bottom,
    })
}
