//! Versioned, self-contained binary encoder for canonical [`ZirModule`].
//!
//! Supports every RVSDG node, explicit [`EdgeFact`]s, wide arbitrary-precision
//! `Int`/`Rat`, canonical IEEE `F64`/`F32`, `Utf8String`, `Bytes`, and regions.
//! Decoding is performed by [`decode_binary`] with strict bounds and
//! allocation checks on every tag and length prefix (zero panics on malformed
//! or truncated inputs).

use zed_ds::DenseMap;
use zed_intern::{Interner, SymId};

use crate::codec_bin_dec::decode_binary_impl;
use crate::codec_bin_nodes::{
    write_bytes_prefixed, write_funcs, write_int, write_len, write_nodes, write_opt_int,
    write_opt_u32, write_regions, write_u16, write_u32, write_u64,
};
use crate::ddg_codec::{write_attached_plans, write_ddg_ranks};
use crate::error::{CodecError, ZirError};
use crate::facts::{AliasClass, CostHint, DomainSummary, EdgeFact, Purity, ZirType};
use crate::ir::{ConstVal, NodeKind, PrimOp, ValueOrigin, ZirModule};
use crate::keypath_codec::{collect_keypath_syms, write_keypaths};
use crate::remap_codec::{collect_remap_syms, write_remaps};

/// Four-byte binary magic prefix (`ZIR\0`).
pub const BINARY_MAGIC: [u8; 4] = *b"ZIR\0";

/// Current binary format version.
pub const BINARY_VERSION: u16 = 1;

/// Flags value indicating full ZIR with all edge facts and spans preserved.
pub const BINARY_FLAGS_FULL: u16 = 0;

/// Flags bit indicating full ZIR with an appended keypath provenance section.
pub const BINARY_FLAGS_KEYPATHS: u16 = 0x0002;

/// Flags bit indicating full ZIR with an appended remap & injectivity certificate section.
pub const BINARY_FLAGS_REMAPS: u16 = 0x0004;

/// Flags bit indicating full ZIR with an appended DDG rank metadata section.
pub const BINARY_FLAGS_DDG_RANKS: u16 = 0x0020;

/// Flags bit indicating full ZIR with an appended specialized ZIR plans section.
pub const BINARY_FLAGS_PLANS: u16 = 0x0040;

/// Flags bit indicating full ZIR with an appended `ParFork` / `DagSchedule` plans section.
pub const BINARY_FLAGS_PAR_FORK: u16 = 0x0080;

/// Encodes `module` into a self-contained versioned binary byte stream.
pub fn encode_binary(module: &ZirModule, interner: &Interner) -> Result<Vec<u8>, CodecError> {
    if module.edge_facts.len() != module.values.len() {
        return Err(CodecError::Validation(ZirError::EdgeFactTableMismatch {
            values: module.values.len(),
            facts: module.edge_facts.len(),
        }));
    }
    if module.node_spans.len() != module.nodes.len() {
        return Err(CodecError::Validation(ZirError::NodeSpanTableMismatch {
            nodes: module.nodes.len(),
            spans: module.node_spans.len(),
        }));
    }

    let mut syms = SymEncoder::new();
    collect_module_syms(module, &mut syms);

    let mut flags = BINARY_FLAGS_FULL;
    if !module.keypaths.is_empty() {
        flags |= BINARY_FLAGS_KEYPATHS;
    }
    if !module.remaps.is_empty() {
        flags |= BINARY_FLAGS_REMAPS;
    }
    if !module.ddg_ranks.is_empty() {
        flags |= BINARY_FLAGS_DDG_RANKS;
    }
    if module.has_attached_plans() {
        flags |= BINARY_FLAGS_PLANS;
    }
    if module.has_par_fork_plans() {
        flags |= BINARY_FLAGS_PAR_FORK;
    }
    let est = 64
        + module.nodes.len() * 24
        + module.values.len() * 20
        + module.consts.len() * 12
        + module.keypaths.len() * 24
        + module.remaps.len() * 64
        + module.ddg_ranks.len() * 32;
    let mut out = Vec::with_capacity(est);
    out.extend_from_slice(&BINARY_MAGIC);
    write_u16(&mut out, BINARY_VERSION);
    write_u16(&mut out, flags);

    write_sym_table(&mut out, &syms, interner);
    write_opt_u32(&mut out, module.entry.map(|f| f.0));
    write_consts(&mut out, module, &syms);
    write_values(&mut out, module, &syms);
    write_nodes(&mut out, module, &syms)?;
    write_regions(&mut out, module);
    write_funcs(&mut out, module, &syms);
    if !module.keypaths.is_empty() {
        write_keypaths(&mut out, module, &syms);
    }
    if !module.remaps.is_empty() {
        write_remaps(&mut out, module, &syms);
    }
    if !module.ddg_ranks.is_empty() {
        write_ddg_ranks(&mut out, module);
    }
    if module.has_attached_plans() {
        write_attached_plans(&mut out, module, interner);
    }
    if module.has_par_fork_plans() {
        crate::par_fork_codec::write_par_fork_section_bin(&mut out, module);
    }
    Ok(out)
}

/// Decodes and structurally validates a [`ZirModule`] from a versioned binary stream.
///
/// Every tag, symbol reference, length prefix, and nested type frame is bounds-checked
/// prior to allocation, returning a typed [`CodecError`] on any truncated or malformed input.
pub fn decode_binary(bytes: &[u8], interner: &mut Interner) -> Result<ZirModule, CodecError> {
    decode_binary_impl(bytes, interner)
}

pub(crate) struct SymEncoder {
    map: DenseMap<u32, u32>,
    order: Vec<SymId>,
}

impl SymEncoder {
    fn new() -> Self {
        Self {
            map: DenseMap::new(),
            order: Vec::new(),
        }
    }

    pub(crate) fn record(&mut self, sym: SymId) {
        if self.map.get(sym.0).is_none() {
            let idx = u32::try_from(self.order.len()).unwrap_or(u32::MAX);
            self.map.insert(sym.0, idx);
            self.order.push(sym);
        }
    }

    pub(crate) fn lookup(&self, sym: SymId) -> u32 {
        self.map.get(sym.0).copied().unwrap_or(0)
    }
}

fn collect_module_syms(module: &ZirModule, syms: &mut SymEncoder) {
    for (_, val) in module.consts.iter_enumerated() {
        if let ConstVal::Atom(s) = *val {
            syms.record(s);
        }
    }
    for (_, def) in module.values.iter_enumerated() {
        if let Some(s) = def.name {
            syms.record(s);
        }
    }
    for fact in &module.edge_facts {
        collect_type_syms(&fact.ty, syms);
    }
    for (_, node) in module.nodes.iter_enumerated() {
        match node.kind {
            NodeKind::Prim(
                PrimOp::AtomWrap(s)
                | PrimOp::AtomIs(s)
                | PrimOp::RecordGet(s)
                | PrimOp::RecordWith(s),
            )
            | NodeKind::PortCall { port: s, .. } => syms.record(s),
            NodeKind::ElseHandle { arms, .. } => {
                for arm in module.else_arms(arms).unwrap_or(&[]) {
                    syms.record(arm.atom);
                }
            }
            _ => {}
        }
    }
    for (_, func) in module.funcs.iter_enumerated() {
        syms.record(func.name);
    }
    collect_keypath_syms(module, syms);
    collect_remap_syms(module, syms);
}

fn collect_type_syms(root: &ZirType, syms: &mut SymEncoder) {
    let mut stack: Vec<&ZirType> = vec![root];
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::Atom(Some(s)) | ZirType::State(s) => syms.record(*s),
            ZirType::Tuple(xs) | ZirType::Union(xs) => {
                for x in xs.iter().rev() {
                    stack.push(x);
                }
            }
            ZirType::Record(fields) => {
                for (name, fty) in fields.iter().rev() {
                    syms.record(*name);
                    stack.push(fty);
                }
            }
            ZirType::Array(elem) | ZirType::Set(elem) | ZirType::Range(elem) => stack.push(elem),
            ZirType::Map(k, v) => {
                stack.push(v);
                stack.push(k);
            }
            ZirType::Function { params, results } => {
                for r in results.iter().rev() {
                    stack.push(r);
                }
                for p in params.iter().rev() {
                    stack.push(p);
                }
            }
            _ => {}
        }
    }
}

fn write_sym_table(out: &mut Vec<u8>, syms: &SymEncoder, interner: &Interner) {
    write_len(out, syms.order.len());
    for &sym in &syms.order {
        write_bytes_prefixed(out, interner.resolve_or_empty(sym).as_bytes());
    }
}

fn write_consts(out: &mut Vec<u8>, module: &ZirModule, syms: &SymEncoder) {
    write_len(out, module.consts.len());
    for (_, val) in module.consts.iter_enumerated() {
        write_const_val(out, val, syms);
    }
}

pub(crate) fn write_const_val(out: &mut Vec<u8>, val: &ConstVal, syms: &SymEncoder) {
    match val {
        ConstVal::Unit => out.push(0),
        ConstVal::Bool(b) => {
            out.push(1);
            out.push(u8::from(*b));
        }
        ConstVal::Int(i) => {
            out.push(2);
            write_int(out, i);
        }
        ConstVal::Rat(r) => {
            out.push(3);
            write_int(out, r.num_ref());
            write_int(out, r.den_ref());
        }
        ConstVal::F64(f) => {
            out.push(4);
            write_u64(out, f.to_bits());
        }
        ConstVal::F32(f) => {
            out.push(5);
            write_u32(out, f.to_bits());
        }
        ConstVal::Str(s) => {
            out.push(6);
            write_bytes_prefixed(out, s.as_bytes());
        }
        ConstVal::Bytes(b) => {
            out.push(7);
            write_bytes_prefixed(out, b);
        }
        ConstVal::Atom(sym) => {
            out.push(8);
            write_u32(out, syms.lookup(*sym));
        }
    }
}

fn write_values(out: &mut Vec<u8>, module: &ZirModule, syms: &SymEncoder) {
    write_len(out, module.values.len());
    for (vid, def) in module.values.iter_enumerated() {
        write_u32(out, def.region.0);
        match def.origin {
            ValueOrigin::RegionParam { region, index } => {
                out.push(0);
                write_u32(out, region.0);
                write_u32(out, index);
            }
            ValueOrigin::NodeOutput { node, index } => {
                out.push(1);
                write_u32(out, node.0);
                write_u32(out, index);
            }
        }
        write_opt_u32(out, def.name.map(|s| syms.lookup(s)));
        if let Some(fact) = module.edge_fact(vid) {
            write_edge_fact(out, fact, syms);
        }
    }
}

fn write_edge_fact(out: &mut Vec<u8>, fact: &EdgeFact, syms: &SymEncoder) {
    write_type(out, &fact.ty, syms);
    match &fact.domain {
        None => out.push(0),
        Some(dom) => {
            out.push(1);
            write_domain(out, dom);
        }
    }
    match fact.alias {
        AliasClass::Unknown => out.push(0),
        AliasClass::Unique => out.push(1),
        AliasClass::Shared => out.push(2),
        AliasClass::Borrowed => out.push(3),
        AliasClass::Region(rid) => {
            out.push(4);
            write_u32(out, rid.0);
        }
    }
    out.push(match fact.purity {
        Purity::Pure => 0,
        Purity::ReadOnly => 1,
        Purity::Impure => 2,
    });
    match fact.cost {
        CostHint::Unknown => out.push(0),
        CostHint::Constant(c) => {
            out.push(1);
            write_u64(out, c);
        }
        CostHint::Linear => out.push(2),
        CostHint::LinearLog => out.push(3),
        CostHint::Bounded { work, alloc_bytes } => {
            out.push(4);
            write_u64(out, work);
            write_u64(out, alloc_bytes);
        }
        CostHint::WorkSpan {
            work_lb,
            work_ub,
            depth_ub,
            alloc_bytes_ub,
            super_constant,
        } => {
            out.push(5);
            write_u64(out, work_lb);
            write_u64(out, work_ub);
            write_u64(out, depth_ub);
            write_u64(out, alloc_bytes_ub);
            out.push(u8::from(super_constant));
        }
    }
    match fact.fact_addr {
        None => out.push(0),
        Some(addr) => {
            out.push(1);
            out.extend_from_slice(addr.0.as_bytes());
        }
    }
}

fn write_domain(out: &mut Vec<u8>, dom: &DomainSummary) {
    out.push(u8::from(dom.is_bottom));
    match &dom.interval {
        None => out.push(0),
        Some(iv) => {
            out.push(1);
            write_opt_int(out, iv.lo.as_ref());
            write_opt_int(out, iv.hi.as_ref());
        }
    }
    match &dom.congruence {
        None => out.push(0),
        Some(c) => {
            out.push(1);
            write_int(out, &c.rem);
            write_int(out, &c.modulus);
        }
    }
    match &dom.finite_set {
        None => out.push(0),
        Some(set) => {
            out.push(1);
            write_len(out, set.len());
            for item in set {
                write_int(out, item);
            }
        }
    }
}

fn write_type(out: &mut Vec<u8>, root: &ZirType, syms: &SymEncoder) {
    let mut stack: Vec<&ZirType> = vec![root];
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::Unknown => out.push(0),
            ZirType::Unit => out.push(1),
            ZirType::Bool => out.push(2),
            ZirType::Int => out.push(3),
            ZirType::Rat => out.push(4),
            ZirType::F64 => out.push(5),
            ZirType::F32 => out.push(6),
            ZirType::Str => out.push(7),
            ZirType::Bytes => out.push(8),
            ZirType::Atom(opt) => {
                out.push(9);
                write_opt_u32(out, opt.map(|s| syms.lookup(s)));
            }
            ZirType::State(sym) => {
                out.push(10);
                write_u32(out, syms.lookup(*sym));
            }
            ZirType::Tuple(xs) => {
                out.push(11);
                write_len(out, xs.len());
                for x in xs.iter().rev() {
                    stack.push(x);
                }
            }
            ZirType::Array(elem) => {
                out.push(12);
                stack.push(elem);
            }
            ZirType::Function { params, results } => {
                out.push(13);
                write_len(out, params.len());
                write_len(out, results.len());
                for r in results.iter().rev() {
                    stack.push(r);
                }
                for p in params.iter().rev() {
                    stack.push(p);
                }
            }
            ZirType::Union(xs) => {
                out.push(14);
                write_len(out, xs.len());
                for x in xs.iter().rev() {
                    stack.push(x);
                }
            }
            ZirType::Record(fields) => {
                out.push(15);
                write_len(out, fields.len());
                for (name, _) in fields {
                    write_u32(out, syms.lookup(*name));
                }
                for (_, fty) in fields.iter().rev() {
                    stack.push(fty);
                }
            }
            ZirType::Map(k, v) => {
                out.push(16);
                stack.push(v);
                stack.push(k);
            }
            ZirType::Set(elem) => {
                out.push(17);
                stack.push(elem);
            }
            ZirType::Range(elem) => {
                out.push(18);
                stack.push(elem);
            }
        }
    }
}
