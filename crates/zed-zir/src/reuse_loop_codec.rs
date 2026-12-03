//! Framed `Domain::Zir` α-invariant BLAKE3-256 content addressing and strictly
//! iterative, bounds-checked anti-OOM binary codec for [`ReuseLoopPlan`].

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;

use crate::hash::alpha_hash_module;
use crate::ir::{FuncId, NodeId, RegionId, ValueId, ZirModule};
use crate::rc_reuse::{ReuseLayout, ReuseSizeClass};

use super::{
    ClosureAllocMode, FrameCallableSite, FuncEscapeSummary, REFCOUNT_FRAME, ReuseDispatchKind,
    ReuseLoopError, ReuseLoopPlan, ReuseLoopStats, ReuseScope, ReuseSitePlan, TrmcHoleOp,
    TrmcLoweredFunc, compute_stats,
};

/// Magic bytes identifying a canonical [`ReuseLoopPlan`] binary payload.
pub const REUSE_LOOP_CODEC_MAGIC: [u8; 4] = *b"ZRLP";

/// Current binary schema version for [`ReuseLoopPlan`].
pub const REUSE_LOOP_CODEC_VERSION: u16 = 1;

/// Domain-separation version tag for [`ReuseLoopPlan`] BLAKE3 digests.
pub const REUSE_LOOP_HASH_TAG: &str = "zed.zir.reuse_loop.v1";

/// Computes the α-invariant framed BLAKE3-256 digest of `plan` bound to
/// `module`'s α-invariant digest under `Domain::Zir`.
pub fn compute_reuse_loop_digest(
    plan: &ReuseLoopPlan,
    module: &ZirModule,
    interner: &Interner,
) -> Result<Digest, ReuseLoopError> {
    let mod_digest = alpha_hash_module(module, interner)?;
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(REUSE_LOOP_HASH_TAG);
    h.write_bytes(mod_digest.as_bytes());
    hash_reuse_sites(&mut h, &plan.reuse_sites);
    hash_trmc_and_escapes(
        &mut h,
        &plan.trmc_funcs,
        &plan.func_escapes,
        &plan.closure_sites,
    );
    Ok(h.finish())
}

fn hash_reuse_sites(h: &mut Hasher, sites: &[ReuseSitePlan]) {
    let mut reuse_keys: Vec<_> = sites
        .iter()
        .map(|s| {
            (
                s.scope.tag(),
                s.dispatch.tag(),
                layout_pair(s.from_layout),
                layout_pair(s.target_layout),
                size_class_pair(s.size_class),
                u8::from(s.composes_with_dismantle),
                u8::from(s.respects_restitution),
            )
        })
        .collect();
    reuse_keys.sort_unstable();
    h.write_u64(reuse_keys.len() as u64);
    for (sc, di, fl, tl, sz, dis, rest) in reuse_keys {
        h.write_u8(sc);
        h.write_u8(di);
        h.write_u8(fl.0);
        h.write_u32(fl.1);
        h.write_u8(tl.0);
        h.write_u32(tl.1);
        h.write_u8(sz.0);
        h.write_u32(sz.1);
        h.write_u8(dis);
        h.write_u8(rest);
    }
}

fn hash_trmc_and_escapes(
    h: &mut Hasher,
    trmc_funcs: &[TrmcLoweredFunc],
    func_escapes: &[FuncEscapeSummary],
    closure_sites: &[FrameCallableSite],
) {
    let mut trmc_keys: Vec<_> = trmc_funcs
        .iter()
        .map(|t| {
            (
                layout_pair(t.constructor_layout),
                t.hole_field_index,
                t.zero_init_op.tag(),
                t.write_hole_op.tag(),
                u8::from(t.abort_drop_safe),
            )
        })
        .collect();
    trmc_keys.sort_unstable();
    h.write_u64(trmc_keys.len() as u64);
    for (cl, hi, zi, wh, ds) in trmc_keys {
        h.write_u8(cl.0);
        h.write_u32(cl.1);
        h.write_u32(hi);
        h.write_u8(zi);
        h.write_u8(wh);
        h.write_u8(ds);
    }

    let mut esc_keys: Vec<_> = func_escapes
        .iter()
        .map(|e| (e.param_count, e.nonescaping_fn_params))
        .collect();
    esc_keys.sort_unstable();
    h.write_u64(esc_keys.len() as u64);
    for (pc, mask) in esc_keys {
        h.write_u32(pc);
        h.write_u64(mask);
    }

    let mut clo_keys: Vec<_> = closure_sites
        .iter()
        .map(|c| (c.alloc_mode.tag(), u8::from(c.refcount_sentinel.is_some())))
        .collect();
    clo_keys.sort_unstable();
    h.write_u64(clo_keys.len() as u64);
    for (mode, has_sent) in clo_keys {
        h.write_u8(mode);
        h.write_u8(has_sent);
    }
}

/// Encodes `plan` into a canonical versioned binary byte vector (strictly iterative).
#[must_use]
pub fn encode_reuse_loop_plan(plan: &ReuseLoopPlan) -> Vec<u8> {
    let mut buf = Vec::with_capacity(128);
    buf.extend_from_slice(&REUSE_LOOP_CODEC_MAGIC);
    buf.extend_from_slice(&REUSE_LOOP_CODEC_VERSION.to_le_bytes());

    push_u32(&mut buf, plan.reuse_sites.len());
    for s in &plan.reuse_sites {
        push_raw_u32(&mut buf, s.region.0);
        push_raw_u32(&mut buf, s.from.0);
        push_raw_u32(&mut buf, s.target_node.0);
        encode_layout(&mut buf, s.from_layout);
        encode_layout(&mut buf, s.target_layout);
        encode_size_class(&mut buf, s.size_class);
        buf.push(s.scope.tag());
        buf.push(s.dispatch.tag());
        buf.push(u8::from(s.composes_with_dismantle));
        buf.push(u8::from(s.respects_restitution));
    }

    push_u32(&mut buf, plan.trmc_funcs.len());
    for t in &plan.trmc_funcs {
        push_raw_u32(&mut buf, t.func.0);
        push_raw_u32(&mut buf, t.theta_node.0);
        encode_layout(&mut buf, t.constructor_layout);
        push_raw_u32(&mut buf, t.hole_field_index);
        buf.push(t.zero_init_op.tag());
        buf.push(t.write_hole_op.tag());
        buf.push(u8::from(t.abort_drop_safe));
    }

    push_u32(&mut buf, plan.func_escapes.len());
    for e in &plan.func_escapes {
        push_raw_u32(&mut buf, e.func.0);
        push_raw_u32(&mut buf, e.param_count);
        buf.extend_from_slice(&e.nonescaping_fn_params.to_le_bytes());
    }

    push_u32(&mut buf, plan.closure_sites.len());
    for c in &plan.closure_sites {
        push_raw_u32(&mut buf, c.region.0);
        push_raw_u32(&mut buf, c.lambda_node.0);
        push_raw_u32(&mut buf, c.lambda_value.0);
        buf.push(c.alloc_mode.tag());
        buf.push(u8::from(c.refcount_sentinel.is_some()));
    }

    buf.extend_from_slice(plan.digest.as_bytes());
    buf
}

/// Decodes a [`ReuseLoopPlan`] from canonical binary bytes with strict
/// anti-OOM length bounds, tag validation, and trailing-byte rejection.
pub fn decode_reuse_loop_plan(bytes: &[u8]) -> Result<ReuseLoopPlan, ReuseLoopError> {
    let mut r = BinReader::new(bytes);
    if r.read_bytes(4)? != REUSE_LOOP_CODEC_MAGIC {
        return Err(codec_err("bad magic header"));
    }
    if r.read_u16()? != REUSE_LOOP_CODEC_VERSION {
        return Err(codec_err("unsupported version"));
    }
    let reuse_sites = decode_reuse_sites(&mut r)?;
    let trmc_funcs = decode_trmc_funcs(&mut r)?;
    let func_escapes = decode_func_escapes(&mut r)?;
    let closure_sites = decode_closure_sites(&mut r)?;
    let d_bytes = r.read_bytes(32)?;
    let mut arr = [0u8; 32];
    arr.copy_from_slice(d_bytes);
    if !r.is_eof() {
        return Err(codec_err("unexpected trailing bytes"));
    }
    let stats: ReuseLoopStats = compute_stats(&reuse_sites, &trmc_funcs, &closure_sites);
    Ok(ReuseLoopPlan {
        reuse_sites,
        trmc_funcs,
        func_escapes,
        closure_sites,
        stats,
        digest: Digest::from_bytes(arr),
    })
}

fn decode_reuse_sites(r: &mut BinReader<'_>) -> Result<Vec<ReuseSitePlan>, ReuseLoopError> {
    let len = r.read_bounded_len(31)?;
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        let b = r.read_bytes(31)?;
        let region = RegionId(le_u32(&b[0..4]));
        let from = ValueId(le_u32(&b[4..8]));
        let target_node = NodeId(le_u32(&b[8..12]));
        let from_layout = decode_layout_bytes(b[12], le_u32(&b[13..17]))?;
        let target_layout = decode_layout_bytes(b[17], le_u32(&b[18..22]))?;
        let size_class = decode_size_class_bytes(b[22], le_u32(&b[23..27]))?;
        let Some(scope) = ReuseScope::from_tag(b[27]) else {
            return Err(codec_err("bad scope tag"));
        };
        let Some(dispatch) = ReuseDispatchKind::from_tag(b[28]) else {
            return Err(codec_err("bad dispatch tag"));
        };
        let composes_with_dismantle = decode_bool_byte(b[29])?;
        let respects_restitution = decode_bool_byte(b[30])?;
        out.push(ReuseSitePlan {
            region,
            from,
            target_node,
            from_layout,
            target_layout,
            size_class,
            scope,
            dispatch,
            composes_with_dismantle,
            respects_restitution,
        });
    }
    Ok(out)
}

fn decode_trmc_funcs(r: &mut BinReader<'_>) -> Result<Vec<TrmcLoweredFunc>, ReuseLoopError> {
    let len = r.read_bounded_len(20)?;
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        let b = r.read_bytes(20)?;
        let func = FuncId(le_u32(&b[0..4]));
        let theta_node = NodeId(le_u32(&b[4..8]));
        let constructor_layout = decode_layout_bytes(b[8], le_u32(&b[9..13]))?;
        let hole_field_index = le_u32(&b[13..17]);
        let Some(zero_init_op) = TrmcHoleOp::from_tag(b[17]) else {
            return Err(codec_err("bad zero_init_op tag"));
        };
        let Some(write_hole_op) = TrmcHoleOp::from_tag(b[18]) else {
            return Err(codec_err("bad write_hole_op tag"));
        };
        let abort_drop_safe = decode_bool_byte(b[19])?;
        out.push(TrmcLoweredFunc {
            func,
            theta_node,
            constructor_layout,
            hole_field_index,
            zero_init_op,
            write_hole_op,
            abort_drop_safe,
        });
    }
    Ok(out)
}

fn decode_func_escapes(r: &mut BinReader<'_>) -> Result<Vec<FuncEscapeSummary>, ReuseLoopError> {
    let len = r.read_bounded_len(16)?;
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        let b = r.read_bytes(16)?;
        out.push(FuncEscapeSummary {
            func: FuncId(le_u32(&b[0..4])),
            param_count: le_u32(&b[4..8]),
            nonescaping_fn_params: le_u64(&b[8..16]),
        });
    }
    Ok(out)
}

fn decode_closure_sites(r: &mut BinReader<'_>) -> Result<Vec<FrameCallableSite>, ReuseLoopError> {
    let len = r.read_bounded_len(14)?;
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        let b = r.read_bytes(14)?;
        let region = RegionId(le_u32(&b[0..4]));
        let lambda_node = NodeId(le_u32(&b[4..8]));
        let lambda_value = ValueId(le_u32(&b[8..12]));
        let Some(alloc_mode) = ClosureAllocMode::from_tag(b[12]) else {
            return Err(codec_err("bad closure mode"));
        };
        let refcount_sentinel = decode_bool_byte(b[13])?.then_some(REFCOUNT_FRAME);
        out.push(FrameCallableSite {
            region,
            lambda_node,
            lambda_value,
            alloc_mode,
            refcount_sentinel,
        });
    }
    Ok(out)
}

const fn layout_pair(layout: ReuseLayout) -> (u8, u32) {
    match layout {
        ReuseLayout::Tuple(n) => (1, n),
        ReuseLayout::Array(n) => (2, n),
        ReuseLayout::AtomPayload => (3, 1),
        ReuseLayout::Closure(n) => (4, n),
        ReuseLayout::Range => (5, 0),
    }
}

const fn size_class_pair(sc: ReuseSizeClass) -> (u8, u32) {
    match sc {
        ReuseSizeClass::WordSeq(n) => (1, n),
        ReuseSizeClass::ClosureWords(n) => (2, n),
        ReuseSizeClass::Range => (3, 0),
    }
}

fn encode_layout(buf: &mut Vec<u8>, layout: ReuseLayout) {
    let (tag, n) = layout_pair(layout);
    buf.push(tag);
    push_raw_u32(buf, n);
}

fn encode_size_class(buf: &mut Vec<u8>, sc: ReuseSizeClass) {
    let (tag, n) = size_class_pair(sc);
    buf.push(tag);
    push_raw_u32(buf, n);
}

const fn decode_layout_bytes(tag: u8, n: u32) -> Result<ReuseLayout, ReuseLoopError> {
    match tag {
        1 => Ok(ReuseLayout::Tuple(n)),
        2 => Ok(ReuseLayout::Array(n)),
        3 if n == 1 => Ok(ReuseLayout::AtomPayload),
        4 => Ok(ReuseLayout::Closure(n)),
        5 if n == 0 => Ok(ReuseLayout::Range),
        _ => Err(codec_err("invalid ReuseLayout tag or payload")),
    }
}

const fn decode_size_class_bytes(tag: u8, n: u32) -> Result<ReuseSizeClass, ReuseLoopError> {
    match tag {
        1 => Ok(ReuseSizeClass::WordSeq(n)),
        2 => Ok(ReuseSizeClass::ClosureWords(n)),
        3 if n == 0 => Ok(ReuseSizeClass::Range),
        _ => Err(codec_err("invalid ReuseSizeClass tag or payload")),
    }
}

const fn decode_bool_byte(b: u8) -> Result<bool, ReuseLoopError> {
    match b {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(codec_err("invalid boolean byte")),
    }
}

const fn le_u32(b: &[u8]) -> u32 {
    u32::from_le_bytes([b[0], b[1], b[2], b[3]])
}

const fn le_u64(b: &[u8]) -> u64 {
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

fn push_u32(buf: &mut Vec<u8>, len: usize) {
    push_raw_u32(buf, u32::try_from(len).unwrap_or(u32::MAX));
}

fn push_raw_u32(buf: &mut Vec<u8>, val: u32) {
    buf.extend_from_slice(&val.to_le_bytes());
}

const fn codec_err(reason: &'static str) -> ReuseLoopError {
    ReuseLoopError::Codec { reason }
}

struct BinReader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> BinReader<'a> {
    const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    const fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    const fn is_eof(&self) -> bool {
        self.pos == self.bytes.len()
    }

    fn read_bytes(&mut self, n: usize) -> Result<&'a [u8], ReuseLoopError> {
        let Some(slice) = self
            .pos
            .checked_add(n)
            .and_then(|e| self.bytes.get(self.pos..e))
        else {
            return Err(codec_err("unexpected end of buffer"));
        };
        self.pos += n;
        Ok(slice)
    }

    fn read_u16(&mut self) -> Result<u16, ReuseLoopError> {
        let b = self.read_bytes(2)?;
        Ok(u16::from_le_bytes([b[0], b[1]]))
    }

    fn read_u32(&mut self) -> Result<u32, ReuseLoopError> {
        Ok(le_u32(self.read_bytes(4)?))
    }

    fn read_bounded_len(&mut self, min_item_bytes: usize) -> Result<usize, ReuseLoopError> {
        let count = self.read_u32()? as usize;
        let needed = count.saturating_mul(min_item_bytes);
        if needed > self.remaining() {
            return Err(codec_err("declared element count exceeds remaining bytes"));
        }
        Ok(count)
    }
}
