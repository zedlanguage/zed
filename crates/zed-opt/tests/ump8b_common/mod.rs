//! ZIR pipeline builders for UMP-8B 3-stage and 4-stage codec fusion tests.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirModule, ZirType,
};

type Res<T> = Result<T, Box<dyn Error>>;
fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn fby() -> EdgeFact {
    EdgeFact::typed(ZirType::Bytes)
}
fn frec(a: SymId, b: SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Record(vec![(a, ZirType::Int), (b, ZirType::Int)]))
}
fn farr(elem: ZirType) -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(elem)))
}

struct B(ModuleBuilder);
impl B {
    fn new() -> Self {
        Self(ModuleBuilder::new())
    }
    fn c(&mut self, r: RegionId, v: i64) -> Res<ValueId> {
        Ok(self
            .0
            .emit_const(r, ConstVal::Int(Int::from(v)), fi(), Span::synthetic())?
            .1)
    }
    fn atom(&mut self, r: RegionId, s: SymId) -> Res<ValueId> {
        let f = EdgeFact::typed(ZirType::Atom(Some(s)));
        Ok(self
            .0
            .emit_const(r, ConstVal::Atom(s), f, Span::synthetic())?
            .1)
    }
    fn p(&mut self, r: RegionId, op: PrimOp, ins: &[ValueId], f: EdgeFact) -> Res<ValueId> {
        Ok(self.0.emit_prim(r, op, ins, f, Span::synthetic())?.1)
    }
    fn reg(&mut self, k: RegionKind, fs: &[EdgeFact]) -> Res<(RegionId, Vec<ValueId>)> {
        let ps: Vec<ParamSpec> = fs.iter().cloned().map(ParamSpec::new).collect();
        Ok(self.0.create_region(k, &ps)?)
    }
    fn br(&mut self) -> Res<RegionId> {
        Ok(self.0.create_region(RegionKind::GammaBranch, &[])?.0)
    }
    fn res(&mut self, r: RegionId, vs: &[ValueId]) -> Res<()> {
        Ok(self.0.set_region_results(r, vs)?)
    }
    fn gam(
        &mut self,
        r: RegionId,
        c: ValueId,
        f: RegionId,
        t: RegionId,
        fs: &[EdgeFact],
    ) -> Res<Vec<ValueId>> {
        Ok(self
            .0
            .emit_gamma(r, c, &[], &[f, t], fs, Span::synthetic())?
            .1)
    }
    #[expect(clippy::too_many_arguments, reason = "test ZIR builder helper")]
    fn gtheta(
        &mut self,
        r: RegionId,
        len: ValueId,
        c0: ValueId,
        body: RegionId,
        inits: &[ValueId],
        fs: &[EdgeFact],
        slot: usize,
        empty: ValueId,
    ) -> Res<ValueId> {
        let ok = self.p(r, PrimOp::Gt, &[len, c0], fb())?;
        let (gf, gt) = (self.br()?, self.br()?);
        self.res(gf, &[empty])?;
        let t = self
            .0
            .emit_node(gt, NodeKind::Theta { body }, inits, fs, Span::synthetic())?
            .1;
        self.res(gt, &[t[slot]])?;
        Ok(self.gam(r, ok, gf, gt, &[fs[slot].clone()])?[0])
    }
    fn entry(
        &mut self,
        payload: Option<&[u8]>,
    ) -> Res<(RegionId, ValueId, ValueId, ValueId, ValueId, ValueId)> {
        let fs = if payload.is_some() {
            vec![]
        } else {
            vec![fby()]
        };
        let (mr, mp) = self.reg(RegionKind::Function, &fs)?;
        let raw = match payload {
            Some(bs) => {
                self.0
                    .emit_const(mr, ConstVal::Bytes(bs.to_vec()), fby(), Span::synthetic())?
                    .1
            }
            None => mp[0],
        };
        let (c0, c1) = (self.c(mr, 0)?, self.c(mr, 1)?);
        let len = self.p(mr, PrimOp::BytesLen, &[raw], fi())?;
        let eb = self.p(mr, PrimOp::BytesMake, &[], fby())?;
        Ok((mr, raw, c0, c1, len, eb))
    }
    #[expect(clippy::too_many_arguments, reason = "test ZIR builder helper")]
    fn pair_rec(
        &mut self,
        mr: RegionId,
        src: ValueId,
        c0: ValueId,
        c1: ValueId,
        f0: SymId,
        f1: SymId,
        rf: &EdgeFact,
        af: &EdgeFact,
    ) -> Res<ValueId> {
        let (k0, k1) = (self.atom(mr, f0)?, self.atom(mr, f1)?);
        let er = self.p(mr, PrimOp::ArrayMake, &[], af.clone())?;
        let slen = self.p(mr, PrimOp::BytesLen, &[src], fi())?;
        let stf = [fi(), fi(), fi(), af.clone()];
        let (sb, sp) = self.reg(RegionKind::ThetaBody, &stf)?;
        let bv = self.p(sb, PrimOp::BytesGet, &[src, sp[0]], fi())?;
        let hf = self.p(sb, PrimOp::Eq, &[sp[1], c1], fb())?;
        let (sf, st) = (self.br()?, self.br()?);
        self.res(sf, &[c1, bv, sp[3]])?;
        let rec = self.p(st, PrimOp::RecordMake, &[k0, sp[2], k1, bv], rf.clone())?;
        let pr = self.p(st, PrimOp::ArrayPush, &[sp[3], rec], af.clone())?;
        self.res(st, &[c0, c0, pr])?;
        let sg = self.gam(sb, hf, sf, st, &[fi(), fi(), af.clone()])?;
        let ni = self.p(sb, PrimOp::Add, &[sp[0], c1], fi())?;
        let go = self.p(sb, PrimOp::Lt, &[ni, slen], fb())?;
        self.res(sb, &[go, ni, sg[0], sg[1], sg[2]])?;
        self.gtheta(mr, slen, c0, sb, &[c0, c0, c0, er], &stf, 3, er)
    }
    fn hex_nib(&mut self, r: RegionId, ch: ValueId, c: &[ValueId; 6]) -> Res<ValueId> {
        let g0 = self.p(r, PrimOp::Ge, &[ch, c[1]], fb())?;
        let l9 = self.p(r, PrimOp::Le, &[ch, c[2]], fb())?;
        let dig = self.p(r, PrimOp::And, &[g0, l9], fb())?;
        let (df, dt) = (self.br()?, self.br()?);
        let ga = self.p(df, PrimOp::Ge, &[ch, c[4]], fb())?;
        let lf = self.p(df, PrimOp::Le, &[ch, c[5]], fb())?;
        let hx = self.p(df, PrimOp::And, &[ga, lf], fb())?;
        let (hf, ht) = (self.br()?, self.br()?);
        self.res(hf, &[c[0]])?;
        let hv = self.p(ht, PrimOp::Sub, &[ch, c[3]], fi())?;
        self.res(ht, &[hv])?;
        let ho = self.gam(df, hx, hf, ht, &[fi()])?[0];
        self.res(df, &[ho])?;
        let dv = self.p(dt, PrimOp::Sub, &[ch, c[1]], fi())?;
        self.res(dt, &[dv])?;
        Ok(self.gam(r, dig, df, dt, &[fi()])?[0])
    }
    fn finish_main(mut self, name: SymId, mr: RegionId, out: ValueId) -> Res<ZirModule> {
        self.res(mr, &[out])?;
        let fid = self.0.add_function(name, mr, true, Span::synthetic())?;
        self.0.set_entry(fid);
        Ok(self.0.finish())
    }
}

pub fn build_3stage_hex_tlv(
    interner: &mut Interner,
    payload: Option<&[u8]>,
    esc: bool,
) -> Res<ZirModule> {
    let (fm, st, sv) = (
        interner.intern("main"),
        interner.intern("tag"),
        interner.intern("val"),
    );
    let (rf, af) = (frec(st, sv), farr(frec(st, sv).ty));
    let mut b = B::new();
    let (mr, raw, c0, c1, rlen, eb) = b.entry(payload)?;
    let c16 = b.c(mr, 16)?;
    let hc = [
        c0,
        b.c(mr, 48)?,
        b.c(mr, 57)?,
        b.c(mr, 87)?,
        b.c(mr, 97)?,
        b.c(mr, 102)?,
    ];
    let stf = [fi(), fi(), fi(), fby()];
    let (s1b, s1p) = b.reg(RegionKind::ThetaBody, &stf)?;
    let ch = b.p(s1b, PrimOp::BytesGet, &[raw, s1p[0]], fi())?;
    let nib = b.hex_nib(s1b, ch, &hc)?;
    let is_lo = b.p(s1b, PrimOp::Eq, &[s1p[1], c1], fb())?;
    let (s1f, s1t) = (b.br()?, b.br()?);
    b.res(s1f, &[c1, nib, s1p[3]])?;
    let hi16 = b.p(s1t, PrimOp::Mul, &[s1p[2], c16], fi())?;
    let bv = b.p(s1t, PrimOp::Add, &[hi16, nib], fi())?;
    let ob = b.p(s1t, PrimOp::BytesMake, &[bv], fby())?;
    let nb = b.p(s1t, PrimOp::BytesConcat, &[s1p[3], ob], fby())?;
    b.res(s1t, &[c0, c0, nb])?;
    let s1g = b.gam(s1b, is_lo, s1f, s1t, &[fi(), fi(), fby()])?;
    let i1 = b.p(s1b, PrimOp::Add, &[s1p[0], c1], fi())?;
    let g1 = b.p(s1b, PrimOp::Lt, &[i1, rlen], fb())?;
    b.res(s1b, &[g1, i1, s1g[0], s1g[1], s1g[2]])?;
    let dec = b.gtheta(mr, rlen, c0, s1b, &[c0, c0, c0, eb], &stf, 3, eb)?;
    let recs = b.pair_rec(mr, dec, c0, c1, st, sv, &rf, &af)?;
    let r2len = b.p(mr, PrimOp::ArrayLen, &[recs], fi())?;
    let (s3b, s3p) = b.reg(RegionKind::ThetaBody, &[fi(), fi()])?;
    let it = b.p(s3b, PrimOp::ArrayGet, &[recs, s3p[0]], rf)?;
    let rt = b.p(s3b, PrimOp::RecordGet(st), &[it], fi())?;
    let rv = b.p(s3b, PrimOp::RecordGet(sv), &[it], fi())?;
    let t1 = b.p(s3b, PrimOp::Eq, &[rt, c1], fb())?;
    let (s3f, s3t) = (b.br()?, b.br()?);
    b.res(s3f, &[s3p[1]])?;
    let add = b.p(s3t, PrimOp::Add, &[s3p[1], rv], fi())?;
    b.res(s3t, &[add])?;
    let ns = b.gam(s3b, t1, s3f, s3t, &[fi()])?[0];
    let i3 = b.p(s3b, PrimOp::Add, &[s3p[0], c1], fi())?;
    let g3 = b.p(s3b, PrimOp::Lt, &[i3, r2len], fb())?;
    b.res(s3b, &[g3, i3, ns])?;
    let tot = b.gtheta(mr, r2len, c0, s3b, &[c0, c0], &[fi(), fi()], 1, c0)?;
    let out = if esc {
        let ex = b.p(mr, PrimOp::BytesLen, &[dec], fi())?;
        b.p(mr, PrimOp::Add, &[tot, ex], fi())?
    } else {
        tot
    };
    b.finish_main(fm, mr, out)
}

pub fn build_4stage_rle_csv(interner: &mut Interner, payload: Option<&[u8]>) -> Res<ZirModule> {
    let (fm, sk, sv) = (
        interner.intern("main"),
        interner.intern("k"),
        interner.intern("v"),
    );
    let (rf, af) = (frec(sk, sv), farr(frec(sk, sv).ty));
    let mut b = B::new();
    let (mr, raw, c0, c1, rlen, eb) = b.entry(payload)?;
    let c10 = b.c(mr, 10)?;
    let er2 = b.p(mr, PrimOp::ArrayMake, &[], af.clone())?;
    let stf = [fi(), fi(), fi(), fby()];
    let (s1b, s1p) = b.reg(RegionKind::ThetaBody, &stf)?;
    let bv = b.p(s1b, PrimOp::BytesGet, &[raw, s1p[0]], fi())?;
    let iv = b.p(s1b, PrimOp::Eq, &[s1p[1], c1], fb())?;
    let (s1f, s1t) = (b.br()?, b.br()?);
    b.res(s1f, &[c1, bv, s1p[3]])?;
    let (ib, ip) = b.reg(RegionKind::ThetaBody, &[fi(), fby()])?;
    let ob = b.p(ib, PrimOp::BytesMake, &[bv], fby())?;
    let pb = b.p(ib, PrimOp::BytesConcat, &[ip[1], ob], fby())?;
    let ik = b.p(ib, PrimOp::Add, &[ip[0], c1], fi())?;
    let igo = b.p(ib, PrimOp::Lt, &[ik, s1p[2]], fb())?;
    b.res(ib, &[igo, ik, pb])?;
    let exb = b.gtheta(
        s1t,
        s1p[2],
        c0,
        ib,
        &[c0, s1p[3]],
        &[fi(), fby()],
        1,
        s1p[3],
    )?;
    b.res(s1t, &[c0, c0, exb])?;
    let s1g = b.gam(s1b, iv, s1f, s1t, &[fi(), fi(), fby()])?;
    let i1 = b.p(s1b, PrimOp::Add, &[s1p[0], c1], fi())?;
    let g1 = b.p(s1b, PrimOp::Lt, &[i1, rlen], fb())?;
    b.res(s1b, &[g1, i1, s1g[0], s1g[1], s1g[2]])?;
    let exp = b.gtheta(mr, rlen, c0, s1b, &[c0, c0, c0, eb], &stf, 3, eb)?;
    let parsed = b.pair_rec(mr, exp, c0, c1, sk, sv, &rf, &af)?;

    let plen = b.p(mr, PrimOp::ArrayLen, &[parsed], fi())?;
    let (s3b, s3p) = b.reg(RegionKind::ThetaBody, &[fi(), af.clone()])?;
    let it = b.p(s3b, PrimOp::ArrayGet, &[parsed, s3p[0]], rf.clone())?;
    let rk = b.p(s3b, PrimOp::RecordGet(sk), &[it], fi())?;
    let keep = b.p(s3b, PrimOp::Gt, &[rk, c10], fb())?;
    let (s3f, s3t) = (b.br()?, b.br()?);
    b.res(s3f, &[s3p[1]])?;
    let kp = b.p(s3t, PrimOp::ArrayPush, &[s3p[1], it], af.clone())?;
    b.res(s3t, &[kp])?;
    let s3g = b.gam(s3b, keep, s3f, s3t, std::slice::from_ref(&af))?[0];
    let i3 = b.p(s3b, PrimOp::Add, &[s3p[0], c1], fi())?;
    let g3 = b.p(s3b, PrimOp::Lt, &[i3, plen], fb())?;
    b.res(s3b, &[g3, i3, s3g])?;
    let filt = b.gtheta(mr, plen, c0, s3b, &[c0, er2], &[fi(), af], 1, er2)?;

    let flen = b.p(mr, PrimOp::ArrayLen, &[filt], fi())?;
    let (s4b, s4p) = b.reg(RegionKind::ThetaBody, &[fi(), fi()])?;
    let fit = b.p(s4b, PrimOp::ArrayGet, &[filt, s4p[0]], rf)?;
    let rv = b.p(s4b, PrimOp::RecordGet(sv), &[fit], fi())?;
    let ns = b.p(s4b, PrimOp::Add, &[s4p[1], rv], fi())?;
    let i4 = b.p(s4b, PrimOp::Add, &[s4p[0], c1], fi())?;
    let g4 = b.p(s4b, PrimOp::Lt, &[i4, flen], fb())?;
    b.res(s4b, &[g4, i4, ns])?;
    let tot = b.gtheta(mr, flen, c0, s4b, &[c0, c0], &[fi(), fi()], 1, c0)?;
    b.finish_main(fm, mr, tot)
}
