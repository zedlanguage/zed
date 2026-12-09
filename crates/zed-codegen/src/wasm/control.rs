//! Structured control, including simultaneous loop-carried value transfers.
#![forbid(unsafe_code)]
use super::{
    WasmLowerError as Error,
    lower::{Function, Result, pool},
};
use std::fmt::Write as _;
use zed_zir::{IdSpan, JoinMode, NodeId, NodeKind, RegionId, ValueId};

impl Function<'_> {
    pub(super) fn control(
        &mut self,
        id: NodeId,
        kind: NodeKind,
        a: &[ValueId],
        out: &[ValueId],
    ) -> Result {
        match kind {
            NodeKind::Gamma { branches } => self.gamma(id, branches, a, out),
            NodeKind::Theta { body } => {
                let reg = &self.zir.regions.as_slice()[body.0 as usize];
                let cond = reg.results[0];
                let next = &reg.results[1..];
                self.assign(&reg.params, a);
                self.ins("loop");
                self.region(body)?;
                self.assign(out, next);
                self.get(cond);
                self.ins("call $truth");
                self.assign(&reg.params, out);
                self.ins("br_if 0 end");
                Ok(())
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                self.bind_region(body, a, out)?;
                let caught = self.zir.regions.as_slice()[body.0 as usize].results[0];
                self.ins("block");
                self.get(caught);
                self.ins("call $is_atom i32.eqz br_if 0");
                let mut args = vec![caught];
                args.extend_from_slice(a);
                for arm in pool(&self.zir.else_arm_pool, arms) {
                    self.get(caught);
                    self.ins("call $atom_tag");
                    self.word((u64::from(arm.atom.0) << 4) | 3);
                    self.ins("i64.eq if");
                    self.bind_region(arm.handler, &args, out)?;
                    self.ins("br 1 end");
                }
                if let Some(r) = default_arm {
                    self.bind_region(r, &args, out)?;
                }
                self.ins("end");
                Ok(())
            }
            NodeKind::ParBool {
                op,
                full_scan,
                branches,
            } => self.boolean(branches, op.absorbing_bool(), full_scan, a, out),
            NodeKind::ParFork {
                join_mode,
                fork_mode,
                branches,
                ..
            } => self.fork(
                id,
                branches,
                join_mode,
                &a[usize::from(fork_mode == zed_zir::ForkMode::Guarded)..],
                out,
            ),
            _ => Err(Error::Unsupported(id, kind)),
        }
    }
    fn fork(
        &mut self,
        id: NodeId,
        branches: IdSpan,
        join_mode: JoinMode,
        a: &[ValueId],
        out: &[ValueId],
    ) -> Result {
        let regions = pool(&self.zir.region_pool, branches);
        match join_mode {
            JoinMode::All => {
                self.ins("block");
                for (&r, v) in regions.iter().zip(out) {
                    self.bind_region(r, a, std::slice::from_ref(v))?;
                    self.get(*v);
                    self.ins("call $is_atom if");
                    self.broadcast(out, *v);
                    self.ins("br 1 end");
                }
                self.ins("end");
                Ok(())
            }
            JoinMode::CancelOnFalse | JoinMode::CancelOnTrue => {
                self.boolean(branches, join_mode == JoinMode::CancelOnTrue, false, a, out)
            }
            JoinMode::SpeculativeSelect => {
                let cond = regions[0];
                let arms = &regions[1..];
                self.assign(&self.zir.regions.as_slice()[cond.0 as usize].params, a);
                self.region(cond)?;
                let sel = self.zir.regions.as_slice()[cond.0 as usize].results[0];
                self.ins("block");
                self.get(sel);
                self.ins("call $is_atom if");
                self.broadcast(out, sel);
                self.ins("br 1 end");
                self.get(sel);
                self.ins("call $tag i32.const 2 i32.eq if");
                self.get(sel);
                self.ins("call $truth i32.eqz i64.extend_i32_u call $int");
                self.set(sel);
                self.ins("end");
                self.get(sel);
                self.ins("call $integer");
                self.word(arms.len() as u64);
                self.ins("i64.ge_u if unreachable end");
                self.switch(id, arms, sel, a, out)?;
                self.ins("end");
                Ok(())
            }
        }
    }
    fn gamma(&mut self, id: NodeId, arms: IdSpan, a: &[ValueId], out: &[ValueId]) -> Result {
        let regions = pool(&self.zir.region_pool, arms);
        let sel = a[0];
        let captures = &a[1..];
        self.ins("block");
        self.get(sel);
        self.ins("call $is_atom if");
        self.broadcast(out, sel);
        self.ins("br 1 end");
        if let [no, yes] = regions {
            self.get(sel);
            self.ins("call $selector i64.eqz if");
            self.bind_region(*no, captures, out)?;
            self.ins("else");
            self.bind_region(*yes, captures, out)?;
            self.ins("end");
        } else {
            self.switch(id, regions, sel, captures, out)?;
        }
        self.ins("end");
        Ok(())
    }
    fn broadcast(&mut self, out: &[ValueId], v: ValueId) {
        for &dest in out {
            self.get(v);
            self.set(dest);
        }
    }
    fn switch(
        &mut self,
        id: NodeId,
        arms: &[RegionId],
        sel: ValueId,
        args: &[ValueId],
        out: &[ValueId],
    ) -> Result {
        let last = arms
            .len()
            .checked_sub(1)
            .ok_or(Error::Invalid("empty switch"))?;
        for _ in arms {
            self.ins("block");
        }
        self.get(sel);
        self.ins("call $selector");
        self.word(last as u64);
        self.ins("i64.ge_u if (result i32)");
        let _ = writeln!(self.code, "i32.const {last} else");
        self.get(sel);
        self.ins("call $selector i32.wrap_i64 end");
        self.code.push_str("br_table ");
        for i in 0..=last {
            let _ = write!(self.code, "{i} ");
        }
        let _ = writeln!(self.code, "{last} ;; {id}");
        for (i, &arm) in arms.iter().enumerate() {
            self.ins("end");
            self.bind_region(arm, args, out)?;
            let _ = writeln!(self.code, "br {}", last - i);
        }
        Ok(())
    }
    fn boolean(
        &mut self,
        arms: IdSpan,
        absorb: bool,
        full: bool,
        a: &[ValueId],
        out: &[ValueId],
    ) -> Result {
        let regions = pool(&self.zir.region_pool, arms);
        self.ins("block");
        self.word(if absorb { 2 } else { 18 });
        self.set(out[0]);
        for &arm in regions {
            let reg = &self.zir.regions.as_slice()[arm.0 as usize];
            self.assign(&reg.params, a);
            self.region(arm)?;
            if full {
                self.get(out[0]);
                self.get(reg.results[0]);
                self.ins(if absorb {
                    "i32.const 1 call $combine_bool"
                } else {
                    "i32.const 0 call $combine_bool"
                });
                self.set(out[0]);
            } else {
                self.assign(out, &reg.results);
                self.get(out[0]);
                self.ins("call $is_atom br_if 0");
                self.get(out[0]);
                self.ins("call $truth");
                if !absorb {
                    self.ins("i32.eqz");
                }
                self.ins("br_if 0");
            }
        }
        self.ins("end");
        Ok(())
    }
}
