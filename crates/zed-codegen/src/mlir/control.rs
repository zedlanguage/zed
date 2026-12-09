//! Conditional, loop, exception and fork edges.
#![forbid(unsafe_code)]
use super::{
    MlirLowerError as Error,
    graph::{Arg, Builder, Inst, Reg, Result},
};
use zed_zir::{ForkMode, IdSpan, JoinMode, NodeId, NodeKind as K, RegionId};
impl Builder<'_, '_> {
    pub fn control(&mut self, k: K, id: NodeId, a: &[Reg], o: &[Reg], d: usize) -> Result<()> {
        match k {
            K::Gamma { branches } => self.gamma(branches, a, o, d),
            K::Theta { body } => self.theta(body, a, o, d),
            K::ElseHandle {
                body,
                arms,
                default_arm,
            } => self.handler(body, arms, default_arm, a, o, d),
            K::ParFork {
                join_mode: JoinMode::All,
                fork_mode,
                branches,
                ..
            } => {
                let rs = &self.z.region_pool[branches.start as usize..][..branches.len()];
                let mut funcs = Vec::new();
                for &r in rs {
                    funcs.push(self.outlined.len());
                    self.outlined.push(r)
                }
                let (guard, args) = match fork_mode {
                    ForkMode::Always => (None, a),
                    ForkMode::Guarded => (Some(a[0]), &a[1..]),
                    ForkMode::Inline => {
                        let g = self.scratch();
                        self.ops.push(Inst::Copy(g, Arg::Word(1, 0)));
                        (Some(g), a)
                    }
                };
                let tuple = self.scratch();
                self.ops
                    .push(Inst::Fork(tuple, funcs, args.to_vec(), guard));
                for (i, &out) in o.iter().enumerate() {
                    self.eval(out, "get", [tuple.into(), Arg::Word(0, i as i64)])
                }
                Ok(())
            }
            _ => Err(Error::Unsupported(id, k)),
        }
    }
    fn gamma(&mut self, b: IdSpan, a: &[Reg], o: &[Reg], d: usize) -> Result<()> {
        let regions = &self.z.region_pool[b.start as usize..][..b.len()];
        let end = self.label();
        let atom = self.label();
        let select = self.label();
        let test = self.scratch();
        self.eval(test, "isatom", [a[0].into()]);
        self.ops.push(Inst::Branch(test, atom, select));
        self.ops.push(Inst::Label(atom));
        for &v in o {
            self.ops.push(Inst::Copy(v, a[0].into()))
        }
        self.ops.push(Inst::Jump(end));
        self.ops.push(Inst::Label(select));
        for (i, &r) in regions.iter().enumerate() {
            let next = self.label();
            if i + 1 < regions.len() {
                let arm = self.label();
                self.eval(test, "indexis", [a[0].into(), Arg::Word(0, i as i64)]);
                self.ops.push(Inst::Branch(test, arm, next));
                self.ops.push(Inst::Label(arm));
            }
            let v = self.bind(r, &a[1..], d)?;
            self.assign(o, &v);
            self.ops.push(Inst::Jump(end));
            if i + 1 < regions.len() {
                self.ops.push(Inst::Label(next))
            }
        }
        self.ops.push(Inst::Label(end));
        Ok(())
    }
    fn theta(&mut self, r: RegionId, a: &[Reg], o: &[Reg], d: usize) -> Result<()> {
        let start = self.label();
        let end = self.label();
        self.assign(o, a);
        self.ops.push(Inst::Jump(start));
        self.ops.push(Inst::Label(start));
        let v = self.bind(r, o, d)?;
        self.assign(o, &v[1..]);
        self.ops.push(Inst::Branch(v[0], start, end));
        self.ops.push(Inst::Label(end));
        Ok(())
    }
    fn handler(
        &mut self,
        body: RegionId,
        arms: IdSpan,
        default: Option<RegionId>,
        a: &[Reg],
        o: &[Reg],
        d: usize,
    ) -> Result<()> {
        let vals = self.bind(body, a, d)?;
        self.assign(o, &vals);
        let failure = *vals.first().ok_or(Error::Invalid("empty else body"))?;
        let args: Vec<_> = std::iter::once(failure).chain(a.iter().copied()).collect();
        let end = self.label();
        let test = self.scratch();
        for arm in &self.z.else_arm_pool[arms.start as usize..][..arms.len()] {
            let yes = self.label();
            let no = self.label();
            self.eval(
                test,
                "atomis",
                [failure.into(), Arg::Word(4, i64::from(arm.atom.0))],
            );
            self.ops.push(Inst::Branch(test, yes, no));
            self.ops.push(Inst::Label(yes));
            let v = self.bind(arm.handler, &args, d)?;
            self.assign(o, &v);
            self.ops.push(Inst::Jump(end));
            self.ops.push(Inst::Label(no));
        }
        if let Some(r) = default {
            let yes = self.label();
            self.eval(test, "isatom", [failure.into()]);
            self.ops.push(Inst::Branch(test, yes, end));
            self.ops.push(Inst::Label(yes));
            let v = self.bind(r, &args, d)?;
            self.assign(o, &v);
        }
        self.ops.push(Inst::Jump(end));
        self.ops.push(Inst::Label(end));
        Ok(())
    }
}
