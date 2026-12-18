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
                    ForkMode::Guarded => {
                        let (&g, rest) = a
                            .split_first()
                            .ok_or(Error::Invalid("missing guard input for guarded par_fork"))?;
                        (Some(g), rest)
                    }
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
        let (&scrut, rest) = a
            .split_first()
            .ok_or(Error::Invalid("gamma requires scrutinee input"))?;
        let regions = &self.z.region_pool[b.start as usize..][..b.len()];
        let end = self.label();
        let atom = self.label();
        let select = self.label();
        let test = self.scratch();
        self.eval(test, "isatom", [scrut.into()]);
        self.ops.push(Inst::Branch(test, atom, select));
        self.ops.push(Inst::Label(atom));
        for &v in o {
            self.ops.push(Inst::Copy(v, scrut.into()))
        }
        self.ops.push(Inst::Jump(end));
        self.ops.push(Inst::Label(select));
        for (i, &r) in regions.iter().enumerate() {
            let next = self.label();
            if i + 1 < regions.len() {
                let arm = self.label();
                self.eval(test, "indexis", [scrut.into(), Arg::Word(0, i as i64)]);
                self.ops.push(Inst::Branch(test, arm, next));
                self.ops.push(Inst::Label(arm));
            }
            let v = self.bind(r, rest, d)?;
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
        let (&cond, rest) = v.split_first().ok_or(Error::Invalid("empty theta body"))?;
        self.assign(o, rest);
        self.ops.push(Inst::Branch(cond, start, end));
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

#[cfg(test)]
mod tests {
    use super::super::graph::run_control_for_test;
    use super::*;
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ZirType};

    #[test]
    fn control_guards_reject_malformed_inputs_and_empty_bodies() {
        let sp = Span::synthetic();
        let mut b = ModuleBuilder::new();
        let mut ns = Interner::new();
        let (f, root, _) = b
            .begin_function(ns.intern("entry"), &[], true, sp)
            .expect("fn");
        b.set_entry(f);
        let c = b
            .emit_const(
                root,
                ConstVal::Int(Int::from(0)),
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .expect("c")
            .1;
        b.set_region_results(root, &[c]).expect("res");
        let valid = b.finish();
        let mut m = valid.clone();
        if let Some(r) = m.regions.get_mut(root) {
            r.results.clear();
        }
        let nid = NodeId(0);
        assert!(
            run_control_for_test(&valid, &valid, K::Const(zed_zir::ConstId(0)), nid, &[], &[])
                .is_err()
        );
        let pf = K::ParFork {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Guarded,
            spec_arm_mask: 0,
            branches: IdSpan::EMPTY,
        };
        assert!(matches!(
            run_control_for_test(&m, &valid, pf, nid, &[], &[]),
            Err(Error::Invalid("missing guard input for guarded par_fork"))
        ));
        assert!(matches!(
            run_control_for_test(
                &m,
                &valid,
                K::Gamma {
                    branches: IdSpan::EMPTY
                },
                nid,
                &[],
                &[]
            ),
            Err(Error::Invalid("gamma requires scrutinee input"))
        ));
        assert!(matches!(
            run_control_for_test(&m, &valid, K::Theta { body: root }, nid, &[], &[]),
            Err(Error::Invalid("empty theta body"))
        ));
        let eh = K::ElseHandle {
            body: root,
            arms: IdSpan::EMPTY,
            default_arm: None,
        };
        assert!(matches!(
            run_control_for_test(&m, &valid, eh, nid, &[], &[]),
            Err(Error::Invalid("empty else body"))
        ));
        let mut bad_bind = valid.clone();
        bad_bind.nodes.get_mut(NodeId(0)).expect("n0").kind = K::Gamma {
            branches: IdSpan::EMPTY,
        };
        bad_bind.region_pool.push(root);
        let one_br = IdSpan { start: 0, len: 1 };
        let g_err = K::Gamma { branches: one_br };
        let _ = run_control_for_test(&bad_bind, &valid, g_err, nid, &[0], &[]);
        let _ = run_control_for_test(&bad_bind, &valid, K::Theta { body: root }, nid, &[], &[]);
        let _ = run_control_for_test(&bad_bind, &valid, eh, nid, &[], &[]);
    }
}
