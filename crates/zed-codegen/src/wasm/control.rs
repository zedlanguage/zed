//! Structured control, including simultaneous loop-carried value transfers.
#![forbid(unsafe_code)]
use super::{
    WasmLowerError as Error,
    lower::{Function, Result},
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
                let (params, results) = self.region_io(body);
                let (cond, next) =
                    self.split_first_val(results, "theta body missing condition result");
                self.assign(params, a);
                self.ins("loop");
                self.region(body)?;
                self.assign(out, next);
                self.get(cond);
                self.ins("call $truth");
                self.assign(params, out);
                self.ins("br_if 0 end");
                self.check_err()
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                let (_, results) = self.region_io(body);
                let caught = self.first_val(results, "else body missing result");
                self.bind_region(body, a, out)?;
                self.ins("block");
                self.get(caught);
                self.ins("call $is_atom i32.eqz br_if 0");
                let mut args = vec![caught];
                args.extend_from_slice(a);
                let arm_slice = self.pool_slice(&self.zir.else_arm_pool, arms);
                for arm in arm_slice {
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
                self.check_err()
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
            } => {
                let skip = usize::from(fork_mode == zed_zir::ForkMode::Guarded);
                let fork_args = self.slice_from(a, skip, "guarded par_fork missing guard operand");
                self.fork(id, branches, join_mode, fork_args, out)
            }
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
        let regions = self.pool_slice(&self.zir.region_pool, branches);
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
                self.check_err()
            }
            JoinMode::CancelOnFalse | JoinMode::CancelOnTrue => {
                self.boolean(branches, join_mode == JoinMode::CancelOnTrue, false, a, out)
            }
            JoinMode::SpeculativeSelect => {
                let (cond, arms) =
                    self.split_first_reg(regions, "speculative select missing condition region");
                let (c_params, c_results) = self.region_io(cond);
                self.assign(c_params, a);
                self.region(cond)?;
                let sel = self.first_val(c_results, "speculative select condition missing result");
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
                self.check_err()
            }
        }
    }
    fn gamma(&mut self, id: NodeId, arms: IdSpan, a: &[ValueId], out: &[ValueId]) -> Result {
        let regions = self.pool_slice(&self.zir.region_pool, arms);
        let (sel, captures) = self.split_first_val(a, "gamma missing selector operand");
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
        self.check_err()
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
        let regions = self.pool_slice(&self.zir.region_pool, arms);
        let out0 = self.first_val(out, "boolean missing output");
        self.ins("block");
        self.word(if absorb { 2 } else { 18 });
        self.set(out0);
        for &arm in regions {
            let (params, results) = self.region_io(arm);
            self.assign(params, a);
            self.region(arm)?;
            if full {
                let arm_res = self.first_val(results, "boolean arm missing result");
                self.get(out0);
                self.get(arm_res);
                self.ins(if absorb {
                    "i32.const 1 call $combine_bool"
                } else {
                    "i32.const 0 call $combine_bool"
                });
                self.set(out0);
            } else {
                self.assign(out, results);
                self.get(out0);
                self.ins("call $is_atom br_if 0");
                self.get(out0);
                self.ins("call $truth");
                if !absorb {
                    self.ins("i32.eqz");
                }
                self.ins("br_if 0");
            }
        }
        self.ins("end");
        self.check_err()
    }
}

#[cfg(test)]
mod tests {
    use super::super::closure::ClosureTable;
    use super::super::lower::{emit_func, get_region, pool};
    use super::*;
    use crate::AtomTable;
    use zed_intern::{Interner, SymId};
    use zed_span::Span;
    use zed_zir::{
        ConstVal, EdgeFact, ElseArm, ForkMode, ModuleBuilder, ModuleRcPlan, ParBoolOp, ParamSpec,
        PrimOp, ZirModule, ZirType,
    };

    fn check_ctrl(
        z: &ZirModule,
        p: &ModuleRcPlan,
        atoms: AtomTable,
        root: RegionId,
        depth: usize,
        cases: &[(NodeKind, &[ValueId], &[ValueId])],
    ) {
        let mut data = Vec::new();
        let ct = ClosureTable::default();
        let mut f = Function::new_for_test(z, p, atoms, root, &mut data, depth, &ct);
        for &(kind, inp, out) in cases {
            assert!(f.control(NodeId(0), kind, inp, out).is_err());
            f.err = None;
        }
    }

    #[test]
    fn wasm_lower_helpers_fail_closed_on_malformed_zir_without_panicking() {
        assert!(pool::<u32>(&[1, 2], IdSpan::new(u32::MAX, 2)).is_err());
        assert!(pool::<ValueId>(&[], IdSpan::new(u32::MAX, 2)).is_err());
        assert!(pool::<RegionId>(&[], IdSpan::new(u32::MAX, 2)).is_err());
        assert!(pool::<ElseArm>(&[], IdSpan::new(u32::MAX, 2)).is_err());
        assert!(pool::<u32>(&[1, 2], IdSpan::new(1, 5)).is_err());
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let (sp, int_f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b
            .begin_function(
                interner.intern("f"),
                &[ParamSpec::new(int_f.clone())],
                true,
                sp,
            )
            .expect("fn");
        let _ = b.set_region_results(rid, &[ps[0]]);
        let mut zir = b.finish();
        let plan = zed_zir::plan_module_rc(&zir).expect("rc");
        assert!(get_region(&zir, RegionId(99)).is_err());
        let mut d1 = Vec::new();
        let ct1 = ClosureTable::default();
        let mut f = Function::new_for_test(&zir, &plan, atoms, rid, &mut d1, 0, &ct1);
        f.assign(&[ps[0]], &[]);
        assert!(f.check_err().is_err());
        f.err = None;
        assert!(f.node(rid, NodeId(99)).is_err());
        let pf = |jm, fm, branches| NodeKind::ParFork {
            join_mode: jm,
            fork_mode: fm,
            branches,
            spec_arm_mask: 0,
        };
        let pb = |full_scan, branches| NodeKind::ParBool {
            op: ParBoolOp::And,
            full_scan,
            branches,
        };
        let eh = |body, arms, default_arm| NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        };
        let (all, ss, fa, fg) = (
            JoinMode::All,
            JoinMode::SpeculativeSelect,
            ForkMode::Always,
            ForkMode::Guarded,
        );
        let (sp0, sp1, sp_bad, sp1_1) = (
            IdSpan::EMPTY,
            IdSpan::new(0, 1),
            IdSpan::new(0, 99),
            IdSpan::new(1, 1),
        );
        check_ctrl(
            &zir,
            &plan,
            atoms,
            rid,
            0,
            &[
                (NodeKind::Gamma { branches: sp0 }, &[], &[]),
                (pf(all, fg, sp0), &[], &[]),
                (pf(ss, fa, sp0), &[], &[]),
                (pb(false, sp0), &[], &[]),
                (NodeKind::Return, &[], &[]),
            ],
        );

        let mut b2 = ModuleBuilder::new();
        let (f2, r2, _) = b2
            .begin_function(interner.intern("g"), &[], true, sp)
            .expect("g");
        let (_, c0) = b2
            .emit_const(r2, ConstVal::Int(zed_num::Int::from(1)), int_f, sp)
            .expect("c");
        let _ = b2.set_region_results(r2, &[c0]);
        let mut z2 = b2.finish();
        let p2 = zed_zir::plan_module_rc(&z2).expect("p2");
        z2.regions.get_mut(r2).expect("r2").results.clear();
        z2.region_pool.extend_from_slice(&[r2, RegionId(99)]);
        check_ctrl(
            &z2,
            &p2,
            atoms,
            r2,
            0,
            &[
                (NodeKind::Theta { body: RegionId(99) }, &[], &[]),
                (NodeKind::Theta { body: r2 }, &[], &[]),
                (eh(RegionId(99), sp0, None), &[], &[]),
                (eh(r2, sp0, None), &[], &[]),
                (pf(all, fa, sp_bad), &[], &[]),
                (pf(ss, fa, sp1), &[], &[c0]),
                (NodeKind::Gamma { branches: sp_bad }, &[], &[]),
                (pb(false, sp_bad), &[], &[]),
                (pb(true, sp1), &[], &[c0]),
                (pb(false, sp1), &[], &[c0]),
            ],
        );
        z2.regions.get_mut(r2).expect("r2").results.push(c0);
        z2.else_arm_pool.extend_from_slice(&[
            ElseArm {
                atom: SymId(1),
                handler: r2,
            },
            ElseArm {
                atom: SymId(2),
                handler: RegionId(99),
            },
        ]);
        check_ctrl(
            &z2,
            &p2,
            atoms,
            r2,
            192,
            &[
                (NodeKind::Theta { body: r2 }, &[], &[]),
                (eh(r2, sp0, None), &[], &[c0]),
                (pf(all, fa, sp1), &[], &[c0]),
                (pf(ss, fa, sp1), &[], &[c0]),
                (pb(false, sp1), &[], &[c0]),
            ],
        );
        check_ctrl(
            &z2,
            &p2,
            atoms,
            r2,
            0,
            &[
                (NodeKind::Gamma { branches: sp0 }, &[c0], &[c0]),
                (pf(ss, fa, sp1_1), &[], &[c0]),
                (pf(ss, fa, sp1), &[], &[c0]),
                (pb(false, sp1_1), &[], &[c0]),
                (eh(r2, sp1, Some(RegionId(99))), &[], &[c0]),
                (eh(r2, sp1_1, None), &[], &[c0]),
            ],
        );
        for kind in [
            NodeKind::Const(zed_zir::ConstId(99)),
            NodeKind::LoadParam { index: 5 },
            NodeKind::Prim(PrimOp::Add),
            NodeKind::Prim(PrimOp::Sub),
            NodeKind::PortCall {
                port: SymId(atoms.stdout_port),
                op: zed_zir::PortOp::Push,
            },
            NodeKind::PortCall {
                port: SymId(atoms.stdout_port),
                op: zed_zir::PortOp::Sync,
            },
        ] {
            let n0 = z2.nodes.get_mut(NodeId(0)).expect("n0");
            n0.kind = kind;
            n0.outputs = if matches!(kind, NodeKind::Prim(PrimOp::Add)) {
                sp0
            } else {
                sp1
            };
            assert!(emit_func(&z2, &p2, f2, r2, atoms, &mut Vec::new(), None, &ct1).is_err());
        }
        let mut d2 = Vec::new();
        let mut f2_err = Function::new_for_test(&zir, &plan, atoms, rid, &mut d2, 0, &ct1);
        assert!(f2_err.bind_region(RegionId(99), &[], &[]).is_err());
        assert!(f2_err.region(RegionId(99)).is_err());
        f2_err.latch_err("latched");
        assert!(f2_err.region(rid).is_err());
        let mut z_bad = z2.clone();
        z_bad.nodes.get_mut(NodeId(0)).expect("n0").inputs = IdSpan::new(u32::MAX, 2);
        assert!(emit_func(&z_bad, &p2, f2, r2, atoms, &mut Vec::new(), None, &ct1).is_err());
        z_bad.nodes.get_mut(NodeId(0)).expect("n0").inputs = IdSpan::EMPTY;
        z_bad.nodes.get_mut(NodeId(0)).expect("n0").outputs = IdSpan::new(u32::MAX, 2);
        assert!(emit_func(&z_bad, &p2, f2, r2, atoms, &mut Vec::new(), None, &ct1).is_err());
        z_bad.nodes.get_mut(NodeId(0)).expect("n0").outputs = IdSpan::EMPTY;
        z_bad.nodes.get_mut(NodeId(0)).expect("n0").kind = NodeKind::LoadParam { index: 0 };
        let mut d3 = Vec::new();
        let mut f3_err = Function::new_for_test(&z_bad, &p2, atoms, r2, &mut d3, 0, &ct1);
        assert!(f3_err.node(RegionId(99), NodeId(0)).is_err());
        let empty_p = ModuleRcPlan::default();
        assert!(emit_func(&zir, &empty_p, fid, rid, atoms, &mut Vec::new(), None, &ct1).is_err());
        zir.funcs.get_mut(fid).expect("fid").body = RegionId(99);
        assert!(
            emit_func(
                &zir,
                &plan,
                fid,
                RegionId(99),
                atoms,
                &mut Vec::new(),
                None,
                &ct1
            )
            .is_err()
        );
    }
}
