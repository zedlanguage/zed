//! Wasm32 closure environment packing, `funcref` table dispatch, and
//! `call_indirect` lowering for `NodeKind::Lambda` and `ApplyTarget::Indirect`.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fmt::Write as _;

use zed_hash::FastHashMap;
use zed_zir::{ApplyTarget, ModuleRcPlan, NodeId, NodeKind, RegionId, ValueId, ZirModule};

use super::WasmLowerError as Error;
use super::lower::{Function, Result, get_region, pool};
use crate::AtomTable;
use crate::tail_call::FuncTailPlan;

/// Tagged word low-nibble tag assigned to heap-allocated closure records.
///
/// Layout of a closure `$seq` object (`stride = 8`, `tag = 15`):
/// - `slot 0`: 0-based `funcref` table index (`u32` stored as `i64`)
/// - `slot 1`: formal parameter arity (`u32` stored as `i64`)
/// - `slot 2..2+K`: captured environment words (`i64`)
pub(super) const CLOSURE_TAG: u64 = 15;

/// Metadata for one discovered `NodeKind::Lambda` trampoline entry.
#[derive(Clone, Copy)]
pub(super) struct LambdaEntry {
    pub(super) table_idx: u32,
    pub(super) body: RegionId,
    pub(super) param_count: u32,
    pub(super) result_count: usize,
}

/// Module-wide `funcref` table plan collected before lowering functions.
#[derive(Default)]
pub(super) struct ClosureTable {
    pub(super) lambdas: Vec<LambdaEntry>,
    by_node: FastHashMap<NodeId, (u32, u32)>,
    sigs: BTreeSet<(usize, usize)>,
    has_indirect: bool,
}

impl ClosureTable {
    /// Scans `zir` in deterministic `NodeId` order to collect all lambdas and
    /// indirect-call signatures.
    pub(super) fn collect(zir: &ZirModule) -> Result<Self> {
        let mut table = Self::default();
        for (id, node) in zir.nodes.iter_enumerated() {
            match node.kind {
                NodeKind::Lambda {
                    body, param_count, ..
                } => {
                    let cap_count = pool(&zir.value_pool, node.inputs)?.len();
                    let reg = get_region(zir, body)?;
                    if reg.params.len() != param_count as usize + cap_count {
                        return Err(Error::Invalid("lambda region param count mismatch"));
                    }
                    let table_idx = table.lambdas.len() as u32;
                    let result_count = reg.results.len();
                    table.lambdas.push(LambdaEntry {
                        table_idx,
                        body,
                        param_count,
                        result_count,
                    });
                    table.by_node.insert(id, (table_idx, param_count));
                    table.sigs.insert((param_count as usize, result_count));
                }
                NodeKind::Apply {
                    target: ApplyTarget::Indirect,
                } => {
                    let inputs = pool(&zir.value_pool, node.inputs)?;
                    if inputs.is_empty() {
                        return Err(Error::Invalid("indirect apply missing callee"));
                    }
                    let outputs = pool(&zir.value_pool, node.outputs)?;
                    table.has_indirect = true;
                    table.sigs.insert((inputs.len() - 1, outputs.len()));
                }
                _ => {}
            }
        }
        Ok(table)
    }

    /// Emits `(type $sig_{arity}_{nres} ...)` definitions for indirect calls.
    pub(super) fn emit_types(&self, m: &mut String) {
        for &(arity, nres) in &self.sigs {
            let _ = write!(m, "(type $sig_{arity}_{nres} (func (param i64)");
            for _ in 0..arity {
                m.push_str(" (param i64)");
            }
            for _ in 0..nres {
                m.push_str(" (result i64)");
            }
            m.push_str("))\n");
        }
    }

    /// Emits `(table ... funcref)` and active `(elem ...)` when closures or
    /// indirect calls exist in the module.
    pub(super) fn emit_table(&self, m: &mut String) {
        if self.lambdas.is_empty() && !self.has_indirect {
            return;
        }
        let _ = writeln!(m, "(table {} funcref)", self.lambdas.len());
        if !self.lambdas.is_empty() {
            m.push_str("(elem (i32.const 0)");
            for entry in &self.lambdas {
                let _ = write!(m, " $lam{}", entry.table_idx);
            }
            m.push_str(")\n");
        }
    }

    pub(super) fn lookup(&self, id: NodeId) -> Result<(u32, u32)> {
        self.by_node
            .get(&id)
            .copied()
            .ok_or(Error::Invalid("missing lambda table entry"))
    }
}

/// Emits one `$lam{table_idx}` trampoline function unpacking captured slots
/// from `$env` and lowering the lambda body region.
pub(super) fn emit_lambda(
    zir: &ZirModule,
    plan: &ModuleRcPlan,
    entry: LambdaEntry,
    atoms: AtomTable,
    data: &mut Vec<u8>,
    closures: &ClosureTable,
) -> Result<String> {
    let reg = get_region(zir, entry.body)?;
    let pc = entry.param_count as usize;
    let mut f = Function::new_body(
        zir,
        plan,
        atoms,
        entry.body,
        data,
        FuncTailPlan::default(),
        closures,
    );
    let mut head = format!(
        "(func $lam{} (type $sig_{}_{}) (param $env i64)",
        entry.table_idx, entry.param_count, entry.result_count
    );
    for p in &reg.params[..pc] {
        let _ = write!(head, " (param ${p} i64)");
    }
    for _ in &reg.results {
        head.push_str(" (result i64)");
    }
    for cap in &reg.params[pc..] {
        let _ = write!(head, " (local ${cap} i64)");
    }
    for (idx, &cap) in reg.params[pc..].iter().enumerate() {
        let _ = writeln!(
            f.code,
            "local.get $env i32.const {} call $slot i64.load local.set ${cap}",
            2 + idx
        );
    }
    f.region(entry.body)?;
    f.check_err()?;
    f.gets(&reg.results);
    head.reserve(f.locals_str().len() + f.code.len() + 8);
    head.push_str(f.locals_str());
    head.push('\n');
    head.push_str(&f.code);
    head.push_str(")\n");
    Ok(head)
}

impl Function<'_> {
    /// Lowers `NodeKind::Lambda` by allocating a tag-15 closure `$seq` storing
    /// `[table_idx, param_count, cap_0, ..., cap_{K-1}]`.
    pub(super) fn emit_lambda_alloc(
        &mut self,
        id: NodeId,
        a: &[ValueId],
        out: &[ValueId],
    ) -> Result {
        let (table_idx, param_count) = self.closures.lookup(id)?;
        let out0 = *out.first().ok_or(Error::Invalid("lambda missing output"))?;
        let total_slots = 2 + a.len();
        let _ = writeln!(
            self.code,
            "i32.const {total_slots} i32.const 8 i64.const {CLOSURE_TAG} call $seq\nlocal.set ${out0}"
        );
        let _ = writeln!(
            self.code,
            "local.get ${out0} i32.const 0 call $slot i64.const {table_idx} i64.store"
        );
        let _ = writeln!(
            self.code,
            "local.get ${out0} i32.const 1 call $slot i64.const {param_count} i64.store"
        );
        for (idx, &cap) in a.iter().enumerate() {
            let _ = writeln!(
                self.code,
                "local.get ${out0} i32.const {} call $slot local.get ${cap} i64.store",
                2 + idx
            );
        }
        Ok(())
    }

    /// Lowers `ApplyTarget::Indirect` with fail-closed closure tag and arity
    /// verification followed by `call_indirect (type $sig_{arity}_{nres})`.
    pub(super) fn emit_indirect_apply(&mut self, a: &[ValueId], out: &[ValueId]) -> Result {
        let (&callee, args) = a
            .split_first()
            .ok_or(Error::Invalid("indirect apply missing callee"))?;
        let arity = args.len();
        let nres = out.len();
        self.get(callee);
        let _ = writeln!(
            self.code,
            "call $tag i32.const {CLOSURE_TAG} i32.ne if unreachable end"
        );
        self.get(callee);
        let _ = writeln!(
            self.code,
            "i32.const 1 call $slot i64.load i64.const {arity} i64.ne if unreachable end"
        );
        self.get(callee);
        self.gets(args);
        self.get(callee);
        let _ = writeln!(
            self.code,
            "i32.const 0 call $slot i64.load i32.wrap_i64\ncall_indirect (type $sig_{arity}_{nres})"
        );
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ZirType};

    #[test]
    fn closure_table_rejects_malformed_lambda_and_indirect_nodes() {
        let mut names = Interner::new();
        let int_f = EdgeFact::typed(ZirType::Int);
        let sp = Span::synthetic();

        // Lambda param_count + captures != region params.
        let mut b = ModuleBuilder::new();
        let (r, _) = b.create_region(RegionKind::Function, &[]).expect("r");
        let (lr, lps) = b
            .create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])
            .expect("lr");
        b.set_region_results(lr, &[lps[0]]).expect("lres");
        let (_, lv) = b
            .emit_lambda(r, lr, 0, 2, &[], int_f.clone(), sp)
            .expect("lam");
        b.set_region_results(r, &[lv]).expect("res");
        let f = b.add_function(names.intern("m"), r, true, sp).expect("fn");
        b.set_entry(f);
        let bad_z = b.finish();
        assert!(matches!(
            ClosureTable::collect(&bad_z),
            Err(Error::Invalid("lambda region param count mismatch"))
        ));
        let empty_plan = zed_zir::ModuleRcPlan::default();
        assert!(
            super::super::module::emit(
                &bad_z,
                &empty_plan,
                &names,
                AtomTable::default(),
                super::super::WasmHost::Standalone,
                f,
            )
            .is_err()
        );

        // Indirect apply with zero inputs (missing callee).
        let mut b2 = ModuleBuilder::new();
        let (r2, _) = b2.create_region(RegionKind::Function, &[]).expect("r2");
        let (_, outs) = b2
            .emit_apply(
                r2,
                ApplyTarget::Indirect,
                &[],
                std::slice::from_ref(&int_f),
                sp,
            )
            .expect("ap");
        b2.set_region_results(r2, &[outs[0]]).expect("res2");
        let f2 = b2
            .add_function(names.intern("m2"), r2, true, sp)
            .expect("fn2");
        b2.set_entry(f2);
        assert!(matches!(
            ClosureTable::collect(&b2.finish()),
            Err(Error::Invalid("indirect apply missing callee"))
        ));

        // Empty ClosureTable lookup fails closed.
        assert!(matches!(
            ClosureTable::default().lookup(NodeId(0)),
            Err(Error::Invalid("missing lambda table entry"))
        ));

        // Indirect apply without any lambdas still emits `(table 0 funcref)`.
        let mut b3 = ModuleBuilder::new();
        let (r3, _) = b3.create_region(RegionKind::Function, &[]).expect("r3");
        let (_, c0) = b3
            .emit_const(r3, zed_zir::ConstVal::Int(1.into()), int_f.clone(), sp)
            .expect("c0");
        let (_, outs3) = b3
            .emit_apply(
                r3,
                ApplyTarget::Indirect,
                &[c0],
                std::slice::from_ref(&int_f),
                sp,
            )
            .expect("ap3");
        b3.set_region_results(r3, &[outs3[0]]).expect("res3");
        let f3 = b3
            .add_function(names.intern("m3"), r3, true, sp)
            .expect("fn3");
        b3.set_entry(f3);
        let z3 = b3.finish();
        let tbl3 = ClosureTable::collect(&z3).expect("tbl3");
        let mut wat = String::new();
        tbl3.emit_types(&mut wat);
        tbl3.emit_table(&mut wat);
        assert!(wat.contains("(type $sig_0_1 (func (param i64) (result i64)))"));
        assert!(wat.contains("(table 0 funcref)"));
        assert!(!wat.contains("(elem "));
    }

    #[test]
    fn closure_with_captures_emits_env_pack_and_unpack() {
        let mut names = Interner::new();
        let atoms = AtomTable::from_interner(&mut names);
        let int_f = EdgeFact::typed(ZirType::Int);
        let sp = Span::synthetic();
        let mut b = ModuleBuilder::new();
        let (r, _) = b.create_region(RegionKind::Function, &[]).expect("r");
        let (_, cap) = b
            .emit_const(r, zed_zir::ConstVal::Int(10.into()), int_f.clone(), sp)
            .expect("cap");
        let (_, arg) = b
            .emit_const(r, zed_zir::ConstVal::Int(32.into()), int_f.clone(), sp)
            .expect("arg");
        let (lr, lps) = b
            .create_region(
                RegionKind::Lambda,
                &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
            )
            .expect("lr");
        let (_, sum) = b
            .emit_prim(
                lr,
                zed_zir::PrimOp::Add,
                &[lps[0], lps[1]],
                int_f.clone(),
                sp,
            )
            .expect("sum");
        b.set_region_results(lr, &[sum]).expect("lres");
        let (_, lam) = b
            .emit_lambda(r, lr, 1, 1, &[cap], int_f.clone(), sp)
            .expect("lam");
        let (_, out) = b
            .emit_apply(
                r,
                ApplyTarget::Indirect,
                &[lam, arg],
                std::slice::from_ref(&int_f),
                sp,
            )
            .expect("icall");
        b.set_region_results(r, &[out[0]]).expect("res");
        let f = b
            .add_function(names.intern("main"), r, true, sp)
            .expect("fn");
        b.set_entry(f);
        let z_ok = b.finish();
        let wat = super::super::lower_wat(&z_ok, &names, atoms, super::super::WasmHost::Wasi)
            .expect("wat");
        assert!(wat.contains("(table 1 funcref)"));
        assert!(wat.contains("(elem (i32.const 0) $lam0)"));
        assert!(wat.contains("i32.const 2 call $slot i64.load"));
        assert!(wat.contains("i32.const 2 call $slot local.get"));
        assert!(wat.contains("call_indirect (type $sig_1_1)"));
        // Also cover module::emit error propagation on emit_lambda (missing lambda schedule)
        // and lower.rs emit_indirect_apply `?` error propagation.
        let full_p = zed_zir::plan_module_rc(&z_ok).expect("fp");
        let mut z_bad_lam = z_ok.clone();
        for (_, n) in z_bad_lam.nodes.iter_enumerated_mut() {
            if matches!(n.kind, NodeKind::Prim(_)) {
                n.kind = NodeKind::Const(zed_zir::ConstId(99));
            }
        }
        assert!(
            super::super::module::emit(
                &z_bad_lam,
                &full_p,
                &names,
                atoms,
                super::super::WasmHost::Wasi,
                f,
            )
            .is_err()
        );
        let mut z_bad_ind = z_ok.clone();
        for (_, n) in z_bad_ind.nodes.iter_enumerated_mut() {
            if matches!(
                n.kind,
                NodeKind::Apply {
                    target: ApplyTarget::Indirect
                }
            ) {
                n.inputs = zed_zir::IdSpan::EMPTY;
            }
        }
        let ct = ClosureTable::collect(&z_ok).expect("ct");
        let mut d = Vec::new();
        let mut fl = Function::new_for_test(&z_bad_ind, &full_p, atoms, r, &mut d, 0, &ct);
        assert!(fl.region(r).is_err());
    }
}
