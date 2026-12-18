//! Region-local instructions and function-local SSA bindings.
#![forbid(unsafe_code)]

use super::WasmLowerError as Error;
use super::closure::ClosureTable;
use crate::{
    AtomTable,
    tail_call::{FuncTailPlan, analyze_func_self_tail_calls_unopt},
};
use std::fmt::Write as _;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, ModuleRcPlan, NodeId, NodeKind, RegionId, ValueId, ZirModule,
};

pub(super) struct Function<'a> {
    pub zir: &'a ZirModule,
    pub plan: &'a ModuleRcPlan,
    pub code: String,
    locals: String,
    pub data: &'a mut Vec<u8>,
    pub atoms: AtomTable,
    root: RegionId,
    tail: FuncTailPlan,
    pub(super) depth: usize,
    pub(super) err: Option<&'static str>,
    pub(super) closures: &'a ClosureTable,
}

pub(super) type Result<T = ()> = std::result::Result<T, Error>;

pub(super) fn pool<T>(values: &[T], span: zed_zir::IdSpan) -> Result<&[T]> {
    let start = span.start as usize;
    let end = start.saturating_add(span.len());
    values
        .get(start..end)
        .ok_or(Error::Invalid("pool span out of bounds"))
}

pub(super) fn get_region(zir: &ZirModule, rid: RegionId) -> Result<&zed_zir::Region> {
    zir.regions
        .get(rid)
        .ok_or(Error::Invalid("region id out of bounds"))
}

#[expect(
    clippy::too_many_arguments,
    reason = "lowers one ZIR function with RC plan, atom table, data buffer, SIMD kernel, and closure table"
)]
pub(super) fn emit_func(
    zir: &ZirModule,
    plan: &ModuleRcPlan,
    id: FuncId,
    root: RegionId,
    atoms: AtomTable,
    data: &mut Vec<u8>,
    simd: Option<&str>,
    closures: &ClosureTable,
) -> Result<String> {
    let tail = analyze_func_self_tail_calls_unopt(zir, plan, id, root);
    let mut f = Function::new_body(zir, plan, atoms, root, data, tail, closures);
    let reg = get_region(zir, root)?;
    let mut head = format!("(func $zir{}", id.0);
    for p in &reg.params {
        let _ = write!(head, " (param ${p} i64)");
    }
    for _ in &reg.results {
        head.push_str(" (result i64)");
    }
    if let Some(kernel) = simd {
        super::simd::dispatch(&mut f.code, kernel, zir, reg)?;
    }
    f.region(root)?;
    f.gets(&reg.results);
    head.reserve(f.locals.len() + f.code.len() + 48);
    head.push_str(&f.locals);
    if f.tail.has_self_tail() {
        head.push_str("\nloop $tail\n");
    }
    head.push_str(&f.code);
    if f.tail.has_self_tail() {
        head.push_str("return end unreachable\n");
    }
    head.push_str(")\n");
    Ok(head)
}

impl<'a> Function<'a> {
    pub(super) fn new_body(
        zir: &'a ZirModule,
        plan: &'a ModuleRcPlan,
        atoms: AtomTable,
        root: RegionId,
        data: &'a mut Vec<u8>,
        tail: FuncTailPlan,
        closures: &'a ClosureTable,
    ) -> Self {
        Self {
            zir,
            plan,
            code: String::with_capacity(256),
            locals: String::with_capacity(64),
            data,
            atoms,
            root,
            tail,
            depth: 0,
            err: None,
            closures,
        }
    }
    pub(super) fn locals_str(&self) -> &str {
        &self.locals
    }
    pub fn ins(&mut self, ins: &str) {
        self.code.push_str(ins);
        self.code.push('\n');
    }
    pub fn get(&mut self, v: ValueId) {
        let _ = writeln!(self.code, "local.get ${v}");
    }
    pub fn set(&mut self, v: ValueId) {
        let _ = writeln!(self.code, "local.set ${v}");
    }
    pub fn gets(&mut self, vs: &[ValueId]) {
        for &v in vs {
            self.get(v);
        }
    }
    pub fn latch_err(&mut self, msg: &'static str) {
        if self.err.is_none() {
            self.err = Some(msg);
        }
    }
    pub fn pool_slice<'b, T>(&mut self, values: &'b [T], span: zed_zir::IdSpan) -> &'b [T] {
        let s = span.start as usize;
        let e = s.saturating_add(span.len());
        if let Some(slice) = values.get(s..e) {
            return slice;
        }
        self.latch_err("pool span out of bounds");
        &[]
    }
    pub fn region_io(&mut self, rid: RegionId) -> (&'a [ValueId], &'a [ValueId]) {
        self.zir.regions.get(rid).map_or_else(
            || {
                self.latch_err("region id out of bounds");
                (&[][..], &[][..])
            },
            |r| (r.params.as_slice(), r.results.as_slice()),
        )
    }
    pub fn slice_from<'b>(
        &mut self,
        vs: &'b [ValueId],
        skip: usize,
        msg: &'static str,
    ) -> &'b [ValueId] {
        vs.get(skip..).unwrap_or_else(|| {
            self.latch_err(msg);
            &[]
        })
    }
    pub fn split_first_reg<'b>(
        &mut self,
        rs: &'b [RegionId],
        msg: &'static str,
    ) -> (RegionId, &'b [RegionId]) {
        rs.split_first().map_or_else(
            || {
                self.latch_err(msg);
                (RegionId(u32::MAX), &[][..])
            },
            |(&f, r)| (f, r),
        )
    }
    pub fn first_val(&mut self, vs: &[ValueId], msg: &'static str) -> ValueId {
        vs.first().copied().unwrap_or_else(|| {
            self.latch_err(msg);
            ValueId(0)
        })
    }
    pub fn split_first_val<'b>(
        &mut self,
        vs: &'b [ValueId],
        msg: &'static str,
    ) -> (ValueId, &'b [ValueId]) {
        vs.split_first().map_or_else(
            || {
                self.latch_err(msg);
                (ValueId(0), &[][..])
            },
            |(&f, r)| (f, r),
        )
    }
    pub fn check_err(&self) -> Result {
        if let Some(msg) = self.err {
            Err(Error::Invalid(msg))
        } else {
            Ok(())
        }
    }
    pub fn assign(&mut self, dest: &[ValueId], src: &[ValueId]) {
        if dest.len() != src.len() {
            self.latch_err("region transfer arity mismatch");
            return;
        }
        self.gets(src);
        for &v in dest.iter().rev() {
            self.set(v);
        }
    }
    pub fn bind_region(&mut self, rid: RegionId, args: &[ValueId], out: &[ValueId]) -> Result {
        let reg = get_region(self.zir, rid)?;
        self.assign(&reg.params, args);
        self.region(rid)?;
        self.assign(out, &reg.results);
        self.check_err()
    }
    pub fn region(&mut self, rid: RegionId) -> Result {
        self.check_err()?;
        self.depth += 1;
        if self.depth > 192 {
            return Err(Error::Invalid("region nesting exceeds Wasm lowering limit"));
        }
        if rid != self.root {
            self.declare(&get_region(self.zir, rid)?.params);
        }
        let order = &self
            .plan
            .region(rid)
            .ok_or(Error::Invalid("missing region schedule"))?
            .node_order;
        for &id in order {
            self.node(rid, id)?;
        }
        self.depth -= 1;
        self.check_err()
    }
    fn declare(&mut self, vs: &[ValueId]) {
        for v in vs {
            let _ = write!(self.locals, " (local ${v} i64)");
        }
    }
    pub(super) fn node(&mut self, rid: RegionId, id: NodeId) -> Result {
        let z = self.zir;
        let node = z
            .nodes
            .get(id)
            .ok_or(Error::Invalid("node id out of bounds"))?;
        let a = pool(&z.value_pool, node.inputs)?;
        let out = pool(&z.value_pool, node.outputs)?;
        self.declare(out);
        match node.kind {
            NodeKind::Const(c) => {
                let cv = z
                    .const_val(c)
                    .ok_or(Error::Invalid("const id out of bounds"))?;
                self.constant(cv)?;
            }
            NodeKind::LoadParam { index } => {
                let param = *get_region(z, rid)?
                    .params
                    .get(index as usize)
                    .ok_or(Error::Invalid("load param index out of bounds"))?;
                self.get(param);
            }
            NodeKind::Return => return Ok(()),
            NodeKind::Lambda { .. } => return self.emit_lambda_alloc(id, a, out),
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } => {
                if self.tail.is_self_tail_apply(id) {
                    self.assign(&get_region(z, self.root)?.params, a);
                    self.ins("br $tail");
                    return self.check_err();
                }
                self.gets(a);
                let _ = writeln!(self.code, "call $zir{}", fid.0);
            }
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            } => self.emit_indirect_apply(a, out)?,
            NodeKind::Prim(p) => {
                let out0 = *out.first().ok_or(Error::Invalid("prim missing output"))?;
                self.prim(id, p, a, out0)?;
            }
            NodeKind::PortCall { port, op } => {
                if op == zed_zir::PortOp::Sync {
                    if a.len() == 2 {
                        for _ in out {
                            self.ins("i64.const 4");
                        }
                    } else {
                        let path = *a.get(2).ok_or(Error::Invalid("fs.read missing path"))?;
                        self.ins("i64.const 4");
                        if out.len() > 1 {
                            self.get(path);
                            self.ins("call $wasi_read_file");
                        }
                    }
                } else {
                    let fd = if port.0 == self.atoms.stderr_port {
                        2
                    } else {
                        1
                    };
                    let payload = *a
                        .get(1)
                        .ok_or(Error::Invalid("port call missing payload"))?;
                    let _ = writeln!(self.code, "i32.const {fd}");
                    self.get(payload);
                    self.ins("call $write_str i64.const 4");
                }
            }
            kind => return self.control(id, kind, a, out),
        }
        for &v in out.iter().rev() {
            self.set(v);
        }
        Ok(())
    }
    fn constant(&mut self, val: &ConstVal) -> Result {
        match val {
            ConstVal::Int(i) => {
                let n = i
                    .to_i64()
                    .ok_or(Error::Invalid("integer literal outside i64"))?;
                let _ = writeln!(self.code, "i64.const {n} call $int");
            }
            ConstVal::Atom(s) => self.word((u64::from(s.0) << 4) | 3),
            ConstVal::Bool(b) => self.word(if *b { 18 } else { 2 }),
            ConstVal::Unit => self.word(4),
            ConstVal::F64(f) => {
                let bits = if f.get().is_nan() {
                    0x7ff8_0000_0000_0000u64
                } else {
                    f.to_bits()
                };
                self.word(bits);
                self.ins("i64.const 10 call $scalar");
            }
            ConstVal::F32(f) => {
                let bits = if f.get().is_nan() {
                    0x7fc0_0000u32
                } else {
                    f.to_bits()
                };
                self.word((u64::from(bits) << 32) | 11);
            }
            ConstVal::Str(s) => self.literal(s.as_bytes(), 5),
            ConstVal::Bytes(b) => self.literal(b, 6),
            ConstVal::Rat(_) => return Err(Error::Invalid("exact rational carrier unavailable")),
        }
        Ok(())
    }
    fn literal(&mut self, bytes: &[u8], tag: u64) {
        let offset = self.data.len().next_multiple_of(16);
        self.data.resize(offset, 0);
        // The complete data segment is checked against memory32 before encoding.
        // Its eight-byte header holds the length followed by four padding bytes.
        self.data
            .extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        self.data.extend_from_slice(bytes);
        self.word((offset as u64 + 64) | tag);
    }
    #[cfg(test)]
    pub(super) fn new_for_test<'b>(
        zir: &'b ZirModule,
        plan: &'b ModuleRcPlan,
        atoms: AtomTable,
        root: RegionId,
        data: &'b mut Vec<u8>,
        depth: usize,
        closures: &'b ClosureTable,
    ) -> Function<'b> {
        Function {
            zir,
            plan,
            code: String::new(),
            locals: String::new(),
            data,
            atoms,
            root,
            tail: FuncTailPlan::default(),
            depth,
            err: None,
            closures,
        }
    }
    pub fn word(&mut self, n: u64) {
        let _ = writeln!(self.code, "i64.const {n}");
    }
}

#[cfg(test)]
mod pool_slice_edge_tests {
    use super::*;
    use zed_zir::{ElseArm, IdSpan, ModuleBuilder, ModuleRcPlan};

    #[test]
    fn pool_slice_oob_latches_error_for_region_and_else_arm() {
        let zm = ModuleBuilder::new().finish();
        let rc = ModuleRcPlan::default();
        let mut names = zed_intern::Interner::new();
        let atoms = AtomTable::from_interner(&mut names);
        let closures = ClosureTable::default();
        let mut data = Vec::new();
        let mut f = Function::new_for_test(&zm, &rc, atoms, RegionId(0), &mut data, 0, &closures);
        assert!(f.pool_slice::<RegionId>(&[], IdSpan::new(9, 1)).is_empty());
        assert!(f.pool_slice::<ElseArm>(&[], IdSpan::new(9, 1)).is_empty());
        assert!(f.pool_slice::<ValueId>(&[], IdSpan::new(9, 1)).is_empty());
        assert!(pool::<ValueId>(&[], IdSpan::new(9, 1)).is_err());
        assert!(pool::<RegionId>(&[], IdSpan::new(9, 1)).is_err());
        assert!(pool::<ElseArm>(&[], IdSpan::new(9, 1)).is_err());
        assert!(get_region(&zm, RegionId(99)).is_err());
        assert_eq!(f.region_io(RegionId(99)), (&[][..], &[][..]));
        assert_eq!(
            f.pool_slice::<ValueId>(&[ValueId(0)], IdSpan::new(0, 1))
                .len(),
            1
        );
        assert_eq!(
            f.pool_slice::<RegionId>(&[RegionId(0)], IdSpan::new(0, 1))
                .len(),
            1
        );
        assert!(pool::<ValueId>(&[ValueId(0)], IdSpan::new(0, 1)).is_ok());
        assert!(pool::<RegionId>(&[RegionId(0)], IdSpan::new(0, 1)).is_ok());
        assert!(f.slice_from(&[], 1, "short").is_empty());
        assert_eq!(f.slice_from(&[ValueId(0)], 1, "ok").len(), 0);
        assert_eq!(f.first_val(&[], "empty"), ValueId(0));
        assert_eq!(f.first_val(&[ValueId(1)], "ok"), ValueId(1));
        assert!(f.check_err().is_err());
    }
}
