//! Region-local instructions and function-local SSA bindings.
#![forbid(unsafe_code)]

use super::WasmLowerError as Error;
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
    depth: usize,
}

pub(super) type Result<T = ()> = std::result::Result<T, Error>;

// plan_module_rc validates all operand, result and region spans before emission.
pub(super) fn pool<T>(values: &[T], span: zed_zir::IdSpan) -> &[T] {
    let start = span.start as usize;
    &values[start..start + span.len()]
}

pub(super) fn emit_func(
    zir: &ZirModule,
    plan: &ModuleRcPlan,
    id: FuncId,
    root: RegionId,
    atoms: AtomTable,
    data: &mut Vec<u8>,
    simd: Option<&str>,
) -> Result<String> {
    let tail = analyze_func_self_tail_calls_unopt(zir, plan, id, root);
    let mut f = Function {
        zir,
        plan,
        code: String::new(),
        locals: String::new(),
        data,
        atoms,
        root,
        tail,
        depth: 0,
    };
    let reg = &zir.regions.as_slice()[root.0 as usize];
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

impl Function<'_> {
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
    pub fn assign(&mut self, dest: &[ValueId], src: &[ValueId]) {
        // ZIR validates structural region arities before scheduling the nodes.
        assert_eq!(dest.len(), src.len(), "invalid compiler-generated transfer");
        self.gets(src);
        for &v in dest.iter().rev() {
            self.set(v);
        }
    }
    pub fn bind_region(&mut self, rid: RegionId, args: &[ValueId], out: &[ValueId]) -> Result {
        self.assign(&self.zir.regions.as_slice()[rid.0 as usize].params, args);
        self.region(rid)?;
        self.assign(out, &self.zir.regions.as_slice()[rid.0 as usize].results);
        Ok(())
    }
    pub fn region(&mut self, rid: RegionId) -> Result {
        self.depth += 1;
        if self.depth > 192 {
            return Err(Error::Invalid("region nesting exceeds Wasm lowering limit"));
        }
        if rid != self.root {
            self.declare(&self.zir.regions.as_slice()[rid.0 as usize].params);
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
        Ok(())
    }
    fn declare(&mut self, vs: &[ValueId]) {
        for v in vs {
            let _ = write!(self.locals, " (local ${v} i64)");
        }
    }
    fn node(&mut self, rid: RegionId, id: NodeId) -> Result {
        let z = self.zir;
        let node = &z.nodes.as_slice()[id.0 as usize];
        let a = pool(&z.value_pool, node.inputs);
        let out = pool(&z.value_pool, node.outputs);
        self.declare(out);
        match node.kind {
            NodeKind::Const(c) => self.constant(&z.consts.as_slice()[c.0 as usize])?,
            NodeKind::LoadParam { index } => {
                self.get(z.regions.as_slice()[rid.0 as usize].params[index as usize])
            }
            NodeKind::Return => return Ok(()),
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } => {
                if self.tail.is_self_tail_apply(id) {
                    self.assign(&z.regions.as_slice()[self.root.0 as usize].params, a);
                    self.ins("br $tail");
                    return Ok(());
                }
                self.gets(a);
                let _ = writeln!(self.code, "call $zir{}", fid.0);
            }
            NodeKind::Prim(p) => {
                self.prim(id, p, a, out[0])?;
            }
            NodeKind::PortCall { port, .. } => {
                let fd = if port.0 == self.atoms.stderr_port {
                    2
                } else {
                    1
                };
                let _ = writeln!(self.code, "i32.const {fd}");
                self.get(a[1]);
                self.ins("call $write_str i64.const 4");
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
                self.word(f.to_bits());
                self.ins("i64.const 10 call $scalar");
            }
            ConstVal::F32(f) => self.word((u64::from(f.to_bits()) << 32) | 11),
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
    pub fn word(&mut self, n: u64) {
        let _ = writeln!(self.code, "i64.const {n}");
    }
}
