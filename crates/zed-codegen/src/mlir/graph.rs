//! Scheduled register transfers shared by the native and compute targets.
#![forbid(unsafe_code)]
use super::MlirLowerError as Error;
use crate::tail_call::{FuncTailPlan, analyze_func_self_tail_calls_unopt};
use zed_hash::FastHashMap;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, ModuleRcPlan, NodeId, NodeKind as K, PortOp, RegionId, ValueId,
    ZirModule, ZirType,
};

pub(crate) type Result<T> = std::result::Result<T, Error>;
pub(crate) type Reg = usize;
#[derive(Clone, Copy, Debug)]
pub(crate) enum Arg {
    Reg(Reg),
    Word(i64, i64),
}
impl From<Reg> for Arg {
    fn from(v: Reg) -> Self {
        Self::Reg(v)
    }
}
pub(crate) enum Inst {
    Copy(Reg, Arg),
    Eval(Reg, &'static str, Vec<Arg>),
    Call(Reg, usize, Vec<Reg>),
    Fork(Reg, Vec<usize>, Vec<Reg>, Option<Reg>),
    Label(usize),
    Jump(usize),
    Branch(Reg, usize, usize),
    Trace(Reg, NodeId),
    Return(Reg),
}
pub(crate) struct Function {
    pub params: Vec<Reg>,
    pub slots: usize,
    pub ops: Vec<Inst>,
}
pub(crate) struct Program {
    pub functions: Vec<Function>,
    pub entry: usize,
    pub str_pool: Vec<Vec<u8>>,
    pub cli_entry: bool,
}
pub(super) struct Builder<'a, 'b> {
    pub z: &'a ZirModule,
    pub plan: &'a ModuleRcPlan,
    pub outlined: &'b mut Vec<RegionId>,
    pub str_pool: &'b mut Vec<Vec<u8>>,
    pub str_index: &'b mut FastHashMap<Vec<u8>, usize>,
    pub ops: Vec<Inst>,
    registers: FastHashMap<ValueId, Reg>,
    slots: usize,
    labels: usize,
    pub debug: bool,
    pub host: bool,
    tail: FuncTailPlan,
    tail_loop: Option<(usize, Vec<Reg>)>,
}
/// Strict numerical/compute subset shared with GPU device lowering (`CUDA` / `SPIR-V`).
pub(crate) fn program(z: &ZirModule, debug: bool) -> Result<Program> {
    build_program(z, debug, false)
}
/// Full native CPU MLIR/LLVM subset including UTF-8 strings, `Bytes`, bitwise ops,
/// `MainArgs`, `stdout`/`stderr` push ports, and self-tail-call loops.
pub(crate) fn program_host(z: &ZirModule, debug: bool) -> Result<Program> {
    build_program(z, debug, true)
}
fn validate_nodes(z: &ZirModule, host: bool) -> Result<()> {
    for (id, n) in z.nodes.iter_enumerated() {
        let port_bad = matches!(n.kind, K::PortCall { op, .. } if !host || op != PortOp::Push);
        if port_bad
            || matches!(
                n.kind,
                K::Lambda { .. }
                    | K::DagSchedule { .. }
                    | K::Apply {
                        target: ApplyTarget::Indirect
                    }
            )
            || matches!(n.kind, K::Prim(p) if !super::primitive::supported(p, host))
        {
            return Err(Error::Unsupported(id, n.kind));
        }
    }
    if !z.cryptosafe_funcs.is_empty() {
        return Err(Error::Invalid("cryptosafe lowering unavailable"));
    }
    Ok(())
}
fn build_program(z: &ZirModule, debug: bool, host: bool) -> Result<Program> {
    let entry = z.entry.ok_or(Error::Invalid("missing entry function"))?.0 as usize;
    validate_nodes(z, host)?;
    let plan = zed_zir::plan_module_rc(z).map_err(|e| Error::Graph(e.to_string()))?;
    let mut outlined: Vec<_> = z.funcs.iter_enumerated().map(|(_, f)| f.body).collect();
    let mut str_pool = Vec::new();
    let mut str_index = FastHashMap::default();
    let mut functions = Vec::new();
    let top_count = z.funcs.len();
    while let Some(&body) = outlined.get(functions.len()) {
        let fidx = functions.len();
        let tail = if host && fidx < top_count {
            analyze_func_self_tail_calls_unopt(z, &plan, FuncId(fidx as u32), body)
        } else {
            FuncTailPlan::default()
        };
        let mut b = Builder {
            z,
            plan: &plan,
            outlined: &mut outlined,
            str_pool: &mut str_pool,
            str_index: &mut str_index,
            ops: Vec::new(),
            registers: FastHashMap::default(),
            slots: 0,
            labels: 0,
            debug,
            host,
            tail,
            tail_loop: None,
        };
        let params = b.declare(&z.regions.as_slice()[body.0 as usize].params);
        if b.tail.has_self_tail() {
            let lbl = b.label();
            b.ops.push(Inst::Jump(lbl));
            b.ops.push(Inst::Label(lbl));
            b.tail_loop = Some((lbl, params.clone()));
        }
        let result = b.region(body, 0)?;
        let [v] = result[..] else {
            return Err(Error::Invalid("expected one function result"));
        };
        b.ops.push(Inst::Return(v));
        functions.push(Function {
            params,
            ops: b.ops,
            slots: b.slots,
        });
    }
    let entry_body = &z.regions.as_slice()[z.funcs.as_slice()[entry].body.0 as usize];
    let cli_entry = match entry_body.params.as_slice() {
        [] => false,
        [p] if host
            && matches!(
                &z.edge_facts[p.0 as usize].ty,
                ZirType::Record(_) | ZirType::Unknown
            ) =>
        {
            true
        }
        _ => return Err(Error::Invalid("entry requires main()")),
    };
    Ok(Program {
        functions,
        entry,
        str_pool,
        cli_entry,
    })
}
impl Builder<'_, '_> {
    pub fn label(&mut self) -> usize {
        let l = self.labels;
        self.labels += 1;
        l
    }
    pub fn scratch(&mut self) -> Reg {
        let r = self.slots;
        self.slots += 1;
        r
    }
    pub fn declare(&mut self, vs: &[ValueId]) -> Vec<Reg> {
        vs.iter()
            .map(|v| {
                let r = self.scratch();
                self.registers.insert(*v, r);
                r
            })
            .collect()
    }
    pub fn regs(&self, vs: &[ValueId]) -> Result<Vec<Reg>> {
        vs.iter()
            .map(|v| {
                self.registers
                    .get(v)
                    .copied()
                    .ok_or(Error::Invalid("unbound region capture"))
            })
            .collect()
    }
    /// The ZIR validator checked region transfer arities before scheduling.
    pub fn assign(&mut self, d: &[Reg], s: &[Reg]) {
        debug_assert_eq!(d.len(), s.len());
        self.ops
            .extend(d.iter().zip(s).map(|(&a, &b)| Inst::Copy(a, b.into())));
    }
    pub fn eval(&mut self, d: Reg, name: &'static str, args: impl IntoIterator<Item = Arg>) {
        self.ops
            .push(Inst::Eval(d, name, args.into_iter().collect()));
    }
    pub fn region(&mut self, r: RegionId, depth: usize) -> Result<Vec<Reg>> {
        if depth > 192 {
            return Err(Error::Invalid("region nesting limit"));
        }
        let z = self.z;
        let reg = &z.regions.as_slice()[r.0 as usize];
        let plan = self
            .plan
            .region(r)
            .ok_or(Error::Invalid("missing schedule"))?;
        for &id in &plan.node_order {
            let n = z.nodes.as_slice()[id.0 as usize];
            let a = self.regs(
                z.node_inputs(id)
                    .ok_or(Error::Invalid("invalid operands"))?,
            )?;
            let o = self.declare(
                z.node_outputs(id)
                    .ok_or(Error::Invalid("invalid results"))?,
            );
            if matches!(n.kind, K::Apply { .. }) && o.len() != 1 {
                return Err(Error::Invalid("expected one call result"));
            }
            match n.kind {
                K::Return => (),
                K::Const(c) => {
                    let arg = self.literal(&z.consts.as_slice()[c.0 as usize])?;
                    self.ops.push(Inst::Copy(o[0], arg));
                }
                K::LoadParam { index } => self.ops.push(Inst::Copy(
                    o[0],
                    self.regs(&reg.params[index as usize..=index as usize])?[0].into(),
                )),
                K::Apply {
                    target: ApplyTarget::Direct(f),
                } if z.intrinsic_of(f) == Some(zed_zir::IntrinsicId::MathSqrt) => {
                    let [x] = a[..] else {
                        return Err(Error::Invalid("invalid sqrt signature"));
                    };
                    self.eval(o[0], "sqrt", [x.into()]);
                    if self.debug {
                        self.ops.push(Inst::Trace(o[0], id));
                    }
                }
                K::Apply {
                    target: ApplyTarget::Direct(FuncId(f)),
                } => self.emit_direct_call(id, f as usize, a, o[0]),
                K::PortCall {
                    port,
                    op: PortOp::Push,
                } if self.host => {
                    let payload = *a.get(1).ok_or(Error::Invalid("missing port push value"))?;
                    self.eval(
                        o[0],
                        "port_push",
                        [Arg::Word(4, i64::from(port.0)), payload.into()],
                    );
                }
                K::Prim(p) => self.primitive(id, p, &a, o[0])?,
                k => self.control(k, id, &a, &o, depth + 1)?,
            }
            if self.debug && matches!(n.kind, K::Prim(_) | K::Const(_)) {
                self.ops.push(Inst::Trace(o[0], id))
            }
        }
        self.regs(&reg.results)
    }
    fn emit_direct_call(&mut self, id: NodeId, f: usize, a: Vec<Reg>, out: Reg) {
        if self.tail.is_self_tail_apply(id)
            && let Some((lbl, ref fparams)) = self.tail_loop
        {
            let fparams = fparams.clone();
            let tmp: Vec<Reg> = (0..a.len()).map(|_| self.scratch()).collect();
            self.assign(&tmp, &a);
            self.assign(&fparams, &tmp);
            self.ops.push(Inst::Jump(lbl));
            let dead = self.label();
            self.ops.push(Inst::Label(dead));
        } else {
            self.ops.push(Inst::Call(out, f, a));
        }
    }
    pub fn bind(&mut self, r: RegionId, a: &[Reg], d: usize) -> Result<Vec<Reg>> {
        let p = self.declare(&self.z.regions.as_slice()[r.0 as usize].params);
        self.assign(&p, a);
        self.region(r, d)
    }
    fn intern_bytes(&mut self, bytes: &[u8]) -> i64 {
        let idx = if let Some(&existing) = self.str_index.get(bytes) {
            existing
        } else {
            let next = self.str_pool.len();
            self.str_pool.push(bytes.to_vec());
            self.str_index.insert(bytes.to_vec(), next);
            next
        };
        -(idx as i64) - 1
    }
    fn literal(&mut self, c: &ConstVal) -> Result<Arg> {
        let (tag, bits) = match c {
            ConstVal::Int(i) => (0, i.to_i64().ok_or(Error::Invalid("integer exceeds i64"))?),
            ConstVal::Bool(b) => (1, i64::from(*b)),
            ConstVal::F64(f) => (2, f.to_bits() as i64),
            ConstVal::F32(f) => (3, i64::from(f.to_bits())),
            ConstVal::Atom(a) => (4, i64::from(a.0)),
            ConstVal::Unit => (5, 0),
            ConstVal::Str(s) if self.host => (9, self.intern_bytes(s.as_bytes())),
            ConstVal::Bytes(bs) if self.host => (10, self.intern_bytes(bs)),
            _ => return Err(Error::Invalid("unsupported literal carrier")),
        };
        Ok(Arg::Word(tag, bits))
    }
}

#[cfg(test)]
pub(super) fn run_control_for_test(
    z: &ZirModule,
    valid: &ZirModule,
    k: K,
    id: NodeId,
    a: &[Reg],
    o: &[Reg],
) -> Result<()> {
    let plan = zed_zir::plan_module_rc(valid).map_err(|e| Error::Graph(e.to_string()))?;
    let (mut outlined, mut str_pool, mut str_index) =
        (Vec::new(), Vec::new(), FastHashMap::default());
    let mut b = Builder {
        z,
        plan: &plan,
        outlined: &mut outlined,
        str_pool: &mut str_pool,
        str_index: &mut str_index,
        ops: Vec::new(),
        registers: FastHashMap::default(),
        slots: 0,
        labels: 0,
        debug: false,
        host: true,
        tail: FuncTailPlan::default(),
        tail_loop: None,
    };
    b.control(k, id, a, o, 0)
}
