//! Scheduled register transfers shared by the native and compute targets.
#![forbid(unsafe_code)]
use super::MlirLowerError as Error;
use std::collections::HashMap;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, ModuleRcPlan, NodeId, NodeKind as K, RegionId, ValueId,
    ZirModule,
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
}
pub(super) struct Builder<'a, 'b> {
    pub z: &'a ZirModule,
    pub plan: &'a ModuleRcPlan,
    pub outlined: &'b mut Vec<RegionId>,
    pub ops: Vec<Inst>,
    registers: HashMap<ValueId, Reg>,
    slots: usize,
    labels: usize,
    pub debug: bool,
}
pub(crate) fn program(z: &ZirModule, debug: bool) -> Result<Program> {
    let entry = z.entry.ok_or(Error::Invalid("missing entry function"))?.0 as usize;
    for (id, n) in z.nodes.iter_enumerated() {
        if matches!(
            n.kind,
            K::PortCall { .. }
                | K::Lambda { .. }
                | K::DagSchedule { .. }
                | K::Apply {
                    target: ApplyTarget::Indirect
                }
        ) || matches!(n.kind,K::Prim(p) if !super::primitive::supported(p))
        {
            return Err(Error::Unsupported(id, n.kind));
        }
    }
    if !z.cryptosafe_funcs.is_empty() {
        return Err(Error::Invalid("cryptosafe lowering unavailable"));
    }
    let plan = zed_zir::plan_module_rc(z).map_err(|e| Error::Graph(e.to_string()))?;
    let mut outlined: Vec<_> = z.funcs.iter_enumerated().map(|(_, f)| f.body).collect();
    let mut functions = Vec::new();
    while let Some(&body) = outlined.get(functions.len()) {
        let mut b = Builder {
            z,
            plan: &plan,
            outlined: &mut outlined,
            ops: Vec::new(),
            registers: HashMap::new(),
            slots: 0,
            labels: 0,
            debug,
        };
        let params = b.declare(&z.regions.as_slice()[body.0 as usize].params);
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
    if !functions[entry].params.is_empty() {
        return Err(Error::Invalid("entry requires main()"));
    }
    Ok(Program { functions, entry })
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
                K::Const(c) => self.ops.push(Inst::Copy(
                    o[0],
                    literal(&z.consts.as_slice()[c.0 as usize])?,
                )),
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
                } => self.ops.push(Inst::Call(o[0], f as usize, a)),
                K::Prim(p) => self.primitive(id, p, &a, o[0])?,
                k => self.control(k, id, &a, &o, depth + 1)?,
            }
            if self.debug && matches!(n.kind, K::Prim(_) | K::Const(_)) {
                self.ops.push(Inst::Trace(o[0], id))
            }
        }
        self.regs(&reg.results)
    }
    pub fn bind(&mut self, r: RegionId, a: &[Reg], d: usize) -> Result<Vec<Reg>> {
        let p = self.declare(&self.z.regions.as_slice()[r.0 as usize].params);
        self.assign(&p, a);
        self.region(r, d)
    }
}
fn literal(c: &ConstVal) -> Result<Arg> {
    let (tag, bits) = match c {
        ConstVal::Int(i) => (0, i.to_i64().ok_or(Error::Invalid("integer exceeds i64"))?),
        ConstVal::Bool(b) => (1, i64::from(*b)),
        ConstVal::F64(f) => (2, f.to_bits() as i64),
        ConstVal::F32(f) => (3, i64::from(f.to_bits())),
        ConstVal::Atom(a) => (4, i64::from(a.0)),
        ConstVal::Unit => (5, 0),
        _ => return Err(Error::Invalid("unsupported literal carrier")),
    };
    Ok(Arg::Word(tag, bits))
}
