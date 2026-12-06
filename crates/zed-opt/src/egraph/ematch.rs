//! Compiled bytecode pattern e-matcher (`EmatchProgram`, `EmatchInst`,
//! `EmatchConfig`, `ConstPat`) (`R7-02a/ematch-rules`).
//!
//! Strictly iterative VM execution and deterministic operator indexing are
//! re-exported here ([`run_ematch`], [`run_ematch_indexed`], [`EGraphIndex`]).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_num::{CanonF32, CanonF64, Int, Rat};

use super::node::{EAcOp, EBinOp, ENode, EUnaryOp};
use super::pat::{DEFAULT_MAX_PAT_NODES, EPat, EPatNode, EmatchError, PatId, PatVar};

pub use super::ematch_vm::{EGraphIndex, EmatchHit, run_ematch, run_ematch_indexed};

/// Resource bounds enforced by [`run_ematch`] and [`run_ematch_indexed`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EmatchConfig {
    /// Maximum matches returned for a single e-match program invocation.
    pub max_matches_per_rule: usize,
    /// Maximum VM instruction steps allowed before stopping deterministically.
    pub max_vm_steps: usize,
}

impl Default for EmatchConfig {
    fn default() -> Self {
        Self {
            max_matches_per_rule: 10_000,
            max_vm_steps: 200_000,
        }
    }
}

impl EmatchConfig {
    /// Validates that every limit field is strictly positive.
    pub fn validate(&self) -> Result<(), EmatchError> {
        if self.max_matches_per_rule == 0 {
            return Err(EmatchError::InvalidLimit {
                field: "max_matches_per_rule",
            });
        }
        if self.max_vm_steps == 0 {
            return Err(EmatchError::InvalidLimit {
                field: "max_vm_steps",
            });
        }
        Ok(())
    }
}

/// Constant payload matched by [`EmatchInst::MatchConst`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ConstPat {
    /// Exact integer constant.
    Int(Int),
    /// Exact rational constant.
    Rat(Rat),
    /// Canonical `f64` constant.
    F64(CanonF64),
    /// Canonical `f32` constant.
    F32(CanonF32),
    /// Boolean literal constant.
    Bool(bool),
}

impl ConstPat {
    pub(crate) fn matches_node(&self, node: &ENode) -> bool {
        match (self, node) {
            (Self::Int(a), ENode::ConstInt(b)) => a == b,
            (Self::Rat(a), ENode::ConstRat(b)) => a == b,
            (Self::F64(a), ENode::ConstF64(b)) => a == b,
            (Self::F32(a), ENode::ConstF32(b)) => a == b,
            (Self::Bool(a), ENode::ConstBool(b)) => a == b,
            _ => false,
        }
    }
}

/// Flat-arena bytecode instruction executed by the iterative e-matching VM.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum EmatchInst {
    /// Binds register `0` to the root [`super::node::EClassId`] being probed.
    BindRoot,
    /// Requires register `reg` to contain an e-node equal to `expected`.
    MatchConst {
        /// Target register holding the canonical class to inspect.
        reg: u32,
        /// Constant literal to match.
        expected: ConstPat,
    },
    /// Matches `Unary(op, child)` in `reg`, writing `child` to `child_reg`.
    MatchUnary {
        /// Register holding the class to inspect.
        reg: u32,
        /// Required unary operator.
        op: EUnaryOp,
        /// Destination register for the matched operand class.
        child_reg: u32,
    },
    /// Matches `Binary(op, lhs, rhs)` in `reg`, writing operands to `lhs_reg`/`rhs_reg`.
    MatchBinary {
        /// Register holding the class to inspect.
        reg: u32,
        /// Required binary operator.
        op: EBinOp,
        /// Destination register for the left operand class.
        lhs_reg: u32,
        /// Destination register for the right operand class.
        rhs_reg: u32,
    },
    /// Matches `AcMulti(op, args)` of length `elem_regs.len()` in `reg`.
    MatchAc {
        /// Register holding the class to inspect.
        reg: u32,
        /// Required AC operator.
        op: EAcOp,
        /// Destination registers for each AC operand slot.
        elem_regs: Vec<u32>,
    },
    /// Matches `CtSelect { cond, then_val, else_val }` in `reg`.
    MatchCtSelect {
        /// Register holding the class to inspect.
        reg: u32,
        /// Destination register for `cond`.
        cond_reg: u32,
        /// Destination register for `then_val`.
        then_reg: u32,
        /// Destination register for `else_val`.
        else_reg: u32,
    },
    /// Matches `Op { tag, args }` of length `arg_regs.len()` in `reg`.
    MatchOp {
        /// Register holding the class to inspect.
        reg: u32,
        /// Required operator discriminant.
        tag: u32,
        /// Destination registers for ordered operands.
        arg_regs: Vec<u32>,
    },
    /// Enforces non-linear repeated-variable equality (`regs[reg_a] == regs[reg_b]`).
    CheckEq {
        /// First occurrence register of a repeated [`PatVar`].
        reg_a: u32,
        /// Repeated occurrence register of the same [`PatVar`].
        reg_b: u32,
    },
}

/// Root operator key used to filter candidate e-classes in `O(matching_classes)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum RootFilter {
    Any,
    ConstInt,
    ConstRat,
    ConstF64,
    ConstF32,
    ConstBool,
    Unary(EUnaryOp),
    Binary(EBinOp),
    AcMulti(EAcOp),
    CtSelect,
    Op(u32),
}

impl RootFilter {
    pub(crate) fn from_node(node: &ENode) -> Option<Self> {
        match node {
            ENode::ConstInt(_) => Some(Self::ConstInt),
            ENode::ConstRat(_) => Some(Self::ConstRat),
            ENode::ConstF64(_) => Some(Self::ConstF64),
            ENode::ConstF32(_) => Some(Self::ConstF32),
            ENode::ConstBool(_) => Some(Self::ConstBool),
            ENode::Var(_) => None,
            ENode::Unary(op, _) => Some(Self::Unary(*op)),
            ENode::Binary(op, _, _) => Some(Self::Binary(*op)),
            ENode::AcMulti(op, _) => Some(Self::AcMulti(*op)),
            ENode::CtSelect { .. } => Some(Self::CtSelect),
            ENode::Op { tag, .. } => Some(Self::Op(*tag)),
        }
    }

    pub(crate) fn from_pat(node: &EPatNode) -> Self {
        match node {
            EPatNode::Var(_) => Self::Any,
            EPatNode::ConstInt(_) => Self::ConstInt,
            EPatNode::ConstRat(_) => Self::ConstRat,
            EPatNode::ConstF64(_) => Self::ConstF64,
            EPatNode::ConstF32(_) => Self::ConstF32,
            EPatNode::ConstBool(_) => Self::ConstBool,
            EPatNode::Unary(op, _) => Self::Unary(*op),
            EPatNode::Binary(op, _, _) => Self::Binary(*op),
            EPatNode::AcMulti(op, _) => Self::AcMulti(*op),
            EPatNode::CtSelect { .. } => Self::CtSelect,
            EPatNode::Op { tag, .. } => Self::Op(*tag),
        }
    }
}

/// Compiled flat-arena bytecode e-matching program for one [`EPat`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EmatchProgram {
    pub(crate) instructions: Vec<EmatchInst>,
    pub(crate) num_regs: usize,
    pub(crate) vars: Vec<PatVar>,
    pub(crate) var_regs: Vec<u32>,
    pub(crate) var_slots: FastHashMap<PatVar, usize>,
    pub(crate) root_filter: RootFilter,
}

impl EmatchProgram {
    /// Compiles a validated [`EPat`] into a flat-arena bytecode [`EmatchProgram`].
    pub fn compile(pat: &EPat) -> Result<Self, EmatchError> {
        pat.validate(DEFAULT_MAX_PAT_NODES)?;
        Ok(Self::compile_valid(pat))
    }

    pub(crate) fn compile_valid(pat: &EPat) -> Self {
        let vars = pat.collect_vars();
        let mut var_slots = FastHashMap::default();
        for (slot, &v) in vars.iter().enumerate() {
            var_slots.insert(v, slot);
        }
        let mut ctx = CompileCtx {
            var_slots: &var_slots,
            var_first_reg: vec![None; vars.len()],
            instructions: vec![EmatchInst::BindRoot],
            next_reg: 1,
            queue: vec![(pat.root(), 0)],
        };
        let mut head = 0usize;
        while head < ctx.queue.len() {
            let (pid, reg) = ctx.queue[head];
            head += 1;
            ctx.emit_node(&pat.nodes()[pid.0 as usize], reg);
        }
        let var_regs = ctx
            .var_first_reg
            .into_iter()
            .map(|r| r.unwrap_or(0))
            .collect();
        Self {
            instructions: ctx.instructions,
            num_regs: ctx.next_reg as usize,
            vars,
            var_regs,
            var_slots,
            root_filter: RootFilter::from_pat(pat.root_node()),
        }
    }

    /// Returns the flat bytecode instruction stream.
    #[must_use]
    pub fn instructions(&self) -> &[EmatchInst] {
        &self.instructions
    }

    /// Returns the total register count required by this program.
    #[must_use]
    pub const fn num_regs(&self) -> usize {
        self.num_regs
    }

    /// Returns the distinct LHS [`PatVar`]s in ascending canonical order.
    #[must_use]
    pub fn vars(&self) -> &[PatVar] {
        &self.vars
    }

    pub(crate) fn var_slots(&self) -> &FastHashMap<PatVar, usize> {
        &self.var_slots
    }
}

struct CompileCtx<'a> {
    var_slots: &'a FastHashMap<PatVar, usize>,
    var_first_reg: Vec<Option<u32>>,
    instructions: Vec<EmatchInst>,
    next_reg: u32,
    queue: Vec<(PatId, u32)>,
}

impl CompileCtx<'_> {
    fn alloc_reg(&mut self, pid: PatId) -> u32 {
        let r = self.next_reg;
        self.next_reg += 1;
        self.queue.push((pid, r));
        r
    }

    fn emit_node(&mut self, node: &EPatNode, reg: u32) {
        match node {
            EPatNode::Var(v) => {
                let slot = self.var_slots[v];
                if let Some(first) = self.var_first_reg[slot] {
                    self.instructions.push(EmatchInst::CheckEq {
                        reg_a: first,
                        reg_b: reg,
                    });
                } else {
                    self.var_first_reg[slot] = Some(reg);
                }
            }
            EPatNode::ConstInt(n) => self.push_const(reg, ConstPat::Int(n.clone())),
            EPatNode::ConstRat(r) => self.push_const(reg, ConstPat::Rat(r.clone())),
            EPatNode::ConstF64(f) => self.push_const(reg, ConstPat::F64(*f)),
            EPatNode::ConstF32(f) => self.push_const(reg, ConstPat::F32(*f)),
            EPatNode::ConstBool(b) => self.push_const(reg, ConstPat::Bool(*b)),
            EPatNode::Unary(op, a) => {
                let child_reg = self.alloc_reg(*a);
                self.instructions.push(EmatchInst::MatchUnary {
                    reg,
                    op: *op,
                    child_reg,
                });
            }
            EPatNode::Binary(op, a, b) => {
                let lhs_reg = self.alloc_reg(*a);
                let rhs_reg = self.alloc_reg(*b);
                self.instructions.push(EmatchInst::MatchBinary {
                    reg,
                    op: *op,
                    lhs_reg,
                    rhs_reg,
                });
            }
            EPatNode::AcMulti(op, args) => {
                let elem_regs = args.iter().map(|&a| self.alloc_reg(a)).collect();
                self.instructions.push(EmatchInst::MatchAc {
                    reg,
                    op: *op,
                    elem_regs,
                });
            }
            EPatNode::CtSelect {
                cond,
                then_val,
                else_val,
            } => {
                let cond_reg = self.alloc_reg(*cond);
                let then_reg = self.alloc_reg(*then_val);
                let else_reg = self.alloc_reg(*else_val);
                self.instructions.push(EmatchInst::MatchCtSelect {
                    reg,
                    cond_reg,
                    then_reg,
                    else_reg,
                });
            }
            EPatNode::Op { tag, args } => {
                let arg_regs = args.iter().map(|&a| self.alloc_reg(a)).collect();
                self.instructions.push(EmatchInst::MatchOp {
                    reg,
                    tag: *tag,
                    arg_regs,
                });
            }
        }
    }

    fn push_const(&mut self, reg: u32, expected: ConstPat) {
        self.instructions
            .push(EmatchInst::MatchConst { reg, expected });
    }
}
