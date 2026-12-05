//! Hash-consed symbolic expression arena with positional alpha-invariant BLAKE3
//! content addressing (`§9.1` Rule 4).
//!
//! Every node's BLAKE3 [`Digest`] is cached at intern time so steady-state
//! digest and cache-hit lookups allocate `0` bytes.

use zed_hash::{Digest, FastHashMap, Hasher};
use zed_num::{CanonF32, CanonF64, Int, Rat};

use super::{SymCarrier, SymId};

const SYM_HASH_DOMAIN: &str = "zed.opt.symbolic.v1";

/// Structural node inside a hash-consed [`SymArena`].
///
/// Variables are addressed strictly by positional binder index (`index: u32`);
/// binder names are debug hints outside the node and never affect equality or
/// BLAKE3 content addresses (`§9.1` Rule 4).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SymNode {
    /// Positional binder variable `v_{index}` with scalar carrier.
    Var {
        /// Zero-based positional binder index.
        index: u32,
        /// Scalar carrier of this binder.
        carrier: SymCarrier,
    },
    /// Exact arbitrary-precision integer constant.
    ConstInt(Int),
    /// Exact canonical rational constant.
    ConstRat(Rat),
    /// Canonical IEEE 754 `f64` constant.
    ConstF64(CanonF64),
    /// Canonical IEEE 754 `f32` constant.
    ConstF32(CanonF32),
    /// Boolean constant.
    ConstBool(bool),
    /// Unary arithmetic negation (`-a`).
    Neg(SymId),
    /// Addition (`a + b`).
    Add(SymId, SymId),
    /// Subtraction (`a - b`).
    Sub(SymId, SymId),
    /// Multiplication (`a * b`).
    Mul(SymId, SymId),
    /// Division (`a / b` or integer `a div b`).
    Div(SymId, SymId),
    /// Remainder / modulo (`a mod b`).
    Mod(SymId, SymId),
    /// Exponentiation (`a ^ b`).
    Pow(SymId, SymId),
    /// Natural exponential (`exp(a)`).
    Exp(SymId),
    /// Natural logarithm (`log(a)`).
    Log(SymId),
    /// Sine (`sin(a)`).
    Sin(SymId),
    /// Cosine (`cos(a)`).
    Cos(SymId),
    /// Logical or bitwise NOT (`!a` / `~a`).
    Not(SymId),
    /// Logical or bitwise AND (`a && b` / `a & b`).
    And(SymId, SymId),
    /// Logical or bitwise OR (`a || b` / `a | b`).
    Or(SymId, SymId),
    /// Logical or bitwise XOR (`a xor b` / `a ^ b`).
    Xor(SymId, SymId),
}

impl SymNode {
    /// Pushes this node's direct child handles onto `out` in left-to-right order.
    pub fn push_children(&self, out: &mut Vec<SymId>) {
        match *self {
            Self::Var { .. }
            | Self::ConstInt(_)
            | Self::ConstRat(_)
            | Self::ConstF64(_)
            | Self::ConstF32(_)
            | Self::ConstBool(_) => {}
            Self::Neg(a)
            | Self::Exp(a)
            | Self::Log(a)
            | Self::Sin(a)
            | Self::Cos(a)
            | Self::Not(a) => out.push(a),
            Self::Add(a, b)
            | Self::Sub(a, b)
            | Self::Mul(a, b)
            | Self::Div(a, b)
            | Self::Mod(a, b)
            | Self::Pow(a, b)
            | Self::And(a, b)
            | Self::Or(a, b)
            | Self::Xor(a, b) => {
                out.push(a);
                out.push(b);
            }
        }
    }

    pub(crate) const fn tag(&self) -> u8 {
        match self {
            Self::Var { .. } => 0,
            Self::ConstInt(_) => 1,
            Self::ConstRat(_) => 2,
            Self::ConstF64(_) => 3,
            Self::ConstF32(_) => 4,
            Self::ConstBool(_) => 5,
            Self::Neg(_) => 6,
            Self::Add(_, _) => 7,
            Self::Sub(_, _) => 8,
            Self::Mul(_, _) => 9,
            Self::Div(_, _) => 10,
            Self::Mod(_, _) => 11,
            Self::Pow(_, _) => 12,
            Self::Exp(_) => 13,
            Self::Log(_) => 14,
            Self::Sin(_) => 15,
            Self::Cos(_) => 16,
            Self::Not(_) => 17,
            Self::And(_, _) => 18,
            Self::Or(_, _) => 19,
            Self::Xor(_, _) => 20,
        }
    }
}

/// Hash-consed symbolic expression DAG arena with cached BLAKE3 digests.
#[derive(Clone, Debug, Default)]
pub struct SymArena {
    nodes: Vec<SymNode>,
    carriers: Vec<SymCarrier>,
    digests: Vec<Digest>,
    intern_map: FastHashMap<SymNode, SymId>,
}

impl SymArena {
    /// Creates an empty symbolic expression arena.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Creates an empty arena with pre-allocated capacity for `cap` nodes.
    #[must_use]
    pub fn with_capacity(cap: usize) -> Self {
        Self {
            nodes: Vec::with_capacity(cap),
            carriers: Vec::with_capacity(cap),
            digests: Vec::with_capacity(cap),
            intern_map: FastHashMap::with_capacity_and_hasher(cap, Default::default()),
        }
    }

    /// Total number of distinct interned nodes in this arena.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Returns `true` when the arena contains zero nodes.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Borrows the [`SymNode`] stored at `id`, if in bounds.
    #[must_use]
    pub fn get(&self, id: SymId) -> Option<&SymNode> {
        self.nodes.get(id.0 as usize)
    }

    /// Returns the cached [`SymCarrier`] of `id` in `O(1)` time (zero allocation).
    #[must_use]
    pub fn carrier(&self, id: SymId) -> Option<SymCarrier> {
        self.carriers.get(id.0 as usize).copied()
    }

    /// Returns the cached alpha-invariant BLAKE3 [`Digest`] of `id` in `O(1)`
    /// time with zero heap allocation.
    #[must_use]
    pub fn digest(&self, id: SymId) -> Option<Digest> {
        self.digests.get(id.0 as usize).copied()
    }

    /// Zero-allocation hash-consing probe for an already-interned node.
    #[must_use]
    pub fn lookup(&self, node: &SymNode) -> Option<SymId> {
        self.intern_map.get(node).copied()
    }

    /// Interns `node`, returning its canonical [`SymId`] (zero allocation on hit).
    pub fn intern(&mut self, node: SymNode) -> SymId {
        if let Some(&existing) = self.intern_map.get(&node) {
            return existing;
        }
        let carrier = self.infer_carrier(&node);
        let digest = self.compute_digest(&node, carrier);
        let id = SymId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(node.clone());
        self.carriers.push(carrier);
        self.digests.push(digest);
        self.intern_map.insert(node, id);
        id
    }

    /// Interns positional variable `v_{index}` with carrier `carrier`.
    pub fn var(&mut self, index: u32, carrier: SymCarrier) -> SymId {
        self.intern(SymNode::Var { index, carrier })
    }

    /// Interns an exact integer constant.
    pub fn int(&mut self, value: Int) -> SymId {
        self.intern(SymNode::ConstInt(value))
    }

    /// Interns an exact small `i64` integer constant.
    pub fn i64(&mut self, value: i64) -> SymId {
        self.int(Int::from(value))
    }

    /// Interns an exact rational constant.
    pub fn rat(&mut self, value: Rat) -> SymId {
        self.intern(SymNode::ConstRat(value))
    }

    /// Interns a canonical IEEE `f64` constant.
    pub fn f64(&mut self, value: CanonF64) -> SymId {
        self.intern(SymNode::ConstF64(value))
    }

    /// Interns a canonical IEEE `f32` constant.
    pub fn f32(&mut self, value: CanonF32) -> SymId {
        self.intern(SymNode::ConstF32(value))
    }

    /// Interns a Boolean constant.
    pub fn bool(&mut self, value: bool) -> SymId {
        self.intern(SymNode::ConstBool(value))
    }

    /// Interns the additive zero constant for `carrier`.
    pub fn zero_of(&mut self, carrier: SymCarrier) -> SymId {
        match carrier {
            SymCarrier::Int => self.int(Int::zero()),
            SymCarrier::Rat => self.rat(Rat::zero()),
            SymCarrier::F64 => self.f64(CanonF64::new(0.0)),
            SymCarrier::F32 => self.f32(CanonF32::new(0.0)),
            SymCarrier::Bool => self.bool(false),
        }
    }

    /// Interns the multiplicative identity constant for `carrier`.
    pub fn one_of(&mut self, carrier: SymCarrier) -> SymId {
        match carrier {
            SymCarrier::Int => self.int(Int::one()),
            SymCarrier::Rat => self.rat(Rat::one()),
            SymCarrier::F64 => self.f64(CanonF64::new(1.0)),
            SymCarrier::F32 => self.f32(CanonF32::new(1.0)),
            SymCarrier::Bool => self.bool(true),
        }
    }

    /// Interns unary negation `-a`.
    pub fn neg(&mut self, a: SymId) -> SymId {
        self.intern(SymNode::Neg(a))
    }

    /// Interns addition `a + b`.
    pub fn add(&mut self, a: SymId, b: SymId) -> SymId {
        self.intern(SymNode::Add(a, b))
    }

    /// Interns subtraction `a - b`.
    pub fn sub(&mut self, a: SymId, b: SymId) -> SymId {
        self.intern(SymNode::Sub(a, b))
    }

    /// Interns multiplication `a * b`.
    pub fn mul(&mut self, a: SymId, b: SymId) -> SymId {
        self.intern(SymNode::Mul(a, b))
    }

    /// Interns division `a / b`.
    pub fn div(&mut self, a: SymId, b: SymId) -> SymId {
        self.intern(SymNode::Div(a, b))
    }

    /// Interns remainder/modulo `a mod b`.
    pub fn rem(&mut self, a: SymId, b: SymId) -> SymId {
        self.intern(SymNode::Mod(a, b))
    }

    /// Interns exponentiation `a ^ b`.
    pub fn pow(&mut self, a: SymId, b: SymId) -> SymId {
        self.intern(SymNode::Pow(a, b))
    }

    /// Interns `exp(a)`.
    pub fn exp(&mut self, a: SymId) -> SymId {
        self.intern(SymNode::Exp(a))
    }

    /// Interns `log(a)`.
    pub fn log(&mut self, a: SymId) -> SymId {
        self.intern(SymNode::Log(a))
    }

    /// Interns `sin(a)`.
    pub fn sin(&mut self, a: SymId) -> SymId {
        self.intern(SymNode::Sin(a))
    }

    /// Interns `cos(a)`.
    pub fn cos(&mut self, a: SymId) -> SymId {
        self.intern(SymNode::Cos(a))
    }

    /// Interns logical/bitwise NOT `!a`.
    pub fn not(&mut self, a: SymId) -> SymId {
        self.intern(SymNode::Not(a))
    }

    /// Interns logical/bitwise AND `a && b`.
    pub fn and(&mut self, a: SymId, b: SymId) -> SymId {
        self.intern(SymNode::And(a, b))
    }

    /// Interns logical/bitwise OR `a || b`.
    pub fn or(&mut self, a: SymId, b: SymId) -> SymId {
        self.intern(SymNode::Or(a, b))
    }

    /// Interns logical/bitwise XOR `a xor b`.
    pub fn xor(&mut self, a: SymId, b: SymId) -> SymId {
        self.intern(SymNode::Xor(a, b))
    }

    fn infer_carrier(&self, node: &SymNode) -> SymCarrier {
        match *node {
            SymNode::Var { carrier, .. } => carrier,
            SymNode::ConstInt(_) => SymCarrier::Int,
            SymNode::ConstRat(_) => SymCarrier::Rat,
            SymNode::ConstF64(_) => SymCarrier::F64,
            SymNode::ConstF32(_) => SymCarrier::F32,
            SymNode::ConstBool(_) => SymCarrier::Bool,
            SymNode::Neg(a)
            | SymNode::Exp(a)
            | SymNode::Log(a)
            | SymNode::Sin(a)
            | SymNode::Cos(a)
            | SymNode::Not(a)
            | SymNode::Add(a, _)
            | SymNode::Sub(a, _)
            | SymNode::Mul(a, _)
            | SymNode::Div(a, _)
            | SymNode::Mod(a, _)
            | SymNode::Pow(a, _)
            | SymNode::And(a, _)
            | SymNode::Or(a, _)
            | SymNode::Xor(a, _) => self.carrier(a).unwrap_or(SymCarrier::Int),
        }
    }

    fn compute_digest(&self, node: &SymNode, carrier: SymCarrier) -> Digest {
        let mut h = Hasher::with_domain(SYM_HASH_DOMAIN);
        h.write_tag(node.tag());
        h.write_u8(carrier.tag());
        match node {
            SymNode::Var { index, .. } => h.write_u32(*index),
            SymNode::ConstInt(n) => hash_int_canon(&mut h, n),
            SymNode::ConstRat(r) => {
                hash_int_canon(&mut h, r.num_ref());
                hash_int_canon(&mut h, r.den_ref());
            }
            SymNode::ConstF64(f) => h.write_u64(f.to_bits()),
            SymNode::ConstF32(f) => h.write_u32(f.to_bits()),
            SymNode::ConstBool(b) => h.write_bool(*b),
            SymNode::Neg(a)
            | SymNode::Exp(a)
            | SymNode::Log(a)
            | SymNode::Sin(a)
            | SymNode::Cos(a)
            | SymNode::Not(a) => {
                h.write_digest(self.digest(*a).unwrap_or(Digest::ZERO));
            }
            SymNode::Add(a, b)
            | SymNode::Sub(a, b)
            | SymNode::Mul(a, b)
            | SymNode::Div(a, b)
            | SymNode::Mod(a, b)
            | SymNode::Pow(a, b)
            | SymNode::And(a, b)
            | SymNode::Or(a, b)
            | SymNode::Xor(a, b) => {
                h.write_digest(self.digest(*a).unwrap_or(Digest::ZERO));
                h.write_digest(self.digest(*b).unwrap_or(Digest::ZERO));
            }
        }
        h.finish()
    }
}

fn hash_int_canon(h: &mut Hasher, value: &Int) {
    if let Some(small) = value.as_small() {
        h.write_tag(0);
        h.write_i64(small);
    } else {
        h.write_tag(1);
        h.write_str(&value.to_string());
    }
}
