//! Validated multi-output DBSP plan specification ([`CompiledDbspPlan`]) and its
//! builder ([`DbspPlanBuilder`]) for long-lived incremental plan handles
//! (`ZedPL/zedc#7`, `design/03-05 §5.3`).
//!
//! A plan is a DAG over `ZBatch<i64, i64>` delta streams in topological order:
//! every node may read only strictly earlier nodes, so evaluation order is fixed
//! and deterministic. Recursion enters exclusively through
//! [`PlanOp::NestedReach`] (mutable-edge `nested_fix`, `ZedPL/zedc#8`), so a
//! single atomic step can update seeds, edges, witnesses, and answers together.
//! Any node may feed several consumers and several named output ports; a node
//! consumed by any [`PlanOp::Join`] keeps exactly **one** shared retained
//! arrangement regardless of how many joins read it.

#![forbid(unsafe_code)]

use crate::abi_dbsp_ops::{FILTER_VAL_MOD_ZERO, MAP_KEY_MOD};
use crate::dbsp::DbspError;

/// Topological index of a node inside a [`CompiledDbspPlan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PlanNode(pub(crate) u32);

impl PlanNode {
    /// Returns the zero-based topological node index.
    #[inline]
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Indexed input port of a [`CompiledDbspPlan`] (declaration order).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct InputPort(pub(crate) u32);

impl InputPort {
    /// Returns the zero-based input port index.
    #[inline]
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Indexed output port of a [`CompiledDbspPlan`] (declaration order).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct OutputPort(pub(crate) u32);

impl OutputPort {
    /// Returns the zero-based output port index.
    #[inline]
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Column selected by a [`JoinProjection`] from a join row `(k, (l, r))`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum JoinColumn {
    /// Shared join key `k`.
    Key,
    /// Left payload `l`.
    Left,
    /// Right payload `r`.
    Right,
    /// Constant (for example a rule-head identifier `c`).
    Const(i64),
}

impl JoinColumn {
    #[inline]
    pub(crate) const fn pick(self, key: i64, left: i64, right: i64) -> i64 {
        match self {
            Self::Key => key,
            Self::Left => left,
            Self::Right => right,
            Self::Const(c) => c,
        }
    }
}

/// Linear projection `(k, (l, r)) ↦ (key, val)` applied to join output rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct JoinProjection {
    /// Column becoming the output key.
    pub key: JoinColumn,
    /// Column becoming the output value.
    pub val: JoinColumn,
}

/// One plan operator; every source reference is a strictly earlier [`PlanNode`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PlanOp {
    /// External signed delta batch fed through `port`.
    Input {
        /// Bound input port.
        port: InputPort,
    },
    /// Linear key/value map (`eval_zset_map` tags, checked arithmetic).
    Map {
        /// Source node.
        src: PlanNode,
        /// Map discriminant (`MAP_*`).
        tag: u32,
        /// Map parameter.
        param: i64,
    },
    /// Linear predicate filter (`eval_zset_filter` tags except non-linear `FILTER_POS_WEIGHT`).
    Filter {
        /// Source node.
        src: PlanNode,
        /// Predicate discriminant (`FILTER_*`).
        tag: u32,
        /// Predicate parameter.
        param: i64,
    },
    /// Signed sum `lhs + rhs`.
    Add {
        /// Left summand.
        lhs: PlanNode,
        /// Right summand.
        rhs: PlanNode,
    },
    /// Additive inverse `-src`.
    Negate {
        /// Source node.
        src: PlanNode,
    },
    /// Bilinear equijoin on keys with linear output projection (`AltNeu` 2-term rule).
    Join {
        /// Left relation.
        left: PlanNode,
        /// Right relation.
        right: PlanNode,
        /// Output projection.
        proj: JoinProjection,
    },
    /// Single-arrangement incremental `distinct`.
    Distinct {
        /// Source node.
        src: PlanNode,
    },
    /// Epoch delay `z^{-depth}` (`depth >= 1`).
    Delay {
        /// Source node.
        src: PlanNode,
        /// Delay depth in sealed epochs.
        depth: usize,
    },
    /// Sliding epoch window: emits `Δ(Σ_{i in (t - width, t]} s[i]) = s[t] - s[t - width]`.
    WaveWindow {
        /// Source node.
        src: PlanNode,
        /// Window width in sealed epochs (`>= 1`).
        width: usize,
    },
    /// Mutable-edge payload-preserving reachability `nested_fix` (`ZedPL/zedc#8`).
    NestedReach {
        /// Edge delta source (`(src, dst)` entries).
        edges: PlanNode,
        /// Seed delta source (`(node, payload)` entries).
        seeds: PlanNode,
        /// Explicit `@fuel(max_steps)` bound (`>= 1`).
        max_steps: usize,
    },
}

/// Immutable, validated multi-output DBSP plan ready for [`Self::instantiate`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledDbspPlan {
    pub(crate) ops: Vec<PlanOp>,
    pub(crate) input_names: Vec<String>,
    pub(crate) input_nodes: Vec<PlanNode>,
    pub(crate) output_names: Vec<String>,
    pub(crate) output_nodes: Vec<PlanNode>,
    pub(crate) arranged: Vec<bool>,
}

impl CompiledDbspPlan {
    /// Returns the number of plan nodes.
    #[inline]
    #[must_use]
    pub fn node_count(&self) -> usize {
        self.ops.len()
    }

    /// Returns the number of input ports.
    #[inline]
    #[must_use]
    pub fn input_count(&self) -> usize {
        self.input_nodes.len()
    }

    /// Returns the number of output ports.
    #[inline]
    #[must_use]
    pub fn output_count(&self) -> usize {
        self.output_nodes.len()
    }

    /// Borrows the topologically ordered operators.
    #[inline]
    #[must_use]
    pub fn ops(&self) -> &[PlanOp] {
        &self.ops
    }

    /// Looks up an input port by name.
    #[must_use]
    pub fn input_port(&self, name: &str) -> Option<InputPort> {
        let idx = self.input_names.iter().position(|n| n == name)?;
        u32::try_from(idx).ok().map(InputPort)
    }

    /// Looks up an output port by name.
    #[must_use]
    pub fn output_port(&self, name: &str) -> Option<OutputPort> {
        let idx = self.output_names.iter().position(|n| n == name)?;
        u32::try_from(idx).ok().map(OutputPort)
    }

    /// Returns the source node of input `port`.
    #[must_use]
    pub fn input_node(&self, port: InputPort) -> Option<PlanNode> {
        self.input_nodes.get(port.index()).copied()
    }

    /// Returns the node tapped by output `port`.
    #[must_use]
    pub fn output_node(&self, port: OutputPort) -> Option<PlanNode> {
        self.output_nodes.get(port.index()).copied()
    }

    /// Returns `true` iff `node` keeps a shared retained join arrangement.
    #[must_use]
    pub fn is_arranged(&self, node: PlanNode) -> bool {
        self.arranged.get(node.index()).copied().unwrap_or(false)
    }
}

/// Incremental builder producing a [`CompiledDbspPlan`] (fail-closed validation).
#[derive(Clone, Debug, Default)]
pub struct DbspPlanBuilder {
    ops: Vec<PlanOp>,
    input_names: Vec<String>,
    input_nodes: Vec<PlanNode>,
    output_names: Vec<String>,
    output_nodes: Vec<PlanNode>,
}

const fn invalid(reason: &'static str) -> DbspError {
    DbspError::InvalidPlan { reason }
}

fn to_u32_idx(n: usize, msg: &'static str) -> Result<u32, DbspError> {
    u32::try_from(n).map_err(|_| invalid(msg))
}

impl DbspPlanBuilder {
    /// Creates an empty builder.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            ops: Vec::new(),
            input_names: Vec::new(),
            input_nodes: Vec::new(),
            output_names: Vec::new(),
            output_nodes: Vec::new(),
        }
    }

    fn check_src(&self, src: PlanNode) -> Result<(), DbspError> {
        if src.index() < self.ops.len() {
            Ok(())
        } else {
            Err(invalid("plan node references a missing or later node"))
        }
    }

    /// Appends `op` after validating every source reference and parameter.
    ///
    /// [`PlanOp::Input`] is rejected here; declare inputs through [`Self::input`].
    pub fn push(&mut self, op: PlanOp) -> Result<PlanNode, DbspError> {
        validate_op(self, op)?;
        self.append(op)
    }

    fn append(&mut self, op: PlanOp) -> Result<PlanNode, DbspError> {
        let id = to_u32_idx(self.ops.len(), "plan exceeds u32 nodes")?;
        self.ops.push(op);
        Ok(PlanNode(id))
    }

    /// Declares a uniquely named input port and returns its source node.
    pub fn input(&mut self, name: &str) -> Result<PlanNode, DbspError> {
        if self.input_names.iter().any(|n| n == name) {
            return Err(invalid("duplicate input port name"));
        }
        let port = to_u32_idx(self.input_nodes.len(), "plan exceeds u32 input ports")?;
        let node = self.append(PlanOp::Input {
            port: InputPort(port),
        })?;
        self.input_names.push(name.to_owned());
        self.input_nodes.push(node);
        Ok(node)
    }

    /// Declares a uniquely named output port tapping `src`.
    pub fn output(&mut self, name: &str, src: PlanNode) -> Result<OutputPort, DbspError> {
        self.check_src(src)?;
        if self.output_names.iter().any(|n| n == name) {
            return Err(invalid("duplicate output port name"));
        }
        let port = to_u32_idx(self.output_nodes.len(), "plan exceeds u32 output ports")?;
        self.output_names.push(name.to_owned());
        self.output_nodes.push(src);
        Ok(OutputPort(port))
    }

    /// Validates the plan (at least one output) and freezes it.
    pub fn build(self) -> Result<CompiledDbspPlan, DbspError> {
        if self.output_nodes.is_empty() {
            return Err(invalid("plan requires at least one output port"));
        }
        let mut arranged = vec![false; self.ops.len()];
        for op in &self.ops {
            if let PlanOp::Join { left, right, .. } = *op {
                arranged[left.index()] = true;
                arranged[right.index()] = true;
            }
        }
        Ok(CompiledDbspPlan {
            ops: self.ops,
            input_names: self.input_names,
            input_nodes: self.input_nodes,
            output_names: self.output_names,
            output_nodes: self.output_nodes,
            arranged,
        })
    }
}

fn validate_op(b: &DbspPlanBuilder, op: PlanOp) -> Result<(), DbspError> {
    match op {
        PlanOp::Input { .. } => Err(invalid(
            "input ports must be declared through DbspPlanBuilder::input",
        )),
        PlanOp::Map { src, tag, param } => {
            b.check_src(src)?;
            if tag > MAP_KEY_MOD || (tag == MAP_KEY_MOD && param <= 0) {
                return Err(invalid("unknown map tag or non-positive KeyMod modulus"));
            }
            Ok(())
        }
        PlanOp::Filter { src, tag, param } => {
            b.check_src(src)?;
            if tag > FILTER_VAL_MOD_ZERO || (tag == FILTER_VAL_MOD_ZERO && param <= 0) {
                return Err(invalid(
                    "filter tag is non-linear/unknown or modulus is non-positive",
                ));
            }
            Ok(())
        }
        PlanOp::Add { lhs, rhs } => b.check_src(lhs).and_then(|()| b.check_src(rhs)),
        PlanOp::Join { left, right, .. } => b.check_src(left).and_then(|()| b.check_src(right)),
        PlanOp::Negate { src } | PlanOp::Distinct { src } => b.check_src(src),
        PlanOp::Delay { src, depth: n } | PlanOp::WaveWindow { src, width: n } => {
            b.check_src(src)?;
            if n == 0 || n > crate::dbsp_delay::MAX_DELAY_DEPTH {
                return Err(invalid("delay depth and window width must be in 1..=65536"));
            }
            Ok(())
        }
        PlanOp::NestedReach {
            edges,
            seeds,
            max_steps,
        } => {
            b.check_src(edges)?;
            b.check_src(seeds)?;
            if max_steps == 0 {
                return Err(invalid("nested reach max_steps must be >= 1"));
            }
            Ok(())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{DbspPlanBuilder, InputPort, OutputPort, PlanNode, PlanOp, to_u32_idx};

    #[test]
    fn builder_rejects_raw_input_and_oob_output() {
        let mut b = DbspPlanBuilder::new();
        assert!(to_u32_idx(usize::MAX, "overflow").is_err());
        assert!(b.push(PlanOp::Input { port: InputPort(0) }).is_err());
        assert!(
            b.push(PlanOp::Map {
                src: PlanNode(9),
                tag: 0,
                param: 1,
            })
            .is_err()
        );
        assert!(
            b.push(PlanOp::Filter {
                src: PlanNode(9),
                tag: 0,
                param: 1,
            })
            .is_err()
        );
        assert!(
            b.push(PlanOp::Delay {
                src: PlanNode(9),
                depth: 1,
            })
            .is_err()
        );
        assert!(
            b.push(PlanOp::NestedReach {
                edges: PlanNode(9),
                seeds: PlanNode(0),
                max_steps: 1,
            })
            .is_err()
        );
        assert!(b.output("o", PlanNode(99)).is_err());
        assert_eq!(PlanNode(3).index(), 3);
        assert_eq!(InputPort(1).index(), 1);
        assert_eq!(OutputPort(2).index(), 2);

        let mut b2 = DbspPlanBuilder::new();
        let (_, src) = b2.input("in0").unwrap_or((InputPort(0), PlanNode(0)));
        assert!(
            b2.push(PlanOp::Delay {
                src,
                depth: crate::dbsp_delay::MAX_DELAY_DEPTH,
            })
            .is_ok()
        );
        assert!(
            b2.push(PlanOp::Delay {
                src,
                depth: crate::dbsp_delay::MAX_DELAY_DEPTH + 1,
            })
            .is_err()
        );
        assert!(
            b2.push(PlanOp::WaveWindow {
                src,
                width: crate::dbsp_delay::MAX_DELAY_DEPTH + 1,
            })
            .is_err()
        );
    }
}
