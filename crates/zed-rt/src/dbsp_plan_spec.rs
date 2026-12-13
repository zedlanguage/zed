//! Flat `i64` wire encoding of a [`CompiledDbspPlan`], shared by the plan
//! C-ABI (`zed_rt_dbsp_plan_*`) and the pure `DbspVal` evaluator
//! (`dbsp_op::DBSP_PLAN`) so JIT, AOT, and `zed-kernel` decode plans identically.
//!
//! A spec is a sequence of fixed-width records `[op, a, b, c, d, e, f]`
//! ([`PLAN_SPEC_RECORD_WIDTH`]). Node records are numbered `0, 1, 2, ...` in order
//! of appearance; [`plan_spec_op::OUTPUT`] records declare output ports and do
//! not consume a node index. Input ports are named `in<k>` and outputs `out<k>`.

#![forbid(unsafe_code)]

use crate::dbsp::DbspError;
use crate::dbsp_plan::{
    CompiledDbspPlan, DbspPlanBuilder, JoinColumn, JoinProjection, PlanNode, PlanOp,
};

/// Width in `i64` words of one plan spec record.
pub const PLAN_SPEC_RECORD_WIDTH: usize = 7;

/// Record opcodes of the flat plan spec encoding.
pub mod plan_spec_op {
    /// `[0]`: declare the next input port.
    pub const INPUT: i64 = 0;
    /// `[1, src, tag, param]`: linear map.
    pub const MAP: i64 = 1;
    /// `[2, src, tag, param]`: linear filter.
    pub const FILTER: i64 = 2;
    /// `[3, lhs, rhs]`: signed sum.
    pub const ADD: i64 = 3;
    /// `[4, src]`: negation.
    pub const NEGATE: i64 = 4;
    /// `[5, left, right, key_col, key_const, val_col, val_const]` (`col`: `0` key,
    /// `1` left, `2` right, `3` constant).
    pub const JOIN: i64 = 5;
    /// `[6, src]`: incremental distinct.
    pub const DISTINCT: i64 = 6;
    /// `[7, src, depth]`: epoch delay.
    pub const DELAY: i64 = 7;
    /// `[8, src, width]`: sliding epoch window.
    pub const WINDOW: i64 = 8;
    /// `[9, edges, seeds, max_steps]`: mutable-edge nested reachability.
    pub const NESTED_REACH: i64 = 9;
    /// `[10, src]`: declare the next output port.
    pub const OUTPUT: i64 = 10;
}

const fn invalid(reason: &'static str) -> DbspError {
    DbspError::InvalidPlan { reason }
}

fn node(raw: i64) -> Result<PlanNode, DbspError> {
    u32::try_from(raw)
        .map(PlanNode)
        .map_err(|_| invalid("plan spec node reference out of range"))
}

fn count(raw: i64) -> Result<usize, DbspError> {
    usize::try_from(raw).map_err(|_| invalid("plan spec count must be non-negative"))
}

fn tag(raw: i64) -> Result<u32, DbspError> {
    u32::try_from(raw).map_err(|_| invalid("plan spec tag out of range"))
}

fn column(raw: i64, value: i64) -> Result<JoinColumn, DbspError> {
    match raw {
        0 => Ok(JoinColumn::Key),
        1 => Ok(JoinColumn::Left),
        2 => Ok(JoinColumn::Right),
        3 => Ok(JoinColumn::Const(value)),
        _ => Err(invalid("unknown plan spec join column tag")),
    }
}

fn decode_op(r: &[i64]) -> Result<PlanOp, DbspError> {
    Ok(match r[0] {
        plan_spec_op::MAP => PlanOp::Map {
            src: node(r[1])?,
            tag: tag(r[2])?,
            param: r[3],
        },
        plan_spec_op::FILTER => PlanOp::Filter {
            src: node(r[1])?,
            tag: tag(r[2])?,
            param: r[3],
        },
        plan_spec_op::ADD => PlanOp::Add {
            lhs: node(r[1])?,
            rhs: node(r[2])?,
        },
        plan_spec_op::NEGATE => PlanOp::Negate { src: node(r[1])? },
        plan_spec_op::JOIN => PlanOp::Join {
            left: node(r[1])?,
            right: node(r[2])?,
            proj: JoinProjection {
                key: column(r[3], r[4])?,
                val: column(r[5], r[6])?,
            },
        },
        plan_spec_op::DISTINCT => PlanOp::Distinct { src: node(r[1])? },
        plan_spec_op::DELAY => PlanOp::Delay {
            src: node(r[1])?,
            depth: count(r[2])?,
        },
        plan_spec_op::WINDOW => PlanOp::WaveWindow {
            src: node(r[1])?,
            width: count(r[2])?,
        },
        plan_spec_op::NESTED_REACH => PlanOp::NestedReach {
            edges: node(r[1])?,
            seeds: node(r[2])?,
            max_steps: count(r[3])?,
        },
        _ => return Err(invalid("unknown plan spec opcode")),
    })
}

/// Decodes a flat record spec into a validated [`CompiledDbspPlan`] (fail-closed).
pub fn decode_plan_spec(words: &[i64]) -> Result<CompiledDbspPlan, DbspError> {
    let (records, rest) = words.as_chunks::<PLAN_SPEC_RECORD_WIDTH>();
    if records.is_empty() || !rest.is_empty() {
        return Err(invalid("plan spec length must be a non-zero multiple of 7"));
    }
    let mut builder = DbspPlanBuilder::new();
    let (mut inputs, mut outputs) = (0usize, 0usize);
    for rec in records {
        match rec[0] {
            plan_spec_op::INPUT => {
                let _ = builder.input(&format!("in{inputs}"))?;
                inputs += 1;
            }
            plan_spec_op::OUTPUT => {
                let _ = builder.output(&format!("out{outputs}"), node(rec[1])?)?;
                outputs += 1;
            }
            _ => {
                let _ = builder.push(decode_op(rec)?)?;
            }
        }
    }
    builder.build()
}
