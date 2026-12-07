//! Concrete Retained SQL Prepared Statement adapter (`design/05-07 §9 #3`).
//!
//! Compares immediate-mode `query(sql_ast, filter_params, hot_cursor)` — which
//! re-parses and re-plans every projected column on every wave in `O(|cols|)` —
//! against retained `PREPARE` query planning (`retain`) + `O(1)` parameter
//! binding `patch` + `O(1)` zero-allocation cursor execution `invoke`, proving
//! bit-exact equivalence.

#![forbid(unsafe_code)]

use super::handle_table::HandleSlotTable;
use super::types::{HandleId, PortId, RetainedPortAdapter, RetainedPortError};

const SQL_STATIC_TAG: &[u8] = b"zed.rt.retained_port.sql.static.v1";
const SQL_DYN_TAG: &[u8] = b"zed.rt.retained_port.sql.dyn.v1";
const SQL_OUT_TAG: &[u8] = b"zed.rt.retained_port.sql.out.v1";

/// Lower-stratum static SQL query AST projection plan (`S`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SqlQueryAst {
    /// Target relation / table catalog identifier.
    pub table_id: u32,
    /// Projected column scoring weights compiled into the query plan.
    pub column_weights: Vec<i64>,
    /// Static query base offset.
    pub base_offset: i64,
}

/// Wave-varying SQL bound filter parameters (`D`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SqlFilterParams {
    /// Inclusive lower key bound.
    pub min_key: i64,
    /// Inclusive upper key bound.
    pub max_key: i64,
    /// Dynamic projection multiplier.
    pub multiplier: i64,
}

/// Hot-transient per-request cursor pagination parameters (`H`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SqlHotCursor {
    /// Maximum rows requested on this page.
    pub limit: u32,
    /// Row offset within the filtered range.
    pub offset: u32,
    /// Ephemeral client pagination token.
    pub page_token: u64,
}

/// Deterministic observable result of a SQL query wave.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SqlQueryOutput {
    /// Exact number of rows returned in the cursor window.
    pub row_count: u32,
    /// Exact aggregate score across projected columns, filter params, and cursor.
    pub aggregate_score: i64,
    /// Deterministic query plan + parameter checksum.
    pub plan_checksum: u64,
    /// Canonical framed BLAKE3 digest of the query result.
    pub result_digest: [u8; 32],
}

#[derive(Clone, Copy)]
struct PreparedSqlPlan {
    table_id: u32,
    base_offset: i64,
    col_count: i64,
    weight_sum: i64,
    plan_fingerprint: u64,
    bound_min: i64,
    bound_max: i64,
    bound_span: u64,
    bound_score_base: i64,
    bound_mix: u64,
}

/// Concrete [`RetainedPortAdapter`] for SQL `PREPARE` statement planning and execution.
pub struct SqlPortAdapter {
    port_id: PortId,
    handles: HandleSlotTable<PreparedSqlPlan>,
    immediate_cols_planned: u64,
    statements_prepared: u64,
    param_bindings: u64,
}

impl SqlPortAdapter {
    /// Creates a verified retained SQL prepared-statement adapter for `port_id`.
    #[must_use]
    pub const fn new(port_id: PortId) -> Self {
        Self {
            port_id,
            handles: HandleSlotTable::new(),
            immediate_cols_planned: 0,
            statements_prepared: 0,
            param_bindings: 0,
        }
    }

    /// Total AST columns re-planned across immediate-mode queries.
    #[must_use]
    pub const fn immediate_cols_planned(&self) -> u64 {
        self.immediate_cols_planned
    }

    /// Total `PREPARE` statement plans compiled (`retain` calls).
    #[must_use]
    pub const fn statements_prepared(&self) -> u64 {
        self.statements_prepared
    }

    /// Total incremental parameter bindings (`patch` calls).
    #[must_use]
    pub const fn param_bindings(&self) -> u64 {
        self.param_bindings
    }
}

fn compile_sql_plan(s: &SqlQueryAst) -> (i64, u64) {
    let mut weight_sum = 0i64;
    let mut fp = u64::from(s.table_id).wrapping_mul(0x94D0_49BB_1331_11EB) ^ (s.base_offset as u64);
    for (idx, &w) in s.column_weights.iter().enumerate() {
        weight_sum = weight_sum.wrapping_add(w);
        let elem = (w as u64).rotate_left(((idx & 31) as u32) + 1)
            ^ (idx as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        fp = fp.rotate_left(11).wrapping_add(elem);
    }
    (weight_sum, fp)
}

fn bind_sql_params(plan: &mut PreparedSqlPlan, d: &SqlFilterParams) {
    plan.bound_min = d.min_key;
    plan.bound_max = d.max_key;
    plan.bound_span = if d.max_key >= d.min_key {
        d.max_key.abs_diff(d.min_key).saturating_add(1)
    } else {
        0
    };
    plan.bound_score_base = plan
        .weight_sum
        .wrapping_mul(d.multiplier)
        .wrapping_add(plan.col_count.wrapping_mul(plan.base_offset));
    plan.bound_mix = plan
        .plan_fingerprint
        .wrapping_add((d.min_key as u64).rotate_left(7))
        ^ (d.max_key as u64).rotate_right(13)
        ^ (d.multiplier as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
}

fn execute_sql_cursor(plan: &PreparedSqlPlan, hot: &SqlHotCursor) -> SqlQueryOutput {
    let available = plan.bound_span.saturating_sub(u64::from(hot.offset));
    let row_count = available.min(u64::from(hot.limit)) as u32;
    let aggregate_score = plan
        .bound_score_base
        .wrapping_add(i64::from(row_count).wrapping_mul(plan.bound_min.wrapping_add(1)))
        .wrapping_add((hot.page_token & 0xFFFF) as i64);
    let plan_checksum = plan
        .bound_mix
        .wrapping_add(u64::from(row_count).wrapping_mul(0x517C_C1B7_2722_0A95))
        ^ hot.page_token.rotate_left(9)
        ^ u64::from(plan.table_id);

    let mut hasher = blake3::Hasher::new();
    hasher.update(SQL_OUT_TAG);
    hasher.update(&row_count.to_le_bytes());
    hasher.update(&aggregate_score.to_le_bytes());
    hasher.update(&plan_checksum.to_le_bytes());
    SqlQueryOutput {
        row_count,
        aggregate_score,
        plan_checksum,
        result_digest: *hasher.finalize().as_bytes(),
    }
}

impl RetainedPortAdapter for SqlPortAdapter {
    type StaticPayload = SqlQueryAst;
    type DynamicPayload = SqlFilterParams;
    type HotPayload = SqlHotCursor;
    type Output = SqlQueryOutput;

    fn port_id(&self) -> PortId {
        self.port_id
    }

    fn is_verified(&self) -> bool {
        true
    }

    fn static_digest(&self, s: &Self::StaticPayload) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(SQL_STATIC_TAG);
        h.update(&s.table_id.to_le_bytes());
        h.update(&s.base_offset.to_le_bytes());
        h.update(&(s.column_weights.len() as u64).to_le_bytes());
        for &w in &s.column_weights {
            h.update(&w.to_le_bytes());
        }
        *h.finalize().as_bytes()
    }

    fn dynamic_digest(&self, d: &Self::DynamicPayload) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(SQL_DYN_TAG);
        h.update(&d.min_key.to_le_bytes());
        h.update(&d.max_key.to_le_bytes());
        h.update(&d.multiplier.to_le_bytes());
        *h.finalize().as_bytes()
    }

    fn resource_cost(&self, s: &Self::StaticPayload) -> u64 {
        96u64.saturating_add((s.column_weights.len() as u64).saturating_mul(16))
    }

    fn retain(&mut self, s: &Self::StaticPayload) -> Result<HandleId, RetainedPortError> {
        let (weight_sum, plan_fingerprint) = compile_sql_plan(s);
        let plan = PreparedSqlPlan {
            table_id: s.table_id,
            base_offset: s.base_offset,
            col_count: s.column_weights.len() as i64,
            weight_sum,
            plan_fingerprint,
            bound_min: 0,
            bound_max: -1,
            bound_span: 0,
            bound_score_base: 0,
            bound_mix: plan_fingerprint,
        };
        let id = self.handles.alloc(plan)?;
        self.statements_prepared += 1;
        Ok(id)
    }

    fn patch(&mut self, h: HandleId, d: &Self::DynamicPayload) -> Result<(), RetainedPortError> {
        let plan = self.handles.get_mut(h)?;
        bind_sql_params(plan, d);
        self.param_bindings += 1;
        Ok(())
    }

    fn invoke(
        &mut self,
        h: HandleId,
        hot: &Self::HotPayload,
    ) -> Result<Self::Output, RetainedPortError> {
        let plan = self.handles.get(h)?;
        Ok(execute_sql_cursor(plan, hot))
    }

    fn release(&mut self, h: HandleId) -> Result<(), RetainedPortError> {
        self.handles.release(h)?;
        Ok(())
    }

    fn submit_immediate(
        &mut self,
        s: &Self::StaticPayload,
        d: &Self::DynamicPayload,
        hot: &Self::HotPayload,
    ) -> Result<Self::Output, RetainedPortError> {
        self.immediate_cols_planned = self
            .immediate_cols_planned
            .saturating_add(s.column_weights.len() as u64);
        let (weight_sum, plan_fingerprint) = compile_sql_plan(s);
        let mut ephemeral = PreparedSqlPlan {
            table_id: s.table_id,
            base_offset: s.base_offset,
            col_count: s.column_weights.len() as i64,
            weight_sum,
            plan_fingerprint,
            bound_min: 0,
            bound_max: -1,
            bound_span: 0,
            bound_score_base: 0,
            bound_mix: 0,
        };
        bind_sql_params(&mut ephemeral, d);
        Ok(execute_sql_cursor(&ephemeral, hot))
    }

    fn live_handles(&self) -> usize {
        self.handles.live_count()
    }
}
