//! Collection method work/depth/allocation/fusion combinators (`R6-03/cost-plan`).

#![forbid(unsafe_code)]

use super::derive_size::DerivedCost;
use super::expr::CostExpr;

/// Applies collection method work/depth/allocation/fusion rules for `recv.method(args)`.
pub(super) fn combine_collection_method(
    method: &str,
    recv: DerivedCost,
    recv_size: CostExpr,
    args_cost: DerivedCost,
    lam: Option<DerivedCost>,
) -> DerivedCost {
    let (lam_w, lam_d, lam_alloc, lam_stack, lam_fused) = match &lam {
        Some(l) => (
            l.work_ub.clone(),
            l.depth_ub.clone(),
            l.alloc_bytes_ub.clone(),
            l.stack_bytes_ub,
            l.fused,
        ),
        None => (
            CostExpr::constant(1),
            CostExpr::constant(1),
            CostExpr::zero(),
            0,
            true,
        ),
    };
    let base_fused = recv.fused && args_cost.fused && lam_fused && !recv.materialized;
    let max_stack = recv
        .stack_bytes_ub
        .max(args_cost.stack_bytes_ub)
        .max(lam_stack);
    match method {
        "map" | "filter" | "rev" => combine_lazy_stage(
            method == "filter",
            recv,
            recv_size,
            args_cost,
            lam_w,
            lam_d,
            lam_alloc,
            max_stack,
            base_fused,
        ),
        "fold" | "foldl" | "foldr" | "reduce" | "sum" | "all" | "any" | "count" | "min" | "max"
        | "minBy" | "maxBy" | "minMax" | "argMin" | "argMax" | "find" | "findLast" | "findAny"
        | "findKey" | "findEntry" | "findMap" | "only" => combine_consumer(
            matches!(method, "fold" | "foldl" | "foldr"),
            recv,
            recv_size,
            args_cost,
            lam_w,
            lam_d,
            lam_alloc,
            max_stack,
            base_fused,
        ),
        "collect" | "toArray" => combine_collect(recv, recv_size),
        "sort" | "sortBy" | "topK" | "bottomK" => combine_sort(
            recv, recv_size, args_cost, lam_w, lam_d, lam_alloc, max_stack, base_fused,
        ),
        "push" | "append" => combine_push(recv, args_cost),
        _ => recv.seq(&args_cost).seq(&DerivedCost::unbounded()),
    }
}

fn combine_collect(recv: DerivedCost, recv_size: CostExpr) -> DerivedCost {
    let one = CostExpr::constant(1);
    let (w_add, d_add) = if recv_size.is_zero() {
        (CostExpr::zero(), CostExpr::zero())
    } else {
        let ov = CostExpr::constant(recv_size.log_upper_coeff_sum());
        (recv_size.mul(&ov), recv_size.log_upper())
    };
    DerivedCost {
        work_lb: recv.work_lb.add(&one),
        work_ub: recv.work_ub.add(&w_add).add(&one),
        depth_ub: recv.depth_ub.add(&d_add).add(&one),
        alloc_bytes_ub: recv
            .alloc_bytes_ub
            .add(&DerivedCost::array_alloc_bytes(&recv_size)),
        stack_bytes_ub: recv.stack_bytes_ub.max(16),
        fused: recv.fused,
        is_lazy_stream: false,
        materialized: true,
        stream_size: Some(recv_size),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "sort/sortBy work, parallel span, comparator allocation, stack, and fusion builder"
)]
fn combine_sort(
    recv: DerivedCost,
    recv_size: CostExpr,
    args_cost: DerivedCost,
    lam_w: CostExpr,
    lam_d: CostExpr,
    lam_alloc: CostExpr,
    max_stack: u64,
    base_fused: bool,
) -> DerivedCost {
    let one = CostExpr::constant(1);
    let (w_add, d_add, a_add) = if recv_size.is_zero() {
        (CostExpr::zero(), CostExpr::zero(), CostExpr::zero())
    } else {
        let lg = recv_size.log_upper();
        let ov = CostExpr::constant(recv_size.log_upper_coeff_sum());
        let n_lg = recv_size.mul(&lg);
        (
            n_lg.mul(&ov).mul(&lam_w),
            lg.pow_u16(2).mul(&lam_d),
            n_lg.mul(&lam_alloc),
        )
    };
    DerivedCost {
        work_lb: recv.work_lb.add(&one),
        work_ub: recv.work_ub.add(&args_cost.work_ub).add(&w_add).add(&one),
        depth_ub: recv.depth_ub.add(&args_cost.depth_ub).add(&d_add).add(&one),
        alloc_bytes_ub: recv
            .alloc_bytes_ub
            .add(&args_cost.alloc_bytes_ub)
            .add(&a_add)
            .add(&DerivedCost::array_alloc_bytes(&recv_size)),
        stack_bytes_ub: max_stack.max(32),
        fused: base_fused,
        is_lazy_stream: false,
        materialized: true,
        stream_size: Some(recv_size),
    }
}

fn combine_push(recv: DerivedCost, args_cost: DerivedCost) -> DerivedCost {
    let one = CostExpr::constant(1);
    DerivedCost {
        work_lb: recv.work_lb.add(&args_cost.work_lb).add(&one),
        work_ub: recv.work_ub.add(&args_cost.work_ub).add(&one),
        depth_ub: recv.depth_ub.add(&args_cost.depth_ub).add(&one),
        alloc_bytes_ub: recv
            .alloc_bytes_ub
            .add(&args_cost.alloc_bytes_ub)
            .add(&CostExpr::constant(16)),
        stack_bytes_ub: recv.stack_bytes_ub.max(args_cost.stack_bytes_ub).max(16),
        fused: recv.fused && args_cost.fused,
        is_lazy_stream: false,
        materialized: true,
        stream_size: None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "lazy map/filter/rev pipeline stage builder"
)]
fn combine_lazy_stage(
    is_filter: bool,
    recv: DerivedCost,
    recv_size: CostExpr,
    args_cost: DerivedCost,
    lam_w: CostExpr,
    lam_d: CostExpr,
    lam_alloc: CostExpr,
    max_stack: u64,
    base_fused: bool,
) -> DerivedCost {
    let one = CostExpr::constant(1);
    let (w_add, d_add, a_add) = if recv_size.is_zero() {
        (CostExpr::zero(), CostExpr::zero(), CostExpr::zero())
    } else {
        let ov = CostExpr::constant(recv_size.log_upper_coeff_sum());
        let stage_d = if is_filter {
            recv_size.log_upper()
        } else {
            one.clone()
        };
        (
            recv_size.mul(&lam_w.add(&ov)),
            lam_d.add(&stage_d),
            recv_size.mul(&lam_alloc),
        )
    };
    DerivedCost {
        work_lb: recv.work_lb.add(&one),
        work_ub: recv.work_ub.add(&args_cost.work_ub).add(&w_add).add(&one),
        depth_ub: recv.depth_ub.add(&args_cost.depth_ub).add(&d_add).add(&one),
        alloc_bytes_ub: recv
            .alloc_bytes_ub
            .add(&args_cost.alloc_bytes_ub)
            .add(&a_add),
        stack_bytes_ub: max_stack.max(16),
        fused: base_fused,
        is_lazy_stream: true,
        materialized: false,
        stream_size: Some(recv_size),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "sequential fold vs parallel tree reduction stage builder"
)]
fn combine_consumer(
    is_sequential_fold: bool,
    recv: DerivedCost,
    recv_size: CostExpr,
    args_cost: DerivedCost,
    lam_w: CostExpr,
    lam_d: CostExpr,
    lam_alloc: CostExpr,
    max_stack: u64,
    base_fused: bool,
) -> DerivedCost {
    let one = CostExpr::constant(1);
    let (w_add, d_add, a_add) = if recv_size.is_zero() {
        (CostExpr::zero(), CostExpr::zero(), CostExpr::zero())
    } else if is_sequential_fold {
        (
            recv_size.mul(&lam_w),
            recv_size.mul(&lam_d),
            recv_size.mul(&lam_alloc),
        )
    } else {
        let ov = CostExpr::constant(recv_size.log_upper_coeff_sum());
        (
            recv_size.mul(&ov).mul(&lam_w),
            recv_size.log_upper().mul(&lam_d),
            recv_size.mul(&lam_alloc),
        )
    };
    DerivedCost {
        work_lb: recv.work_lb.add(&args_cost.work_lb).add(&one),
        work_ub: recv.work_ub.add(&args_cost.work_ub).add(&w_add).add(&one),
        depth_ub: recv.depth_ub.add(&args_cost.depth_ub).add(&d_add).add(&one),
        alloc_bytes_ub: recv
            .alloc_bytes_ub
            .add(&args_cost.alloc_bytes_ub)
            .add(&a_add),
        stack_bytes_ub: max_stack.max(16),
        fused: base_fused,
        is_lazy_stream: false,
        materialized: false,
        stream_size: None,
    }
}
