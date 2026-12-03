#![forbid(unsafe_code)]
//! Strict `O(n log n)` / sublinear hardware-PMU `1x -> 8x` scaling suite for
//! `R4-02a/fold-map-rec` Euler-tour RVSDG ZIR lowering, structural/RC verification,
//! deep-tree evaluation, and `O(1)`/`O(log V)` variant-tag dispatch (`V = 8 -> 64`):
//! 1. `N` variants lowered into Euler-tour ZIR + `validate_module` + `alpha_hash_module` +
//!    `plan_module_rc` + `verify_rc_balance` (`16 -> 128`)
//! 2. `N` deep recursive tree nodes contracted via `eval_euler_fold` + `eval_fused_map_fold` (`2048 -> 16384`)
//! 3. Fixed-node-count (`N = 2048`) tree contraction growing variant count `V = 8 -> 64`
//!    across BOTH the lowered RVSDG ZIR module (`driver_fn -> enter_fn / exit_fn` with
//!    `O(log V)` `PMap` tag lookup + `O(1)` cached exit discriminant) AND `eval_euler_fold`
//!    (`WorkExpectation::Sublinear { max_ratio: 2.0 }`)
//! 4. Explicit linear-chain (`~8x` > `2.0x`), `ExpectZero`, and quadratic (`~64x`) negative controls.

use std::collections::BTreeMap;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, assert_bytes_ratio, black_box, check_scaling, check_scaling_fresh,
};
use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_zir::{
    ApplyTarget, ConstVal, EulerFieldVal, EulerLoweredIr, EulerMemberSpec, EulerNodeId,
    EulerScalar, EulerSlotKind, EulerTourPlan, EulerTreeArena, EulerVariantSpec, FuncId, NodeId,
    NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirRecFoldOp, ZirRecMapOp, ZirType,
    eval_euler_fold, eval_fused_map_fold, lower_rec_fold_to_zir, plan_module_rc, verify_rc_balance,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear_pmu(report: &ScalingReport) -> TestRes {
    eprintln!(
        "{}: {:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio,
    );
    assert_bytes_ratio(report, BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(
        !report.above_preferred,
        "{} exceeded preferred {:.1}x ratio",
        report.name, PREFERRED_RATIO
    );
    Ok(())
}

struct LowerSetup {
    op: ZirRecFoldOp,
    interner: Interner,
}

fn build_lower_setup(variant_count: usize) -> LowerSetup {
    let mut interner = Interner::new();
    let root_name = interner.intern("Expr");
    let mut variants = Vec::with_capacity(variant_count);
    for i in 0..variant_count {
        let tag = interner.intern(&format!("v_{i}"));
        let slots = if i % 2 == 0 {
            vec![EulerSlotKind::ScalarPayload(ZirType::Int)]
        } else {
            vec![
                EulerSlotKind::RecursiveChild { member_idx: 0 },
                EulerSlotKind::RecursiveChild { member_idx: 0 },
            ]
        };
        variants.push(EulerVariantSpec { tag, slots });
    }
    for s in [
        "__zed_rec_euler_enter",
        "__zed_rec_euler_exit",
        "__zed_rec_euler_driver",
        "work",
        "node",
        "member_idx",
        "tag_maps",
        "tag_idx",
        "res",
        "root",
    ] {
        let _ = interner.intern(s);
    }
    let op = ZirRecFoldOp {
        root_member: 0,
        members: vec![EulerMemberSpec {
            name: root_name,
            variants,
            result_ty: ZirType::Int,
        }],
        parallel_independent_children: true,
        fused_map_params: Vec::new(),
    };
    LowerSetup { op, interner }
}

struct EvalSetup {
    plan: Option<EulerTourPlan>,
    arena: EulerTreeArena,
    root: EulerNodeId,
    nil_tag: SymId,
}

fn build_eval_setup(depth: usize) -> EvalSetup {
    let mut interner = Interner::new();
    let list_name = interner.intern("List");
    let nil_tag = interner.intern("nil");
    let cons_tag = interner.intern("cons");
    let param_a = interner.intern("A");
    let plan = EulerTourPlan::new_map(
        ZirRecMapOp {
            root_member: 0,
            members: vec![EulerMemberSpec {
                name: list_name,
                variants: vec![
                    EulerVariantSpec {
                        tag: nil_tag,
                        slots: Vec::new(),
                    },
                    EulerVariantSpec {
                        tag: cons_tag,
                        slots: vec![
                            EulerSlotKind::MappedParam {
                                param: param_a,
                                src_ty: ZirType::Int,
                                dst_ty: ZirType::Int,
                            },
                            EulerSlotKind::RecursiveChild { member_idx: 0 },
                        ],
                    },
                ],
                result_ty: ZirType::Int,
            }],
            mapped_params: vec![param_a],
            parallel_independent_children: true,
        },
        &interner,
    )
    .ok();

    let mut arena = EulerTreeArena::with_capacity(depth + 1);
    let mut cur = arena.alloc(0, nil_tag, Vec::new());
    for i in (1..=depth).rev() {
        cur = arena.alloc(
            0,
            cons_tag,
            vec![
                EulerFieldVal::Scalar(EulerScalar::Int(i as i64)),
                EulerFieldVal::Child(cur),
            ],
        );
    }
    EvalSetup {
        plan,
        arena,
        root: cur,
        nil_tag,
    }
}

#[derive(Clone, Copy, Debug)]
struct ZirTreeNode {
    tag: SymId,
    scalar: i64,
    child: Option<u32>,
}

/// Copy 16-byte handle for executing lowered Euler-tour RVSDG ZIR in strict `O(1)` per op
/// (`O(log V)` for `PrimOp::MapGet`), mirroring Perceus unique `PVec` / heap handles.
#[derive(Clone, Copy, Debug)]
enum RecVmVal {
    Int(i64),
    Bool(bool),
    Atom(SymId),
    TreeNode(u32),
    TreePayload(u32),
    AtomWrap(SymId, u32),
    Tuple(u32, u8),
    Array(u32),
    TagMap(u32),
    HostAlg(SymId),
}

struct RecVmCtx<'a> {
    tree: &'a [ZirTreeNode],
    arrays: Vec<Vec<RecVmVal>>,
    tuples: Vec<RecVmVal>,
    maps: Vec<BTreeMap<u32, i64>>,
    scratch: Vec<RecVmVal>,
}

impl<'a> RecVmCtx<'a> {
    fn new(tree: &'a [ZirTreeNode], node_cap: usize) -> Self {
        Self {
            tree,
            arrays: Vec::with_capacity(8),
            tuples: Vec::with_capacity(node_cap * 10),
            maps: Vec::with_capacity(2),
            scratch: Vec::with_capacity(16),
        }
    }

    fn alloc_array(&mut self, items: Vec<RecVmVal>) -> RecVmVal {
        let id = self.arrays.len() as u32;
        self.arrays.push(items);
        RecVmVal::Array(id)
    }

    fn alloc_tuple(&mut self, items: &[RecVmVal]) -> RecVmVal {
        let start = self.tuples.len() as u32;
        let len = items.len() as u8;
        self.tuples.extend_from_slice(items);
        RecVmVal::Tuple(start, len)
    }

    fn tuple_slice(&self, start: u32, len: u8) -> &[RecVmVal] {
        let s = start as usize;
        &self.tuples[s..s + usize::from(len)]
    }
}

struct RecVmFrame {
    region: RegionId,
    cursor: usize,
    vals_base: usize,
    theta_body: Option<RegionId>,
}

fn run_euler_zir_vm<'a>(
    ir: &EulerLoweredIr,
    tree: &'a [ZirTreeNode],
    root_idx: u32,
    nil_tag: SymId,
    vals: &mut Vec<Option<RecVmVal>>,
) -> Result<(i64, RecVmCtx<'a>), String> {
    let module = &ir.module;
    let func = module.funcs.get(ir.driver_fn).ok_or("missing driver")?;
    let stride = module.values.len();
    let mut ctx = RecVmCtx::new(tree, tree.len());
    let algs = ctx.alloc_array(vec![RecVmVal::HostAlg(nil_tag)]);
    bind_rec_params(
        module,
        func.body,
        &[RecVmVal::TreeNode(root_idx), algs],
        0,
        vals,
    )?;
    let mut stack: Vec<(RecVmFrame, NodeId)> = Vec::with_capacity(8);
    let mut cur = RecVmFrame {
        region: func.body,
        cursor: 0,
        vals_base: 0,
        theta_body: None,
    };
    let mut res_buf = Vec::with_capacity(8);

    loop {
        let reg = module.regions.get(cur.region).ok_or("missing region")?;
        if cur.cursor < reg.nodes.len() {
            let nid = reg.nodes[cur.cursor];
            cur.cursor += 1;
            if let Some(child) = step_rec_node(module, nid, cur.vals_base, stride, vals, &mut ctx)?
            {
                stack.push((cur, nid));
                cur = child;
            }
            continue;
        }
        fill_rec_vals(vals, cur.vals_base, &reg.results, &mut res_buf)?;
        let out_slice = if let Some(tb) = cur.theta_body {
            let Some(RecVmVal::Bool(cont)) = res_buf.first().copied() else {
                return Err("Theta result[0] not Bool".into());
            };
            if cont {
                bind_rec_params(module, tb, &res_buf[1..], cur.vals_base, vals)?;
                cur.region = tb;
                cur.cursor = 0;
                continue;
            }
            &res_buf[1..]
        } else {
            &res_buf[..]
        };
        let Some((parent, dest_nid)) = stack.pop() else {
            let Some(RecVmVal::Int(ans)) = res_buf.first().copied() else {
                return Err("driver result not Int".into());
            };
            return Ok((ans, ctx));
        };
        bind_rec_outputs(module, dest_nid, out_slice, parent.vals_base, vals)?;
        cur = parent;
    }
}

fn step_rec_node(
    module: &ZirModule,
    nid: NodeId,
    base: usize,
    stride: usize,
    vals: &mut Vec<Option<RecVmVal>>,
    ctx: &mut RecVmCtx<'_>,
) -> Result<Option<RecVmFrame>, String> {
    let node = module.nodes.get(nid).ok_or("node oob")?;
    let inputs = module.node_inputs(nid).ok_or("inputs oob")?;
    match node.kind {
        NodeKind::Const(cid) => {
            let v = match module.const_val(cid).ok_or("const oob")? {
                ConstVal::Int(n) => RecVmVal::Int(n.to_i64().unwrap_or(0)),
                ConstVal::Bool(b) => RecVmVal::Bool(*b),
                ConstVal::Atom(s) => RecVmVal::Atom(*s),
                _ => return Err("unsupported const".into()),
            };
            bind_rec_outputs(module, nid, &[v], base, vals)?;
            Ok(None)
        }
        NodeKind::Prim(op) => {
            eval_rec_prim_in_place(module, nid, op, inputs, base, vals, ctx)?;
            Ok(None)
        }
        NodeKind::Gamma { branches } => {
            let idx = match read_rec_val(vals, base, inputs[0])? {
                RecVmVal::Bool(b) => usize::from(b),
                RecVmVal::Int(i) => usize::try_from(i).map_err(|_| "neg gamma idx")?,
                _ => return Err("bad gamma pred".into()),
            };
            let brs = module.gamma_branches(branches).ok_or("gamma brs")?;
            let br = *brs.get(idx).ok_or("gamma idx oob")?;
            fill_rec_vals(vals, base, &inputs[1..], &mut ctx.scratch)?;
            bind_rec_params(module, br, &ctx.scratch, base, vals)?;
            Ok(Some(RecVmFrame {
                region: br,
                cursor: 0,
                vals_base: base,
                theta_body: None,
            }))
        }
        NodeKind::Theta { body } => {
            fill_rec_vals(vals, base, inputs, &mut ctx.scratch)?;
            bind_rec_params(module, body, &ctx.scratch, base, vals)?;
            Ok(Some(RecVmFrame {
                region: body,
                cursor: 0,
                vals_base: base,
                theta_body: Some(body),
            }))
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => step_rec_direct_call(module, fid, inputs, base, stride, vals, ctx),
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => {
            fill_rec_vals(vals, base, inputs, &mut ctx.scratch)?;
            let out = match ctx.scratch.as_slice() {
                [RecVmVal::HostAlg(nil_tag), RecVmVal::Atom(tag)] if tag == nil_tag => {
                    RecVmVal::Int(0)
                }
                [RecVmVal::HostAlg(_), RecVmVal::AtomWrap(_, tid)] => {
                    let s = *tid as usize;
                    match ctx.tuples.get(s..s + 2) {
                        Some([RecVmVal::Int(v), RecVmVal::Int(kid)]) => {
                            RecVmVal::Int(v.wrapping_add(*kid))
                        }
                        _ => return Err("unexpected tuple in HostAlg".into()),
                    }
                }
                _ => return Err("unexpected Indirect Apply in RecVm".into()),
            };
            bind_rec_outputs(module, nid, &[out], base, vals)?;
            Ok(None)
        }
        _ => Err("unsupported node kind".into()),
    }
}

fn step_rec_direct_call(
    module: &ZirModule,
    fid: FuncId,
    inputs: &[ValueId],
    base: usize,
    stride: usize,
    vals: &mut Vec<Option<RecVmVal>>,
    ctx: &mut RecVmCtx<'_>,
) -> Result<Option<RecVmFrame>, String> {
    let callee = module.funcs.get(fid).ok_or("missing callee")?;
    fill_rec_vals(vals, base, inputs, &mut ctx.scratch)?;
    let child_base = base + stride;
    if vals.len() < child_base + stride {
        vals.resize(child_base + stride, None);
    }
    bind_rec_params(module, callee.body, &ctx.scratch, child_base, vals)?;
    Ok(Some(RecVmFrame {
        region: callee.body,
        cursor: 0,
        vals_base: child_base,
        theta_body: None,
    }))
}

fn eval_rec_prim_in_place(
    module: &ZirModule,
    nid: NodeId,
    op: PrimOp,
    inputs: &[ValueId],
    base: usize,
    vals: &mut [Option<RecVmVal>],
    ctx: &mut RecVmCtx<'_>,
) -> Result<(), String> {
    let out = match op {
        PrimOp::ArrayPush => {
            let RecVmVal::Array(aid) = read_rec_val(vals, base, inputs[0])? else {
                return Err("ArrayPush non-Array".into());
            };
            let item = read_rec_val(vals, base, inputs[1])?;
            ctx.arrays[aid as usize].push(item);
            RecVmVal::Array(aid)
        }
        PrimOp::ArrayPop => {
            let RecVmVal::Array(aid) = read_rec_val(vals, base, inputs[0])? else {
                return Err("ArrayPop non-Array".into());
            };
            let top = ctx.arrays[aid as usize].pop().ok_or("ArrayPop on empty")?;
            ctx.alloc_tuple(&[RecVmVal::Array(aid), top])
        }
        PrimOp::ArrayLen => match read_rec_val(vals, base, inputs[0])? {
            RecVmVal::Array(aid) => RecVmVal::Int(ctx.arrays[aid as usize].len() as i64),
            _ => return Err("ArrayLen non-Array".into()),
        },
        PrimOp::ArrayGet => match (
            read_rec_val(vals, base, inputs[0])?,
            read_rec_val(vals, base, inputs[1])?,
        ) {
            (RecVmVal::Array(aid), RecVmVal::Int(i)) => ctx.arrays[aid as usize]
                .get(i as usize)
                .copied()
                .ok_or_else(|| "ArrayGet oob".to_string())?,
            _ => return Err("ArrayGet bad args".into()),
        },
        PrimOp::MapGet => match (
            read_rec_val(vals, base, inputs[0])?,
            read_rec_val(vals, base, inputs[1])?,
        ) {
            (RecVmVal::TagMap(mid), RecVmVal::Atom(sym)) => {
                let idx = *ctx.maps[mid as usize]
                    .get(&sym.0)
                    .ok_or("MapGet missing tag")?;
                RecVmVal::Int(idx)
            }
            _ => return Err("MapGet bad args".into()),
        },
        _ => eval_rec_value_prim(op, inputs, base, vals, ctx)?,
    };
    bind_rec_outputs(module, nid, &[out], base, vals)
}

fn eval_rec_value_prim(
    op: PrimOp,
    inputs: &[ValueId],
    base: usize,
    vals: &[Option<RecVmVal>],
    ctx: &mut RecVmCtx<'_>,
) -> Result<RecVmVal, String> {
    fill_rec_vals(vals, base, inputs, &mut ctx.scratch)?;
    match (op, ctx.scratch.as_slice()) {
        (PrimOp::Ne, &[RecVmVal::Int(a), RecVmVal::Int(b)]) => Ok(RecVmVal::Bool(a != b)),
        (PrimOp::Gt, &[RecVmVal::Int(a), RecVmVal::Int(b)]) => Ok(RecVmVal::Bool(a > b)),
        (PrimOp::TupleMake, _) => {
            let start = ctx.tuples.len() as u32;
            let len = ctx.scratch.len() as u8;
            ctx.tuples.extend_from_slice(&ctx.scratch);
            Ok(RecVmVal::Tuple(start, len))
        }
        (PrimOp::TupleGet(i), &[RecVmVal::Tuple(start, len)]) => ctx
            .tuple_slice(start, len)
            .get(i as usize)
            .copied()
            .ok_or_else(|| "TupleGet oob".into()),
        (PrimOp::TupleGet(0), &[RecVmVal::TreePayload(n)]) => {
            Ok(RecVmVal::Int(ctx.tree[n as usize].scalar))
        }
        (PrimOp::TupleGet(1), &[RecVmVal::TreePayload(n)]) => ctx.tree[n as usize]
            .child
            .map(RecVmVal::TreeNode)
            .ok_or_else(|| "TreePayload missing child".into()),
        (PrimOp::ArrayMake, _) => {
            let items = ctx.scratch.clone();
            Ok(ctx.alloc_array(items))
        }
        (PrimOp::AtomIs(sym), &[v]) => {
            let tag = match v {
                RecVmVal::Atom(s) | RecVmVal::AtomWrap(s, _) => s,
                RecVmVal::TreeNode(n) => ctx.tree[n as usize].tag,
                _ => return Ok(RecVmVal::Bool(false)),
            };
            Ok(RecVmVal::Bool(tag == sym))
        }
        (PrimOp::AtomTag, &[v]) => match v {
            RecVmVal::Atom(s) | RecVmVal::AtomWrap(s, _) => Ok(RecVmVal::Atom(s)),
            RecVmVal::TreeNode(n) => Ok(RecVmVal::Atom(ctx.tree[n as usize].tag)),
            _ => Err("AtomTag non-atom".into()),
        },
        (PrimOp::AtomPayload, &[RecVmVal::TreeNode(n)]) => Ok(RecVmVal::TreePayload(n)),
        (PrimOp::AtomWrap(sym), &[RecVmVal::Tuple(start, _)]) => Ok(RecVmVal::AtomWrap(sym, start)),
        (PrimOp::MapMake, _) => {
            let mut m = BTreeMap::new();
            for pair in ctx.scratch.as_chunks::<2>().0 {
                let [RecVmVal::Atom(sym), RecVmVal::Int(idx)] = pair else {
                    return Err("MapMake bad pair".into());
                };
                m.insert(sym.0, *idx);
            }
            let mid = ctx.maps.len() as u32;
            ctx.maps.push(m);
            Ok(RecVmVal::TagMap(mid))
        }
        _ => Err(format!("unsupported PrimOp {op:?}")),
    }
}

fn read_rec_val(vals: &[Option<RecVmVal>], base: usize, vid: ValueId) -> Result<RecVmVal, String> {
    vals.get(base + vid.index())
        .and_then(|x| *x)
        .ok_or_else(|| "unassigned val".into())
}

fn fill_rec_vals(
    vals: &[Option<RecVmVal>],
    base: usize,
    ids: &[ValueId],
    out: &mut Vec<RecVmVal>,
) -> Result<(), String> {
    out.clear();
    for &id in ids {
        out.push(read_rec_val(vals, base, id)?);
    }
    Ok(())
}

fn bind_rec_params(
    module: &ZirModule,
    rid: RegionId,
    params: &[RecVmVal],
    base: usize,
    vals: &mut [Option<RecVmVal>],
) -> Result<(), String> {
    let reg = module.regions.get(rid).ok_or("missing reg")?;
    for (&vid, &val) in reg.params.iter().zip(params.iter()) {
        vals[base + vid.index()] = Some(val);
    }
    Ok(())
}

fn bind_rec_outputs(
    module: &ZirModule,
    nid: NodeId,
    outs: &[RecVmVal],
    base: usize,
    vals: &mut [Option<RecVmVal>],
) -> Result<(), String> {
    let ids = module.node_outputs(nid).ok_or("missing outs")?;
    for (&vid, &val) in ids.iter().zip(outs.iter()) {
        vals[base + vid.index()] = Some(val);
    }
    Ok(())
}

struct VariantDispatchSetup {
    ir: Option<EulerLoweredIr>,
    arena: EulerTreeArena,
    root_id: EulerNodeId,
    zir_tree: Vec<ZirTreeNode>,
    zir_root_idx: u32,
    nil_tag: SymId,
    vals_buf: Vec<Option<RecVmVal>>,
}

fn build_variant_dispatch_setup(variant_count: usize) -> VariantDispatchSetup {
    const NODE_COUNT: usize = 2_048;
    let mut interner = Interner::new();
    let member_name = interner.intern("WideExpr");
    let nil_tag = interner.intern("v_nil");
    let mut variants = Vec::with_capacity(variant_count);
    variants.push(EulerVariantSpec {
        tag: nil_tag,
        slots: Vec::new(),
    });
    let mut non_nil_tags = Vec::with_capacity(variant_count.saturating_sub(1));
    for i in 1..variant_count {
        let tag = interner.intern(&format!("v_cons_{i}"));
        non_nil_tags.push(tag);
        variants.push(EulerVariantSpec {
            tag,
            slots: vec![
                EulerSlotKind::ScalarPayload(ZirType::Int),
                EulerSlotKind::RecursiveChild { member_idx: 0 },
            ],
        });
    }
    let op = ZirRecFoldOp {
        root_member: 0,
        members: vec![EulerMemberSpec {
            name: member_name,
            variants,
            result_ty: ZirType::Int,
        }],
        parallel_independent_children: true,
        fused_map_params: Vec::new(),
    };
    let ir_res = lower_rec_fold_to_zir(&op, &mut interner);
    assert!(ir_res.is_ok(), "lower_rec_fold_to_zir failed: {ir_res:?}");
    let ir = ir_res.ok();
    let vals_len = ir.as_ref().map_or(0, |x| x.module.values.len() * 3);
    let vals_buf = vec![None; vals_len];

    let mut arena = EulerTreeArena::with_capacity(NODE_COUNT + 1);
    let mut zir_tree = Vec::with_capacity(NODE_COUNT + 1);
    let mut cur_id = arena.alloc(0, nil_tag, Vec::new());
    zir_tree.push(ZirTreeNode {
        tag: nil_tag,
        scalar: 0,
        child: None,
    });
    let mut cur_zir_idx = 0u32;
    for step in 0..NODE_COUNT {
        let tag = non_nil_tags[step % non_nil_tags.len()];
        let val = (step as i64) + 1;
        cur_id = arena.alloc(
            0,
            tag,
            vec![
                EulerFieldVal::Scalar(EulerScalar::Int(val)),
                EulerFieldVal::Child(cur_id),
            ],
        );
        let next_idx = zir_tree.len() as u32;
        zir_tree.push(ZirTreeNode {
            tag,
            scalar: val,
            child: Some(cur_zir_idx),
        });
        cur_zir_idx = next_idx;
    }
    VariantDispatchSetup {
        ir,
        arena,
        root_id: cur_id,
        zir_tree,
        zir_root_idx: cur_zir_idx,
        nil_tag,
        vals_buf,
    }
}

#[test]
fn zir_rec_euler_hardware_pmu_scaling_suite() -> TestRes {
    // 1. Scale Euler-tour ZIR lowering + validation + α-hashing + Perceus RC balance (16 -> 128 variants).
    let lower_rep = check_scaling_fresh(
        "zir_rec_euler_lower_validate_rc_1x_8x",
        16,
        3,
        build_lower_setup,
        |mut setup| {
            let ir_res = lower_rec_fold_to_zir(&setup.op, &mut setup.interner);
            assert!(ir_res.is_ok());
            if let Ok(ir) = ir_res {
                assert!(ir.verify_digest(&setup.interner));
                let rc_res = plan_module_rc(&ir.module);
                assert!(rc_res.is_ok());
                if let Ok(rc_plan) = rc_res {
                    assert!(verify_rc_balance(&ir.module, &rc_plan).is_ok());
                    return black_box((Some((ir, rc_plan)), setup));
                }
            }
            black_box((None, setup))
        },
    )?;
    assert_linear_pmu(&lower_rep)?;

    // 2. Scale constant-stack Euler-tour fold + fused map-fold evaluation (2048 -> 16384 nodes).
    let eval_rep = check_scaling_fresh(
        "zir_rec_euler_eval_deep_tree_1x_8x",
        2048,
        3,
        build_eval_setup,
        |setup| {
            let nil_tag = setup.nil_tag;
            let alg = |_m: u32, tag: SymId, scalars: &[EulerScalar], kids: &[i64]| {
                if tag == nil_tag {
                    0i64
                } else if let EulerScalar::Int(v) = scalars[0] {
                    v.wrapping_add(kids[0])
                } else {
                    0
                }
            };
            assert!(setup.plan.is_some());
            if let Some(plan) = &setup.plan {
                let s1 = eval_euler_fold(plan, &setup.arena, setup.root, alg);
                let s2 = eval_fused_map_fold(
                    plan,
                    &setup.arena,
                    setup.root,
                    |_p, s| match s {
                        EulerScalar::Int(v) => EulerScalar::Int(v.wrapping_mul(3).wrapping_add(1)),
                        other => other.clone(),
                    },
                    alg,
                );
                assert!(s1.is_ok() && s2.is_ok());
                return black_box((s1.ok(), s2.ok(), setup));
            }
            black_box((None, None, setup))
        },
    )?;
    assert_linear_pmu(&eval_rep)?;

    // 3. Sublinear O(1)/O(log V) per-node variant dispatch scaling V = 8 -> 64 at fixed N = 2048 nodes
    // across BOTH lowered RVSDG ZIR (`driver_fn -> enter_fn / exit_fn`) AND `eval_euler_fold`.
    let dispatch_rep = check_scaling_fresh(
        "zir_rec_euler_variant_dispatch_8_to_64_sublinear",
        8,
        3,
        build_variant_dispatch_setup,
        |setup| {
            let VariantDispatchSetup {
                ir,
                arena,
                root_id,
                zir_tree,
                zir_root_idx,
                nil_tag,
                mut vals_buf,
            } = setup;
            assert!(ir.is_some());
            if let Some(ir_ref) = &ir {
                let ref_sum =
                    eval_euler_fold(&ir_ref.plan, &arena, root_id, |_m, tag, scalars, kids| {
                        if tag == nil_tag {
                            0i64
                        } else if let EulerScalar::Int(v) = scalars[0] {
                            v.wrapping_add(kids[0])
                        } else {
                            0
                        }
                    });
                let zir_out =
                    run_euler_zir_vm(ir_ref, &zir_tree, zir_root_idx, nil_tag, &mut vals_buf);
                assert!(ref_sum.is_ok() && zir_out.is_ok());
                if let (Ok(rs), Ok((zs, vm_ctx))) = (ref_sum, zir_out) {
                    assert_eq!(rs, zs);
                    let vm_bytes_keep = (vm_ctx.arrays, vm_ctx.tuples, vm_ctx.maps, vm_ctx.scratch);
                    return black_box((Some(rs), vm_bytes_keep, ir, arena, zir_tree, vals_buf));
                }
            }
            black_box((
                None,
                (Vec::new(), Vec::new(), Vec::new(), Vec::new()),
                ir,
                arena,
                zir_tree,
                vals_buf,
            ))
        },
    )?;
    eprintln!(
        "{}: {:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        dispatch_rep.name,
        dispatch_rep.metric,
        dispatch_rep.work_small,
        dispatch_rep.work_large,
        dispatch_rep.work_ratio,
        dispatch_rep.bytes_small,
        dispatch_rep.bytes_large,
        dispatch_rep.bytes_ratio,
    );
    assert_bytes_ratio(&dispatch_rep, BytesExpectation::MustAllocate)?;
    dispatch_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;

    // 4a. Explicit linear-chain variant-scan negative control (V = 8 -> 64 at fixed N = 2048):
    // proves WorkExpectation::Sublinear { max_ratio: 2.0 } rejects O(N * V) tag chains (~8x).
    let linear_chain_rep = check_scaling(
        "zir_rec_euler_linear_tag_chain_negative_control",
        8,
        3,
        |v_cnt| {
            let tags: Vec<u32> = (0..v_cnt as u32).collect();
            let nodes: Vec<u32> = (0..2_048u32).map(|i| i % (v_cnt as u32)).collect();
            (tags, nodes)
        },
        |(tags, nodes)| {
            let mut acc = 0usize;
            for &nt in nodes {
                let mut hit = 0usize;
                for (vidx, &vt) in tags.iter().enumerate() {
                    if nt == vt {
                        hit = vidx;
                    }
                }
                acc = acc.wrapping_add(hit);
            }
            black_box(acc)
        },
    )?;
    assert!(
        linear_chain_rep
            .assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })
            .is_err(),
        "expected Sublinear(2.0x) to reject O(N * V) linear chain ({:.2}x)",
        linear_chain_rep.work_ratio
    );

    // 4b. Explicit ExpectZero negative control proving unexpected allocations fail.
    assert!(assert_bytes_ratio(&lower_rep, BytesExpectation::ExpectZero).is_err());

    // 4c. Explicit quadratic negative control proving `check_scaling` rejects O(n^2) work (~64x).
    let neg = check_scaling(
        "zir_rec_euler_quadratic_negative_control",
        256,
        1,
        |n| {
            (0..n)
                .map(|i| (i as u64).wrapping_mul(29))
                .collect::<Vec<_>>()
        },
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a ^ b);
                }
            }
            black_box(acc);
        },
    );
    match neg {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(ratio > 20.0, "expected ~64x, got {ratio:.2}x");
        }
        other => {
            return Err(format!("expected BenchError::WorkLimitExceeded, got {other:?}").into());
        }
    }

    if std::env::var("ZED_BENCH_REQUIRE_PMU").is_ok_and(|v| v == "1" || v == "true") {
        assert_eq!(lower_rep.metric, WorkMetric::RetiredInstructions);
        assert_eq!(eval_rep.metric, WorkMetric::RetiredInstructions);
        assert_eq!(dispatch_rep.metric, WorkMetric::RetiredInstructions);
    }

    Ok(())
}
