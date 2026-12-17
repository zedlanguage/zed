//! Runtime C-ABI symbol registration and Cranelift module declarations.

use cranelift_codegen::ir::{Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::abi;

#[path = "port_rt_symbols.rs"]
pub mod port_rt_symbols;

use self::port_rt_symbols::{PortRtSymbols, declare_port_rt_symbols, register_port_rt_symbols};
use crate::CodegenError;
use crate::abi_map::make_sig;
use crate::coll_ops::{CollRtSymbols, declare_coll_rt_symbols, register_coll_rt_symbols};
use crate::join_ops::{JoinRtSymbols, declare_join_rt_symbols, register_join_rt_symbols};
use crate::keypath_ops as kp;
use crate::linalg::rt_syms::{
    LinalgRtSymbols, declare_linalg_rt_symbols, register_linalg_rt_symbols,
};
use crate::math_fast::{
    MathFastRtSymbols, declare_math_fast_rt_symbols, register_math_fast_rt_symbols,
};
use crate::pmu_ops::{PmuRtSymbols, declare_pmu_rt_symbols, register_pmu_rt_symbols};
use crate::ssa_dbsp::{DbspRtSymbols, declare_dbsp_rt_symbols, register_dbsp_rt_symbols};
use crate::ssa_gen::{GenRtSymbols, declare_gen_rt_symbols, register_gen_rt_symbols};
use crate::ssa_memo::{MemoRtSymbols, declare_memo_rt_symbols, register_memo_rt_symbols};
use crate::ssa_par_fold::{
    ParFoldRtSymbols, declare_par_fold_rt_symbols, register_par_fold_rt_symbols,
};
use crate::ssa_reactive::{
    ReactiveRtSymbols, declare_reactive_rt_symbols, register_reactive_rt_symbols,
};
use crate::ssa_resource::{
    ResourceRtSymbols, declare_resource_rt_symbols, register_resource_rt_symbols,
};
use crate::ssa_rpc_split::{
    RpcSplitRtSymbols, declare_rpc_split_rt_symbols, register_rpc_split_rt_symbols,
};
use crate::ssa_rt_compile::{R7RtSymbols, declare_r7_rt_symbols, register_r7_rt_symbols};
use crate::str_ops::{StrRtSymbols, declare_str_rt_symbols, register_str_rt_symbols};
use crate::{
    rt_arith, rt_atoms, rt_atoms_hole, rt_coll_seq, rt_pair_shims as ps, rt_restitute, rt_shims,
};

/// Declared Cranelift `FuncId` handles for `zed_rt_*` and `zed_jit_*` runtime calls.
#[derive(Clone, Copy, Debug)]
pub struct RtSymbols {
    /// `zed_rt_inc_rc(ctx, w)`
    pub inc_rc: ClifFuncId,
    /// `zed_rt_dec_rc(ctx, w)`
    pub dec_rc: ClifFuncId,
    /// `zed_rt_promote_rc_atomic(ctx, w)`
    pub promote_rc_atomic: ClifFuncId,
    /// `zed_rt_inc_rc_atomic(ctx, w)`
    pub inc_rc_atomic: ClifFuncId,
    /// `zed_rt_dec_rc_atomic(ctx, w)`
    pub dec_rc_atomic: ClifFuncId,
    /// `zed_rt_stack_enter(ctx) -> Word`
    pub stack_enter: ClifFuncId,
    /// `zed_rt_stack_leave(ctx)`
    pub stack_leave: ClifFuncId,
    /// `zed_rt_fuel_enter(ctx, scc_id, stack_slot_ptr) -> usize`
    pub fuel_enter: ClifFuncId,
    /// `zed_rt_fuel_exit(ctx, scc_id)`
    pub fuel_exit: ClifFuncId,
    /// `zed_rt_str_new(ctx, ptr, len) -> Word`
    pub str_new: ClifFuncId,
    /// `zed_rt_str_concat(ctx, a, b) -> Word`
    pub str_concat: ClifFuncId,
    /// `zed_rt_closure_fn_ptr(ctx, clo) -> usize`
    pub closure_fn_ptr: ClifFuncId,
    /// `zed_rt_closure_capture(ctx, clo, idx) -> Word`
    pub closure_capture: ClifFuncId,
    /// `zed_rt_port_stdout_write(ctx, w) -> Word`
    pub port_stdout: ClifFuncId,
    /// `zed_rt_port_stderr_write(ctx, w) -> Word`
    pub port_stderr: ClifFuncId,
    /// `zed_rt_port_stdin_read_line(ctx) -> Word`
    pub port_stdin: ClifFuncId,
    /// `zed_rt_port_clock_monotonic_ns(ctx) -> Word`
    pub port_clock: ClifFuncId,
    /// Atomic wall and monotonic readings from a single host event.
    pub port_clock_now: ClifFuncId,
    /// Applies a standard codec layer to a borrowed operand.
    pub codec_apply: ClifFuncId,
    /// `zed_jit_tuple_new_owned(ctx, atoms, ptr, len) -> Word`
    pub tuple_new: ClifFuncId,
    /// `zed_jit_tuple_reuse_owned(ctx, atoms, old, ptr, len) -> Word`
    pub tuple_reuse: ClifFuncId,
    /// `zed_jit_tuple_get_owned(ctx, atoms, w, idx) -> Word`
    pub tuple_get: ClifFuncId,
    /// `zed_jit_array_new_owned(ctx, atoms, ptr, len) -> Word`
    pub array_new: ClifFuncId,
    /// `zed_jit_array_with_capacity_owned(ctx, atoms, kind, cap) -> Word`
    pub array_with_capacity: ClifFuncId,
    /// `zed_jit_array_reuse_owned(ctx, atoms, old, ptr, len) -> Word`
    pub array_reuse: ClifFuncId,
    /// `zed_jit_array_get_owned(ctx, atoms, w, idx) -> Word`
    pub array_get: ClifFuncId,
    /// `zed_jit_array_get_unchecked_owned(ctx, arr, idx_i64) -> Word`
    pub array_get_unchecked: ClifFuncId,
    /// `zed_jit_array_slice_owned(ctx, atoms, arr, start, end) -> Word`
    pub array_slice: ClifFuncId,
    /// `zed_jit_len(ctx, atoms, w) -> Word`
    pub len: ClifFuncId,
    /// `zed_jit_atom_wrap_owned(ctx, atoms, tag, ptr, len) -> Word`
    pub atom_wrap: ClifFuncId,
    /// `zed_jit_atom_wrap_reuse_owned(ctx, atoms, old, tag, ptr, len) -> Word`
    pub atom_wrap_reuse: ClifFuncId,
    /// `zed_jit_atom_tag(ctx, atoms, w) -> Word`
    pub atom_tag: ClifFuncId,
    /// `zed_jit_atom_payload_owned(ctx, atoms, w) -> Word`
    pub atom_payload: ClifFuncId,
    /// `zed_jit_atom_is(ctx, w, tag) -> i8`
    pub atom_is: ClifFuncId,
    /// `zed_jit_user_atom_id(ctx, w) -> i64`
    pub user_atom_id: ClifFuncId,
    /// `zed_jit_closure_new_owned(ctx, atoms, fn_ptr, arity, ptr, len) -> Word`
    pub closure_new: ClifFuncId,
    /// `zed_jit_closure_reuse_owned(ctx, atoms, old, fn_ptr, arity, ptr, len) -> Word`
    pub closure_reuse: ClifFuncId,
    /// `zed_jit_drop_words(ctx, ptr, len)`
    pub drop_words: ClifFuncId,
    /// `zed_jit_const_bigint(ctx, atoms, sign, ptr, len) -> Word`
    pub const_bigint: ClifFuncId,
    /// `zed_jit_const_rat(ctx, atoms, ptr, len) -> Word`
    pub const_rat: ClifFuncId,
    /// `zed_jit_const_bytes(ctx, atoms, ptr, len) -> Word`
    pub const_bytes: ClifFuncId,
    /// `zed_jit_const_str(ctx, atoms, ptr, len) -> Word`
    pub const_str: ClifFuncId,
    /// `zed_jit_prim_unary(ctx, op, atoms, a) -> Word`
    pub prim_unary: ClifFuncId,
    /// `zed_jit_prim_binary(ctx, op, atoms, a, b) -> Word` & split shims.
    pub prim_binary: ClifFuncId,
    /// Split per-op-family binary primitive shims.
    pub slim_prim: crate::rt_symbols_slim::SlimPrimRtSymbols,
    /// `zed_jit_i64_div_euclid(a, b) -> i64`
    pub i64_div_euclid: ClifFuncId,
    /// `zed_jit_i64_rem_pos(a, b) -> i64`
    pub i64_rem_pos: ClifFuncId,
    /// `zed_jit_record_make_owned(ctx, atoms, ptr, len) -> Word`
    pub record_make: ClifFuncId,
    /// `zed_jit_record_make_reuse_owned(ctx, atoms, old, ptr, len) -> Word`
    pub record_make_reuse: ClifFuncId,
    /// `zed_jit_record_get_owned(ctx, atoms, rec, field_id) -> Word`
    pub record_get: ClifFuncId,
    /// `zed_jit_record_with_owned(ctx, atoms, base, field_id, val) -> Word`
    pub record_with: ClifFuncId,
    /// `zed_jit_record_take_owned(ctx, atoms, rec, field_id) -> Word` (§2.4.2)
    pub record_take: ClifFuncId,
    /// `zed_jit_tuple_take_owned(ctx, atoms, tup, idx) -> Word` (§2.4.2)
    pub tuple_take: ClifFuncId,
    /// `zed_jit_record_refill_owned(ctx, rec, field_id, val)` (§2.4.2 + §2.4.1)
    pub record_refill: ClifFuncId,
    /// `zed_jit_tuple_refill_owned(ctx, tup, idx, val)` (§2.4.2 + §2.4.1)
    pub tuple_refill: ClifFuncId,
    /// `zed_jit_pvec_set_restitute(ctx, atoms, mask, arr, idx, val) -> Word` (§2.4.1)
    pub pvec_set_restitute: ClifFuncId,
    /// `zed_jit_pvec_pop_restitute(ctx, atoms, mask, arr) -> Word` (§2.4.1)
    pub pvec_pop_restitute: ClifFuncId,
    /// `zed_jit_translate_port_word(atoms, w) -> Word`
    pub translate_port_word: ClifFuncId,
    /// `zed_jit_write_hole_slot_owned(ctx, atoms, cell, idx, child) -> Word` (§2.4.3)
    pub write_hole_slot: ClifFuncId,
    /// `zed_rt_par_bool_run(ctx, op, lanes_ptr, lane_count, env_ptr, env_len) -> Word`
    pub par_bool_run: ClifFuncId,
    /// `zed_rt_par_bool_combine_full_scan(ctx, op, words_ptr, len) -> Word`
    pub par_bool_combine_full_scan: ClifFuncId,
    /// `zed_rt_ctx_is_cancelled(ctx) -> u8`
    pub ctx_is_cancelled: ClifFuncId,
    /// `zed_rt_par_fork_all(ctx, lanes_ptr, lane_count, env_ptr, env_len, out_ptr) -> Word`
    pub par_fork_all: ClifFuncId,
    /// `zed_rt_par_fork_spec_select(ctx, lanes_ptr, lane_count, mask, headroom, env_ptr, env_len) -> Word`
    pub par_fork_spec_select: ClifFuncId,
    /// `zed_rt_dag_schedule_run(ctx, desc_ptr, env_ptr, env_len, out_ptr, out_len) -> Word`
    pub dag_schedule_run: ClifFuncId,
    /// `zed_rt_cpu_features_mask() -> u64`
    pub cpu_features_mask: ClifFuncId,
    /// `R3-01` collection symbols.
    pub coll: CollRtSymbols,
    /// `R3-02b2` ordered `PamSeq`, prefix-scan, and join runtime symbols.
    pub join: JoinRtSymbols,
    /// `R3-02a` keypath provenance, origin, shard, and entries runtime symbols.
    pub keypath: kp::KeypathRtSymbols,
    /// `R9-04` `Utf8String` scalar/codepoint/byte/slice runtime symbols.
    pub str_ops: StrRtSymbols,
    /// Direct unboxed `f64 -> f64` fast-math C-ABI symbols (`exp`/`sin`/`cos`/`ln`).
    pub math_fast: MathFastRtSymbols,
    /// `R3-04` bit-identical parallel reduction runtime symbols.
    pub par_fold: ParFoldRtSymbols,
    /// `R5-01a` full capability port, store, and resilience runtime symbols.
    pub ports: PortRtSymbols,
    /// `R8-00` hardware PMU & heap telemetry runtime symbols.
    pub pmu: PmuRtSymbols,
    /// `R9-01c` reactive LUT, bounded memo checkpoint, and retained-port runtime symbols.
    pub reactive: ReactiveRtSymbols,
    /// `R5-02a` / `R5-03` DBSP Z-set, delay, window, wave, and nested-fix runtime symbols.
    pub dbsp: DbspRtSymbols,
    /// `R5-02b` `@memoized` / `@memoizationArena` runtime symbols.
    pub memo: MemoRtSymbols,
    /// `R7-03b/rpc-split` wire framing and loopback/pipe RPC runtime symbols.
    pub rpc_split: RpcSplitRtSymbols,
    /// `R9-02c/perceus-resources-idemp` Perceus resource lifecycle runtime symbols.
    pub resource: ResourceRtSymbols,
    /// `R4` generation `FrameRing`/`FrameBank`, `patch`/`splice`, and wavefront symbols.
    pub gen_ops: GenRtSymbols,
    /// `R7` `rt-compile`, `user-grammar`, and `persist-store` runtime symbols.
    pub(crate) r7: R7RtSymbols,
    /// `R6-02a` native Cranelift linear-algebra marshaler symbols.
    pub linalg: LinalgRtSymbols,
    /// Compact pair-node & 2-tuple slab shims.
    pub pair: ps::PairRtSymbols,
    /// Unconditional statically-unique (`rc == 1`) Perceus shims (`UMP-1B-SHIMS`).
    pub ump: crate::rt_ump_fast::UmpRtSymbols,
    /// Scoped bump `RegionArena` C-ABI entrypoints (`UMP-3B-WIRE`).
    pub ump_arena: crate::rt_ump_arena::UmpArenaRtSymbols,
}
const I64: Type = types::I64;
const I32: Type = types::I32;
const I16: Type = types::I16;
const I8: Type = types::I8;
const WORD: &[Type] = &[I64, I64];
const I64_4: &[Type] = &[I64; 4];
const I64_5: &[Type] = &[I64; 5];
const CODEC_ARGS: &[Type] = &[I64, I32, I32, I32, I64, I64, I64, I64, I64, I64];
const I64_6: &[Type] = &[I64; 6];
const I64_8: &[Type] = &[I64; 8];
const RT_DECL_SPECS: &[(&str, &[Type], &[Type])] = &[
    ("zed_rt_inc_rc", &[I64, I64, I64], &[]),
    ("zed_rt_dec_rc", &[I64, I64, I64], &[]),
    ("zed_rt_promote_rc_atomic", &[I64, I64, I64], &[]),
    ("zed_rt_inc_rc_atomic", &[I64, I64, I64], &[]),
    ("zed_rt_dec_rc_atomic", &[I64, I64, I64], &[]),
    ("zed_rt_stack_enter", &[I64], WORD),
    ("zed_rt_stack_leave", &[I64], &[]),
    ("zed_rt_fuel_enter", &[I64, I32, I64], &[I64]),
    ("zed_rt_fuel_exit", &[I64, I32], &[]),
    ("zed_rt_str_new", &[I64, I64, I64], WORD),
    ("zed_rt_str_concat", I64_5, WORD),
    ("zed_rt_closure_fn_ptr", &[I64, I64, I64], &[I64]),
    ("zed_rt_closure_capture", I64_4, WORD),
    ("zed_jit_tuple_new_owned", I64_4, WORD),
    ("zed_jit_tuple_reuse_owned", I64_6, WORD),
    ("zed_jit_tuple_get_owned", I64_5, WORD),
    ("zed_jit_array_new_owned", I64_4, WORD),
    ("zed_jit_array_reuse_owned", I64_6, WORD),
    ("zed_jit_array_get_owned", I64_6, WORD),
    ("zed_jit_array_get_unchecked_owned", I64_4, WORD),
    ("zed_jit_array_slice_owned", I64_8, WORD),
    ("zed_jit_len", &[I64, I64, I64, I64], WORD),
    ("zed_jit_atom_wrap_owned", &[I64, I64, I32, I64, I64], WORD),
    (
        "zed_jit_atom_wrap_reuse_owned",
        &[I64, I64, I64, I64, I32, I64, I64],
        WORD,
    ),
    ("zed_jit_atom_tag", &[I64, I64, I64, I64], WORD),
    ("zed_jit_atom_payload_owned", &[I64, I64, I64, I64], WORD),
    ("zed_jit_atom_is", &[I64, I64, I64, I32], &[I8]),
    ("zed_jit_user_atom_id", &[I64, I64, I64], &[I64]),
    (
        "zed_jit_closure_new_owned",
        &[I64, I64, I64, I16, I64, I64],
        WORD,
    ),
    (
        "zed_jit_closure_reuse_owned",
        &[I64, I64, I64, I64, I64, I16, I64, I64],
        WORD,
    ),
    ("zed_jit_drop_words", &[I64, I64, I64], &[]),
    ("zed_jit_const_bigint", &[I64, I64, I8, I64, I64], WORD),
    ("zed_jit_const_rat", &[I64, I64, I64, I64], WORD),
    ("zed_jit_const_bytes", &[I64, I64, I64, I64], WORD),
    ("zed_jit_const_str", &[I64, I64, I64, I64], WORD),
    ("zed_jit_prim_unary", &[I64, I32, I64, I64, I64], WORD),
    (
        "zed_jit_prim_binary",
        &[I64, I32, I64, I64, I64, I64, I64],
        WORD,
    ),
    ("zed_jit_i64_div_euclid", &[I64, I64], &[I64]),
    ("zed_jit_i64_rem_pos", &[I64, I64], &[I64]),
    ("zed_jit_record_make_owned", &[I64, I64, I64, I64], WORD),
    ("zed_jit_record_make_reuse_owned", I64_6, WORD),
    ("zed_jit_record_get_owned", &[I64, I64, I64, I64, I32], WORD),
    (
        "zed_jit_record_with_owned",
        &[I64, I64, I64, I64, I32, I64, I64],
        WORD,
    ),
    (
        "zed_jit_record_take_owned",
        &[I64, I64, I64, I64, I32],
        WORD,
    ),
    ("zed_jit_tuple_take_owned", &[I64, I64, I64, I64, I64], WORD),
    (
        "zed_jit_record_refill_owned",
        &[I64, I64, I64, I32, I64, I64],
        &[],
    ),
    ("zed_jit_tuple_refill_owned", I64_6, &[]),
    ("zed_jit_pvec_set_restitute", &[I64; 9], WORD),
    ("zed_jit_pvec_pop_restitute", &[I64; 5], WORD),
    ("zed_jit_translate_port_word", &[I64; 3], WORD),
    ("zed_jit_write_hole_slot_owned", I64_8, WORD),
    ("zed_rt_par_bool_run", &[I64, I8, I64, I64, I64, I64], WORD),
    (
        "zed_rt_par_bool_combine_full_scan",
        &[I64, I8, I64, I64],
        WORD,
    ),
    ("zed_rt_ctx_is_cancelled", &[I64], &[I8]),
    ("zed_rt_par_fork_all", I64_6, WORD),
    (
        "zed_rt_par_fork_spec_select",
        &[I64, I64, I64, I32, I8, I64, I64],
        WORD,
    ),
    ("zed_rt_dag_schedule_run", I64_6, WORD),
    ("zed_rt_cpu_features_mask", &[], &[I64]),
    ("zed_rt_codec_apply", CODEC_ARGS, WORD),
    ("zed_rt_check_limits", &[I64; 2], WORD),
    ("zed_rt_ctx_new_with_limits", &[I64, I64, I64, I32], &[I64]),
    ("zed_rt_tls_match_hostname", &[I64; 5], WORD),
    ("zed_rt_tls_verify_chain", &[I64; 8], WORD),
    ("zed_rt_tls_seal_record", &[I64; 8], WORD),
    ("zed_jit_array_with_capacity_owned", I64_4, WORD),
];

/// Registers every `zed_rt_*` and `zed_jit_*` symbol into `builder` for Cranelift JIT.
pub fn register_rt_symbols(builder: &mut JITBuilder) {
    register_core_rt_symbols(builder);
    register_port_rt_symbols(builder);
    register_jit_helper_symbols(builder);
    register_coll_rt_symbols(builder);
    register_join_rt_symbols(builder);
    kp::register_keypath_rt_symbols(builder);
    register_str_rt_symbols(builder);
    register_par_fold_rt_symbols(builder);
    register_pmu_rt_symbols(builder);
    register_reactive_rt_symbols(builder);
    register_dbsp_rt_symbols(builder);
    register_memo_rt_symbols(builder);
    register_rpc_split_rt_symbols(builder);
    register_resource_rt_symbols(builder);
    register_gen_rt_symbols(builder);
    register_r7_rt_symbols(builder);
    register_linalg_rt_symbols(builder);
    register_math_fast_rt_symbols(builder);
    ps::register_pair_rt_symbols(builder);
    crate::rt_ump_fast::register_ump_rt_symbols(builder);
    crate::rt_ump_arena::register_ump_arena_rt_symbols(builder);
}
macro_rules! reg_syms {
    ($builder:expr, $mod_path:ident => [$($sym:ident),* $(,)?]) => {
        $( $builder.symbol(stringify!($sym), $mod_path::$sym as *const u8); )*
    };
}
fn register_core_rt_symbols(builder: &mut JITBuilder) {
    reg_syms!(builder, abi => [
        zed_rt_inc_rc, zed_rt_dec_rc, zed_rt_promote_rc_atomic, zed_rt_inc_rc_atomic, zed_rt_dec_rc_atomic,
        zed_rt_stack_enter, zed_rt_stack_leave, zed_rt_fuel_enter, zed_rt_fuel_exit,
        zed_rt_str_new, zed_rt_str_concat, zed_rt_closure_fn_ptr, zed_rt_closure_capture,
        zed_rt_codec_apply, zed_rt_check_limits, zed_rt_ctx_new_with_limits,
        zed_rt_par_bool_run, zed_rt_par_bool_combine_full_scan, zed_rt_ctx_is_cancelled,
        zed_rt_par_fork_all, zed_rt_par_fork_spec_select, zed_rt_dag_schedule_run,
        zed_rt_cpu_features_mask,
        zed_rt_tls_match_hostname, zed_rt_tls_verify_chain, zed_rt_tls_seal_record,
    ]);
}
fn register_jit_helper_symbols(builder: &mut JITBuilder) {
    reg_syms!(builder, rt_shims => [
        zed_jit_tuple_new_owned, zed_jit_tuple_reuse_owned, zed_jit_tuple_get_owned,
        zed_jit_array_new_owned, zed_jit_array_reuse_owned, zed_jit_array_get_owned,
        zed_jit_array_get_unchecked_owned, zed_jit_array_slice_owned, zed_jit_len,
    ]);
    reg_syms!(builder, rt_atoms => [
        zed_jit_atom_wrap_owned, zed_jit_atom_wrap_reuse_owned,
        zed_jit_atom_tag, zed_jit_atom_payload_owned,
        zed_jit_record_make_owned, zed_jit_record_make_reuse_owned,
        zed_jit_record_get_owned, zed_jit_record_with_owned,
        zed_jit_atom_is, zed_jit_user_atom_id,
        zed_jit_closure_new_owned, zed_jit_closure_reuse_owned,
        zed_jit_drop_words, zed_jit_const_bytes, zed_jit_const_str, zed_jit_translate_port_word,
    ]);
    reg_syms!(builder, rt_restitute => [
        zed_jit_record_take_owned, zed_jit_tuple_take_owned,
        zed_jit_record_refill_owned, zed_jit_tuple_refill_owned,
        zed_jit_pvec_set_restitute, zed_jit_pvec_pop_restitute,
    ]);
    reg_syms!(builder, rt_atoms_hole => [zed_jit_write_hole_slot_owned]);
    reg_syms!(builder, rt_coll_seq => [zed_jit_array_with_capacity_owned]);
    reg_syms!(builder, rt_arith => [zed_jit_const_bigint, zed_jit_const_rat, zed_jit_prim_unary, zed_jit_prim_binary, zed_jit_i64_div_euclid, zed_jit_i64_rem_pos]);
    crate::rt_symbols_slim::register_slim_prim_rt_symbols(builder);
}
macro_rules! build_rt_symbols {
    ($ids:ident, $ports:ident, $module:ident) => {
        RtSymbols {
            inc_rc: $ids[0],
            dec_rc: $ids[1],
            promote_rc_atomic: $ids[2],
            inc_rc_atomic: $ids[3],
            dec_rc_atomic: $ids[4],
            stack_enter: $ids[5],
            stack_leave: $ids[6],
            fuel_enter: $ids[7],
            fuel_exit: $ids[8],
            str_new: $ids[9],
            str_concat: $ids[10],
            closure_fn_ptr: $ids[11],
            closure_capture: $ids[12],
            port_stdout: $ports.stdout_write,
            port_stderr: $ports.stderr_write,
            port_stdin: $ports.stdin_read_line,
            port_clock: $ports.clock_monotonic_ns,
            port_clock_now: $ports.clock_now,
            codec_apply: $ids[58],
            tuple_new: $ids[13],
            tuple_reuse: $ids[14],
            tuple_get: $ids[15],
            array_new: $ids[16],
            array_with_capacity: $ids[$ids.len() - 1],
            array_reuse: $ids[17],
            array_get: $ids[18],
            array_get_unchecked: $ids[19],
            array_slice: $ids[20],
            len: $ids[21],
            atom_wrap: $ids[22],
            atom_wrap_reuse: $ids[23],
            atom_tag: $ids[24],
            atom_payload: $ids[25],
            atom_is: $ids[26],
            user_atom_id: $ids[27],
            closure_new: $ids[28],
            closure_reuse: $ids[29],
            drop_words: $ids[30],
            const_bigint: $ids[31],
            const_rat: $ids[32],
            const_bytes: $ids[33],
            const_str: $ids[34],
            prim_unary: $ids[35],
            prim_binary: $ids[36],
            i64_div_euclid: $ids[37],
            i64_rem_pos: $ids[38],
            record_make: $ids[39],
            record_make_reuse: $ids[40],
            record_get: $ids[41],
            record_with: $ids[42],
            record_take: $ids[43],
            tuple_take: $ids[44],
            record_refill: $ids[45],
            tuple_refill: $ids[46],
            pvec_set_restitute: $ids[47],
            pvec_pop_restitute: $ids[48],
            translate_port_word: $ids[49],
            write_hole_slot: $ids[50],
            par_bool_run: $ids[51],
            par_bool_combine_full_scan: $ids[52],
            ctx_is_cancelled: $ids[53],
            par_fork_all: $ids[54],
            par_fork_spec_select: $ids[55],
            dag_schedule_run: $ids[56],
            cpu_features_mask: $ids[57],
            coll: declare_coll_rt_symbols($module)?,
            join: declare_join_rt_symbols($module)?,
            keypath: kp::declare_keypath_rt_symbols($module)?,
            str_ops: declare_str_rt_symbols($module)?,
            par_fold: declare_par_fold_rt_symbols($module)?,
            ports: $ports,
            pmu: declare_pmu_rt_symbols($module)?,
            reactive: declare_reactive_rt_symbols($module)?,
            dbsp: declare_dbsp_rt_symbols($module)?,
            memo: declare_memo_rt_symbols($module)?,
            rpc_split: declare_rpc_split_rt_symbols($module)?,
            resource: declare_resource_rt_symbols($module)?,
            gen_ops: declare_gen_rt_symbols($module)?,
            r7: declare_r7_rt_symbols($module)?,
            linalg: declare_linalg_rt_symbols($module)?,
            math_fast: declare_math_fast_rt_symbols($module)?,
            pair: ps::declare_pair_rt_symbols($module)?,
            slim_prim: crate::rt_symbols_slim::declare_slim_prim_rt_symbols($module)?,
            ump: crate::rt_ump_fast::declare_ump_rt_symbols($module)?,
            ump_arena: crate::rt_ump_arena::declare_ump_arena_rt_symbols($module)?,
        }
    };
}

/// Declares all runtime C-ABI symbols in `module`.
pub fn declare_rt_symbols<M: Module>(module: &mut M) -> Result<RtSymbols, CodegenError> {
    let mut ids = Vec::with_capacity(RT_DECL_SPECS.len());
    for &(name, params, rets) in RT_DECL_SPECS {
        let sig = make_sig(module, params, rets);
        ids.push(module.declare_function(name, Linkage::Import, &sig)?);
    }
    let ports = declare_port_rt_symbols(module)?;
    Ok(build_rt_symbols!(ids, ports, module))
}
