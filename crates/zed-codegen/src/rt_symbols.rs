//! Runtime C-ABI symbol registration and Cranelift module declarations for
//! `zed_rt_*` and `zed_jit_*` entrypoints.

use cranelift_codegen::ir::{Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::abi;

use crate::CodegenError;
use crate::abi_map::make_sig;
use crate::coll_ops::{CollRtSymbols, declare_coll_rt_symbols, register_coll_rt_symbols};
use crate::{rt_arith, rt_atoms, rt_restitute, rt_shims};

/// Declared Cranelift `FuncId` handles for `zed_rt_*` and `zed_jit_*` runtime calls.
#[derive(Clone, Copy, Debug)]
pub struct RtSymbols {
    /// `zed_rt_inc_rc(ctx, w)`
    pub inc_rc: ClifFuncId,
    /// `zed_rt_dec_rc(ctx, w)`
    pub dec_rc: ClifFuncId,
    /// `zed_rt_stack_enter(ctx) -> Word`
    pub stack_enter: ClifFuncId,
    /// `zed_rt_stack_leave(ctx)`
    pub stack_leave: ClifFuncId,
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
    /// `zed_jit_tuple_new_owned(ctx, ptr, len) -> Word`
    pub tuple_new: ClifFuncId,
    /// `zed_jit_tuple_reuse_owned(ctx, old, ptr, len) -> Word`
    pub tuple_reuse: ClifFuncId,
    /// `zed_jit_tuple_get_owned(ctx, atoms, w, idx) -> Word`
    pub tuple_get: ClifFuncId,
    /// `zed_jit_array_new_owned(ctx, ptr, len) -> Word`
    pub array_new: ClifFuncId,
    /// `zed_jit_array_reuse_owned(ctx, old, ptr, len) -> Word`
    pub array_reuse: ClifFuncId,
    /// `zed_jit_array_get_owned(ctx, atoms, w, idx) -> Word`
    pub array_get: ClifFuncId,
    /// `zed_jit_array_get_unchecked_owned(ctx, arr, idx_i64) -> Word`
    pub array_get_unchecked: ClifFuncId,
    /// `zed_jit_array_slice_owned(ctx, atoms, arr, start, end) -> Word`
    pub array_slice: ClifFuncId,
    /// `zed_jit_len(ctx, atoms, w) -> Word`
    pub len: ClifFuncId,
    /// `zed_jit_atom_wrap_owned(ctx, tag, ptr, len) -> Word`
    pub atom_wrap: ClifFuncId,
    /// `zed_jit_atom_wrap_reuse_owned(ctx, old, tag, ptr, len) -> Word`
    pub atom_wrap_reuse: ClifFuncId,
    /// `zed_jit_atom_tag(ctx, atoms, w) -> Word`
    pub atom_tag: ClifFuncId,
    /// `zed_jit_atom_payload_owned(ctx, atoms, w) -> Word`
    pub atom_payload: ClifFuncId,
    /// `zed_jit_atom_is(ctx, w, tag) -> i8`
    pub atom_is: ClifFuncId,
    /// `zed_jit_user_atom_id(ctx, w) -> i64`
    pub user_atom_id: ClifFuncId,
    /// `zed_jit_closure_new_owned(ctx, fn_ptr, arity, ptr, len) -> Word`
    pub closure_new: ClifFuncId,
    /// `zed_jit_closure_reuse_owned(ctx, old, fn_ptr, arity, ptr, len) -> Word`
    pub closure_reuse: ClifFuncId,
    /// `zed_jit_drop_words(ctx, ptr, len)`
    pub drop_words: ClifFuncId,
    /// `zed_jit_const_bigint(ctx, sign, ptr, len) -> Word`
    pub const_bigint: ClifFuncId,
    /// `zed_jit_const_rat(ctx, ptr, len) -> Word`
    pub const_rat: ClifFuncId,
    /// `zed_jit_const_bytes(ctx, ptr, len) -> Word`
    pub const_bytes: ClifFuncId,
    /// `zed_jit_prim_unary(ctx, op, atoms, a) -> Word`
    pub prim_unary: ClifFuncId,
    /// `zed_jit_prim_binary(ctx, op, atoms, a, b) -> Word`
    pub prim_binary: ClifFuncId,
    /// `zed_jit_i64_div_euclid(a, b) -> i64`
    pub i64_div_euclid: ClifFuncId,
    /// `zed_jit_i64_rem_pos(a, b) -> i64`
    pub i64_rem_pos: ClifFuncId,
    /// `zed_jit_record_make_owned(ctx, ptr, len) -> Word`
    pub record_make: ClifFuncId,
    /// `zed_jit_record_make_reuse_owned(ctx, old, ptr, len) -> Word`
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
    /// `R3-01` persistent collection, `Bytes`, and `Range` runtime symbols.
    pub coll: CollRtSymbols,
}

const I64: Type = types::I64;
const I32: Type = types::I32;
const I16: Type = types::I16;
const I8: Type = types::I8;
const WORD: &[Type] = &[I64, I64];

const RT_DECL_SPECS: &[(&str, &[Type], &[Type])] = &[
    ("zed_rt_inc_rc", &[I64, I64, I64], &[]),
    ("zed_rt_dec_rc", &[I64, I64, I64], &[]),
    ("zed_rt_stack_enter", &[I64], WORD),
    ("zed_rt_stack_leave", &[I64], &[]),
    ("zed_rt_str_new", &[I64, I64, I64], WORD),
    ("zed_rt_str_concat", &[I64, I64, I64, I64, I64], WORD),
    ("zed_rt_closure_fn_ptr", &[I64, I64, I64], &[I64]),
    ("zed_rt_closure_capture", &[I64, I64, I64, I64], WORD),
    ("zed_rt_port_stdout_write", &[I64, I64, I64], WORD),
    ("zed_rt_port_stderr_write", &[I64, I64, I64], WORD),
    ("zed_rt_port_stdin_read_line", &[I64], WORD),
    ("zed_rt_port_clock_monotonic_ns", &[I64], WORD),
    ("zed_jit_tuple_new_owned", &[I64, I64, I64], WORD),
    (
        "zed_jit_tuple_reuse_owned",
        &[I64, I64, I64, I64, I64],
        WORD,
    ),
    ("zed_jit_tuple_get_owned", &[I64, I64, I64, I64, I64], WORD),
    ("zed_jit_array_new_owned", &[I64, I64, I64], WORD),
    (
        "zed_jit_array_reuse_owned",
        &[I64, I64, I64, I64, I64],
        WORD,
    ),
    (
        "zed_jit_array_get_owned",
        &[I64, I64, I64, I64, I64, I64],
        WORD,
    ),
    (
        "zed_jit_array_get_unchecked_owned",
        &[I64, I64, I64, I64],
        WORD,
    ),
    (
        "zed_jit_array_slice_owned",
        &[I64, I64, I64, I64, I64, I64, I64, I64],
        WORD,
    ),
    ("zed_jit_len", &[I64, I64, I64, I64], WORD),
    ("zed_jit_atom_wrap_owned", &[I64, I32, I64, I64], WORD),
    (
        "zed_jit_atom_wrap_reuse_owned",
        &[I64, I64, I64, I32, I64, I64],
        WORD,
    ),
    ("zed_jit_atom_tag", &[I64, I64, I64, I64], WORD),
    ("zed_jit_atom_payload_owned", &[I64, I64, I64, I64], WORD),
    ("zed_jit_atom_is", &[I64, I64, I64, I32], &[I8]),
    ("zed_jit_user_atom_id", &[I64, I64, I64], &[I64]),
    (
        "zed_jit_closure_new_owned",
        &[I64, I64, I16, I64, I64],
        WORD,
    ),
    (
        "zed_jit_closure_reuse_owned",
        &[I64, I64, I64, I64, I16, I64, I64],
        WORD,
    ),
    ("zed_jit_drop_words", &[I64, I64, I64], &[]),
    ("zed_jit_const_bigint", &[I64, I8, I64, I64], WORD),
    ("zed_jit_const_rat", &[I64, I64, I64], WORD),
    ("zed_jit_const_bytes", &[I64, I64, I64], WORD),
    ("zed_jit_prim_unary", &[I64, I32, I64, I64, I64], WORD),
    (
        "zed_jit_prim_binary",
        &[I64, I32, I64, I64, I64, I64, I64],
        WORD,
    ),
    ("zed_jit_i64_div_euclid", &[I64, I64], &[I64]),
    ("zed_jit_i64_rem_pos", &[I64, I64], &[I64]),
    ("zed_jit_record_make_owned", &[I64, I64, I64], WORD),
    (
        "zed_jit_record_make_reuse_owned",
        &[I64, I64, I64, I64, I64],
        WORD,
    ),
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
    (
        "zed_jit_tuple_refill_owned",
        &[I64, I64, I64, I64, I64, I64],
        &[],
    ),
    (
        "zed_jit_pvec_set_restitute",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64],
        WORD,
    ),
    (
        "zed_jit_pvec_pop_restitute",
        &[I64, I64, I64, I64, I64],
        WORD,
    ),
];

/// Registers every `zed_rt_*` and `zed_jit_*` symbol into `builder` for Cranelift JIT.
pub fn register_rt_symbols(builder: &mut JITBuilder) {
    register_core_rt_symbols(builder);
    register_jit_coll_symbols(builder);
    register_jit_restitute_symbols(builder);
    register_jit_atom_arith_symbols(builder);
    register_coll_rt_symbols(builder);
}

fn register_core_rt_symbols(builder: &mut JITBuilder) {
    let entries: &[(&str, *const u8)] = &[
        ("zed_rt_inc_rc", abi::zed_rt_inc_rc as *const u8),
        ("zed_rt_dec_rc", abi::zed_rt_dec_rc as *const u8),
        ("zed_rt_stack_enter", abi::zed_rt_stack_enter as *const u8),
        ("zed_rt_stack_leave", abi::zed_rt_stack_leave as *const u8),
        ("zed_rt_str_new", abi::zed_rt_str_new as *const u8),
        ("zed_rt_str_concat", abi::zed_rt_str_concat as *const u8),
        (
            "zed_rt_closure_fn_ptr",
            abi::zed_rt_closure_fn_ptr as *const u8,
        ),
        (
            "zed_rt_closure_capture",
            abi::zed_rt_closure_capture as *const u8,
        ),
        (
            "zed_rt_port_stdout_write",
            abi::zed_rt_port_stdout_write as *const u8,
        ),
        (
            "zed_rt_port_stderr_write",
            abi::zed_rt_port_stderr_write as *const u8,
        ),
        (
            "zed_rt_port_stdin_read_line",
            abi::zed_rt_port_stdin_read_line as *const u8,
        ),
        (
            "zed_rt_port_clock_monotonic_ns",
            abi::zed_rt_port_clock_monotonic_ns as *const u8,
        ),
    ];
    for &(name, ptr) in entries {
        builder.symbol(name, ptr);
    }
}

fn register_jit_coll_symbols(builder: &mut JITBuilder) {
    let entries: &[(&str, *const u8)] = &[
        (
            "zed_jit_tuple_new_owned",
            rt_shims::zed_jit_tuple_new_owned as *const u8,
        ),
        (
            "zed_jit_tuple_reuse_owned",
            rt_shims::zed_jit_tuple_reuse_owned as *const u8,
        ),
        (
            "zed_jit_tuple_get_owned",
            rt_shims::zed_jit_tuple_get_owned as *const u8,
        ),
        (
            "zed_jit_array_new_owned",
            rt_shims::zed_jit_array_new_owned as *const u8,
        ),
        (
            "zed_jit_array_reuse_owned",
            rt_shims::zed_jit_array_reuse_owned as *const u8,
        ),
        (
            "zed_jit_array_get_owned",
            rt_shims::zed_jit_array_get_owned as *const u8,
        ),
        (
            "zed_jit_array_get_unchecked_owned",
            rt_shims::zed_jit_array_get_unchecked_owned as *const u8,
        ),
        (
            "zed_jit_array_slice_owned",
            rt_shims::zed_jit_array_slice_owned as *const u8,
        ),
        ("zed_jit_len", rt_shims::zed_jit_len as *const u8),
        (
            "zed_jit_atom_wrap_owned",
            rt_atoms::zed_jit_atom_wrap_owned as *const u8,
        ),
        (
            "zed_jit_atom_wrap_reuse_owned",
            rt_atoms::zed_jit_atom_wrap_reuse_owned as *const u8,
        ),
        ("zed_jit_atom_tag", rt_atoms::zed_jit_atom_tag as *const u8),
        (
            "zed_jit_atom_payload_owned",
            rt_atoms::zed_jit_atom_payload_owned as *const u8,
        ),
        (
            "zed_jit_record_make_owned",
            rt_atoms::zed_jit_record_make_owned as *const u8,
        ),
        (
            "zed_jit_record_make_reuse_owned",
            rt_atoms::zed_jit_record_make_reuse_owned as *const u8,
        ),
        (
            "zed_jit_record_get_owned",
            rt_atoms::zed_jit_record_get_owned as *const u8,
        ),
        (
            "zed_jit_record_with_owned",
            rt_atoms::zed_jit_record_with_owned as *const u8,
        ),
    ];
    for &(name, ptr) in entries {
        builder.symbol(name, ptr);
    }
}

fn register_jit_restitute_symbols(builder: &mut JITBuilder) {
    let entries: &[(&str, *const u8)] = &[
        (
            "zed_jit_record_take_owned",
            rt_restitute::zed_jit_record_take_owned as *const u8,
        ),
        (
            "zed_jit_tuple_take_owned",
            rt_restitute::zed_jit_tuple_take_owned as *const u8,
        ),
        (
            "zed_jit_record_refill_owned",
            rt_restitute::zed_jit_record_refill_owned as *const u8,
        ),
        (
            "zed_jit_tuple_refill_owned",
            rt_restitute::zed_jit_tuple_refill_owned as *const u8,
        ),
        (
            "zed_jit_pvec_set_restitute",
            rt_restitute::zed_jit_pvec_set_restitute as *const u8,
        ),
        (
            "zed_jit_pvec_pop_restitute",
            rt_restitute::zed_jit_pvec_pop_restitute as *const u8,
        ),
    ];
    for &(name, ptr) in entries {
        builder.symbol(name, ptr);
    }
}

fn register_jit_atom_arith_symbols(builder: &mut JITBuilder) {
    let entries: &[(&str, *const u8)] = &[
        ("zed_jit_atom_is", rt_atoms::zed_jit_atom_is as *const u8),
        (
            "zed_jit_user_atom_id",
            rt_atoms::zed_jit_user_atom_id as *const u8,
        ),
        (
            "zed_jit_closure_new_owned",
            rt_atoms::zed_jit_closure_new_owned as *const u8,
        ),
        (
            "zed_jit_closure_reuse_owned",
            rt_atoms::zed_jit_closure_reuse_owned as *const u8,
        ),
        (
            "zed_jit_drop_words",
            rt_atoms::zed_jit_drop_words as *const u8,
        ),
        (
            "zed_jit_const_bytes",
            rt_atoms::zed_jit_const_bytes as *const u8,
        ),
        (
            "zed_jit_const_bigint",
            rt_arith::zed_jit_const_bigint as *const u8,
        ),
        (
            "zed_jit_const_rat",
            rt_arith::zed_jit_const_rat as *const u8,
        ),
        (
            "zed_jit_prim_unary",
            rt_arith::zed_jit_prim_unary as *const u8,
        ),
        (
            "zed_jit_prim_binary",
            rt_arith::zed_jit_prim_binary as *const u8,
        ),
        (
            "zed_jit_i64_div_euclid",
            rt_arith::zed_jit_i64_div_euclid as *const u8,
        ),
        (
            "zed_jit_i64_rem_pos",
            rt_arith::zed_jit_i64_rem_pos as *const u8,
        ),
    ];
    for &(name, ptr) in entries {
        builder.symbol(name, ptr);
    }
}

/// Declares all runtime C-ABI symbols in `module`.
pub fn declare_rt_symbols<M: Module>(module: &mut M) -> Result<RtSymbols, CodegenError> {
    let mut ids = Vec::with_capacity(RT_DECL_SPECS.len());
    for &(name, params, rets) in RT_DECL_SPECS {
        let sig = make_sig(module, params, rets);
        ids.push(module.declare_function(name, Linkage::Import, &sig)?);
    }
    Ok(RtSymbols {
        inc_rc: ids[0],
        dec_rc: ids[1],
        stack_enter: ids[2],
        stack_leave: ids[3],
        str_new: ids[4],
        str_concat: ids[5],
        closure_fn_ptr: ids[6],
        closure_capture: ids[7],
        port_stdout: ids[8],
        port_stderr: ids[9],
        port_stdin: ids[10],
        port_clock: ids[11],
        tuple_new: ids[12],
        tuple_reuse: ids[13],
        tuple_get: ids[14],
        array_new: ids[15],
        array_reuse: ids[16],
        array_get: ids[17],
        array_get_unchecked: ids[18],
        array_slice: ids[19],
        len: ids[20],
        atom_wrap: ids[21],
        atom_wrap_reuse: ids[22],
        atom_tag: ids[23],
        atom_payload: ids[24],
        atom_is: ids[25],
        user_atom_id: ids[26],
        closure_new: ids[27],
        closure_reuse: ids[28],
        drop_words: ids[29],
        const_bigint: ids[30],
        const_rat: ids[31],
        const_bytes: ids[32],
        prim_unary: ids[33],
        prim_binary: ids[34],
        i64_div_euclid: ids[35],
        i64_rem_pos: ids[36],
        record_make: ids[37],
        record_make_reuse: ids[38],
        record_get: ids[39],
        record_with: ids[40],
        record_take: ids[41],
        tuple_take: ids[42],
        record_refill: ids[43],
        tuple_refill: ids[44],
        pvec_set_restitute: ids[45],
        pvec_pop_restitute: ids[46],
        coll: declare_coll_rt_symbols(module)?,
    })
}
