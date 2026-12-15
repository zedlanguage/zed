//! Host interfaces, static data layout and Wasm command entrypoints.
#![forbid(unsafe_code)]
use super::{
    WasmHost, WasmLowerError as Error,
    closure::{ClosureTable, emit_lambda},
    lower::{Result, emit_func},
};
use crate::AtomTable;
use std::fmt::Write as _;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_zir::{FuncId, ModuleRcPlan, NodeKind, ZirModule, ZirType};

const CORE: &str = include_str!("runtime.wat");
const WASI: &str = include_str!("wasi.wat");
const WASI_FS: &str = include_str!("wasi_fs.wat");
const ARGV: &str = include_str!("argv.wat");
const COLLECTIONS: &str = include_str!("collections.wat");

pub(super) fn emit(
    z: &ZirModule,
    plan: &ModuleRcPlan,
    names: &Interner,
    atoms: AtomTable,
    host: WasmHost,
    entry: FuncId,
) -> Result<String> {
    let (ret, cli) = entry_signature(z, entry)?;
    let ports = z
        .nodes
        .iter_enumerated()
        .any(|(_, n)| matches!(n.kind, NodeKind::PortCall { .. }));
    let fs_read = z.nodes.iter_enumerated().any(|(_, n)| {
        matches!(
            n.kind,
            NodeKind::PortCall {
                op: zed_zir::PortOp::Sync,
                ..
            }
        )
    });
    let closures = ClosureTable::collect(z)?;
    let mut m = String::from("(module\n");
    closures.emit_types(&mut m);
    imports(&mut m, host, cli, ports, fs_read);
    let mut funcs = String::new();
    let mut data = Vec::new();
    let kernels: FastHashMap<_, _> = z
        .intrinsics
        .iter()
        .filter_map(|t| super::simd::kernel(t.id).map(|k| (t.func, k)))
        .collect();
    if !kernels.is_empty() {
        funcs.push_str(include_str!("simd.wat"));
    }
    for (id, f) in z.funcs.iter_enumerated() {
        funcs.push_str(&emit_func(
            z,
            plan,
            id,
            f.body,
            atoms,
            &mut data,
            kernels.get(&id).copied(),
            &closures,
        )?);
    }
    for &entry in &closures.lambdas {
        funcs.push_str(&emit_lambda(z, plan, entry, atoms, &mut data, &closures)?);
    }
    let start = memory(&mut m, &data, atoms)?;
    closures.emit_table(&mut m);
    emit_helpers(&mut m, &funcs, host, cli, ports, fs_read);
    m.push_str(&funcs);
    if cli {
        main_args(&mut m, names, host);
    }
    let _ = writeln!(
        m,
        "(func $entry (result i64) i64.const {start} global.set $heap {} call $zir{})",
        if cli { "call $main_args" } else { "" },
        entry.0
    );
    let ty = &z.edge_facts[ret.0 as usize].ty;
    export(&mut m, ty)?;
    if host == WasmHost::Wasi {
        command(&mut m, cli, ty)?;
    }
    m.push(')');
    Ok(m)
}

fn emit_helpers(
    m: &mut String,
    funcs: &str,
    host: WasmHost,
    cli: bool,
    ports: bool,
    fs_read: bool,
) {
    m.push_str(CORE);
    if funcs.contains("call $eq_f32vec") {
        m.push_str(include_str!("f32.wat"));
    }
    if [
        "call $str_",
        "call $cast_to_str",
        "call $map_",
        "call $set_",
        "call $array_pop",
        "call $range_",
    ]
    .iter()
    .any(|k| funcs.contains(k))
    {
        m.push_str(COLLECTIONS);
    }
    if host == WasmHost::Wasi {
        m.push_str(WASI);
        if fs_read {
            m.push_str(WASI_FS);
        }
        if cli {
            m.push_str(ARGV);
        }
    }
    if ports || host == WasmHost::Wasi {
        m.push_str("(func $write_str (param $fd i32) (param $v i64) local.get $v call $tag i32.const 5 i32.ne if unreachable end local.get $fd local.get $v call $data local.get $v call $len call $write)\n");
    }
}

fn entry_signature(z: &ZirModule, entry: FuncId) -> Result<(zed_zir::ValueId, bool)> {
    let body = &z.regions.as_slice()[z.funcs.as_slice()[entry.0 as usize].body.0 as usize];
    let [ret] = body.results.as_slice() else {
        return Err(Error::Invalid("expected one entry result"));
    };
    let cli = match body.params.as_slice() {
        [] => false,
        [p] if matches!(
            &z.edge_facts[p.0 as usize].ty,
            ZirType::Record(_) | ZirType::Unknown
        ) =>
        {
            true
        }
        _ => return Err(Error::Invalid("entry must be main() or main(m: MainArgs)")),
    };
    Ok((*ret, cli))
}

fn memory(m: &mut String, data: &[u8], atoms: AtomTable) -> Result<usize> {
    let start = (64 + data.len()).next_multiple_of(16);
    let pages = start.div_ceil(65536);
    if pages > 65535 {
        return Err(Error::Invalid("static data exceeds memory32"));
    }
    let _ = writeln!(
        m,
        "(memory (export \"memory\") {pages})\n(global $heap (mut i64) (i64.const {start}))"
    );
    for (sym, id) in [
        ("bounds", atoms.out_of_bounds),
        ("zero", atoms.div_by_zero),
        ("type_error", atoms.type_mismatch),
        ("invalid", atoms.invalid),
        ("not_finite", atoms.not_finite),
        ("not_found", atoms.not_found),
        ("io_error", atoms.io_error),
        ("empty", atoms.empty),
        ("bad_encoding", atoms.bad_encoding),
    ] {
        let _ = writeln!(
            m,
            "(global ${sym} i64 (i64.const {}))",
            (u64::from(id) << 4) | 3
        );
    }
    if !data.is_empty() {
        m.push_str("(data (i32.const 64) \"");
        for b in data {
            let _ = write!(m, "\\{b:02x}");
        }
        m.push_str("\")\n");
    }
    Ok(start)
}

fn imports(m: &mut String, host: WasmHost, cli: bool, ports: bool, fs_read: bool) {
    if host == WasmHost::Wasi {
        m.push_str("(import \"wasi_snapshot_preview1\" \"fd_write\" (func $fd_write (param i32 i32 i32 i32) (result i32)))\n");
        m.push_str("(import \"wasi_snapshot_preview1\" \"proc_exit\" (func $exit (param i32)))\n");
        if fs_read {
            m.push_str("(import \"wasi_snapshot_preview1\" \"path_open\" (func $path_open (param i32 i32 i32 i32 i32 i64 i64 i32 i32) (result i32)))\n");
            m.push_str("(import \"wasi_snapshot_preview1\" \"fd_read\" (func $fd_read (param i32 i32 i32 i32) (result i32)))\n");
            m.push_str("(import \"wasi_snapshot_preview1\" \"fd_close\" (func $fd_close (param i32) (result i32)))\n");
        }
        if cli {
            for n in ["args_get", "args_sizes_get"] {
                let _ = writeln!(
                    m,
                    "(import \"wasi_snapshot_preview1\" \"{n}\" (func ${n} (param i32 i32) (result i32)))"
                );
            }
        }
    } else if ports {
        m.push_str("(import \"zed\" \"write\" (func $write (param i32 i32 i32)))\n");
    }
}

fn main_args(m: &mut String, names: &Interner, host: WasmHost) {
    let fields = ["args", "env", "stderr", "stdin", "stdout"]
        .into_iter()
        .filter_map(|s| names.get(s).map(|id| (s, id)))
        .collect::<Vec<_>>();
    let _ = writeln!(
        m,
        "(func $main_args (result i64) (local $r i64) i32.const {} i32.const 8 i64.const 9 call $seq local.set $r",
        fields.len() * 2
    );
    for (i, (name, sym)) in fields.into_iter().enumerate() {
        let _ = writeln!(
            m,
            "local.get $r i32.const {} call $slot i64.const {} i64.store",
            2 * i,
            (u64::from(sym.0) << 4) | 3
        );
        let value = match name {
            "args" if host == WasmHost::Wasi => "call $argv",
            "env" => "i32.const 0 i32.const 8 i64.const 13 call $seq",
            _ => "i32.const 0 i32.const 8 i64.const 7 call $seq",
        };
        let _ = writeln!(
            m,
            "local.get $r i32.const {} call $slot {value} i64.store",
            2 * i + 1
        );
    }
    m.push_str("local.get $r)\n");
}

fn export(m: &mut String, ty: &ZirType) -> Result {
    let (wasm, unpack) = match ty {
        ZirType::Int => ("i64", "call $integer"),
        ZirType::Bool => ("i32", "call $truth"),
        ZirType::F32 => ("f32", "call $as32"),
        ZirType::F64 => ("f64", "call $as64"),
        ZirType::Unit => ("", "drop"),
        ZirType::Str | ZirType::Bytes => (
            "i64",
            "local.tee $v call $len i64.extend_i32_u i64.const 32 i64.shl local.get $v call $data i64.extend_i32_u i64.or",
        ),
        ZirType::Unknown => ("i64", "call $integer"),
        ZirType::Atom(_) => ("i32", "call $atom_tag i64.const 4 i64.shr_u i32.wrap_i64"),
        ZirType::Union(_) | ZirType::Array(_) | ZirType::Tuple(_) | ZirType::Record(_) => {
            ("i64", "")
        }
        _ => return Err(Error::Invalid("entry result ABI unavailable")),
    };
    let _ = writeln!(
        m,
        "(func (export \"main\") (result {wasm}) (local $v i64) call $entry {unpack})"
    );
    Ok(())
}

fn command(m: &mut String, cli: bool, ty: &ZirType) -> Result {
    m.push_str("(func (export \"_start\") (local $v i64) call $entry local.set $v\n");
    if cli {
        m.push_str("local.get $v call $is_atom if i32.const 1 call $exit return end\nlocal.get $v i64.const 4 i64.eq if return end\nlocal.get $v call $integer i32.wrap_i64 call $exit");
    } else {
        match ty {
            ZirType::Int|ZirType::Unknown => m.push_str("local.get $v call $integer call $print_int"),
            ZirType::Unit=>m.push_str("i32.const 16 i32.const 0xa2928 i32.store i32.const 1 i32.const 16 i32.const 3 call $write"),
            ZirType::Bool=>m.push_str("i32.const 16 i64.const 0x0a65757274 i64.store i32.const 24 i64.const 0x0a65736c6166 i64.store i32.const 1 i32.const 16 i32.const 24 local.get $v call $truth select i32.const 5 i32.const 6 local.get $v call $truth select call $write"),
            ZirType::Str=>m.push_str("i32.const 1 local.get $v call $write_str i32.const 16 i32.const 10 i32.store8 i32.const 1 i32.const 16 i32.const 1 call $write"),
            _=>return Err(Error::Invalid("WASI result rendering unavailable")),
        }
    }
    m.push_str(")\n");
    Ok(())
}
