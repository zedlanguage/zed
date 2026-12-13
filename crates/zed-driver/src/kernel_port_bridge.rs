//! Safe `zed-kernel` [`PortHost`] bridge backed by [`zed_rt::RtPortHost`],
//! [`zed_rt::rt_state_ext::RtStoreTable`], [`zed_rt::rt_state_ext::RtPolicyTable`],
//! and [`zed_rt::LimitTracker`] for 4-way differential parity (`R5-01a`).

#![forbid(unsafe_code)]

#[path = "kernel_port_bridge_ext.rs"]
mod ext;

use zed_codegen::AtomTable;
use zed_intern::{Interner, SymId};
use zed_kernel::{
    BufferedPush, BuiltinAtoms, Commutes, KernelError, MemoryPorts, PortHost, PortTxMark, Value,
};
use zed_num::Int;
use zed_rt::port_policy::PolicyError;
use zed_rt::rt_state_ext::{RtPolicyTable, RtStoreTable};
use zed_rt::{
    LimitTracker, MainLimits, PortCaps, PortError, RtPortHost, StdPortHost, builtin_atom,
};
use zed_zir::port_ops::{
    OP_CLOCK_MONOTONIC_NS, OP_CLOCK_NOW, OP_CLOCK_WALL_NS, OP_FS_EXISTS, OP_FS_LIST, OP_FS_READ,
    OP_FS_READ_BYTES, OP_FS_WRITE, OP_FS_WRITE_BYTES, OP_LOG_WRITE, OP_PROC_RUN,
    OP_STDIN_READ_BYTES, OP_STDIN_READ_LINE,
};

const MAX_BOUNDED_IO_BYTES: usize = 64 * 1024 * 1024;

/// Bridges `zed-kernel` [`PortHost::sync`] and stdio pushes onto `zed-rt`
/// capability ports, transactional stores, resilience policies, and `MainLimits`.
pub(crate) struct KernelRtPortBridge {
    mem: MemoryPorts,
    host: Box<dyn RtPortHost>,
    stores: RtStoreTable,
    policies: RtPolicyTable,
    limits: LimitTracker,
    atoms: AtomTable,
}

impl KernelRtPortBridge {
    /// Creates a kernel port bridge backed by `StdPortHost::new(caps)` and `limits`.
    #[must_use]
    pub(crate) fn new(
        caps: PortCaps,
        limits: MainLimits,
        atoms: AtomTable,
        interner: &mut Interner,
    ) -> Self {
        Self::with_host(Box::new(StdPortHost::new(caps)), limits, atoms, interner)
    }

    /// Creates a kernel port bridge backed by a custom [`RtPortHost`].
    #[must_use]
    pub(crate) fn with_host(
        host: Box<dyn RtPortHost>,
        limits: MainLimits,
        atoms: AtomTable,
        interner: &mut Interner,
    ) -> Self {
        let mut mem = MemoryPorts::new();
        zed_check::elab::KernelOracle::register_stdio_outputs(&mut mem, interner);
        let mut tracker = LimitTracker::new(limits);
        tracker.set_start_ns(host.monotonic_ns_unchecked());
        Self {
            mem,
            host,
            stores: RtStoreTable::default(),
            policies: RtPolicyTable::default(),
            limits: tracker,
            atoms,
        }
    }

    /// Returns all bytes pushed to `port_sym` (`stdout` or `stderr`) during kernel eval.
    #[must_use]
    pub(crate) fn collect_output_bytes(&self, port_sym: SymId) -> Vec<u8> {
        let mut out = Vec::new();
        for entry in self.mem.output_entries(port_sym) {
            if let Value::Str(ref s) = entry.value {
                out.extend_from_slice(s.as_bytes());
            }
        }
        out
    }

    fn atom(&self, id: u32) -> Value {
        Value::Atom {
            name: SymId(id),
            payload: Vec::new(),
        }
    }

    fn translate_builtin(&self, raw: u32) -> Value {
        let at = &self.atoms;
        let id = match raw {
            builtin_atom::DIV_BY_ZERO => at.div_by_zero,
            builtin_atom::INT_OVERFLOW => at.int_overflow,
            builtin_atom::OUT_OF_BOUNDS => at.out_of_bounds,
            builtin_atom::NOT_FOUND => at.not_found,
            builtin_atom::STACK_OVERFLOW => at.stack_overflow,
            builtin_atom::TYPE_MISMATCH => at.type_mismatch,
            builtin_atom::ALLOC_FAILED => at.alloc_failed,
            builtin_atom::INVALID_UTF8 => at.invalid_utf8,
            builtin_atom::ARITY_MISMATCH => at.arity_mismatch,
            builtin_atom::TIMEOUT => at.timeout,
            builtin_atom::PERMISSION_DENIED => at.permission_denied,
            builtin_atom::IO_ERROR | builtin_atom::IO_NOT_A_FILE..=builtin_atom::IO_OTHER => {
                at.io_error
            }
            builtin_atom::REPLAY_MISMATCH => at.replay_mismatch,
            builtin_atom::INVALID_LIMIT => at.invalid_limit,
            builtin_atom::OK => at.ok,
            builtin_atom::FULL => at.full,
            builtin_atom::BREAKER_OPEN => at.breaker_open,
            builtin_atom::CONTRACT_MISMATCH => at.contract_mismatch,
            builtin_atom::COLLISION => at.collision,
            builtin_atom::NOT_FINITE => at.not_finite,
            builtin_atom::EMPTY => at.empty,
            builtin_atom::RATE_LIMITED => at.rate_limited,
            other => other,
        };
        self.atom(id)
    }

    fn map_port_err(&self, err: &PortError) -> Value {
        let raw = err.to_atom().as_atom().unwrap_or(builtin_atom::IO_ERROR);
        self.translate_builtin(raw)
    }

    fn map_policy_err(&self, err: &PolicyError) -> Value {
        let raw = match err {
            PolicyError::RateLimited { .. } => builtin_atom::RATE_LIMITED,
            other => other
                .to_atom_word()
                .as_atom()
                .unwrap_or(builtin_atom::IO_ERROR),
        };
        self.translate_builtin(raw)
    }

    fn check_limits(&mut self) -> Result<(), Value> {
        let now_ns = self.host.monotonic_ns_unchecked();
        if let Err(word) = self.limits.tick(1, Some(now_ns), 0, 0) {
            return Err(self.translate_builtin(word.as_atom().unwrap_or(builtin_atom::TIMEOUT)));
        }
        Ok(())
    }

    fn admit(&mut self, check: impl FnOnce(&PortCaps) -> bool) -> Result<(), Value> {
        if check(self.host.caps()) {
            return self.check_limits();
        }
        Err(self.atom(self.atoms.permission_denied))
    }

    fn arg_str<'a>(&self, args: &'a [Value], idx: usize) -> Result<&'a str, Value> {
        match args.get(idx) {
            Some(Value::Str(s)) => Ok(s.as_str()),
            _ => Err(self.atom(self.atoms.type_mismatch)),
        }
    }

    fn arg_bytes<'a>(&self, args: &'a [Value], idx: usize) -> Result<&'a [u8], Value> {
        match args.get(idx) {
            Some(Value::Bytes(b)) => Ok(b.as_slice()),
            _ => Err(self.atom(self.atoms.type_mismatch)),
        }
    }

    fn arg_i64(&self, args: &[Value], idx: usize) -> Result<i64, Value> {
        match args.get(idx) {
            Some(Value::Int(n)) => n.to_i64().ok_or_else(|| self.atom(self.atoms.int_overflow)),
            _ => Err(self.atom(self.atoms.type_mismatch)),
        }
    }

    fn arg_u64(&self, args: &[Value], idx: usize) -> Result<u64, Value> {
        let n = self.arg_i64(args, idx)?;
        u64::try_from(n).map_err(|_| self.atom(self.atoms.invalid_limit))
    }

    fn arg_bool(&self, args: &[Value], idx: usize) -> Result<bool, Value> {
        match args.get(idx) {
            Some(Value::Bool(b)) => Ok(*b),
            _ => Err(self.atom(self.atoms.type_mismatch)),
        }
    }

    fn arg_max_bytes(&self, args: &[Value], idx: usize) -> Result<usize, Value> {
        let n = self.arg_u64(args, idx)?;
        let req = usize::try_from(n).map_err(|_| self.atom(self.atoms.invalid_limit))?;
        if req > MAX_BOUNDED_IO_BYTES {
            return Err(self.atom(self.atoms.invalid_limit));
        }
        Ok(req)
    }

    fn arg_str_list(&self, args: &[Value], idx: usize) -> Result<Vec<String>, Value> {
        let Some(Value::Tuple(items)) = args.get(idx) else {
            return Err(self.atom(self.atoms.type_mismatch));
        };
        let mut out = Vec::with_capacity(items.len());
        for item in items {
            let Value::Str(s) = item else {
                return Err(self.atom(self.atoms.type_mismatch));
            };
            out.push(s.clone());
        }
        Ok(out)
    }

    fn u64_val(&self, v: u64) -> Value {
        i64::try_from(v).map_or_else(
            |_| self.atom(self.atoms.int_overflow),
            |n| Value::Int(Int::from(n)),
        )
    }

    fn bytes_to_str_val(&self, bytes: Vec<u8>) -> Value {
        String::from_utf8(bytes).map_or_else(|_| self.atom(self.atoms.invalid_utf8), Value::Str)
    }

    fn dispatch_fs_clock_sync(&mut self, op: u32, args: &[Value]) -> Option<Value> {
        let val = match op {
            OP_FS_READ => self.eval_res(|s| {
                s.admit(|c| !c.read_paths.is_empty())?;
                let p = s.arg_str(args, 0)?;
                let b = s.host.file_read(p).map_err(|e| s.map_port_err(&e))?;
                Ok(s.bytes_to_str_val(b))
            }),
            OP_FS_WRITE => self.eval_res(|s| {
                s.admit(|c| !c.write_paths.is_empty())?;
                let (p, body) = (s.arg_str(args, 0)?, s.arg_str(args, 1)?);
                s.host
                    .file_write(p, body.as_bytes())
                    .map_err(|e| s.map_port_err(&e))?;
                Ok(Value::Unit)
            }),
            OP_FS_READ_BYTES => self.eval_res(|s| {
                s.admit(|c| !c.read_paths.is_empty())?;
                let p = s.arg_str(args, 0)?;
                let b = s.host.file_read(p).map_err(|e| s.map_port_err(&e))?;
                Ok(Value::Bytes(b))
            }),
            OP_FS_WRITE_BYTES => self.eval_res(|s| {
                s.admit(|c| !c.write_paths.is_empty())?;
                let (p, body) = (s.arg_str(args, 0)?, s.arg_bytes(args, 1)?);
                s.host.file_write(p, body).map_err(|e| s.map_port_err(&e))?;
                Ok(Value::Unit)
            }),
            OP_FS_EXISTS => self.eval_res(|s| {
                s.admit(|c| !c.read_paths.is_empty())?;
                let p = s.arg_str(args, 0)?;
                let ok = s.host.file_exists(p).map_err(|e| s.map_port_err(&e))?;
                Ok(Value::Bool(ok))
            }),
            OP_FS_LIST => self.eval_res(|s| {
                s.admit(|c| !c.read_paths.is_empty())?;
                let p = s.arg_str(args, 0)?;
                let xs = s.host.file_list(p).map_err(|e| s.map_port_err(&e))?;
                Ok(Value::Tuple(xs.into_iter().map(Value::Str).collect()))
            }),
            OP_CLOCK_NOW => self.eval_res(|s| {
                s.admit(|c| c.clock)?;
                let r = s.host.clock_now().map_err(|e| s.map_port_err(&e))?;
                let (Ok(w), Ok(m)) = (i64::try_from(r.wall_ns), i64::try_from(r.monotonic_ns))
                else {
                    return Ok(s.atom(s.atoms.int_overflow));
                };
                Ok(Value::Tuple(vec![
                    Value::Int(w.into()),
                    Value::Int(m.into()),
                ]))
            }),
            OP_CLOCK_WALL_NS => self.eval_res(|s| {
                s.admit(|c| c.clock)?;
                let r = s.host.clock_now().map_err(|e| s.map_port_err(&e))?;
                Ok(s.u64_val(r.wall_ns))
            }),
            OP_CLOCK_MONOTONIC_NS => self.eval_res(|s| {
                s.admit(|c| c.clock)?;
                let r = s.host.clock_now().map_err(|e| s.map_port_err(&e))?;
                Ok(s.u64_val(r.monotonic_ns))
            }),
            90..=95 => self.atom(self.atoms.pmu_unavailable),
            _ => return None,
        };
        Some(val)
    }

    fn dispatch_stdio_proc_sync(&mut self, op: u32, args: &[Value]) -> Option<Value> {
        let val = match op {
            OP_STDIN_READ_LINE => self.eval_res(|s| {
                s.admit(|c| c.stdin)?;
                let line = s.host.stdin_read_line().map_err(|e| s.map_port_err(&e))?;
                Ok(line.map_or(Value::Unit, Value::Str))
            }),
            OP_STDIN_READ_BYTES => self.eval_res(|s| {
                s.admit(|c| c.stdin)?;
                let lim = s.arg_max_bytes(args, 0)?;
                let b = s
                    .host
                    .stdin_read_bytes_bounded(lim)
                    .map_err(|e| s.map_port_err(&e))?;
                Ok(Value::Bytes(b))
            }),
            OP_LOG_WRITE => self.eval_res(|s| {
                s.admit(|c| c.log)?;
                let msg = s.arg_str(args, 0)?;
                s.host.log_write(msg).map_err(|e| s.map_port_err(&e))?;
                Ok(s.atom(s.atoms.ok))
            }),
            OP_PROC_RUN => self.eval_res(|s| {
                s.admit(|c| !c.proc_spawn.is_empty())?;
                let exe = s.arg_str(args, 0)?;
                let argv = s.arg_str_list(args, 1)?;
                let (code, out_b, err_b) = s
                    .host
                    .proc_run(exe, &argv, None)
                    .map_err(|e| s.map_port_err(&e))?;
                let out_v = s.bytes_to_str_val(out_b);
                if matches!(out_v, Value::Atom { .. }) {
                    return Ok(out_v);
                }
                let err_v = s.bytes_to_str_val(err_b);
                if matches!(err_v, Value::Atom { .. }) {
                    return Ok(err_v);
                }
                Ok(Value::Tuple(vec![
                    Value::Int(i64::from(code).into()),
                    out_v,
                    err_v,
                ]))
            }),
            _ => return None,
        };
        Some(val)
    }

    fn eval_res(&mut self, f: impl FnOnce(&mut Self) -> Result<Value, Value>) -> Value {
        match f(self) {
            Ok(v) | Err(v) => v,
        }
    }
}

impl PortHost for KernelRtPortBridge {
    fn commutes(&self, port: SymId) -> Option<Commutes> {
        self.mem.commutes(port)
    }
    fn is_log(&self, port: SymId) -> bool {
        self.mem.is_log(port)
    }
    fn read(&mut self, port: SymId, keypath: &[Value]) -> Result<Value, KernelError> {
        self.mem.read(port, keypath)
    }
    fn lookup(
        &mut self,
        port: SymId,
        key: &Value,
        keypath: &[Value],
        atoms: BuiltinAtoms,
    ) -> Result<Value, KernelError> {
        self.mem.lookup(port, key, keypath, atoms)
    }
    fn push(
        &mut self,
        port: SymId,
        key: Option<Value>,
        value: Value,
        keypath: &[Value],
        atoms: BuiltinAtoms,
    ) -> Result<Value, KernelError> {
        if port.0 == self.atoms.log_port
            && self.host.caps().log
            && let Value::Str(ref s) = value
        {
            let _ = self.host.log_write(s);
        }
        self.mem.push(port, key, value, keypath, atoms)
    }
    fn begin_tx(&mut self) -> PortTxMark {
        self.mem.begin_tx()
    }
    fn rollback_tx(&mut self, mark: PortTxMark) {
        self.mem.rollback_tx(mark);
    }
    fn take_tx(&mut self, mark: PortTxMark) -> Vec<BufferedPush> {
        self.mem.take_tx(mark)
    }
    fn apply_committed(
        &mut self,
        pushes: Vec<BufferedPush>,
        atoms: BuiltinAtoms,
    ) -> Result<(), KernelError> {
        self.mem.apply_committed(pushes, atoms)
    }
    fn sync(
        &mut self,
        port: SymId,
        op: u32,
        args: &[Value],
        _keypath: &[Value],
        _atoms: BuiltinAtoms,
    ) -> Result<Value, KernelError> {
        if op == 0 {
            return Ok(Value::Unit);
        }
        if let Some(v) = self
            .dispatch_fs_clock_sync(op, args)
            .or_else(|| self.dispatch_stdio_proc_sync(op, args))
            .or_else(|| self.dispatch_net_sync(op, args))
            .or_else(|| self.dispatch_store_sync(op, args))
            .or_else(|| self.dispatch_policy_sync(op, args))
        {
            return Ok(v);
        }
        Err(KernelError::UnknownPort(port))
    }
}

#[cfg(test)]
#[path = "kernel_port_bridge_tests.rs"]
mod tests;
