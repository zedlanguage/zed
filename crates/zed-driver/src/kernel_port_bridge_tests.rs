//! Unit tests for `kernel_port_bridge` covering `KernelRtPortBridge::new`/`with_host`,
//! `translate_builtin` (all 23 atoms + custom), `PortHost` trait forwarding, FS/clock/stdio/proc
//! sync opcodes, arg validation errors, capability denials, limit exhaustion, UTF-8/overflow
//! edge cases, and host `PortError` mapping.

#![forbid(unsafe_code)]

use zed_codegen::AtomTable;
use zed_intern::{Interner, SymId};
use zed_kernel::{BuiltinAtoms, PortHost, Value};
use zed_num::Int;
use zed_rt::ClockReading;
use zed_rt::port_net::{NetGrant, PortRange};
use zed_rt::port_proc::{ProcGrant, ProcStatus, RunOutput};
use zed_rt::{MainLimits, MockPortHost, PortCaps, PortError, RtPortHost, builtin_atom};
use zed_zir::port_ops::{
    OP_CLOCK_MONOTONIC_NS, OP_CLOCK_NOW, OP_CLOCK_WALL_NS, OP_FS_EXISTS, OP_FS_LIST, OP_FS_READ,
    OP_FS_WRITE, OP_LOG_WRITE, OP_PROC_RUN, OP_STDIN_READ_BYTES, OP_STDIN_READ_LINE,
};

use super::KernelRtPortBridge;

pub(super) struct FailingPortHost {
    pub caps: PortCaps,
    pub overflow_clock: bool,
    pub bad_udp_utf8: bool,
}

impl FailingPortHost {
    pub(super) fn permissive() -> PortCaps {
        PortCaps {
            stdin: true,
            stdout: true,
            stderr: true,
            clock: true,
            log: true,
            ..PortCaps::deny_all()
        }
        .allow_read("/tmp")
        .expect("read")
        .allow_write("/tmp")
        .expect("write")
        .allow_net_connect(NetGrant::loopback_v4(PortRange::any()))
        .allow_net_listen(NetGrant::loopback_v4(PortRange::any()))
        .allow_proc_spawn(ProcGrant::new("/bin/echo").expect("proc"))
    }
}

impl RtPortHost for FailingPortHost {
    fn caps(&self) -> &PortCaps {
        &self.caps
    }
    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        Err(PortError::Io {
            op: "stdin",
            detail: "eof-err".to_owned(),
        })
    }
    fn stdin_read_bytes_bounded(&mut self, _max: usize) -> Result<Vec<u8>, PortError> {
        Err(PortError::Io {
            op: "stdin_bytes",
            detail: "err".to_owned(),
        })
    }
    fn stdout_write(&mut self, _bytes: &[u8]) -> Result<(), PortError> {
        Ok(())
    }
    fn stderr_write(&mut self, _bytes: &[u8]) -> Result<(), PortError> {
        Ok(())
    }
    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        Err(PortError::NotFound {
            path: path.to_owned(),
        })
    }
    fn file_write(&mut self, _path: &str, _bytes: &[u8]) -> Result<(), PortError> {
        Err(PortError::Io {
            op: "write",
            detail: "disk full".to_owned(),
        })
    }
    fn file_exists(&mut self, _path: &str) -> Result<bool, PortError> {
        Err(PortError::Io {
            op: "exists",
            detail: "err".to_owned(),
        })
    }
    fn file_list(&mut self, _path: &str) -> Result<Vec<String>, PortError> {
        Err(PortError::Io {
            op: "list",
            detail: "err".to_owned(),
        })
    }
    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        if self.overflow_clock {
            return Ok(ClockReading {
                wall_ns: u64::MAX,
                monotonic_ns: u64::MAX,
            });
        }
        Err(PortError::Io {
            op: "clock",
            detail: "clock err".to_owned(),
        })
    }
    fn monotonic_ns_unchecked(&self) -> u64 {
        10
    }
    fn log_write(&mut self, _msg: &str) -> Result<(), PortError> {
        Err(PortError::Io {
            op: "log",
            detail: "err".to_owned(),
        })
    }
    fn net_udp_recv_from(&mut self, _h: u64, _max: usize) -> Result<(String, Vec<u8>), PortError> {
        if self.bad_udp_utf8 {
            return Ok(("127.0.0.1:1".to_owned(), vec![0xFF, 0xFE]));
        }
        Err(PortError::Io {
            op: "udp_recv",
            detail: "err".to_owned(),
        })
    }
}

pub(super) fn mk_atoms(interner: &mut Interner) -> (AtomTable, BuiltinAtoms) {
    let at = AtomTable::from_interner(interner);
    let ba = BuiltinAtoms::from_interner(interner);
    (at, ba)
}

#[test]
fn translate_builtin_covers_all_atoms_and_arg_helpers() {
    let mut interner = Interner::new();
    let (at, ba) = mk_atoms(&mut interner);
    let mut br = KernelRtPortBridge::new(
        PortCaps::deny_all(),
        MainLimits::unbounded(),
        at,
        &mut interner,
    );

    let all_raws = [
        (builtin_atom::DIV_BY_ZERO, at.div_by_zero),
        (builtin_atom::INT_OVERFLOW, at.int_overflow),
        (builtin_atom::OUT_OF_BOUNDS, at.out_of_bounds),
        (builtin_atom::NOT_FOUND, at.not_found),
        (builtin_atom::STACK_OVERFLOW, at.stack_overflow),
        (builtin_atom::TYPE_MISMATCH, at.type_mismatch),
        (builtin_atom::ALLOC_FAILED, at.alloc_failed),
        (builtin_atom::INVALID_UTF8, at.invalid_utf8),
        (builtin_atom::ARITY_MISMATCH, at.arity_mismatch),
        (builtin_atom::TIMEOUT, at.timeout),
        (builtin_atom::PERMISSION_DENIED, at.permission_denied),
        (builtin_atom::IO_ERROR, at.io_error),
        (builtin_atom::IO_NOT_A_FILE, at.io_error),
        (builtin_atom::REPLAY_MISMATCH, at.replay_mismatch),
        (builtin_atom::INVALID_LIMIT, at.invalid_limit),
        (builtin_atom::OK, at.ok),
        (builtin_atom::FULL, at.full),
        (builtin_atom::BREAKER_OPEN, at.breaker_open),
        (builtin_atom::CONTRACT_MISMATCH, at.contract_mismatch),
        (builtin_atom::COLLISION, at.collision),
        (builtin_atom::NOT_FINITE, at.not_finite),
        (builtin_atom::EMPTY, at.empty),
        (builtin_atom::RATE_LIMITED, at.rate_limited),
        (42_424, 42_424),
    ];
    for (raw, expected) in all_raws {
        assert_eq!(br.translate_builtin(raw), br.atom(expected));
    }

    // Arg helper edge cases: missing/wrong type, bigint overflow, negative u64, oversized max_bytes, bad str_list.
    let huge = Int::from(i64::MAX).add(&Int::from(10i64));
    assert_eq!(
        br.arg_str(&[Value::Unit], 0),
        Err(br.atom(at.type_mismatch))
    );
    assert_eq!(
        br.arg_i64(&[Value::Int(huge)], 0),
        Err(br.atom(at.int_overflow))
    );
    assert_eq!(
        br.arg_i64(&[Value::Unit], 0),
        Err(br.atom(at.type_mismatch))
    );
    assert_eq!(
        br.arg_u64(&[Value::Int((-1i64).into())], 0),
        Err(br.atom(at.invalid_limit))
    );
    assert_eq!(
        br.arg_bool(&[Value::Unit], 0),
        Err(br.atom(at.type_mismatch))
    );
    assert_eq!(
        br.arg_max_bytes(&[Value::Int((100_000_000i64).into())], 0),
        Err(br.atom(at.invalid_limit))
    );
    assert_eq!(
        br.arg_str_list(&[Value::Unit], 0),
        Err(br.atom(at.type_mismatch))
    );
    assert_eq!(
        br.arg_str_list(&[Value::Tuple(vec![Value::Int(1.into())])], 0),
        Err(br.atom(at.type_mismatch))
    );
    assert_eq!(br.u64_val(u64::MAX), br.atom(at.int_overflow));
    assert_eq!(br.bytes_to_str_val(vec![0xFF]), br.atom(at.invalid_utf8));

    // PortHost forwarding + sync op==0 + unknown op error.
    let stdout_sym = interner.intern("stdout");
    let _ = br.commutes(stdout_sym);
    let _ = br.is_log(stdout_sym);
    let _ = br.read(stdout_sym, &[]);
    let _ = br.lookup(stdout_sym, &Value::Unit, &[], ba);
    let mark = br.begin_tx();
    let _ = br.push(stdout_sym, None, Value::Str("abc".to_owned()), &[], ba);
    let taken = br.take_tx(mark);
    let _ = br.apply_committed(taken, ba);
    assert_eq!(br.collect_output_bytes(stdout_sym), b"abc");
    let m2 = br.begin_tx();
    br.rollback_tx(m2);

    assert_eq!(
        br.sync(stdout_sym, 0, &[], &[], ba).expect("op 0"),
        Value::Unit
    );
    assert!(br.sync(stdout_sym, 999_999, &[], &[], ba).is_err());
}

#[test]
fn fs_clock_stdio_proc_happy_denied_limit_and_error_paths() {
    let mut interner = Interner::new();
    let (at, ba) = mk_atoms(&mut interner);
    let p = SymId(0);

    // 1. Happy paths via MockPortHost (including invalid UTF-8 proc stdout/stderr + log_port push).
    let caps = FailingPortHost::permissive();
    let mut mock = MockPortHost::new(caps.clone())
        .with_clock(500, 100, 5)
        .with_stdin("hello\nworld");
    mock.proc_mut().script_run(
        "/bin/echo",
        vec!["ok".to_owned()],
        RunOutput {
            status: ProcStatus::Ok,
            stdout: b"out".to_vec(),
            stderr: b"err".to_vec(),
        },
    );
    mock.proc_mut().script_run(
        "/bin/echo",
        vec!["bad_out".to_owned()],
        RunOutput {
            status: ProcStatus::Ok,
            stdout: vec![0xFF],
            stderr: Vec::new(),
        },
    );
    mock.proc_mut().script_run(
        "/bin/echo",
        vec!["bad_err".to_owned()],
        RunOutput {
            status: ProcStatus::Ok,
            stdout: b"ok".to_vec(),
            stderr: vec![0xFE],
        },
    );
    let mut br =
        KernelRtPortBridge::with_host(Box::new(mock), MainLimits::unbounded(), at, &mut interner);

    assert_eq!(
        br.sync(
            p,
            OP_FS_WRITE,
            &[
                Value::Str("/tmp/a.txt".to_owned()),
                Value::Str("hi".to_owned())
            ],
            &[],
            ba
        )
        .expect("w"),
        Value::Unit
    );
    assert_eq!(
        br.sync(
            p,
            OP_FS_READ,
            &[Value::Str("/tmp/a.txt".to_owned())],
            &[],
            ba
        )
        .expect("r"),
        Value::Str("hi".to_owned())
    );
    assert_eq!(
        br.sync(
            p,
            OP_FS_EXISTS,
            &[Value::Str("/tmp/a.txt".to_owned())],
            &[],
            ba
        )
        .expect("ex"),
        Value::Bool(true)
    );
    assert!(matches!(
        br.sync(p, OP_FS_LIST, &[Value::Str("/tmp".to_owned())], &[], ba)
            .expect("ls"),
        Value::Tuple(_)
    ));
    assert!(matches!(
        br.sync(p, OP_CLOCK_NOW, &[], &[], ba).expect("now"),
        Value::Tuple(_)
    ));
    assert!(matches!(
        br.sync(p, OP_CLOCK_WALL_NS, &[], &[], ba).expect("wall"),
        Value::Int(_)
    ));
    assert!(matches!(
        br.sync(p, OP_CLOCK_MONOTONIC_NS, &[], &[], ba)
            .expect("mono"),
        Value::Int(_)
    ));
    assert_eq!(
        br.sync(p, OP_STDIN_READ_LINE, &[], &[], ba).expect("rl"),
        Value::Str("hello".to_owned())
    );
    assert_eq!(
        br.sync(p, OP_STDIN_READ_BYTES, &[Value::Int(5.into())], &[], ba)
            .expect("rb"),
        Value::Bytes(b"world".to_vec())
    );
    assert_eq!(
        br.sync(p, OP_STDIN_READ_LINE, &[], &[], ba).expect("eof"),
        Value::Unit
    );
    assert_eq!(
        br.sync(p, OP_LOG_WRITE, &[Value::Str("msg".to_owned())], &[], ba)
            .expect("log"),
        br.atom(at.ok)
    );
    // Push to log_port with caps.log = true forwards to host.log_write.
    let _ = br.push(
        SymId(at.log_port),
        None,
        Value::Str("via_push".to_owned()),
        &[],
        ba,
    );
    let ok_proc = br
        .sync(
            p,
            OP_PROC_RUN,
            &[
                Value::Str("/bin/echo".to_owned()),
                Value::Tuple(vec![Value::Str("ok".to_owned())]),
            ],
            &[],
            ba,
        )
        .expect("proc ok");
    assert!(matches!(ok_proc, Value::Tuple(_)));
    assert_eq!(
        br.sync(
            p,
            OP_PROC_RUN,
            &[
                Value::Str("/bin/echo".to_owned()),
                Value::Tuple(vec![Value::Str("bad_out".to_owned())])
            ],
            &[],
            ba,
        )
        .expect("proc bad out"),
        br.atom(at.invalid_utf8)
    );
    assert_eq!(
        br.sync(
            p,
            OP_PROC_RUN,
            &[
                Value::Str("/bin/echo".to_owned()),
                Value::Tuple(vec![Value::Str("bad_err".to_owned())])
            ],
            &[],
            ba,
        )
        .expect("proc bad err"),
        br.atom(at.invalid_utf8)
    );

    // 2. Host error paths + clock overflow via FailingPortHost.
    let mut fail_host = FailingPortHost {
        caps: caps.clone(),
        overflow_clock: false,
        bad_udp_utf8: false,
    };
    assert!(fail_host.stdout_write(b"").is_ok() && fail_host.stderr_write(b"").is_ok());
    let mut err_br = KernelRtPortBridge::with_host(
        Box::new(fail_host),
        MainLimits::unbounded(),
        at,
        &mut interner,
    );
    for (op, args) in [
        (OP_FS_READ, vec![Value::Str("/tmp/x".to_owned())]),
        (
            OP_FS_WRITE,
            vec![Value::Str("/tmp/x".to_owned()), Value::Str("v".to_owned())],
        ),
        (OP_FS_EXISTS, vec![Value::Str("/tmp/x".to_owned())]),
        (OP_FS_LIST, vec![Value::Str("/tmp".to_owned())]),
        (OP_CLOCK_NOW, vec![]),
        (OP_CLOCK_WALL_NS, vec![]),
        (OP_CLOCK_MONOTONIC_NS, vec![]),
        (OP_STDIN_READ_LINE, vec![]),
        (OP_STDIN_READ_BYTES, vec![Value::Int(8.into())]),
        (OP_LOG_WRITE, vec![Value::Str("m".to_owned())]),
        (
            OP_PROC_RUN,
            vec![Value::Str("/bin/echo".to_owned()), Value::Tuple(vec![])],
        ),
    ] {
        let v = err_br.sync(p, op, &args, &[], ba).expect("sync err atom");
        assert!(matches!(v, Value::Atom { .. }));
        // Also hit arg-error `?` branches on each op that takes args.
        let v_bad = err_br.sync(p, op, &[], &[], ba).expect("sync bad arg");
        assert!(matches!(v_bad, Value::Atom { .. }));
    }

    // Clock overflow -> int_overflow atom.
    let mut ovf_br = KernelRtPortBridge::with_host(
        Box::new(FailingPortHost {
            caps: caps.clone(),
            overflow_clock: true,
            bad_udp_utf8: false,
        }),
        MainLimits::unbounded(),
        at,
        &mut interner,
    );
    assert_eq!(
        ovf_br.sync(p, OP_CLOCK_NOW, &[], &[], ba).expect("ovf"),
        ovf_br.atom(at.int_overflow)
    );

    // Denied caps + exhausted step limit.
    let mut denied_br = KernelRtPortBridge::new(
        PortCaps::deny_all(),
        MainLimits::unbounded(),
        at,
        &mut interner,
    );
    for op in [
        OP_FS_READ,
        OP_FS_WRITE,
        OP_FS_EXISTS,
        OP_FS_LIST,
        OP_CLOCK_NOW,
        OP_CLOCK_WALL_NS,
        OP_CLOCK_MONOTONIC_NS,
        OP_STDIN_READ_LINE,
        OP_STDIN_READ_BYTES,
        OP_LOG_WRITE,
        OP_PROC_RUN,
    ] {
        assert_eq!(
            denied_br.sync(p, op, &[], &[], ba).expect("denied"),
            denied_br.atom(at.permission_denied)
        );
    }
    let mut lim_br = KernelRtPortBridge::new(
        caps,
        MainLimits::unbounded().with_steps(0),
        at,
        &mut interner,
    );
    assert!(matches!(
        lim_br.sync(p, OP_CLOCK_NOW, &[], &[], ba).expect("lim"),
        Value::Atom { .. }
    ));
}
