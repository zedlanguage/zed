//! Runs a documentation example with its entry arguments and an in-memory stdout port.
#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::rc::Rc;

use zed_driver::{
    CompiledUnit, DriverError, PortCaps, RunConfig, RunOutput, run_jit_with_cli_args,
};
use zed_intern::{Interner, SymId};
use zed_rt::{ClockReading, MemoryPortHost, PortError, RtPortHost};

struct DocPorts {
    memory: MemoryPortHost,
    stdout: Rc<RefCell<Vec<u8>>>,
}

impl RtPortHost for DocPorts {
    fn caps(&self) -> &PortCaps {
        self.memory.caps()
    }
    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        self.memory.stdin_read_line()
    }
    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.memory.stdout_write(bytes)?;
        self.stdout.borrow_mut().extend_from_slice(bytes);
        Ok(())
    }
    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.memory.stderr_write(bytes)
    }
    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        self.memory.file_read(path)
    }
    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError> {
        self.memory.file_write(path, bytes)
    }
    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        self.memory.clock_now()
    }
    fn monotonic_ns_unchecked(&self) -> u64 {
        self.memory.monotonic_ns_unchecked()
    }
}

/// Resolves raw numeric `SymId`s inside canonical `record:{id=...}` and `atom:id`
/// strings using the unit's interner so JIT output matches playground canonical output.
fn resolve_canonical_syms(canonical: &str, interner: &Interner) -> String {
    let bytes = canonical.as_bytes();
    let mut out = String::with_capacity(canonical.len());
    let mut i = 0;
    let mut in_record_stack: Vec<bool> = Vec::new();
    let mut expect_field = false;

    while i < bytes.len() {
        // Copy quoted string literals verbatim without rewriting inner contents.
        if bytes[i] == b'"' {
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            out.push_str(&canonical[start..i]);
            expect_field = false;
            continue;
        }

        if bytes[i..].starts_with(b"record:{") {
            out.push_str("record:{");
            i += "record:{".len();
            in_record_stack.push(true);
            expect_field = true;
            continue;
        }

        if bytes[i..].starts_with(b"atom:") {
            out.push_str("atom:");
            i += "atom:".len();
            let start = i;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i > start {
                let num_str = &canonical[start..i];
                if let Ok(id) = num_str.parse::<u32>()
                    && let Some(name) = interner.resolve(SymId(id))
                {
                    out.push('#');
                    out.push_str(name);
                } else {
                    out.push_str(num_str);
                }
            }
            expect_field = false;
            continue;
        }

        if expect_field && bytes[i].is_ascii_digit() {
            let start = i;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            let num_str = &canonical[start..i];
            if i < bytes.len() && bytes[i] == b'=' {
                if let Ok(id) = num_str.parse::<u32>()
                    && let Some(name) = interner.resolve(SymId(id))
                {
                    out.push_str(name);
                } else {
                    out.push_str(num_str);
                }
                out.push('=');
                i += 1;
                expect_field = false;
                continue;
            }
            out.push_str(num_str);
            expect_field = false;
            continue;
        }

        match bytes[i] {
            b'{' | b'[' | b'(' => {
                in_record_stack.push(false);
                expect_field = false;
                out.push(bytes[i] as char);
            }
            b'}' | b']' | b')' => {
                in_record_stack.pop();
                expect_field = false;
                out.push(bytes[i] as char);
            }
            b',' => {
                out.push(',');
                expect_field = in_record_stack.last().copied().unwrap_or(false);
            }
            _ => {
                let ch = canonical[i..].chars().next().unwrap_or('\0');
                out.push(ch);
                i += ch.len_utf8();
                continue;
            }
        }
        i += 1;
    }
    out
}

pub(super) fn run_example(
    unit: &CompiledUnit,
    use_residual: bool,
    expected_stdout: Option<&str>,
) -> Result<RunOutput, DriverError> {
    let cfg = RunConfig {
        use_residual,
        port_caps: PortCaps {
            stdout: true,
            ..PortCaps::default()
        },
        ..RunConfig::default()
    };
    let stdout = Rc::new(RefCell::new(Vec::new()));
    let host = DocPorts {
        memory: MemoryPortHost::new(cfg.port_caps.clone()),
        stdout: Rc::clone(&stdout),
    };
    let mut output = run_jit_with_cli_args(unit, &cfg, &[], Some(Box::new(host)))?;
    if let Some(expected) = expected_stdout {
        assert_eq!(
            stdout.borrow().as_slice(),
            expected.as_bytes(),
            "stdout (residual={use_residual})"
        );
    }
    output.run.canonical = resolve_canonical_syms(&output.run.canonical, &unit.interner);
    Ok(output.run)
}
