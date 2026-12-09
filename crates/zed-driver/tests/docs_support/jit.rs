//! Runs a documentation example with its entry arguments and an in-memory stdout port.
#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::rc::Rc;

use zed_driver::{
    CompiledUnit, DriverError, PortCaps, RunConfig, RunOutput, run_jit_with_cli_args,
};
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
    let output = run_jit_with_cli_args(unit, &cfg, &[], Some(Box::new(host)))?;
    if let Some(expected) = expected_stdout {
        assert_eq!(
            stdout.borrow().as_slice(),
            expected.as_bytes(),
            "stdout (residual={use_residual})"
        );
    }
    Ok(output.run)
}
