//! Unit-crate (`zed-rt --lib`) coverage bridge re-running C-ABI `#[no_mangle]`
//! test modules inside the `--lib` binary alongside integration tests so both
//! `--lib` and `rlib` coverage hashes stay `>= 96%` independent of `llvm-cov`
//! `--object` ordering, plus white-box tests for internal helpers.

#[path = "../wave1b_cov_dbsp_cabi.rs"]
mod dbsp_cabi;
#[path = "../wave1b_cov_dbsp_fix.rs"]
mod dbsp_fix;
#[path = "../wave1b_cov_memo.rs"]
mod memo;
#[path = "../wave2_cov_zed_rt/persist_cabi_cov95.rs"]
mod persist_cabi_cov95;
#[path = "../wave1b_cov_ports_ext.rs"]
mod ports_ext;
#[path = "../r10_persist_store_caps_security.rs"]
mod r10_persist_store_caps_security;
#[path = "../wave1b_cov_reactive.rs"]
mod reactive;
#[path = "../wave1b_cov_resource.rs"]
mod resource;
#[path = "../wave1b_cov_rpc_cabi.rs"]
mod rpc_cabi;
#[path = "../wave1b_cov_store_replay.rs"]
mod store_replay;

mod rt_internal_unit;
