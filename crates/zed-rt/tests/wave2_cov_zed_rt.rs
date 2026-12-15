//! Wave 2 coverage tests for `zed-rt` lower/mid target files.

#[path = "wave2_cov_zed_rt/gen_stack.rs"]
mod gen_stack;
#[path = "wave2_cov_zed_rt/grammar.rs"]
mod grammar;
#[path = "wave2_cov_zed_rt/grammar_abi.rs"]
mod grammar_abi;
#[path = "wave2_cov_zed_rt/persist.rs"]
mod persist;
#[path = "wave2_cov_zed_rt/persist_cabi_cov95.rs"]
mod persist_cabi_cov95;
#[path = "wave2_cov_zed_rt/rt_compile.rs"]
mod rt_compile;
