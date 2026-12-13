//! Offline SMT / `MOp` verification and Lemire x86-64 real-hardware tier parity tests
//! (`docs/TODO.md` §6.1–§6.2).

#![forbid(unsafe_code)]

#[path = "r10_mop_verify_and_lemire_parity/lemire.rs"]
mod lemire;
#[path = "r10_mop_verify_and_lemire_parity/mop_verify.rs"]
mod mop_verify;
#[path = "r10_mop_verify_and_lemire_parity/selfhost_rules.rs"]
mod selfhost_rules;
