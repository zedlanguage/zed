//! Integer range primitive lowering for Wasm32.
#![forbid(unsafe_code)]
use super::lower::{Function, Result};
use zed_zir::{NodeId, PrimOp as P, ValueId};

impl Function<'_> {
    pub(super) fn range_ops(&mut self, id: NodeId, p: P, a: &[ValueId], out: ValueId) -> Result {
        match p {
            P::RangeMake { inclusive } => {
                for &v in a {
                    self.get(v);
                    self.ins("call $integer");
                }
                self.ins(if inclusive {
                    "i64.const 1 call $range_make"
                } else {
                    "i64.const 0 call $range_make"
                });
            }
            P::RangeMakeOpen => {
                self.get(a[0]);
                self.ins("call $integer i64.const 0 i64.const 2 call $range_make");
            }
            P::RangeLen => {
                self.get(a[0]);
                self.ins("call $range_len");
            }
            P::RangeGet | P::RangeContains => {
                self.get(a[0]);
                self.get(a[1]);
                self.ins(if p == P::RangeGet {
                    "call $integer call $range_get"
                } else {
                    "call $integer call $range_contains"
                });
            }
            P::RangeSlice => {
                self.get(a[0]);
                for &v in &a[1..] {
                    self.get(v);
                    self.ins("call $integer");
                }
                self.ins("call $range_slice");
            }
            _ => return self.numeric(id, p, a, out),
        }
        Ok(())
    }
}
