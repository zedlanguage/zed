//! Target-independent numeric and aggregate operators.
#![forbid(unsafe_code)]
use super::{
    MlirLowerError as Error,
    graph::{Arg, Builder, Reg, Result},
};
use zed_zir::{NodeId, NodeKind, PrimOp as P};
fn scalar(p: P) -> Option<&'static str> {
    Some(match p {
        P::Add => "add",
        P::Sub => "sub",
        P::Mul => "mul",
        P::Div => "div",
        P::Mod => "mod",
        P::Lt => "lt",
        P::Le => "le",
        P::Gt => "gt",
        P::Ge => "ge",
        P::Eq => "eq",
        P::Ne => "ne",
        P::Neg => "neg",
        P::Abs => "abs",
        P::Not => "not",
        P::And => "and",
        P::Or => "or",
        P::Xor => "xor",
        P::ArrayGet => "get",
        P::ArrayPush => "push",
        P::ArrayConcat => "concat",
        P::ArraySet => "set",
        P::ArrayLen => "len",
        P::IsAnyAtom => "isatom",
        P::CastToF64 => "as64",
        P::CastToF32 => "as32",
        _ => return None,
    })
}
pub(super) fn supported(p: P) -> bool {
    scalar(p).is_some()
        || matches!(
            p,
            P::RecordWith(_)
                | P::TupleGet(_)
                | P::RecordGet(_)
                | P::AtomIs(_)
                | P::ArrayMake
                | P::TupleMake
                | P::RecordMake
        )
}
impl Builder<'_, '_> {
    pub fn primitive(&mut self, id: NodeId, p: P, a: &[Reg], o: Reg) -> Result<()> {
        if let Some(name) = scalar(p) {
            self.eval(o, name, a.iter().copied().map(Arg::Reg));
            return Ok(());
        }
        match p {
            P::RecordWith(key) => {
                self.eval(
                    o,
                    "withfield",
                    [a[0].into(), Arg::Word(4, i64::from(key.0)), a[1].into()],
                );
            }
            P::TupleGet(i) => {
                self.eval(o, "get", [a[0].into(), Arg::Word(0, i.into())]);
            }
            P::RecordGet(s) | P::AtomIs(s) => {
                self.eval(
                    o,
                    if matches!(p, P::RecordGet(_)) {
                        "field"
                    } else {
                        "atomis"
                    },
                    [a[0].into(), Arg::Word(4, s.0.into())],
                );
            }
            P::ArrayMake | P::TupleMake | P::RecordMake => {
                let tag = match p {
                    P::ArrayMake => 6,
                    P::TupleMake => 7,
                    _ => 8,
                };
                self.eval(o, "alloc", [Arg::Word(tag, a.len() as i64)]);
                for (i, &r) in a.iter().enumerate() {
                    let t = self.scratch();
                    self.eval(t, "store", [o.into(), Arg::Word(0, i as i64), r.into()]);
                }
            }
            _ => return Err(Error::Unsupported(id, NodeKind::Prim(p))),
        }
        Ok(())
    }
}
