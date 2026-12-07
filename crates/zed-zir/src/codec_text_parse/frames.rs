//! Compound-type frame completion helper for [`super::parse_zir_type`].

use crate::codec_text_lex::TextLexer;
use crate::error::CodecError;
use crate::facts::ZirType;

use super::{TypeFrame, expect_head};

pub(super) fn finish_rparen_frame(
    lex: &mut TextLexer<'_>,
    top: TypeFrame,
    stack: &mut Vec<TypeFrame>,
) -> Result<Option<ZirType>, CodecError> {
    match top {
        TypeFrame::Tuple(v) => Ok(Some(ZirType::Tuple(v))),
        TypeFrame::Union(v) => Ok(Some(ZirType::Union(v))),
        TypeFrame::Record(fields) => Ok(Some(ZirType::Record(fields))),
        TypeFrame::FnParams(params) => {
            expect_head(lex, "results")?;
            stack.push(TypeFrame::FnResults {
                params,
                results: Vec::new(),
            });
            Ok(None)
        }
        TypeFrame::FnResults { params, results } => {
            lex.expect_rparen()?;
            Ok(Some(ZirType::Function { params, results }))
        }
        TypeFrame::Unary(_) | TypeFrame::Map(_) | TypeFrame::RecordField(_) => {
            Err(lex.err("expected element type inside compound type"))
        }
    }
}
