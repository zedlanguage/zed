//! Extended payload-free [`PrimOp`] binary wire tags and canonical text names
//! (tags `50..=89` and `91..=111`; tag `90` is reserved for parameterized
//! [`PrimOp::TargetHasIntrinsic`]) split from [`crate::prim_meta`] to keep metadata compact.

#![forbid(unsafe_code)]

use crate::ir::PrimOp;

pub(crate) const fn prim_ext_simple_meta(op: PrimOp) -> Option<(u8, &'static str)> {
    match op {
        PrimOp::SetMake => Some((50, "set-make")),
        PrimOp::SetInsert => Some((51, "set-insert")),
        PrimOp::SetRemove => Some((52, "set-remove")),
        PrimOp::SetContains => Some((53, "set-contains")),
        PrimOp::SetLen => Some((54, "set-len")),
        PrimOp::SetUnion => Some((55, "set-union")),
        PrimOp::SetInter => Some((56, "set-inter")),
        PrimOp::SetDiff => Some((57, "set-diff")),
        PrimOp::BytesMake => Some((58, "bytes-make")),
        PrimOp::BytesLen => Some((59, "bytes-len")),
        PrimOp::BytesGet => Some((60, "bytes-get")),
        PrimOp::BytesSlice => Some((61, "bytes-slice")),
        PrimOp::BytesConcat => Some((62, "bytes-concat")),
        PrimOp::RangeMake { inclusive: true } => Some((63, "range-make-incl")),
        PrimOp::RangeMake { inclusive: false } => Some((64, "range-make-excl")),
        PrimOp::RangeMakeOpen => Some((65, "range-make-open")),
        PrimOp::RangeLen => Some((66, "range-len")),
        PrimOp::RangeGet => Some((67, "range-get")),
        PrimOp::RangeContains => Some((68, "range-contains")),
        PrimOp::RangeSlice => Some((69, "range-slice")),
        PrimOp::Reindex => Some((70, "reindex")),
        PrimOp::Group => Some((71, "group")),
        PrimOp::Discard => Some((72, "discard")),
        PrimOp::MapInverse => Some((73, "map-inverse")),
        PrimOp::MapImage => Some((74, "map-image")),
        PrimOp::Classes => Some((75, "classes")),
        PrimOp::SeqMake => Some((76, "seq-make")),
        PrimOp::SeqConcat => Some((77, "seq-concat")),
        PrimOp::SeqSlice => Some((78, "seq-slice")),
        PrimOp::SeqSliceByKey => Some((79, "seq-slice-by-key")),
        PrimOp::SeqSort => Some((80, "seq-sort")),
        PrimOp::SeqChunkBy => Some((81, "seq-chunk-by")),
        PrimOp::SeqRangeSummary => Some((82, "seq-range-summary")),
        PrimOp::SeqOrderedValues => Some((83, "seq-ordered-values")),
        PrimOp::PrefixScan => Some((84, "prefix-scan")),
        PrimOp::Join3 => Some((85, "join3")),
        PrimOp::JoinDiff => Some((86, "join-diff")),
        PrimOp::JoinNWay => Some((87, "join-nway")),
        PrimOp::BoxAllocZeroed => Some((88, "box-alloc-zeroed")),
        PrimOp::WriteHoleSlot => Some((89, "write-hole-slot")),
        PrimOp::StrFromCodepoint => Some((91, "str-from-codepoint")),
        PrimOp::StrCharAt => Some((92, "str-char-at")),
        PrimOp::StrSlice => Some((93, "str-slice")),
        PrimOp::StrByteAt => Some((94, "str-byte-at")),
        PrimOp::StrLen => Some((95, "str-len")),
        PrimOp::StrByteLen => Some((96, "str-byte-len")),
        PrimOp::StrBytes => Some((97, "str-bytes")),
        PrimOp::StrFromBytes => Some((98, "str-from-bytes")),
        PrimOp::CastToInt => Some((99, "cast-to-int")),
        PrimOp::CastToF64 => Some((100, "cast-to-f64")),
        PrimOp::CastToF32 => Some((101, "cast-to-f32")),
        PrimOp::CastToStr => Some((102, "cast-to-str")),
        PrimOp::CastF32ToStr => Some((103, "cast-f32-to-str")),
        PrimOp::StrCodepoints => Some((104, "str-codepoints")),
        PrimOp::StrSplit => Some((105, "str-split")),
        PrimOp::StrLower => Some((106, "str-lower")),
        PrimOp::StrUpper => Some((107, "str-upper")),
        PrimOp::CodecApply => Some((109, "codec-apply")),
        PrimOp::DbspApply => Some((111, "dbsp-apply")),
        PrimOp::StrTrim => Some((108, "str-trim")),
        PrimOp::ParFold => Some((110, "par-fold")),
        _ => None,
    }
}

pub(crate) const fn prim_from_ext_tag(tag: u8) -> Option<PrimOp> {
    match tag {
        50 => Some(PrimOp::SetMake),
        51 => Some(PrimOp::SetInsert),
        52 => Some(PrimOp::SetRemove),
        53 => Some(PrimOp::SetContains),
        54 => Some(PrimOp::SetLen),
        55 => Some(PrimOp::SetUnion),
        56 => Some(PrimOp::SetInter),
        57 => Some(PrimOp::SetDiff),
        58 => Some(PrimOp::BytesMake),
        59 => Some(PrimOp::BytesLen),
        60 => Some(PrimOp::BytesGet),
        61 => Some(PrimOp::BytesSlice),
        62 => Some(PrimOp::BytesConcat),
        63 => Some(PrimOp::RangeMake { inclusive: true }),
        64 => Some(PrimOp::RangeMake { inclusive: false }),
        65 => Some(PrimOp::RangeMakeOpen),
        66 => Some(PrimOp::RangeLen),
        67 => Some(PrimOp::RangeGet),
        68 => Some(PrimOp::RangeContains),
        69 => Some(PrimOp::RangeSlice),
        70 => Some(PrimOp::Reindex),
        71 => Some(PrimOp::Group),
        72 => Some(PrimOp::Discard),
        73 => Some(PrimOp::MapInverse),
        74 => Some(PrimOp::MapImage),
        75 => Some(PrimOp::Classes),
        76 => Some(PrimOp::SeqMake),
        77 => Some(PrimOp::SeqConcat),
        78 => Some(PrimOp::SeqSlice),
        79 => Some(PrimOp::SeqSliceByKey),
        80 => Some(PrimOp::SeqSort),
        81 => Some(PrimOp::SeqChunkBy),
        82 => Some(PrimOp::SeqRangeSummary),
        83 => Some(PrimOp::SeqOrderedValues),
        84 => Some(PrimOp::PrefixScan),
        85 => Some(PrimOp::Join3),
        86 => Some(PrimOp::JoinDiff),
        87 => Some(PrimOp::JoinNWay),
        88 => Some(PrimOp::BoxAllocZeroed),
        89 => Some(PrimOp::WriteHoleSlot),
        91 => Some(PrimOp::StrFromCodepoint),
        92 => Some(PrimOp::StrCharAt),
        93 => Some(PrimOp::StrSlice),
        94 => Some(PrimOp::StrByteAt),
        95 => Some(PrimOp::StrLen),
        96 => Some(PrimOp::StrByteLen),
        97 => Some(PrimOp::StrBytes),
        98 => Some(PrimOp::StrFromBytes),
        99 => Some(PrimOp::CastToInt),
        100 => Some(PrimOp::CastToF64),
        101 => Some(PrimOp::CastToF32),
        102 => Some(PrimOp::CastToStr),
        103 => Some(PrimOp::CastF32ToStr),
        104 => Some(PrimOp::StrCodepoints),
        105 => Some(PrimOp::StrSplit),
        106 => Some(PrimOp::StrLower),
        107 => Some(PrimOp::StrUpper),
        109 => Some(PrimOp::CodecApply),
        111 => Some(PrimOp::DbspApply),
        108 => Some(PrimOp::StrTrim),
        110 => Some(PrimOp::ParFold),
        _ => None,
    }
}

pub(crate) fn prim_from_ext_text(name: &str) -> Option<PrimOp> {
    match name {
        "set-make" => Some(PrimOp::SetMake),
        "set-insert" => Some(PrimOp::SetInsert),
        "set-remove" => Some(PrimOp::SetRemove),
        "set-contains" => Some(PrimOp::SetContains),
        "set-len" => Some(PrimOp::SetLen),
        "set-union" => Some(PrimOp::SetUnion),
        "set-inter" => Some(PrimOp::SetInter),
        "set-diff" => Some(PrimOp::SetDiff),
        "bytes-make" => Some(PrimOp::BytesMake),
        "bytes-len" => Some(PrimOp::BytesLen),
        "bytes-get" => Some(PrimOp::BytesGet),
        "bytes-slice" => Some(PrimOp::BytesSlice),
        "bytes-concat" => Some(PrimOp::BytesConcat),
        "range-make-incl" => Some(PrimOp::RangeMake { inclusive: true }),
        "range-make-excl" => Some(PrimOp::RangeMake { inclusive: false }),
        "range-make-open" => Some(PrimOp::RangeMakeOpen),
        "range-len" => Some(PrimOp::RangeLen),
        "range-get" => Some(PrimOp::RangeGet),
        "range-contains" => Some(PrimOp::RangeContains),
        "range-slice" => Some(PrimOp::RangeSlice),
        "reindex" => Some(PrimOp::Reindex),
        "group" => Some(PrimOp::Group),
        "discard" => Some(PrimOp::Discard),
        "map-inverse" => Some(PrimOp::MapInverse),
        "map-image" => Some(PrimOp::MapImage),
        "classes" => Some(PrimOp::Classes),
        "seq-make" => Some(PrimOp::SeqMake),
        "seq-concat" => Some(PrimOp::SeqConcat),
        "seq-slice" => Some(PrimOp::SeqSlice),
        "seq-slice-by-key" => Some(PrimOp::SeqSliceByKey),
        "seq-sort" => Some(PrimOp::SeqSort),
        "seq-chunk-by" => Some(PrimOp::SeqChunkBy),
        "seq-range-summary" => Some(PrimOp::SeqRangeSummary),
        "seq-ordered-values" => Some(PrimOp::SeqOrderedValues),
        "prefix-scan" => Some(PrimOp::PrefixScan),
        "join3" => Some(PrimOp::Join3),
        "join-diff" => Some(PrimOp::JoinDiff),
        "join-nway" => Some(PrimOp::JoinNWay),
        "box-alloc-zeroed" => Some(PrimOp::BoxAllocZeroed),
        "write-hole-slot" => Some(PrimOp::WriteHoleSlot),
        "str-from-codepoint" => Some(PrimOp::StrFromCodepoint),
        "str-char-at" => Some(PrimOp::StrCharAt),
        "str-slice" => Some(PrimOp::StrSlice),
        "str-byte-at" => Some(PrimOp::StrByteAt),
        "str-len" => Some(PrimOp::StrLen),
        "str-byte-len" => Some(PrimOp::StrByteLen),
        "str-bytes" => Some(PrimOp::StrBytes),
        "str-from-bytes" => Some(PrimOp::StrFromBytes),
        "cast-to-int" => Some(PrimOp::CastToInt),
        "cast-to-f64" => Some(PrimOp::CastToF64),
        "cast-to-f32" => Some(PrimOp::CastToF32),
        "cast-to-str" => Some(PrimOp::CastToStr),
        "cast-f32-to-str" => Some(PrimOp::CastF32ToStr),
        "str-codepoints" => Some(PrimOp::StrCodepoints),
        "str-split" => Some(PrimOp::StrSplit),
        "str-lower" => Some(PrimOp::StrLower),
        "str-upper" => Some(PrimOp::StrUpper),
        "codec-apply" => Some(PrimOp::CodecApply),
        "dbsp-apply" => Some(PrimOp::DbspApply),
        "str-trim" => Some(PrimOp::StrTrim),
        "par-fold" => Some(PrimOp::ParFold),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ext_simple_prims_round_trip_tags_and_names() {
        for tag in (50u8..=89).chain(91u8..=111) {
            let op = prim_from_ext_tag(tag);
            assert!(op.is_some());
            if let Some(op) = op {
                let meta = prim_ext_simple_meta(op);
                assert!(meta.is_some());
                if let Some((rt_tag, name)) = meta {
                    assert_eq!(rt_tag, tag);
                    assert_eq!(prim_from_ext_text(name), Some(op));
                }
            }
        }
        assert_eq!(prim_from_ext_tag(49), None);
        assert_eq!(prim_from_ext_tag(90), None);
        assert_eq!(prim_from_ext_tag(112), None);
        assert_eq!(prim_from_ext_text("no-such-prim"), None);
        assert_eq!(prim_ext_simple_meta(PrimOp::Add), None);
    }
}
