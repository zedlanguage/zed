//! Directional `port via codec` attachment against `InStream`, `OutStream`,
//! `Pull`, and `Store` port descriptors (`design/03-03 §3.8`, `R5-01b/codec-trait`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::{SubtypeChecker, TypeArena, TypeId, atom_tags, format_type, without_atom_tag};

use crate::codec::{
    CodecClass, CodecCountUnit, CodecSpec, E_CODEC_CONTRACT, InvertibilityTier,
    check_codec_class_requirement,
};
use crate::infer_ctrl::wild::has_explicit_loose_atoms;
use crate::ports::{
    PortDirection, PortSpec, PureRegionKind, check_port_descriptor, check_port_purity,
};

/// Capability port descriptor paired with its underlying wire element type `W`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PortStreamType {
    /// Underlying capability port descriptor.
    pub port: PortSpec,
    /// Wire element type `W` carried by the port (typically `u8` for `p::bytes`).
    pub wire_ty: TypeId,
}

/// Inputs for checking a directional `port via codec` view (`design/03-03 §3.8`).
#[derive(Clone, Debug)]
pub struct ViaViewCheck<'a> {
    /// Underlying port and its wire element type `W`.
    pub port_stream: PortStreamType,
    /// Codec layer or composed `then` stack attached via `.via(...)`.
    pub codec: &'a CodecSpec,
    /// Optional minimum codec class required by the enclosing context.
    pub required_class: Option<CodecClass>,
    /// Enclosing pure regions checked against `T-Port` purity rules.
    pub enclosing_pure_regions: &'a [PureRegionKind],
    /// `true` iff the `via` view is used inside a `@nonblocking` function.
    pub in_nonblocking_fn: bool,
    /// Failure atoms handled by an enclosing `else` or declared in the return union.
    pub handled_decode_atoms: &'a [SymId],
    /// When `true`, any unhandled decode failure atom on an input/store view fails
    /// with `E_UNHANDLED_FAILURE`.
    pub must_handle_decode_errors: bool,
    /// Source span of the `port via codec` attachment.
    pub via_span: Span,
}

/// Checked directional port view produced by [`check_port_via_codec`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedViaPort {
    /// Underlying port descriptor (preserving commit strength, overflow, `@nonblocking`, etc.).
    pub port: PortSpec,
    /// Structural direction of the underlying port.
    pub direction: PortDirection,
    /// Effective stream element type:
    /// - `InStream` / `Pull` / `Store`: `V | E` (exposing decode failure union `E`).
    /// - `OutStream`: `V` (encodes pushed `V -> W`).
    pub element_ty: TypeId,
    /// Accepted input type on push/write (`Some(V)` for `OutStream`/`Store`, `None` for read-only).
    pub encode_input_ty: Option<TypeId>,
    /// Exposed decode failure union (`E` for input/store views, `never` for `OutStream`).
    pub decode_error_ty: TypeId,
    /// Sorted exposed decode failure atom tags (`empty` for `OutStream`).
    pub exposed_error_atoms: Vec<SymId>,
    /// Effective codec class of the attached layer/stack.
    pub codec_class: CodecClass,
    /// Effective push-pull invertibility tier.
    pub invertibility: InvertibilityTier,
    /// Decoded stream count unit.
    pub count_unit: CodecCountUnit,
}

/// Checks `port via codec` against `InStream` / `OutStream` / `Pull` / `Store`
/// directionality, wire-type subtyping, `PurityRegion` / `@nonblocking` port
/// invariants, codec class soundness, and decode failure-atom handling.
pub fn check_port_via_codec(
    check: &ViaViewCheck<'_>,
    arena: &mut TypeArena,
    interner: &mut Interner,
) -> Result<CheckedViaPort, Vec<DiagDoc>> {
    let port = check.port_stream.port;
    let mut diags = check_port_descriptor(&port, check.in_nonblocking_fn, interner);

    if let Err(doc) = check_via_port_purity(
        &port,
        check.enclosing_pure_regions,
        check.via_span,
        interner,
    ) {
        diags.push(*doc);
    }

    let min_class = effective_required_class(port.direction, check.required_class);
    if let Err(doc) =
        check_codec_class_requirement(check.codec, min_class, check.via_span, interner)
    {
        diags.push(*doc);
    }

    if let Err(doc) = check_directional_wire_compat(
        check.port_stream,
        check.codec,
        arena,
        interner,
        check.via_span,
    ) {
        diags.push(*doc);
    }

    let exposes_decode = !matches!(port.direction, PortDirection::OutStream);
    let exposed_error_atoms = if exposes_decode {
        collect_exposed_error_atoms(check.codec, arena, interner)
    } else {
        Vec::new()
    };

    if exposes_decode && check.must_handle_decode_errors {
        let has_wild = has_wildcard_loose_error(check.codec.error_ty, &exposed_error_atoms, arena);
        if !exposed_error_atoms.is_empty() || has_wild {
            check_unhandled_decode_atoms(
                check,
                &exposed_error_atoms,
                has_wild,
                interner,
                &mut diags,
            );
        }
    }

    if !diags.is_empty() {
        return Err(diags);
    }

    let (element_ty, encode_input_ty, decode_error_ty) =
        compute_via_element_types(port.direction, check.codec, arena);

    Ok(CheckedViaPort {
        port,
        direction: port.direction,
        element_ty,
        encode_input_ty,
        decode_error_ty,
        exposed_error_atoms,
        codec_class: check.codec.class,
        invertibility: check.codec.invertibility,
        count_unit: check.codec.count_unit,
    })
}

fn compute_via_element_types(
    direction: PortDirection,
    codec: &CodecSpec,
    arena: &mut TypeArena,
) -> (TypeId, Option<TypeId>, TypeId) {
    match direction {
        PortDirection::InStream | PortDirection::Pull => {
            let elem = union_value_and_err(arena, codec.value_ty, codec.error_ty);
            (elem, None, codec.error_ty)
        }
        PortDirection::OutStream => (codec.value_ty, Some(codec.value_ty), arena.never),
        PortDirection::Store => {
            let elem = union_value_and_err(arena, codec.value_ty, codec.error_ty);
            (elem, Some(codec.value_ty), codec.error_ty)
        }
    }
}

/// Checks pushing a value of type `pushed_ty` into an output `via` view (`out <- v`).
pub fn check_via_out_push(
    view: &CheckedViaPort,
    pushed_ty: TypeId,
    push_span: Span,
    arena: &TypeArena,
    interner: &Interner,
) -> Result<(), Box<DiagDoc>> {
    let pname = interner.resolve(view.port.name).unwrap_or("port");
    let Some(expected_v) = view.encode_input_ty else {
        return Err(Box::new(
            DiagDoc::error(
                E_CODEC_CONTRACT,
                push_span,
                format!(
                    "cannot push values into read-only `{:?}` port view `{pname}`",
                    view.direction
                ),
            )
            .with_secondary_label(view.port.span, format!("port `{pname}` declared here")),
        ));
    };
    let mut checker = SubtypeChecker::new(arena);
    if checker.is_subtype(pushed_ty, expected_v).unwrap_or(false) {
        return Ok(());
    }
    let found_s = format_type(arena, interner, pushed_ty);
    let exp_s = format_type(arena, interner, expected_v);
    Err(Box::new(
        DiagDoc::error(
            E_CODEC_CONTRACT,
            push_span,
            format!(
                "cannot encode `{found_s}` onto output port `{pname}` via codec expecting `{exp_s}`"
            ),
        )
        .with_secondary_label(view.port.span, format!("port `{pname}` declared here"))
        .with_note("output `via` views encode `V -> W`; pushed items must be subtypes of `V`"),
    ))
}

fn effective_required_class(direction: PortDirection, explicit: Option<CodecClass>) -> CodecClass {
    let floor = match direction {
        // Stored collections require lossless bidirectional round-trip codecs.
        PortDirection::Store => CodecClass::Codec,
        PortDirection::InStream | PortDirection::OutStream | PortDirection::Pull => {
            CodecClass::LossyCodec
        }
    };
    match explicit {
        Some(req) if req.rank() > floor.rank() => req,
        _ => floor,
    }
}

fn check_directional_wire_compat(
    port_stream: PortStreamType,
    codec: &CodecSpec,
    arena: &TypeArena,
    interner: &Interner,
    via_span: Span,
) -> Result<(), Box<DiagDoc>> {
    let mut checker = SubtypeChecker::new(arena);
    let pname = interner.resolve(port_stream.port.name).unwrap_or("port");
    let cname = interner.resolve(codec.name).unwrap_or("codec");

    let needs_decode = matches!(
        port_stream.port.direction,
        PortDirection::InStream | PortDirection::Pull | PortDirection::Store
    );
    if needs_decode
        && !checker
            .is_subtype(port_stream.wire_ty, codec.wire_ty)
            .unwrap_or(false)
    {
        let p_s = format_type(arena, interner, port_stream.wire_ty);
        let c_s = format_type(arena, interner, codec.wire_ty);
        return Err(Box::new(
            DiagDoc::error(
                E_CODEC_CONTRACT,
                via_span,
                format!(
                    "input `{pname} via {cname}` wire mismatch: port produces `{p_s}` which is not a subtype of codec wire input `{c_s}`"
                ),
            )
            .with_secondary_label(port_stream.port.span, format!("port `{pname}` carries `{p_s}`"))
            .with_secondary_label(codec.span, format!("codec `{cname}` decodes from `{c_s}`")),
        ));
    }

    let needs_encode = matches!(
        port_stream.port.direction,
        PortDirection::OutStream | PortDirection::Store
    );
    if needs_encode
        && !checker
            .is_subtype(codec.wire_ty, port_stream.wire_ty)
            .unwrap_or(false)
    {
        let p_s = format_type(arena, interner, port_stream.wire_ty);
        let c_s = format_type(arena, interner, codec.wire_ty);
        return Err(Box::new(
            DiagDoc::error(
                E_CODEC_CONTRACT,
                via_span,
                format!(
                    "output `{pname} via {cname}` wire mismatch: codec encodes to `{c_s}` which is not a subtype of port wire sink `{p_s}`"
                ),
            )
            .with_secondary_label(port_stream.port.span, format!("port `{pname}` accepts `{p_s}`"))
            .with_secondary_label(codec.span, format!("codec `{cname}` encodes to `{c_s}`")),
        ));
    }

    Ok(())
}

fn check_via_port_purity(
    port: &PortSpec,
    enclosing_pure_regions: &[PureRegionKind],
    via_span: Span,
    interner: &Interner,
) -> Result<(), Box<DiagDoc>> {
    match port.direction {
        PortDirection::InStream | PortDirection::Pull => {
            check_port_purity(port, enclosing_pure_regions, false, via_span, interner)
        }
        PortDirection::OutStream => {
            check_port_purity(port, enclosing_pure_regions, true, via_span, interner)
        }
        PortDirection::Store => {
            check_port_purity(port, enclosing_pure_regions, false, via_span, interner)?;
            check_port_purity(port, enclosing_pure_regions, true, via_span, interner)
        }
    }
}

fn collect_exposed_error_atoms(
    codec: &CodecSpec,
    arena: &TypeArena,
    interner: &mut Interner,
) -> Vec<SymId> {
    let mut out = codec.all_error_atoms(interner);
    out.extend(atom_tags(arena, codec.error_ty));
    out.sort_unstable();
    out.dedup();
    out
}

fn has_wildcard_loose_error(
    error_ty: TypeId,
    concrete_tags: &[SymId],
    arena: &mut TypeArena,
) -> bool {
    let mut rem = error_ty;
    for &tag in concrete_tags {
        rem = without_atom_tag(arena, rem, tag);
    }
    has_explicit_loose_atoms(arena, rem)
}

fn check_unhandled_decode_atoms(
    check: &ViaViewCheck<'_>,
    exposed: &[SymId],
    has_wildcard_loose: bool,
    interner: &Interner,
    diags: &mut Vec<DiagDoc>,
) {
    let mut names: Vec<String> = exposed
        .iter()
        .copied()
        .filter(|a| !check.handled_decode_atoms.contains(a))
        .map(|a| format!("#{}", interner.resolve(a).unwrap_or("error")))
        .collect();
    if has_wildcard_loose {
        names.push("#_".to_owned());
    }
    if names.is_empty() {
        return;
    }
    let pname = interner
        .resolve(check.port_stream.port.name)
        .unwrap_or("port");
    let cname = interner.resolve(check.codec.name).unwrap_or("codec");
    let joined = names.join(" | ");
    let insert_end = Span::new(check.via_span.file, check.via_span.end, check.via_span.end);
    diags.push(
        DiagDoc::error(
            "E_UNHANDLED_FAILURE",
            check.via_span,
            format!("unhandled decode failure {joined} on `{pname} via {cname}`"),
        )
        .with_secondary_label(check.codec.span, format!("codec `{cname}` can emit {joined}"))
        .with_note("handle decode failures with `else` or include them in the function return union (`design/03-03 §3.8`)")
        .with_repair(
            RepairOption::single(
                insert_end,
                format!(" else ({joined}) -> ..."),
                format!("handle codec decode failure {joined} with `else`"),
            )
            .with_safety(RepairSafety::LocalControlOrFallback),
        ),
    );
}

fn union_value_and_err(arena: &mut TypeArena, value_ty: TypeId, error_ty: TypeId) -> TypeId {
    if error_ty == arena.never {
        value_ty
    } else {
        arena.union([value_ty, error_ty])
    }
}
