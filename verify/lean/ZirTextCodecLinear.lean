/-
  ZIR Text Codec Single-Pass parts.concat("") Linear Equivalence
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 13.
-/
namespace ZedVerify.ZirTextCodecLinear

abbrev Bytes := List UInt8

def concatEmpty (parts : List Bytes) : Bytes :=
  parts.flatten

def iterAccum (parts : List Bytes) : Bytes :=
  parts.foldl (fun acc p => acc ++ p) []

def concatSep (sep : Bytes) : List Bytes → Bytes
  | []      => []
  | [p]     => p
  | p :: ps => p ++ sep ++ concatSep sep ps

def formatZirTypeSinglePass (name : Bytes) (args : List Bytes) : Bytes :=
  if args.isEmpty then name
  else concatEmpty [name, [60], concatSep [44, 32] args, [62]]

def formatZirTypeIter (name : Bytes) (args : List Bytes) : Bytes :=
  if args.isEmpty then name
  else iterAccum [name, [60], concatSep [44, 32] args, [62]]

def keypathShowSinglePass (segs : List Bytes) : Bytes :=
  concatEmpty [[46], concatSep [46] segs]

def keypathShowIter (segs : List Bytes) : Bytes :=
  iterAccum [[46], concatSep [46] segs]

def writeElseHandleSinglePass (hdr body : Bytes) : Bytes :=
  concatEmpty [hdr, [32, 123, 32], body, [32, 125]]

def writeElseHandleIter (hdr body : Bytes) : Bytes :=
  iterAccum [hdr, [32, 123, 32], body, [32, 125]]

/-- Theorem 1: Left-fold accumulation with prefix `acc` equals `acc ++ parts.flatten`. -/
theorem foldl_append_eq_flatten (acc : Bytes) (parts : List Bytes) :
    parts.foldl (fun a p => a ++ p) acc = acc ++ parts.flatten := by
  induction parts generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.flatten_cons, ih, List.append_assoc]

/--
info: 'ZedVerify.ZirTextCodecLinear.foldl_append_eq_flatten' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.foldl_append_eq_flatten

/-- Theorem 2: Single-pass `parts.concat("")` equals iterative `acc = acc ++ part` accumulation. -/
theorem concat_empty_equiv_iter (parts : List Bytes) :
    concatEmpty parts = iterAccum parts := by
  unfold concatEmpty iterAccum
  rw [foldl_append_eq_flatten]
  simp

/--
info: 'ZedVerify.ZirTextCodecLinear.concat_empty_equiv_iter' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.concat_empty_equiv_iter

/-- Theorem 3: `concatEmpty` conserves exact total byte length (`(parts.map length).sum`). -/
theorem concat_empty_byte_len (parts : List Bytes) :
    (concatEmpty parts).length = (parts.map List.length).sum := by
  simp [concatEmpty, List.length_flatten]

/--
info: 'ZedVerify.ZirTextCodecLinear.concat_empty_byte_len' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.concat_empty_byte_len

/-- Theorem 4: `concatEmpty` is associative over chunk list concatenation. -/
theorem concat_empty_append (p1 p2 : List Bytes) :
    concatEmpty (p1 ++ p2) = concatEmpty p1 ++ concatEmpty p2 := by
  simp [concatEmpty, List.flatten_append]

/--
info: 'ZedVerify.ZirTextCodecLinear.concat_empty_append' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.concat_empty_append

/-- Theorem 5: `format_zir_type` single-pass equals iterative formatting for all inputs. -/
theorem format_zir_type_equiv (name : Bytes) (args : List Bytes) :
    formatZirTypeSinglePass name args = formatZirTypeIter name args := by
  unfold formatZirTypeSinglePass formatZirTypeIter
  split
  · rfl
  · exact concat_empty_equiv_iter _

/--
info: 'ZedVerify.ZirTextCodecLinear.format_zir_type_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.format_zir_type_equiv

/-- Theorem 6: `keypath_show` single-pass equals iterative formatting for all segment lists. -/
theorem keypath_show_equiv (segs : List Bytes) :
    keypathShowSinglePass segs = keypathShowIter segs :=
  concat_empty_equiv_iter _

/--
info: 'ZedVerify.ZirTextCodecLinear.keypath_show_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.keypath_show_equiv

/-- Theorem 7: `write_else_handle_text` single-pass equals iterative formatting. -/
theorem write_else_handle_equiv (hdr body : Bytes) :
    writeElseHandleSinglePass hdr body = writeElseHandleIter hdr body :=
  concat_empty_equiv_iter _

/--
info: 'ZedVerify.ZirTextCodecLinear.write_else_handle_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.write_else_handle_equiv

/-- Theorem 8: `write_else_handle_text` output byte length is `hdr.length + body.length + 5`. -/
theorem write_else_handle_byte_len (hdr body : Bytes) :
    (writeElseHandleSinglePass hdr body).length = hdr.length + body.length + 5 := by
  simp [writeElseHandleSinglePass, concat_empty_byte_len]
  omega

/--
info: 'ZedVerify.ZirTextCodecLinear.write_else_handle_byte_len' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.write_else_handle_byte_len

/-- Theorem 9: Empty parts list encodes to empty byte slice (`[]`). -/
theorem concat_empty_nil :
    concatEmpty [] = [] := by
  rfl

/--
info: 'ZedVerify.ZirTextCodecLinear.concat_empty_nil' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.concat_empty_nil

/-- Theorem 10: Canonical determinism — identical inputs always yield identical ZIR text bytes. -/
theorem codec_canonical_deterministic (p1 p2 : List Bytes) (h : p1 = p2) :
    concatEmpty p1 = concatEmpty p2 := by
  rw [h]

/--
info: 'ZedVerify.ZirTextCodecLinear.codec_canonical_deterministic' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.codec_canonical_deterministic

/-- Theorem 11 (Negative Control 1): Reversing non-identical parts breaks canonical output. -/
theorem neg_reversed_parts_break_canonical :
    concatEmpty [[65], [66]] ≠ concatEmpty [[66], [65]] := by
  decide

/--
info: 'ZedVerify.ZirTextCodecLinear.neg_reversed_parts_break_canonical' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.neg_reversed_parts_break_canonical

/-- Theorem 12 (Negative Control 2): Omitting separator in `keypath_show` diverges from canonical. -/
theorem neg_missing_dot_prefix_diverges :
    keypathShowSinglePass [[97], [98]] ≠ concatSep [46] [[97], [98]] := by
  decide

/--
info: 'ZedVerify.ZirTextCodecLinear.neg_missing_dot_prefix_diverges' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.neg_missing_dot_prefix_diverges

end ZedVerify.ZirTextCodecLinear
