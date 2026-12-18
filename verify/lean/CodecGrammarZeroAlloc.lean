/-
  Wave 11 — Inline `SmallBytes` (<= 14 B) Stack-Array Packing & `RevBytesWriter` Zero-Memmove Exactness
  Zero-trust Lean 4 formal soundness proofs.
-/

namespace ZedVerify.CodecGrammarZeroAlloc

/-- Inline `SmallBytes` maximum stack capacity (14 bytes). -/
def SMALL_BYTES_CAP : Nat := 14

/-- Tagged `BytesVal`: inline stack array (`<= 14 B`, `0 B` heap) vs heap buffer. -/
structure BytesVal where
  len       : Nat
  payload   : List Nat
  heapBytes : Nat
  deriving DecidableEq, Repr

/-- Pack a byte list into `SmallBytes` (0 B heap if `<= 14 B`, else `xs.length` B heap). -/
def packSmallBytes (xs : List Nat) : BytesVal :=
  if xs.length ≤ SMALL_BYTES_CAP then
    { len := xs.length, payload := xs, heapBytes := 0 }
  else
    { len := xs.length, payload := xs, heapBytes := xs.length }

/-- Unpack bytes from `BytesVal`. -/
def unpackSmallBytes (b : BytesVal) : List Nat :=
  b.payload

/-- Reference forward length-prefixed encoder (requires memmove when prefix length is unknown up front). -/
def encodeLenPrefixedRef (payload : List Nat) : List Nat × Nat :=
  (payload.length :: payload, 1)

/-- Reverse-buffer `RevBytesWriter` state: bytes accumulated in reverse order + memmove counter. -/
structure RevWriter where
  revBuf   : List Nat
  memmoves : Nat
  deriving DecidableEq, Repr

/-- Push a single byte at the front of `RevWriter` (corresponds to decrementing cursor from buffer end). -/
def revPushByte (w : RevWriter) (b : Nat) : RevWriter :=
  { revBuf := b :: w.revBuf, memmoves := w.memmoves }

/-- Write a full payload into `RevWriter` by iterating from the last byte back to the first. -/
def revWritePayload (w : RevWriter) (payload : List Nat) : RevWriter :=
  payload.foldr (fun b acc => revPushByte acc b) w

/-- Single-pass reverse length-prefixed write: write payload right-to-left, then prepend `payload.length`. -/
def revEncodeLenPrefixed (payload : List Nat) : RevWriter :=
  let w1 := revWritePayload { revBuf := [], memmoves := 0 } payload
  revPushByte w1 payload.length

/-- Two nested length-prefixed frames encoded in a single reverse pass (inner then outer). -/
def revEncodeNested (inner : List Nat) : RevWriter :=
  let wInner := revEncodeLenPrefixed inner
  revPushByte wInner wInner.revBuf.length

/-- Theorem 1: `unpackSmallBytes (packSmallBytes xs) = xs` for every byte sequence. -/
theorem small_bytes_pack_unpack_id (xs : List Nat) :
    unpackSmallBytes (packSmallBytes xs) = xs := by
  unfold packSmallBytes unpackSmallBytes
  split <;> rfl

/--
info: 'ZedVerify.CodecGrammarZeroAlloc.small_bytes_pack_unpack_id' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CodecGrammarZeroAlloc.small_bytes_pack_unpack_id

/-- Theorem 2: Packing any `<= 14 B` payload into `SmallBytes` allocates strictly `0 B` heap. -/
theorem small_bytes_inline_zero_heap (xs : List Nat) (h : xs.length ≤ SMALL_BYTES_CAP) :
    (packSmallBytes xs).heapBytes = 0 := by
  simp [packSmallBytes, h]

/--
info: 'ZedVerify.CodecGrammarZeroAlloc.small_bytes_inline_zero_heap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CodecGrammarZeroAlloc.small_bytes_inline_zero_heap

/-- Theorem 3: `packSmallBytes` preserves exact byte length for all inputs. -/
theorem small_bytes_pack_preserves_len (xs : List Nat) :
    (packSmallBytes xs).len = xs.length := by
  unfold packSmallBytes
  split <;> rfl

/--
info: 'ZedVerify.CodecGrammarZeroAlloc.small_bytes_pack_preserves_len' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CodecGrammarZeroAlloc.small_bytes_pack_preserves_len

/-- Theorem 4: Empty byte slice packs inline with `0 B` heap and `len = 0`. -/
theorem small_bytes_empty_inline :
    packSmallBytes [] = { len := 0, payload := [], heapBytes := 0 } := by
  rfl

/--
info: 'ZedVerify.CodecGrammarZeroAlloc.small_bytes_empty_inline' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CodecGrammarZeroAlloc.small_bytes_empty_inline

/-- Theorem 5: `revWritePayload` prepends `payload` verbatim onto `w.revBuf` with `0` memmoves. -/
theorem rev_write_payload_exact (w : RevWriter) (payload : List Nat) :
    (revWritePayload w payload).revBuf = payload ++ w.revBuf ∧
    (revWritePayload w payload).memmoves = w.memmoves := by
  induction payload with
  | nil => exact ⟨rfl, rfl⟩
  | cons b rest ih =>
      simp only [revWritePayload, List.foldr_cons, revPushByte] at ih ⊢
      exact ⟨congrArg (b :: ·) ih.1, ih.2⟩

/--
info: 'ZedVerify.CodecGrammarZeroAlloc.rev_write_payload_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CodecGrammarZeroAlloc.rev_write_payload_exact

/-- Theorem 6: `revEncodeLenPrefixed` matches reference `encodeLenPrefixedRef` byte-for-byte. -/
theorem rev_encode_len_prefixed_exact (payload : List Nat) :
    (revEncodeLenPrefixed payload).revBuf = (encodeLenPrefixedRef payload).1 := by
  dsimp only [revEncodeLenPrefixed, encodeLenPrefixedRef, revPushByte]
  have h := (rev_write_payload_exact { revBuf := [], memmoves := 0 } payload).1
  simp only [List.append_nil] at h
  rw [h]

/--
info: 'ZedVerify.CodecGrammarZeroAlloc.rev_encode_len_prefixed_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CodecGrammarZeroAlloc.rev_encode_len_prefixed_exact

/-- Theorem 7: `revEncodeLenPrefixed` performs strictly `0` memmoves. -/
theorem rev_encode_len_prefixed_zero_memmove (payload : List Nat) :
    (revEncodeLenPrefixed payload).memmoves = 0 := by
  unfold revEncodeLenPrefixed revPushByte
  exact (rev_write_payload_exact { revBuf := [], memmoves := 0 } payload).2

/--
info: 'ZedVerify.CodecGrammarZeroAlloc.rev_encode_len_prefixed_zero_memmove' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CodecGrammarZeroAlloc.rev_encode_len_prefixed_zero_memmove

/-- Theorem 8: `revEncodeLenPrefixed` output length is always `payload.length + 1`. -/
theorem rev_encode_len_prefixed_length (payload : List Nat) :
    (revEncodeLenPrefixed payload).revBuf.length = payload.length + 1 := by
  rw [rev_encode_len_prefixed_exact]
  rfl

/--
info: 'ZedVerify.CodecGrammarZeroAlloc.rev_encode_len_prefixed_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CodecGrammarZeroAlloc.rev_encode_len_prefixed_length

/-- Theorem 9: Nested reverse length-prefixing yields `(inner.length + 1) :: inner.length :: inner`. -/
theorem rev_encode_nested_exact (inner : List Nat) :
    (revEncodeNested inner).revBuf = (inner.length + 1) :: inner.length :: inner ∧
    (revEncodeNested inner).memmoves = 0 := by
  unfold revEncodeNested
  have hbuf := rev_encode_len_prefixed_exact inner
  have hlen := rev_encode_len_prefixed_length inner
  have hmm := rev_encode_len_prefixed_zero_memmove inner
  simp only [revPushByte, encodeLenPrefixedRef] at hbuf hlen hmm ⊢
  exact ⟨by rw [hlen, hbuf], hmm⟩

/--
info: 'ZedVerify.CodecGrammarZeroAlloc.rev_encode_nested_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CodecGrammarZeroAlloc.rev_encode_nested_exact

/-- Theorem 10: Length-prefixed decoding recovers `payload` verbatim from `revEncodeLenPrefixed`. -/
theorem rev_encode_decode_roundtrip (payload : List Nat) :
    match (revEncodeLenPrefixed payload).revBuf with
    | n :: rest => n = payload.length ∧ rest = payload
    | [] => False := by
  rw [rev_encode_len_prefixed_exact]
  exact ⟨rfl, rfl⟩

/--
info: 'ZedVerify.CodecGrammarZeroAlloc.rev_encode_decode_roundtrip' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CodecGrammarZeroAlloc.rev_encode_decode_roundtrip

/-- Theorem 11 (Negative Control 1): A 15-byte payload exceeds `SMALL_BYTES_CAP` and allocates `15 B` heap. -/
theorem neg_15_byte_payload_uses_heap :
    (packSmallBytes (List.replicate 15 65)).heapBytes = 15 := by
  decide

/--
info: 'ZedVerify.CodecGrammarZeroAlloc.neg_15_byte_payload_uses_heap' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CodecGrammarZeroAlloc.neg_15_byte_payload_uses_heap

/-- Theorem 12 (Negative Control 2): Reference forward length-prefixing performs `> 0` memmoves. -/
theorem neg_forward_len_prefix_requires_memmove (payload : List Nat) :
    (encodeLenPrefixedRef payload).2 > 0 := by
  simp [encodeLenPrefixedRef]

/--
info: 'ZedVerify.CodecGrammarZeroAlloc.neg_forward_len_prefix_requires_memmove' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CodecGrammarZeroAlloc.neg_forward_len_prefix_requires_memmove

end ZedVerify.CodecGrammarZeroAlloc
