/-
  ZedVerify.BuffaCodecLaws — Machine-checked Lean 4 soundness proofs for
  Protobuf / Buffa wire-format codec invariants:
  * Unsigned LEB128/varint encoding termination (`≤ 10` bytes for `u64`, exact
    `varintLen`),
  * Exact `decodeVarint (encodeVarint v ++ rest) = some (v, rest)` round-trip
    bijection and injectivity,
  * Fail-closed rejection of truncated and `> 10`-byte malformed varints,
  * Hoisted-terminator bulk packed varint soundness (`payload[end - 1] < 0x80`
    guarantees termination `≤ end` without per-byte bounds checks + negative
    control when `≥ 0x80`),
  * Reverse-buffer (`RevBytesWriter`) length-prefix emission invariance vs.
    forward two-pass size-prefixed encoding,
  * Complement-span unknown-field preservation and `S0` dead-field projection
    equivalence.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.BuffaCodecLaws

/-- Unsigned LEB128 varint encoder (terminating by strict division by `128`). -/
def encodeVarint (v : Nat) : List Nat :=
  if h : v < 128 then
    [v]
  else
    have : v / 128 < v := Nat.div_lt_self (by omega) (by decide)
    (v % 128 + 128) :: encodeVarint (v / 128)
termination_by v

/-- Exact LEB128 byte length of a natural number. -/
def varintLen (v : Nat) : Nat :=
  if h : v < 128 then
    1
  else
    have : v / 128 < v := Nat.div_lt_self (by omega) (by decide)
    1 + varintLen (v / 128)
termination_by v

/-- Fuel-bounded LEB128 decoder enforcing the `10`-byte `u64` limit and byte bounds. -/
def decodeVarintAux (bytes : List Nat) (shift acc count : Nat) : Option (Nat × List Nat) :=
  match bytes with
  | [] => none
  | b :: bs =>
    if count ≥ 10 then none
    else if b ≥ 256 then none
    else if count = 9 ∧ b > 1 then none
    else
      let acc' := acc + (b % 128) * 2 ^ shift
      if b < 128 then
        some (acc', bs)
      else
        decodeVarintAux bs (shift + 7) acc' (count + 1)

/-- Top-level `u64` LEB128 varint decoder. -/
def decodeVarint (bytes : List Nat) : Option (Nat × List Nat) :=
  decodeVarintAux bytes 0 0 0

/-- `encodeVarint` always produces exactly `varintLen v` bytes. -/
theorem encodeVarint_length_eq_varintLen (v : Nat) :
    (encodeVarint v).length = varintLen v := by
  induction v using Nat.strongRecOn with
  | ind n ih =>
    unfold encodeVarint varintLen
    split
    · rfl
    · rename_i hge
      have hlt : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
      simp only [List.length_cons, ih (n / 128) hlt]
      omega
/--
info: 'ZedVerify.BuffaCodecLaws.encodeVarint_length_eq_varintLen' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BuffaCodecLaws.encodeVarint_length_eq_varintLen

/-- Helper: `varintLen v ≤ k` whenever `v < 2 ^ (7 * k)` (`k ≥ 1`). -/
theorem varintLen_le_pow (k v : Nat) (hk : 1 ≤ k) (hv : v < 2 ^ (7 * k)) :
    varintLen v ≤ k := by
  induction k generalizing v with
  | zero => omega
  | succ k' ih =>
    unfold varintLen
    split
    · omega
    · rename_i hge
      dsimp only
      cases k' with
      | zero =>
        simp at hv
        omega
      | succ k'' =>
        have hpow : 2 ^ (7 * (k'' + 2)) = 128 * 2 ^ (7 * (k'' + 1)) := by
          have : 7 * (k'' + 2) = 7 + 7 * (k'' + 1) := by omega
          rw [this, Nat.pow_add]
        have hdiv : v / 128 < 2 ^ (7 * (k'' + 1)) := by
          rw [hpow] at hv
          exact Nat.div_lt_of_lt_mul hv
        have hrec := ih (v / 128) (by omega) hdiv
        omega
/--
info: 'ZedVerify.BuffaCodecLaws.varintLen_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BuffaCodecLaws.varintLen_le_pow

/-- Every `u64` (`v < 2^64`) encodes in at most `10` LEB128 bytes. -/
theorem encodeVarint_le10 (v : Nat) (hv : v < 2 ^ 64) :
    (encodeVarint v).length ≤ 10 := by
  rw [encodeVarint_length_eq_varintLen]
  have hv70 : v < 2 ^ (7 * 10) := by
    have : (2 ^ 64 : Nat) ≤ 2 ^ (7 * 10) := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  exact varintLen_le_pow 10 v (by decide) hv70
/--
info: 'ZedVerify.BuffaCodecLaws.encodeVarint_le10' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BuffaCodecLaws.encodeVarint_le10

/-- Every encoded varint is non-empty and its final byte is `< 0x80`. -/
theorem encodeVarint_last_lt_128 (v : Nat) :
    ∃ hne : encodeVarint v ≠ [], (encodeVarint v).getLast hne < 128 := by
  induction v using Nat.strongRecOn with
  | ind n ih =>
    unfold encodeVarint
    split
    · rename_i hlt
      exact ⟨by simp, by simpa using hlt⟩
    · rename_i hge
      have hlt : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
      rcases ih (n / 128) hlt with ⟨hne', hlast'⟩
      refine ⟨by simp, ?_⟩
      simpa [List.getLast_cons hne'] using hlast'
/--
info: 'ZedVerify.BuffaCodecLaws.encodeVarint_last_lt_128' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BuffaCodecLaws.encodeVarint_last_lt_128

/-- Generalized round-trip helper for `decodeVarintAux`. -/
theorem decodeAux_encode (v count shift acc : Nat) (rest : List Nat)
    (hcnt : count ≤ 9) (hv : v < 2 ^ (64 - 7 * count)) (hsh : shift = 7 * count) :
    decodeVarintAux (encodeVarint v ++ rest) shift acc count =
      some (acc + v * 2 ^ shift, rest) := by
  induction v using Nat.strongRecOn generalizing count shift acc with
  | ind n ih =>
    unfold encodeVarint
    split
    · rename_i hlt
      simp only [List.cons_append, List.nil_append, decodeVarintAux]
      have hnotge10 : ¬ (count ≥ 10) := by omega
      have hnotge256 : ¬ (n ≥ 256) := by omega
      have hnot9gt1 : ¬ (count = 9 ∧ n > 1) := by
        intro ⟨hc9, hgt1⟩
        subst hc9
        simp at hv
        omega
      simp only [hnotge10, hnotge256, hnot9gt1, ↓reduceIte, hlt]
      have hmod : n % 128 = n := Nat.mod_eq_of_lt hlt
      rw [hmod]
    · rename_i hge
      dsimp only
      have hltdiv : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
      have hc_lt9 : count < 9 := by
        cases Nat.lt_or_ge count 9 with
        | inl h => exact h
        | inr h =>
          have hc9 : count = 9 := by omega
          subst hc9
          simp at hv
          omega
      simp only [List.cons_append, decodeVarintAux]
      have hnotge10 : ¬ (count ≥ 10) := by omega
      have hnotge256 : ¬ (n % 128 + 128 ≥ 256) := by omega
      have hnot9gt1 : ¬ (count = 9 ∧ n % 128 + 128 > 1) := by omega
      have hnotlt128 : ¬ (n % 128 + 128 < 128) := by omega
      simp only [hnotge10, hnotge256, hnot9gt1, hnotlt128, ↓reduceIte]
      have hpow : 2 ^ (64 - 7 * count) = 128 * 2 ^ (64 - 7 * (count + 1)) := by
        have : 64 - 7 * count = 7 + (64 - 7 * (count + 1)) := by omega
        rw [this, Nat.pow_add]
      have hdiv_bound : n / 128 < 2 ^ (64 - 7 * (count + 1)) := by
        rw [hpow] at hv
        exact Nat.div_lt_of_lt_mul hv
      have hmod128 : (n % 128 + 128) % 128 = n % 128 := by omega
      rw [hmod128]
      rw [ih (n / 128) hltdiv (count + 1) (shift + 7)
            (acc + n % 128 * 2 ^ shift) (by omega) hdiv_bound (by omega)]
      congr 1
      have hpow_sh : 2 ^ (shift + 7) = 128 * 2 ^ shift := by
        rw [Nat.pow_add, Nat.mul_comm]
      have hdm : 128 * (n / 128) + n % 128 = n := Nat.div_add_mod n 128
      have hring :
          acc + n % 128 * 2 ^ shift + n / 128 * 2 ^ (shift + 7) =
          acc + n * 2 ^ shift := by
        rw [hpow_sh]
        have h1 : n / 128 * (128 * 2 ^ shift) = (128 * (n / 128)) * 2 ^ shift := by
          rw [Nat.mul_comm (n / 128) (128 * 2 ^ shift), Nat.mul_assoc,
              Nat.mul_comm (2 ^ shift) (n / 128), ← Nat.mul_assoc]
        rw [h1, Nat.add_assoc, ← Nat.add_mul, Nat.add_comm (n % 128), hdm]
      rw [hring]
/--
info: 'ZedVerify.BuffaCodecLaws.decodeAux_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BuffaCodecLaws.decodeAux_encode

/-- Exact round-trip bijection: `decodeVarint (encodeVarint v ++ rest) = some (v, rest)`. -/
theorem decodeVarint_encodeVarint_roundtrip (v : Nat) (rest : List Nat) (hv : v < 2 ^ 64) :
    decodeVarint (encodeVarint v ++ rest) = some (v, rest) := by
  unfold decodeVarint
  have h := decodeAux_encode v 0 0 0 rest (by decide) (by simpa using hv) rfl
  simpa using h
/--
info: 'ZedVerify.BuffaCodecLaws.decodeVarint_encodeVarint_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BuffaCodecLaws.decodeVarint_encodeVarint_roundtrip

/-- Injectivity of `encodeVarint` on `u64` values. -/
theorem varint_injective (v1 v2 : Nat) (h1 : v1 < 2 ^ 64) (h2 : v2 < 2 ^ 64)
    (heq : encodeVarint v1 = encodeVarint v2) : v1 = v2 := by
  have hd1 := decodeVarint_encodeVarint_roundtrip v1 [] h1
  have hd2 := decodeVarint_encodeVarint_roundtrip v2 [] h2
  rw [List.append_nil] at hd1 hd2
  rw [heq] at hd1
  rw [hd1] at hd2
  injection hd2 with hp
  injection hp
/--
info: 'ZedVerify.BuffaCodecLaws.varint_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BuffaCodecLaws.varint_injective

/-- Fail-closed: empty input is rejected. -/
theorem decodeVarint_empty_none : decodeVarint [] = none := by
  rfl
/--
info: 'ZedVerify.BuffaCodecLaws.decodeVarint_empty_none' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BuffaCodecLaws.decodeVarint_empty_none

/-- Fail-closed: truncated varints (all continuation bytes `≥ 0x80`) return `none`. -/
theorem decodeVarint_truncated_none (bs : List Nat)
    (hall : ∀ b ∈ bs, 128 ≤ b) : decodeVarint bs = none := by
  suffices ∀ shift acc count, decodeVarintAux bs shift acc count = none from this 0 0 0
  induction bs with
  | nil => intro _ _ _; rfl
  | cons b rest ih =>
    intro shift acc count
    have hb : 128 ≤ b := hall b (by simp)
    have hrest : ∀ x ∈ rest, 128 ≤ x := fun x hx => hall x (by simp [hx])
    unfold decodeVarintAux
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · have hnotlt : ¬ (b < 128) := by omega
          simp only [hnotlt, ↓reduceIte]
          exact ih hrest (shift + 7) (acc + b % 128 * 2 ^ shift) (count + 1)
/--
info: 'ZedVerify.BuffaCodecLaws.decodeVarint_truncated_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BuffaCodecLaws.decodeVarint_truncated_none

/-- Fail-closed: any `> 10`-byte sequence starting with `10` continuation bytes returns `none`. -/
theorem decodeVarint_overlong_none (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat) (tail : List Nat)
    (h0 : 128 ≤ b0) (h1 : 128 ≤ b1) (h2 : 128 ≤ b2) (h3 : 128 ≤ b3) (h4 : 128 ≤ b4)
    (h5 : 128 ≤ b5) (h6 : 128 ≤ b6) (h7 : 128 ≤ b7) (h8 : 128 ≤ b8) (h9 : 128 ≤ b9) :
    decodeVarint (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: tail) = none := by
  have step : ∀ (b : Nat) (xs : List Nat) (sh ac c : Nat),
      128 ≤ b →
      (decodeVarintAux xs (sh + 7) (ac + b % 128 * 2 ^ sh) (c + 1) = none) →
      decodeVarintAux (b :: xs) sh ac c = none := by
    intro b xs sh ac c hb hnext
    unfold decodeVarintAux
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · have hnotlt : ¬ (b < 128) := by omega
          simp only [hnotlt, ↓reduceIte]
          exact hnext
  unfold decodeVarint
  apply step b0 _ 0 0 0 h0
  apply step b1 _ _ _ 1 h1
  apply step b2 _ _ _ 2 h2
  apply step b3 _ _ _ 3 h3
  apply step b4 _ _ _ 4 h4
  apply step b5 _ _ _ 5 h5
  apply step b6 _ _ _ 6 h6
  apply step b7 _ _ _ 7 h7
  apply step b8 _ _ _ 8 h8
  unfold decodeVarintAux
  split
  · rfl
  · split
    · rfl
    · have h9gt : (9 : Nat) = 9 ∧ b9 > 1 := ⟨rfl, by omega⟩
      simp [h9gt]
/--
info: 'ZedVerify.BuffaCodecLaws.decodeVarint_overlong_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BuffaCodecLaws.decodeVarint_overlong_none

/-- Unchecked varint terminator scanner returning steps consumed (`1`-based end offset). -/
def scanTerminator : List Nat → Option Nat
  | [] => none
  | b :: bs =>
    if b < 128 then some 1
    else (scanTerminator bs).map (· + 1)

/-- Hoisted-terminator soundness: `last < 0x80` guarantees termination within `bs.length`. -/
theorem hoisted_terminator_bounded (bs : List Nat) (hne : bs ≠ [])
    (hlast : bs.getLast hne < 128) :
    ∃ k, scanTerminator bs = some k ∧ 1 ≤ k ∧ k ≤ bs.length := by
  induction bs with
  | nil => contradiction
  | cons b rest ih =>
    unfold scanTerminator
    split
    · exact ⟨1, rfl, by decide, by simp⟩
    · rename_i hge
      cases rest with
      | nil =>
        simp at hlast
        omega
      | cons b2 rest2 =>
        have hne' : b2 :: rest2 ≠ [] := by simp
        have hlast' : (b2 :: rest2).getLast hne' < 128 := by
          simpa [List.getLast_cons hne'] using hlast
        rcases ih hne' hlast' with ⟨k, hscan, hge1, hle⟩
        refine ⟨k + 1, by simp [hscan], by omega, ?_⟩
        simp only [List.length_cons] at *
        omega
/--
info: 'ZedVerify.BuffaCodecLaws.hoisted_terminator_bounded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BuffaCodecLaws.hoisted_terminator_bounded

/-- Negative control: if `last ≥ 0x80` (all continuation bytes), unchecked scan overflows. -/
theorem hoisted_terminator_negative_control :
    let bad := [0x81, 0x82, 0x83]
    bad.getLast (by decide) ≥ 128 ∧ scanTerminator bad = none := by
  decide
/--
info: 'ZedVerify.BuffaCodecLaws.hoisted_terminator_negative_control' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BuffaCodecLaws.hoisted_terminator_negative_control

/-- Forward two-pass length-prefixed encoding: compute length, emit varint, then payload. -/
def encodeLenPrefixedFwd (payload : List Nat) : List Nat :=
  encodeVarint payload.length ++ payload

/-- Reverse-buffer writer (`RevBytesWriter`) storing written suffix in reverse order. -/
structure RevBytesWriter where
  revBuf : List Nat
  deriving DecidableEq

/-- Prepend a forward byte slice before existing suffix by appending reversed bytes. -/
def RevBytesWriter.pushSlice (w : RevBytesWriter) (bytes : List Nat) : RevBytesWriter :=
  ⟨w.revBuf ++ bytes.reverse⟩

/-- Materialize `RevBytesWriter` into a forward byte slice. -/
def RevBytesWriter.finish (w : RevBytesWriter) : List Nat :=
  w.revBuf.reverse

/-- Single-pass reverse emission: write payload first, then prepend its length varint. -/
def revEmitLenPrefixed (w : RevBytesWriter) (payload : List Nat) : RevBytesWriter :=
  let w1 := w.pushSlice payload
  w1.pushSlice (encodeVarint payload.length)

/-- Reverse-buffer length-prefix emission equals forward two-pass encoding verbatim. -/
theorem rev_bytes_writer_eq_fwd_two_pass (payload : List Nat) :
    (revEmitLenPrefixed ⟨[]⟩ payload).finish = encodeLenPrefixedFwd payload := by
  unfold revEmitLenPrefixed RevBytesWriter.pushSlice RevBytesWriter.finish encodeLenPrefixedFwd
  simp [List.reverse_append]
/--
info: 'ZedVerify.BuffaCodecLaws.rev_bytes_writer_eq_fwd_two_pass' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BuffaCodecLaws.rev_bytes_writer_eq_fwd_two_pass

/-- Nested reverse emission commutes with forward concatenation into an existing suffix. -/
theorem rev_bytes_writer_nested_invariant (w : RevBytesWriter) (payload : List Nat) :
    (revEmitLenPrefixed w payload).finish = encodeLenPrefixedFwd payload ++ w.finish := by
  unfold revEmitLenPrefixed RevBytesWriter.pushSlice RevBytesWriter.finish encodeLenPrefixedFwd
  simp [List.reverse_append, List.append_assoc]
/--
info: 'ZedVerify.BuffaCodecLaws.rev_bytes_writer_nested_invariant' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BuffaCodecLaws.rev_bytes_writer_nested_invariant

/-- Wire-level protobuf field record `(fieldNumber, rawBytes)`. -/
structure FieldRec where
  fieldNum : Nat
  raw : List Nat
  deriving DecidableEq

/-- Complement-span extractor retaining all unknown fields in wire order. -/
def extractUnknown (isKnown : Nat → Bool) (fs : List FieldRec) : List FieldRec :=
  fs.filter (fun f => !(isKnown f.fieldNum))

/-- Complement-span unknown-field preservation across re-encoding with known fields. -/
theorem complement_span_preserves_unknown_fields
    (isKnown : Nat → Bool) (known unknown : List FieldRec)
    (hk : ∀ f ∈ known, isKnown f.fieldNum = true)
    (hu : ∀ f ∈ unknown, isKnown f.fieldNum = false) :
    extractUnknown isKnown (known ++ unknown) = unknown := by
  unfold extractUnknown
  rw [List.filter_append]
  have hkf : known.filter (fun f => !(isKnown f.fieldNum)) = [] := by
    induction known with
    | nil => rfl
    | cons x xs ih =>
      have hx : isKnown x.fieldNum = true := hk x (by simp)
      have hxs : ∀ f ∈ xs, isKnown f.fieldNum = true := fun f hf => hk f (by simp [hf])
      simp [hx, ih hxs]
  have huf : unknown.filter (fun f => !(isKnown f.fieldNum)) = unknown := by
    induction unknown with
    | nil => rfl
    | cons x xs ih =>
      have hx : isKnown x.fieldNum = false := hu x (by simp)
      have hxs : ∀ f ∈ xs, isKnown f.fieldNum = false := fun f hf => hu f (by simp [hf])
      simp [hx, ih hxs]
  rw [hkf, huf, List.nil_append]
/--
info: 'ZedVerify.BuffaCodecLaws.complement_span_preserves_unknown_fields' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BuffaCodecLaws.complement_span_preserves_unknown_fields

/-- `S0` dead-field projection keeping only fields observed by the consumer. -/
def projectLive (isLive : Nat → Bool) (fs : List FieldRec) : List FieldRec :=
  fs.filter (fun f => isLive f.fieldNum)

/-- First-match field lookup on a wire stream. -/
def findField (tag : Nat) (fs : List FieldRec) : Option (List Nat) :=
  (fs.find? (fun f => f.fieldNum == tag)).map (·.raw)

/-- `S0` dead-field projection preserves `findField` for every live tag. -/
theorem s0_dead_field_proj (isLive : Nat → Bool) (fs : List FieldRec)
    (tag : Nat) (hlive : isLive tag = true) :
    findField tag (projectLive isLive fs) = findField tag fs := by
  unfold findField projectLive
  congr 1
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    by_cases htag : f.fieldNum = tag
    · subst htag
      simp [hlive]
    · have hne : (f.fieldNum == tag) = false := beq_false_of_ne htag
      cases hfl : isLive f.fieldNum <;> simp [hfl, hne, ih]
/--
info: 'ZedVerify.BuffaCodecLaws.s0_dead_field_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BuffaCodecLaws.s0_dead_field_proj

end ZedVerify.BuffaCodecLaws
