/-
  Wave 10 — 128-Byte ASCII Block-Scan LineIndex & BiMap Bijection Soundness (#123)
  Zero-trust Lean 4 formal soundness proofs.
-/

namespace ZedVerify.LineIndexBimapSoundness

/-- Byte-by-byte newline counter (`0x0A = 10`). -/
def countNewlines (xs : List Nat) : Nat :=
  (xs.filter (fun b => decide (b = 10))).length

/-- 128-byte block-scan newline counter (splits one 128-byte block plus tail). -/
def countNewlinesBlock (blockSize : Nat) (xs : List Nat) : Nat :=
  countNewlines (xs.take blockSize) + countNewlines (xs.drop blockSize)

/-- 1-indexed `(line, col)` coordinate for a byte offset given `lineStart ≤ offset`. -/
structure LineCol where
  line : Nat
  col  : Nat
  deriving DecidableEq, Repr

/-- Convert byte offset into `(line, col)` given current line index and line start offset. -/
def byteToLineCol (lineIdx lineStart offset : Nat) : LineCol :=
  { line := lineIdx, col := offset - lineStart }

/-- Pure ASCII predicate: every byte is `< 128` (so UTF-8 char column equals byte column). -/
def isAsciiByte (b : Nat) : Bool :=
  decide (b < 128)

/-- UTF-8 character width in bytes for a single ASCII byte (`< 128` => `1` byte/char). -/
def utf8CharCount (xs : List Nat) : Nat :=
  (xs.filter (fun b => decide (¬ (128 ≤ b ∧ b < 192)))).length

/-- BiMap diagnostic error codes matching `E_DUP_BIMAP_KEY` and `E_DUP_BIMAP_VAL`. -/
inductive BiMapErr where
  | dupKey
  | dupVal
  deriving DecidableEq, Repr

/-- Finite `BiMap` modeled as a list of `(key, val)` pairs. -/
abbrev BiMap := List (Nat × Nat)

/-- Forward key lookup in `BiMap`. -/
def bimapFwd (m : BiMap) (k : Nat) : Option Nat :=
  match m with
  | [] => none
  | (mk, mv) :: rest => if mk = k then some mv else bimapFwd rest k

/-- Reverse value lookup in `BiMap`. -/
def bimapRev (m : BiMap) (v : Nat) : Option Nat :=
  match m with
  | [] => none
  | (mk, mv) :: rest => if mv = v then some mk else bimapRev rest v

/-- Checked `BiMap` insertion enforcing unique keys (`E_DUP_BIMAP_KEY`) and unique values (`E_DUP_BIMAP_VAL`). -/
def bimapInsert (m : BiMap) (k v : Nat) : Except BiMapErr BiMap :=
  match bimapFwd m k with
  | some _ => Except.error BiMapErr.dupKey
  | none =>
      match bimapRev m v with
      | some _ => Except.error BiMapErr.dupVal
      | none   => Except.ok ((k, v) :: m)

/-- Bijection invariant: forward and reverse lookups are mutual inverses. -/
def isBijective (m : BiMap) : Prop :=
  (∀ k v, bimapFwd m k = some v → bimapRev m v = some k) ∧
  (∀ k v, bimapRev m v = some k → bimapFwd m k = some v)

/-- Theorem 1: 128-byte block-scan newline count equals exact byte-by-byte newline count. -/
theorem block_scan_128_eq_byte_scan (xs : List Nat) :
    countNewlinesBlock 128 xs = countNewlines xs := by
  unfold countNewlinesBlock countNewlines
  rw [← List.length_append, ← List.filter_append, List.take_append_drop]

/--
info: 'ZedVerify.LineIndexBimapSoundness.block_scan_128_eq_byte_scan' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LineIndexBimapSoundness.block_scan_128_eq_byte_scan

/-- Theorem 2: General block-size newline scan is exact for any block width `B`. -/
theorem block_scan_any_width_exact (B : Nat) (xs : List Nat) :
    countNewlinesBlock B xs = countNewlines xs := by
  unfold countNewlinesBlock countNewlines
  rw [← List.length_append, ← List.filter_append, List.take_append_drop]

/--
info: 'ZedVerify.LineIndexBimapSoundness.block_scan_any_width_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LineIndexBimapSoundness.block_scan_any_width_exact

/-- Theorem 3: `byteToLineCol` reconstructs exact byte offset (`lineStart + col = offset`). -/
theorem line_col_reconstruct_offset (lineIdx lineStart offset : Nat) (h : lineStart ≤ offset) :
    lineStart + (byteToLineCol lineIdx lineStart offset).col = offset := by
  simp only [byteToLineCol]
  omega

/--
info: 'ZedVerify.LineIndexBimapSoundness.line_col_reconstruct_offset' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LineIndexBimapSoundness.line_col_reconstruct_offset

/-- Theorem 4: `byteToLineCol` column is monotone in byte offset within the same line. -/
theorem line_col_monotone (lineIdx lineStart o1 o2 : Nat)
    (h1 : lineStart ≤ o1) (h12 : o1 ≤ o2) :
    (byteToLineCol lineIdx lineStart o1).col ≤ (byteToLineCol lineIdx lineStart o2).col := by
  simp only [byteToLineCol]
  omega

/--
info: 'ZedVerify.LineIndexBimapSoundness.line_col_monotone' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LineIndexBimapSoundness.line_col_monotone

/-- Theorem 5: On pure ASCII slices (`∀ b ∈ xs, b < 128`), UTF-8 char count equals byte length. -/
theorem ascii_utf8_char_count_eq_len (xs : List Nat) (hascii : ∀ b ∈ xs, b < 128) :
    utf8CharCount xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
      have hb : b < 128 := hascii b List.mem_cons_self
      have hrest : ∀ c ∈ rest, c < 128 := fun c hc => hascii c (List.mem_cons_of_mem b hc)
      have hpred : decide (¬ (128 ≤ b ∧ b < 192)) = true := by
        simp only [decide_eq_true_eq]
        omega
      simp only [utf8CharCount, List.filter_cons, hpred, ↓reduceIte, List.length_cons]
      have hrec := ih hrest
      simp only [utf8CharCount] at hrec
      omega

/--
info: 'ZedVerify.LineIndexBimapSoundness.ascii_utf8_char_count_eq_len' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LineIndexBimapSoundness.ascii_utf8_char_count_eq_len

/-- Theorem 6: Empty `BiMap` satisfies the bijection invariant. -/
theorem bimap_empty_bijective :
    isBijective [] := by
  constructor <;> (intro k v h; simp [bimapFwd, bimapRev] at h)

/--
info: 'ZedVerify.LineIndexBimapSoundness.bimap_empty_bijective' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LineIndexBimapSoundness.bimap_empty_bijective

/-- Theorem 7: `bimapInsert` rejects duplicate keys with `E_DUP_BIMAP_KEY`. -/
theorem bimap_rejects_dup_key (m : BiMap) (k v v0 : Nat) (h : bimapFwd m k = some v0) :
    bimapInsert m k v = Except.error BiMapErr.dupKey := by
  simp [bimapInsert, h]

/--
info: 'ZedVerify.LineIndexBimapSoundness.bimap_rejects_dup_key' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LineIndexBimapSoundness.bimap_rejects_dup_key

/-- Theorem 8: `bimapInsert` rejects duplicate values with `E_DUP_BIMAP_VAL`. -/
theorem bimap_rejects_dup_val (m : BiMap) (k v k0 : Nat)
    (hk : bimapFwd m k = none) (hv : bimapRev m v = some k0) :
    bimapInsert m k v = Except.error BiMapErr.dupVal := by
  simp [bimapInsert, hk, hv]

/--
info: 'ZedVerify.LineIndexBimapSoundness.bimap_rejects_dup_val' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LineIndexBimapSoundness.bimap_rejects_dup_val

/-- Theorem 9: Successful `bimapInsert` preserves the `BiMap` bijection invariant. -/
theorem bimap_insert_preserves_bijection (m m' : BiMap) (k v : Nat)
    (hb : isBijective m) (hok : bimapInsert m k v = Except.ok m') :
    isBijective m' := by
  unfold bimapInsert at hok
  cases hfk : bimapFwd m k with
  | some _ => simp [hfk] at hok
  | none =>
      simp only [hfk] at hok
      cases hrv : bimapRev m v with
      | some _ => simp [hrv] at hok
      | none =>
          simp only [hrv, Except.ok.injEq] at hok
          subst hok
          constructor
          · intro k' v' hfwd
            simp only [bimapFwd] at hfwd
            split at hfwd
            · rename_i heq
              cases hfwd
              simp [bimapRev, heq]
            · rename_i hne
              have hrev := hb.1 k' v' hfwd
              have hvne : v ≠ v' := by
                intro hveq
                rw [hveq, hrev] at hrv
                cases hrv
              simp [bimapRev, hvne, hrev]
          · intro k' v' hrev
            simp only [bimapRev] at hrev
            split at hrev
            · rename_i heq
              cases hrev
              simp [bimapFwd, heq]
            · rename_i hne
              have hfwd := hb.2 k' v' hrev
              have hkne : k ≠ k' := by
                intro hkeq
                rw [hkeq, hfwd] at hfk
                cases hfk
              simp [bimapFwd, hkne, hfwd]

/--
info: 'ZedVerify.LineIndexBimapSoundness.bimap_insert_preserves_bijection' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LineIndexBimapSoundness.bimap_insert_preserves_bijection

/-- Theorem 10: Newly inserted `(k, v)` roundtrips immediately through `bimapFwd` and `bimapRev`. -/
theorem bimap_insert_lookup_self (m m' : BiMap) (k v : Nat)
    (hok : bimapInsert m k v = Except.ok m') :
    bimapFwd m' k = some v ∧ bimapRev m' v = some k := by
  unfold bimapInsert at hok
  cases hfk : bimapFwd m k with
  | some _ => simp [hfk] at hok
  | none =>
      simp only [hfk] at hok
      cases hrv : bimapRev m v with
      | some _ => simp [hrv] at hok
      | none =>
          simp only [hrv, Except.ok.injEq] at hok
          subst hok
          simp [bimapFwd, bimapRev]

/--
info: 'ZedVerify.LineIndexBimapSoundness.bimap_insert_lookup_self' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LineIndexBimapSoundness.bimap_insert_lookup_self

/-- Theorem 11 (Negative Control 1): Inserting duplicate key `1` into `[(1, 10)]` triggers `dupKey`. -/
theorem neg_bimap_dup_key_rejected :
    bimapInsert [(1, 10)] 1 20 = Except.error BiMapErr.dupKey := by
  rfl

/--
info: 'ZedVerify.LineIndexBimapSoundness.neg_bimap_dup_key_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LineIndexBimapSoundness.neg_bimap_dup_key_rejected

/-- Theorem 12 (Negative Control 2): Inserting duplicate value `10` into `[(1, 10)]` triggers `dupVal`. -/
theorem neg_bimap_dup_val_rejected :
    bimapInsert [(1, 10)] 2 10 = Except.error BiMapErr.dupVal := by
  rfl

/--
info: 'ZedVerify.LineIndexBimapSoundness.neg_bimap_dup_val_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LineIndexBimapSoundness.neg_bimap_dup_val_rejected

end ZedVerify.LineIndexBimapSoundness
