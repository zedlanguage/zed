/-
  Wave 10 — DBSP Empty-Delta Noop Bypass, Monotonic ZBatch Sorted-Key Map,
  Memo-Cache Exact Lookup Invariance, and Zero-Realloc Replay/Merkle Codec Roundtrip (#122)
  Zero-trust Lean 4 formal soundness proofs.
-/

namespace ZedVerify.DbspEmptyDeltaMonotonic

/-- Weighted Z-set entry `(key, weight)` in a sorted `ZBatch`. -/
structure ZEntry where
  key    : Int
  weight : Int
  deriving DecidableEq, Repr

/-- Sorted `ZBatch` predicate: strictly increasing keys. -/
def isSortedBatch : List ZEntry → Prop
  | [] => True
  | [_] => True
  | e1 :: e2 :: rest => e1.key < e2.key ∧ isSortedBatch (e2 :: rest)

/-- DBSP integrator step: empty delta is a zero-cost noop bypass. -/
def dbspIntegrate (state delta : List ZEntry) : List ZEntry × Nat :=
  if delta.isEmpty then
    (state, 0)
  else
    (state ++ delta, delta.length)

/-- Monotonic key map over a `ZBatch` (preserves order without re-sorting). -/
def mapBatchKeys (f : Int → Int) (xs : List ZEntry) : List ZEntry :=
  xs.map fun e => { key := f e.key, weight := e.weight }

/-- Pure memo-cache modeled as an association list `(key, val)`. -/
def memoLookup (cache : List (Int × Int)) (k : Int) : Option Int :=
  match cache with
  | [] => none
  | (ck, cv) :: rest => if ck = k then some cv else memoLookup rest k

/-- Memo-cache consistency invariant for pure function `f`. -/
def memoSound (f : Int → Int) (cache : List (Int × Int)) : Prop :=
  ∀ k v, memoLookup cache k = some v → v = f k

/-- Memoized evaluation: cache hit returns stored value, miss computes `f k` and inserts. -/
def memoEval (f : Int → Int) (cache : List (Int × Int)) (k : Int) : Int × List (Int × Int) :=
  match memoLookup cache k with
  | some v => (v, cache)
  | none   => let v := f k; (v, (k, v) :: cache)

/-- Replay/Merkle frame record `(epoch, hashLo, hashHi)` encoded into a fixed 3-word buffer. -/
structure ReplayFrame where
  epoch  : Nat
  hashLo : Nat
  hashHi : Nat
  deriving DecidableEq, Repr

/-- Fixed-size replay frame encoder (3 words). -/
def encodeReplay (r : ReplayFrame) : List Nat :=
  [r.epoch, r.hashLo, r.hashHi]

/-- Fixed-size replay frame decoder. -/
def decodeReplay : List Nat → Option ReplayFrame
  | [e, lo, hi] => some { epoch := e, hashLo := lo, hashHi := hi }
  | _           => none

/-- Buffer write reallocation counter when pre-allocated capacity is `cap`. -/
def codecReallocs (cap needed : Nat) : Nat :=
  if needed ≤ cap then 0 else 1

/-- Theorem 1: Empty-delta DBSP integration leaves state strictly unchanged. -/
theorem dbsp_empty_delta_noop_state (state : List ZEntry) :
    (dbspIntegrate state []).1 = state := by
  rfl

/--
info: 'ZedVerify.DbspEmptyDeltaMonotonic.dbsp_empty_delta_noop_state' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DbspEmptyDeltaMonotonic.dbsp_empty_delta_noop_state

/-- Theorem 2: Empty-delta DBSP integration performs strictly 0 merge steps. -/
theorem dbsp_empty_delta_zero_work (state : List ZEntry) :
    (dbspIntegrate state []).2 = 0 := by
  rfl

/--
info: 'ZedVerify.DbspEmptyDeltaMonotonic.dbsp_empty_delta_zero_work' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DbspEmptyDeltaMonotonic.dbsp_empty_delta_zero_work

/-- Theorem 3: Strictly increasing key map preserves `ZBatch` sortedness without re-sorting. -/
theorem monotonic_map_preserves_sorted (f : Int → Int)
    (hmono : ∀ a b, a < b → f a < f b) (xs : List ZEntry)
    (hs : isSortedBatch xs) :
    isSortedBatch (mapBatchKeys f xs) := by
  induction xs with
  | nil => trivial
  | cons e1 rest ih =>
      cases rest with
      | nil => trivial
      | cons e2 tail =>
          have ⟨hlt, hrest⟩ := hs
          exact ⟨hmono e1.key e2.key hlt, ih hrest⟩

/--
info: 'ZedVerify.DbspEmptyDeltaMonotonic.monotonic_map_preserves_sorted' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DbspEmptyDeltaMonotonic.monotonic_map_preserves_sorted

/-- Theorem 4: Monotonic key map preserves exact batch length (zero dropped entries). -/
theorem monotonic_map_preserves_length (f : Int → Int) (xs : List ZEntry) :
    (mapBatchKeys f xs).length = xs.length := by
  simp [mapBatchKeys]

/--
info: 'ZedVerify.DbspEmptyDeltaMonotonic.monotonic_map_preserves_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspEmptyDeltaMonotonic.monotonic_map_preserves_length

/-- Theorem 5: Monotonic key map fusion (`map g (map f xs) = map (g ∘ f) xs`). -/
theorem monotonic_map_compose (f g : Int → Int) (xs : List ZEntry) :
    mapBatchKeys g (mapBatchKeys f xs) = mapBatchKeys (fun x => g (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
      simp [mapBatchKeys]

/--
info: 'ZedVerify.DbspEmptyDeltaMonotonic.monotonic_map_compose' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspEmptyDeltaMonotonic.monotonic_map_compose

/-- Theorem 6: Memo-cache lookup returns exact `f k` under `memoSound`. -/
theorem memo_eval_exact (f : Int → Int) (cache : List (Int × Int)) (k : Int)
    (hs : memoSound f cache) :
    (memoEval f cache k).1 = f k := by
  unfold memoEval
  cases h : memoLookup cache k with
  | none => rfl
  | some v => exact hs k v h

/--
info: 'ZedVerify.DbspEmptyDeltaMonotonic.memo_eval_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DbspEmptyDeltaMonotonic.memo_eval_exact

/-- Theorem 7: Memo-cache evaluation preserves the `memoSound` invariant on both hit and miss. -/
theorem memo_eval_preserves_sound (f : Int → Int) (cache : List (Int × Int)) (k : Int)
    (hs : memoSound f cache) :
    memoSound f (memoEval f cache k).2 := by
  unfold memoEval
  cases h : memoLookup cache k with
  | some v => exact hs
  | none =>
      intro k' v' hlk
      simp only [memoLookup] at hlk
      split at hlk
      · rename_i heq
        cases hlk
        rw [heq]
      · exact hs k' v' hlk

/--
info: 'ZedVerify.DbspEmptyDeltaMonotonic.memo_eval_preserves_sound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DbspEmptyDeltaMonotonic.memo_eval_preserves_sound

/-- Theorem 8: Replay/Merkle codec roundtrip is exact (`decodeReplay (encodeReplay r) = some r`). -/
theorem replay_codec_roundtrip (r : ReplayFrame) :
    decodeReplay (encodeReplay r) = some r := by
  rfl

/--
info: 'ZedVerify.DbspEmptyDeltaMonotonic.replay_codec_roundtrip' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspEmptyDeltaMonotonic.replay_codec_roundtrip

/-- Theorem 9: Replay/Merkle frame encoding always uses exactly 3 words. -/
theorem replay_codec_fixed_len (r : ReplayFrame) :
    (encodeReplay r).length = 3 := by
  rfl

/--
info: 'ZedVerify.DbspEmptyDeltaMonotonic.replay_codec_fixed_len' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DbspEmptyDeltaMonotonic.replay_codec_fixed_len

/-- Theorem 10: Pre-reserved buffer (`cap ≥ 3`) encodes a replay frame with strictly 0 reallocations. -/
theorem replay_codec_zero_realloc (r : ReplayFrame) (cap : Nat) (hcap : 3 ≤ cap) :
    codecReallocs cap (encodeReplay r).length = 0 := by
  simp [codecReallocs, encodeReplay, hcap]

/--
info: 'ZedVerify.DbspEmptyDeltaMonotonic.replay_codec_zero_realloc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspEmptyDeltaMonotonic.replay_codec_zero_realloc

/-- Theorem 11 (Negative Control 1): Non-empty delta does NOT take the zero-work noop bypass. -/
theorem neg_nonempty_delta_does_work (state : List ZEntry) (e : ZEntry) :
    (dbspIntegrate state [e]).2 ≠ 0 := by
  simp [dbspIntegrate]

/--
info: 'ZedVerify.DbspEmptyDeltaMonotonic.neg_nonempty_delta_does_work' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspEmptyDeltaMonotonic.neg_nonempty_delta_does_work

/-- Theorem 12 (Negative Control 2): Non-monotonic negation `(-x)` breaks `ZBatch` sortedness. -/
theorem neg_nonmonotonic_map_breaks_sorted :
    ¬ isSortedBatch (mapBatchKeys (fun x => -x) [{ key := 1, weight := 1 }, { key := 2, weight := 1 }]) := by
  simp [mapBatchKeys, isSortedBatch]

/--
info: 'ZedVerify.DbspEmptyDeltaMonotonic.neg_nonmonotonic_map_breaks_sorted' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspEmptyDeltaMonotonic.neg_nonmonotonic_map_breaks_sorted

end ZedVerify.DbspEmptyDeltaMonotonic
