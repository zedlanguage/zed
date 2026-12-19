/-
  ZedVerify.UmpWave3Soundness — Machine-checked Lean 4 (`--trust=0`) soundness proofs
  for the Wave 3 UMP/RC P0 compiler & runtime invariants:
  1. `!value_may_be_atom` necessity and sufficiency for borrowed-read
     `StaticCard::Unique` preservation (`memory_plan_classify.rs`, `prim_meta.rs`,
     `unique_alias.rs`),
  2. `DEAD_SLAB_FLAG` (`0x2000`) + bit-62 tagged intrusive freelist double-free / UAF
     detection and inline RC ceiling (`1 << 62`) soundness (`rc_fast.rs`,
     `region_arena.rs`, `ssa_flat_mut.rs`),
  3. `RegionArena` `reg_results` escape rejection soundness in `admit_comp`
     (`ssa_ump_arena.rs`),
  4. `apply_alias_facts` `Unique` sanitization and conflicting-use downgrade soundness
     (`rc_alias.rs`, `unique_alias.rs`, `ump_rc_spec_pass.rs`).

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`), with zero
  `sorry`, `admit`, `axiom`, `unsafe`, `@[implemented_by]`, `@[extern]`, `partial`,
  or `opaque`, and `#print axioms` guarded on every theorem.
-/

namespace ZedVerify.UmpWave3Soundness

/-! ### 1. `!value_may_be_atom` Necessity & Sufficiency for Borrowed-Read `StaticCard::Unique` -/

/-- Static ZIR type representation relevant to failure-atom propagation. -/
inductive ZirTy where
  | int
  | bytes
  | record
  | array
  | tuple
  | atom (tag : Nat)
  | unknown
  | union (arms : List ZirTy)
  deriving Repr

/-- Value origin classification matching `prim_meta::value_may_be_atom`. -/
inductive ValOrigin where
  | freshAlloc
  | atomWrap
  | constAtom
  | param
  | other
  deriving DecidableEq, Repr

/-- Value descriptor combining origin and optional static `EdgeFact` type. -/
structure ValDesc where
  origin : ValOrigin
  fact : Option ZirTy
  deriving Repr

-- Structural check mirroring the iterative worklist in `value_may_be_atom`.
mutual
  /-- Returns `true` iff `ZirTy` admits an `Atom` or `Unknown` (including inside `Union`). -/
  def tyMayBeAtom : ZirTy → Bool
    | .atom _ => true
    | .unknown => true
    | .union arms => tyListMayBeAtom arms
    | _ => false

  /-- Helper over `Union` arm lists. -/
  def tyListMayBeAtom : List ZirTy → Bool
    | [] => false
    | t :: rest => tyMayBeAtom t || tyListMayBeAtom rest
end

/-- Exact mirror of `prim_meta::value_may_be_atom` and `unique_alias::value_may_be_atom`. -/
def valueMayBeAtom (v : ValDesc) : Bool :=
  match v.origin with
  | .atomWrap => true
  | .constAtom => true
  | _ =>
      match v.fact with
      | none => true
      | some ty => tyMayBeAtom ty

/-- Dynamic runtime value classification. -/
inductive RtVal where
  | scalar
  | heapNonAtom
  | payloadAtom (tag : Nat)
  deriving DecidableEq, Repr

-- Runtime value-to-static-type soundness relation.
mutual
  /-- Runtime value `rv` inhabits static type `ty`. -/
  def valMatchesTy : RtVal → ZirTy → Prop
    | .scalar, .int => True
    | .heapNonAtom, .bytes => True
    | .heapNonAtom, .record => True
    | .heapNonAtom, .array => True
    | .heapNonAtom, .tuple => True
    | .payloadAtom t, .atom t' => t = t'
    | _, .unknown => True
    | rv, .union arms => valMatchesAny rv arms
    | _, _ => False

  /-- Runtime value `rv` inhabits at least one arm in a `Union` list. -/
  def valMatchesAny : RtVal → List ZirTy → Prop
    | _, [] => False
    | rv, t :: rest => valMatchesTy rv t ∨ valMatchesAny rv rest
end

/-- Borrowed-read primitive operations classified in `memory_plan_classify.rs`. -/
inductive BorrowPrimOp where
  | eq | ne | atomIs | isAnyAtom | atomTag
  | recordGet | arrayLen | arrayGet | tupleGet
  | mapLen | mapGet | lt | le | gt | ge | bytesLen | strLen
  deriving DecidableEq, Repr

/-- Ops that inspect or compare without retaining/propagating failure atoms. -/
def isNonPropagatingOp : BorrowPrimOp → Bool
  | .eq | .ne | .atomIs | .isAnyAtom | .atomTag => true
  | _ => false

/-- Exact Wave 3 mirror of `memory_plan_classify::prim_borrowed_slot_may_retain`. -/
def primBorrowedSlotMayRetain (op : BorrowPrimOp) (v : ValDesc) : Bool :=
  if isNonPropagatingOp op then false else valueMayBeAtom v

/-- Pre-Wave-3 buggy classifier that omitted `!value_may_be_atom` on borrowed reads. -/
def primBorrowedSlotMayRetainBuggy (_op : BorrowPrimOp) (_v : ValDesc) : Bool :=
  false

/-- Runtime reference count transition for a borrowed-read call:
    failure-atom-propagating ops call `propagate_borrowed_atoms` (`inc_rc`) on payloaded atoms. -/
def stepBorrowedReadRc (op : BorrowPrimOp) (rv : RtVal) (rc : Nat) : Nat :=
  match isNonPropagatingOp op, rv with
  | false, .payloadAtom _ => rc + 1
  | _, _ => rc

/-- Static uniqueness cardinality (`StaticCard`). -/
inductive StaticCard where
  | unique
  | borrowed
  | dynamic
  | scalar
  deriving DecidableEq, Repr

/-- Abstract transfer of `StaticCard` across a borrowed read. -/
def cardAfterBorrowedRead (mayRetain : Bool) (c : StaticCard) : StaticCard :=
  if mayRetain then .dynamic else c

/-- Safety predicate required by `drop_unique`: `StaticCard::Unique` implies `rc == 1`. -/
def dropUniqueSafe (c : StaticCard) (runtimeRc : Nat) : Prop :=
  c = .unique → runtimeRc = 1

/-- Structural soundness: `tyMayBeAtom ty = false` excludes every runtime `payloadAtom`,
    including across arbitrary nested `Union` trees. -/
theorem tyMayBeAtom_false_excludes_atom (ty : ZirTy) :
    ∀ (t : Nat), tyMayBeAtom ty = false → ¬ valMatchesTy (.payloadAtom t) ty := by
  refine ZirTy.rec
    (motive_1 := fun ty => ∀ t, tyMayBeAtom ty = false → ¬ valMatchesTy (.payloadAtom t) ty)
    (motive_2 := fun arms => ∀ t,
      tyListMayBeAtom arms = false → ¬ valMatchesAny (.payloadAtom t) arms)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ty
  · intro _ _ h; exact h
  · intro _ _ h; exact h
  · intro _ _ h; exact h
  · intro _ _ h; exact h
  · intro _ _ h; exact h
  · intro _ _ h; simp [tyMayBeAtom] at h
  · intro _ h; simp [tyMayBeAtom] at h
  · intro arms ih t h hmatch; exact ih t h hmatch
  · intro _ _ h; exact h
  · intro hd tl ihHd ihTl t h hmatch
    simp [tyListMayBeAtom] at h
    cases hmatch with
    | inl hm => exact ihHd t h.1 hm
    | inr hm => exact ihTl t h.2 hm

/--
info: 'ZedVerify.UmpWave3Soundness.tyMayBeAtom_false_excludes_atom' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.tyMayBeAtom_false_excludes_atom

/-- Structural characterization of `valueMayBeAtom v = false`. -/
theorem valueMayBeAtom_false_spec (v : ValDesc) (h : valueMayBeAtom v = false) :
    v.origin ≠ .atomWrap ∧ v.origin ≠ .constAtom ∧
      ∃ ty, v.fact = some ty ∧ tyMayBeAtom ty = false := by
  cases ho : v.origin with
  | atomWrap => simp [valueMayBeAtom, ho] at h
  | constAtom => simp [valueMayBeAtom, ho] at h
  | freshAlloc =>
      cases hf : v.fact with
      | none => simp [valueMayBeAtom, ho, hf] at h
      | some ty =>
          simp [valueMayBeAtom, ho, hf] at h
          exact ⟨by decide, by decide, ty, rfl, h⟩
  | param =>
      cases hf : v.fact with
      | none => simp [valueMayBeAtom, ho, hf] at h
      | some ty =>
          simp [valueMayBeAtom, ho, hf] at h
          exact ⟨by decide, by decide, ty, rfl, h⟩
  | other =>
      cases hf : v.fact with
      | none => simp [valueMayBeAtom, ho, hf] at h
      | some ty =>
          simp [valueMayBeAtom, ho, hf] at h
          exact ⟨by decide, by decide, ty, rfl, h⟩

/--
info: 'ZedVerify.UmpWave3Soundness.valueMayBeAtom_false_spec' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.valueMayBeAtom_false_spec

/-- Sufficiency: when `primBorrowedSlotMayRetain op v = false` and `rv` is well-typed
    against `v.fact`, a borrowed read on a `rc = 1` value preserves `rc = 1` and
    `dropUniqueSafe` for `StaticCard::Unique`. -/
theorem borrowedRead_unique_preservation_sufficient
    (op : BorrowPrimOp) (v : ValDesc) (rv : RtVal)
    (hNoRetain : primBorrowedSlotMayRetain op v = false)
    (hTyped : ∀ ty, v.fact = some ty → valMatchesTy rv ty) :
    stepBorrowedReadRc op rv 1 = 1 ∧
      dropUniqueSafe (cardAfterBorrowedRead (primBorrowedSlotMayRetain op v) .unique)
        (stepBorrowedReadRc op rv 1) := by
  cases hnp : isNonPropagatingOp op with
  | true =>
      simp [stepBorrowedReadRc, hnp, hNoRetain, cardAfterBorrowedRead, dropUniqueSafe]
  | false =>
      have hNotAtom : valueMayBeAtom v = false := by
        simpa [primBorrowedSlotMayRetain, hnp] using hNoRetain
      obtain ⟨_, _, ty, hfact, hty⟩ := valueMayBeAtom_false_spec v hNotAtom
      have hmatch := hTyped ty hfact
      cases rv with
      | scalar =>
          simp [stepBorrowedReadRc, hnp, hNoRetain, cardAfterBorrowedRead, dropUniqueSafe]
      | heapNonAtom =>
          simp [stepBorrowedReadRc, hnp, hNoRetain, cardAfterBorrowedRead, dropUniqueSafe]
      | payloadAtom t =>
          exact absurd hmatch (tyMayBeAtom_false_excludes_atom ty t hty)

/--
info: 'ZedVerify.UmpWave3Soundness.borrowedRead_unique_preservation_sufficient' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.borrowedRead_unique_preservation_sufficient

/-- Non-propagating inspection/equality ops (`Eq`, `Ne`, `AtomIs`, `IsAnyAtom`, `AtomTag`)
    preserve `rc = 1` unconditionally, even on live payloaded failure atoms. -/
theorem nonPropagating_op_preserves_unique_on_atom
    (op : BorrowPrimOp) (hnp : isNonPropagatingOp op = true) (v : ValDesc) (t : Nat) :
    primBorrowedSlotMayRetain op v = false ∧
      stepBorrowedReadRc op (.payloadAtom t) 1 = 1 ∧
      dropUniqueSafe (cardAfterBorrowedRead (primBorrowedSlotMayRetain op v) .unique)
        (stepBorrowedReadRc op (.payloadAtom t) 1) := by
  simp [primBorrowedSlotMayRetain, stepBorrowedReadRc, hnp, cardAfterBorrowedRead, dropUniqueSafe]

/--
info: 'ZedVerify.UmpWave3Soundness.nonPropagating_op_preserves_unique_on_atom' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.nonPropagating_op_preserves_unique_on_atom

/-- Necessity (Negative Control): for every failure-atom-propagating borrowed read
    (e.g., `RecordGet`, `ArrayLen`, `TupleGet`, `Lt`), omitting `!value_may_be_atom`
    preserves `StaticCard::Unique` on a `Union([Record, Atom(7)])` value while runtime
    `propagate_borrowed_atoms` raises `rc` from `1` to `2`, violating `dropUniqueSafe`
    (the exact Wave 3 P0 `drop_unique` UAF bug). -/
theorem borrowedRead_atom_guard_necessary_neg_control
    (op : BorrowPrimOp) (hprop : isNonPropagatingOp op = false) :
    let v : ValDesc := { origin := .other, fact := some (.union [.record, .atom 7]) }
    let rv : RtVal := .payloadAtom 7
    valMatchesTy rv (.union [.record, .atom 7]) ∧
      valueMayBeAtom v = true ∧
      primBorrowedSlotMayRetain op v = true ∧
      cardAfterBorrowedRead (primBorrowedSlotMayRetain op v) .unique = .dynamic ∧
      stepBorrowedReadRc op rv 1 = 2 ∧
      ¬ dropUniqueSafe (cardAfterBorrowedRead (primBorrowedSlotMayRetainBuggy op v) .unique)
          (stepBorrowedReadRc op rv 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Or.inr (Or.inl rfl)
  · rfl
  · simp [primBorrowedSlotMayRetain, hprop, valueMayBeAtom, tyMayBeAtom, tyListMayBeAtom]
  · simp [primBorrowedSlotMayRetain, hprop, valueMayBeAtom, tyMayBeAtom, tyListMayBeAtom,
      cardAfterBorrowedRead]
  · simp [stepBorrowedReadRc, hprop]
  · intro hsafe
    have h1 : stepBorrowedReadRc op (.payloadAtom 7) 1 = 1 :=
      hsafe (by simp [primBorrowedSlotMayRetainBuggy, cardAfterBorrowedRead])
    simp [stepBorrowedReadRc, hprop] at h1

/--
info: 'ZedVerify.UmpWave3Soundness.borrowedRead_atom_guard_necessary_neg_control' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.borrowedRead_atom_guard_necessary_neg_control

/-- Mirror of `memory_plan_classify::inputs_cannot_propagate_rc_atom`. -/
def inputsCannotPropagateRcAtom (ins : List (Bool × ValDesc)) : Bool :=
  ins.all fun (needsRc, v) => !needsRc || !valueMayBeAtom v

/-- Soundness of `inputs_cannot_propagate_rc_atom`: every RC-managed input has
    `valueMayBeAtom = false` and therefore cannot be a runtime payloaded failure atom. -/
theorem inputsCannotPropagateRcAtom_sound
    (ins : List (Bool × ValDesc)) (h : inputsCannotPropagateRcAtom ins = true)
    (v : ValDesc) (hMem : (true, v) ∈ ins) (ty : ZirTy) (hFact : v.fact = some ty)
    (t : Nat) : ¬ valMatchesTy (.payloadAtom t) ty := by
  have hall := List.all_eq_true.mp h (true, v) hMem
  have hv : valueMayBeAtom v = false := by
    cases hma : valueMayBeAtom v with
    | false => rfl
    | true => simp [hma] at hall
  obtain ⟨_, _, ty', hfact', hty'⟩ := valueMayBeAtom_false_spec v hv
  rw [hFact] at hfact'
  injection hfact' with heq
  subst heq
  exact tyMayBeAtom_false_excludes_atom ty t hty'

/--
info: 'ZedVerify.UmpWave3Soundness.inputsCannotPropagateRcAtom_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.inputsCannotPropagateRcAtom_sound


/-! ### 2. `DEAD_SLAB_FLAG` + Bit-62 Tagged Freelist Double-Free Detection Soundness -/

/-- Flag bit stored in `RcHeader::flags` while a dead node sits inside `FlatSlab` (`rc_fast.rs`). -/
def DEAD_SLAB_FLAG : Nat := 0x2000

/-- Flag bit stored in `RcHeader::flags` for `RegionArena` objects (`region_arena.rs`). -/
def REGION_ARENA_FLAG : Nat := 0x4000

/-- Combined special-header mask checked by `try_inc_rc_fast` and `try_dec_rc_fast`. -/
def SPECIAL_FLAGS : Nat := REGION_ARENA_FLAG ||| DEAD_SLAB_FLAG

/-- Ceiling `1 << 62` separating live non-atomic refcounts from tagged dead links & arena tags. -/
def FAST_RC_CEIL : Nat := 2 ^ 62

/-- Cranelift `emit_inline_rc_step` ceiling `(1 << 62) - 2` (`ssa_flat_mut.rs`). -/
def NON_ATOMIC_RC_LIMIT : Nat := 2 ^ 62 - 2

/-- Bit-62 tag set on intrusive `FlatSlab` freelist `next` pointers (`rc_fast.rs`). -/
def DEAD_SLAB_LINK_BIT : Nat := 2 ^ 62

/-- Sentinel `(1 << 62) | 4` for `None` at the tail of a `FlatSlab` freelist (`rc_fast.rs`). -/
def DEAD_SLAB_NONE_RAW : Nat := 2 ^ 62 + 4

/-- Sentinel refcount `(1 << 62) | 0xA2E4_A2E4` for `RegionArena` objects (`region_arena.rs`). -/
def RC_REGION_ARENA : Nat := 2 ^ 62 + 0xA2E4A2E4

/-- 64-bit unsigned modulus `2^64`. -/
def U64_MOD : Nat := 2 ^ 64

/-- Valid 8-byte-aligned non-zero 64-bit heap address below `2^62`. -/
def ValidSlabAddr (a : Nat) : Prop :=
  0 < a ∧ a < 2 ^ 62 ∧ a % 8 = 0

/-- 64-bit wrapping subtraction `(x - y) mod 2^64`. -/
def wrappingSub64 (x y : Nat) : Nat :=
  (x + U64_MOD - y % U64_MOD) % U64_MOD

/-- Bit-62 tagged encoding written into offset 0 by `slab_push_dead`. -/
def encodeDeadLink (next : Option Nat) : Nat :=
  match next with
  | some a => DEAD_SLAB_LINK_BIT + a
  | none => DEAD_SLAB_NONE_RAW

/-- Bit-62 tagged decoding read from offset 0 by `slab_pop_dead`. -/
def decodeDeadLink (raw : Nat) : Option Nat :=
  if raw == DEAD_SLAB_NONE_RAW then none else some (raw - DEAD_SLAB_LINK_BIT)

/-- Inline Cranelift `emit_inline_rc_step` fast-dec predicate (`(raw - 2) < NON_ATOMIC_RC_LIMIT`). -/
def inlineFastDecTaken (raw : Nat) : Bool :=
  decide (wrappingSub64 raw 2 < NON_ATOMIC_RC_LIMIT)

/-- Runtime `try_inc_rc_fast` fast-inc range predicate (`(raw - 1) < FAST_RC_CEIL - 1`). -/
def inlineFastIncTaken (raw : Nat) : Bool :=
  decide (wrappingSub64 raw 1 < FAST_RC_CEIL - 1)

/-- Outcome of `try_inc_rc_fast` (`rc_fast.rs`). -/
inductive FastIncRes where
  | done | arena | deadSlab | slow
  deriving DecidableEq, Repr

/-- Outcome of `try_dec_rc_fast` (`rc_fast.rs`). -/
inductive FastDecRes where
  | done | arena | deadSlab | slowOrRecycle
  deriving DecidableEq, Repr

/-- Exact mirror of `rc_fast::try_inc_rc_fast` decision tree. -/
def tryIncRcFast (raw flags : Nat) : FastIncRes :=
  if (flags &&& SPECIAL_FLAGS) == 0 && inlineFastIncTaken raw then
    .done
  else if (flags &&& DEAD_SLAB_FLAG) != 0 then
    .deadSlab
  else if (flags &&& REGION_ARENA_FLAG) != 0 || raw == RC_REGION_ARENA then
    .arena
  else
    .slow

/-- Exact mirror of `rc_fast::try_dec_rc_fast` decision tree. -/
def tryDecRcFast (raw flags : Nat) : FastDecRes :=
  if (flags &&& SPECIAL_FLAGS) == 0 && inlineFastDecTaken raw then
    .done
  else if (flags &&& DEAD_SLAB_FLAG) != 0 then
    .deadSlab
  else if (flags &&& REGION_ARENA_FLAG) != 0 || raw == RC_REGION_ARENA then
    .arena
  else
    .slowOrRecycle

/-- Helper: setting `DEAD_SLAB_FLAG` via bitwise OR guarantees bit 13 is set in the result. -/
theorem lor_dead_slab_flag_nonzero (flags : Nat) :
    ((flags ||| DEAD_SLAB_FLAG) &&& DEAD_SLAB_FLAG) = DEAD_SLAB_FLAG := by
  have hbit : ∀ i, (((flags ||| DEAD_SLAB_FLAG) &&& DEAD_SLAB_FLAG).testBit i) =
      (DEAD_SLAB_FLAG.testBit i) := by
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases DEAD_SLAB_FLAG.testBit i <;> simp
  exact Nat.eq_of_testBit_eq hbit

/--
info: 'ZedVerify.UmpWave3Soundness.lor_dead_slab_flag_nonzero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.lor_dead_slab_flag_nonzero

/-- Sentinel disjointness: no 8-byte-aligned address collides with `DEAD_SLAB_NONE_RAW`
    (since `a % 8 = 0` whereas `DEAD_SLAB_NONE_RAW % 8 = 4`). -/
theorem encodeDeadLink_some_ne_none (a : Nat) (h : ValidSlabAddr a) :
    encodeDeadLink (some a) ≠ DEAD_SLAB_NONE_RAW := by
  simp only [encodeDeadLink, DEAD_SLAB_LINK_BIT, DEAD_SLAB_NONE_RAW, ValidSlabAddr] at *
  omega

/--
info: 'ZedVerify.UmpWave3Soundness.encodeDeadLink_some_ne_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.encodeDeadLink_some_ne_none

/-- Exact round-trip bijectivity of `slab_push_dead` / `slab_pop_dead` link tagging. -/
theorem decode_encodeDeadLink_roundtrip (next : Option Nat)
    (hValid : ∀ a, next = some a → ValidSlabAddr a) :
    decodeDeadLink (encodeDeadLink next) = next := by
  cases next with
  | none =>
      simp [encodeDeadLink, decodeDeadLink]
  | some a =>
      have ha : ValidSlabAddr a := hValid a rfl
      have hne : encodeDeadLink (some a) ≠ DEAD_SLAB_NONE_RAW :=
        encodeDeadLink_some_ne_none a ha
      simp only [decodeDeadLink, encodeDeadLink] at *
      have hbeq : (DEAD_SLAB_LINK_BIT + a == DEAD_SLAB_NONE_RAW) = false :=
        beq_false_of_ne hne
      simp [hbeq]

/--
info: 'ZedVerify.UmpWave3Soundness.decode_encodeDeadLink_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.decode_encodeDeadLink_roundtrip

/-- Every encoded dead link lies strictly in `[2^62, 2^63)`. -/
theorem encodeDeadLink_bounds (next : Option Nat)
    (hValid : ∀ a, next = some a → ValidSlabAddr a) :
    2 ^ 62 ≤ encodeDeadLink next ∧ encodeDeadLink next < 2 ^ 63 := by
  cases next with
  | none =>
      simp only [encodeDeadLink, DEAD_SLAB_NONE_RAW]
      omega
  | some a =>
      have ha : ValidSlabAddr a := hValid a rfl
      simp only [encodeDeadLink, DEAD_SLAB_LINK_BIT, ValidSlabAddr] at *
      omega

/--
info: 'ZedVerify.UmpWave3Soundness.encodeDeadLink_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.encodeDeadLink_bounds

/-- Inline Cranelift `emit_inline_rc_step` (`raw.wrapping_sub(2) < NON_ATOMIC_RC_LIMIT`)
    ALWAYS rejects every bit-62 tagged dead link, forcing fallthrough to the slow path. -/
theorem deadLink_rejects_inline_fast_dec (next : Option Nat)
    (hValid : ∀ a, next = some a → ValidSlabAddr a) :
    inlineFastDecTaken (encodeDeadLink next) = false := by
  have ⟨hlo, hhi⟩ := encodeDeadLink_bounds next hValid
  unfold inlineFastDecTaken wrappingSub64 NON_ATOMIC_RC_LIMIT U64_MOD
  simp only [decide_eq_false_iff_not]
  omega

/--
info: 'ZedVerify.UmpWave3Soundness.deadLink_rejects_inline_fast_dec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.deadLink_rejects_inline_fast_dec

/-- Runtime `try_inc_rc_fast` range check (`raw.wrapping_sub(1) < FAST_RC_CEIL - 1`)
    ALSO rejects every bit-62 tagged dead link. -/
theorem deadLink_rejects_inline_fast_inc (next : Option Nat)
    (hValid : ∀ a, next = some a → ValidSlabAddr a) :
    inlineFastIncTaken (encodeDeadLink next) = false := by
  have ⟨hlo, hhi⟩ := encodeDeadLink_bounds next hValid
  unfold inlineFastIncTaken wrappingSub64 FAST_RC_CEIL U64_MOD
  simp only [decide_eq_false_iff_not]
  omega

/--
info: 'ZedVerify.UmpWave3Soundness.deadLink_rejects_inline_fast_inc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.deadLink_rejects_inline_fast_inc

/-- `RC_REGION_ARENA` is excluded by both inline fast-dec and fast-inc ceilings. -/
theorem rcRegionArena_rejects_inline_fast_paths :
    inlineFastDecTaken RC_REGION_ARENA = false ∧
      inlineFastIncTaken RC_REGION_ARENA = false := by
  constructor
  · unfold inlineFastDecTaken wrappingSub64 RC_REGION_ARENA NON_ATOMIC_RC_LIMIT U64_MOD
    simp only [decide_eq_false_iff_not]
    omega
  · unfold inlineFastIncTaken wrappingSub64 RC_REGION_ARENA FAST_RC_CEIL U64_MOD
    simp only [decide_eq_false_iff_not]
    omega

/--
info: 'ZedVerify.UmpWave3Soundness.rcRegionArena_rejects_inline_fast_paths' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.rcRegionArena_rejects_inline_fast_paths

/-- End-to-end `DEAD_SLAB_FLAG` double-free / UAF detection soundness:
    once `slab_push_dead` writes `flags' = flags ||| DEAD_SLAB_FLAG` and
    `raw' = encodeDeadLink next`, BOTH `tryDecRcFast` and `tryIncRcFast`
    unconditionally return `.deadSlab`. -/
theorem slab_push_dead_detects_double_free (flags : Nat) (next : Option Nat)
    (hValid : ∀ a, next = some a → ValidSlabAddr a) :
    let raw' := encodeDeadLink next
    let flags' := flags ||| DEAD_SLAB_FLAG
    tryDecRcFast raw' flags' = .deadSlab ∧
      tryIncRcFast raw' flags' = .deadSlab := by
  have hdec := deadLink_rejects_inline_fast_dec next hValid
  have hinc := deadLink_rejects_inline_fast_inc next hValid
  have hflag := lor_dead_slab_flag_nonzero flags
  have hne : ((flags ||| DEAD_SLAB_FLAG) &&& DEAD_SLAB_FLAG) ≠ 0 := by
    rw [hflag]; decide
  have hbne : (((flags ||| DEAD_SLAB_FLAG) &&& DEAD_SLAB_FLAG) != 0) = true := by
    simp [hne]
  constructor
  · simp [tryDecRcFast, hdec, hbne]
  · simp [tryIncRcFast, hinc, hbne]

/--
info: 'ZedVerify.UmpWave3Soundness.slab_push_dead_detects_double_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.slab_push_dead_detects_double_free

/-- Negative Control: under the pre-Wave-3 `(1 << 63) - 2` ceiling with an untagged
    freelist `next` pointer `a = 0x1000`, inline RC decrement erroneously took the fast
    path and decremented the pointer to `0x0FFF`, silently corrupting the freelist. -/
theorem untagged_freelist_old_ceiling_neg_control :
    let a := 0x1000
    ValidSlabAddr a ∧ wrappingSub64 a 2 < (2 ^ 63 - 2) := by
  unfold ValidSlabAddr wrappingSub64 U64_MOD
  omega

/--
info: 'ZedVerify.UmpWave3Soundness.untagged_freelist_old_ceiling_neg_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.untagged_freelist_old_ceiling_neg_control

/-- Stack-allocated `RcHeader` zero-initialization soundness: zeroing `flags = 0`
    guarantees `(flags &&& SPECIAL_FLAGS) = 0` so live stack headers take the normal
    path and never spuriously trip `DEAD_SLAB_FLAG` or `REGION_ARENA_FLAG`. -/
theorem zero_init_stack_header_clears_special_flags :
    (0 &&& SPECIAL_FLAGS) = 0 ∧
      tryIncRcFast 1 0 = .done ∧
      tryDecRcFast 2 0 = .done := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold tryIncRcFast inlineFastIncTaken wrappingSub64 SPECIAL_FLAGS FAST_RC_CEIL U64_MOD
    decide
  · unfold tryDecRcFast inlineFastDecTaken wrappingSub64 SPECIAL_FLAGS NON_ATOMIC_RC_LIMIT U64_MOD
    decide

/--
info: 'ZedVerify.UmpWave3Soundness.zero_init_stack_header_clears_special_flags' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.zero_init_stack_header_clears_special_flags


/-! ### 3. `RegionArena` `reg_results` Escape Rejection Soundness (`ssa_ump_arena.rs`) -/

/-- Value representation relevant to `ssa_ump_arena::admit_comp`. -/
inductive ArenaValRepr where
  | boxedWord
  | unboxedI64
  | other
  deriving DecidableEq, Repr

/-- Producer node kind admitted by `ssa_ump_arena::admit_comp`. -/
inductive ArenaProdKind where
  | arrayMake (ins : List Nat)
  | tupleMake (ins : List Nat)
  | other
  deriving DecidableEq, Repr

/-- Consumer use kind checked by `ssa_ump_arena::admit_comp`. -/
inductive ArenaUse where
  | arrayLen
  | arrayGet
  | tupleMake (out : Nat)
  | tupleGet (out : Nat) (needsRc : Bool) (outUses : List ArenaUse)
  | other
  deriving Repr

/-- Non-retaining leaf read predicate for `TupleGet` RC-managed outputs. -/
def isArrayReadUse : ArenaUse → Bool
  | .arrayLen | .arrayGet => true
  | _ => false

/-- Abstract component model mirroring `ssa_ump_arena::admit_comp` inputs. -/
structure ArenaCompModel where
  values : List Nat
  regResults : List Nat
  repr : Nat → ArenaValRepr
  needsRc : Nat → Bool
  prodKind : Nat → ArenaProdKind
  uses : Nat → List ArenaUse
  stackExcluded : Nat → Bool
  skippedAlloc : Nat → Bool
  hasReuseFrom : Nat → Bool

/-- Per-use admission check mirroring `admit_comp` lines 183–211. -/
def admitUse (m : ArenaCompModel) (isTuple : Bool) (u : ArenaUse) : Bool :=
  match u with
  | .arrayLen | .arrayGet => !isTuple
  | .tupleMake out => out ∈ m.values
  | .tupleGet out needsRc outUses =>
      isTuple &&
        (!needsRc ||
          (!(out ∈ m.regResults) &&
            m.repr out == .boxedWord &&
            outUses.all isArrayReadUse))
  | .other => false

/-- Per-value admission check mirroring `admit_comp` lines 152–212 (with `reg_results` guard). -/
def admitValue (m : ArenaCompModel) (vid : Nat) : Bool :=
  if m.repr vid != .boxedWord ||
      (vid ∈ m.regResults) ||
      m.stackExcluded vid ||
      m.skippedAlloc vid ||
      m.hasReuseFrom vid then
    false
  else
    match m.prodKind vid with
    | .arrayMake ins =>
        ins.all (fun iv => m.repr iv == .unboxedI64) &&
          (m.uses vid).all (admitUse m false)
    | .tupleMake ins =>
        ins.all (fun iv => !m.needsRc iv || (iv ∈ m.values)) &&
          (m.uses vid).all (admitUse m true)
    | .other => false

/-- Full `admit_comp` admission predicate (`ssa_ump_arena.rs`). -/
def admitComp (m : ArenaCompModel) : Bool :=
  m.values.all (admitValue m)

/-- Pre-Wave-3 buggy `admitValue` that omitted the `vid ∈ m.regResults` check. -/
def admitValueBuggyNoRegResultsGuard (m : ArenaCompModel) (vid : Nat) : Bool :=
  if m.repr vid != .boxedWord ||
      m.stackExcluded vid ||
      m.skippedAlloc vid ||
      m.hasReuseFrom vid then
    false
  else
    match m.prodKind vid with
    | .arrayMake ins =>
        ins.all (fun iv => m.repr iv == .unboxedI64) &&
          (m.uses vid).all (admitUse m false)
    | .tupleMake ins =>
        ins.all (fun iv => !m.needsRc iv || (iv ∈ m.values)) &&
          (m.uses vid).all (admitUse m true)
    | .other => false

/-- Theorem 3.1: No value admitted by `admitComp` can escape via any region's `results`. -/
theorem admitComp_no_direct_result_escape (m : ArenaCompModel) (h : admitComp m = true)
    (v : Nat) (hv : v ∈ m.values) : v ∉ m.regResults := by
  have hav : admitValue m v = true := List.all_eq_true.mp h v hv
  intro hres
  unfold admitValue at hav
  simp [hres] at hav

/--
info: 'ZedVerify.UmpWave3Soundness.admitComp_no_direct_result_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.admitComp_no_direct_result_escape

/-- Helper: every use of an admitted value satisfies `admitUse`. -/
theorem admitValue_uses_admitted (m : ArenaCompModel) (v : Nat) (h : admitValue m v = true) :
    ∃ isTuple, ∀ u ∈ m.uses v, admitUse m isTuple u = true := by
  unfold admitValue at h
  split at h
  · contradiction
  · rename_i hcond
    cases hp : m.prodKind v with
    | arrayMake ins =>
        rw [hp] at h
        have huses := (Bool.and_eq_true _ _).mp h |>.2
        exact ⟨false, List.all_eq_true.mp huses⟩
    | tupleMake ins =>
        rw [hp] at h
        have huses := (Bool.and_eq_true _ _).mp h |>.2
        exact ⟨true, List.all_eq_true.mp huses⟩
    | other =>
        rw [hp] at h; contradiction

/--
info: 'ZedVerify.UmpWave3Soundness.admitValue_uses_admitted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.admitValue_uses_admitted

/-- Theorem 3.2: No RC-managed `TupleGet` projection of an admitted arena value can
    escape via `reg_results`, and every use of that projection is a non-retaining
    `ArrayLen` or `ArrayGet` read. -/
theorem admitComp_tupleGet_non_escape (m : ArenaCompModel) (h : admitComp m = true)
    (v : Nat) (hv : v ∈ m.values) (out : Nat) (outUses : List ArenaUse)
    (hUse : ArenaUse.tupleGet out true outUses ∈ m.uses v) :
    out ∉ m.regResults ∧
      m.repr out = .boxedWord ∧
      ∀ u ∈ outUses, u = .arrayLen ∨ u = .arrayGet := by
  have hav : admitValue m v = true := List.all_eq_true.mp h v hv
  obtain ⟨isTuple, hall⟩ := admitValue_uses_admitted m v hav
  have hu : admitUse m isTuple (.tupleGet out true outUses) = true := hall _ hUse
  unfold admitUse at hu
  cases isTuple with
  | false => simp at hu
  | true =>
      simp only [Bool.true_and, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hu
      refine ⟨hu.1.1, hu.1.2, ?_⟩
      intro u huMem
      have hread := List.all_eq_true.mp hu.2 u huMem
      cases u <;> simp [isArrayReadUse] at hread
      · exact Or.inl rfl
      · exact Or.inr rfl

/--
info: 'ZedVerify.UmpWave3Soundness.admitComp_tupleGet_non_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.admitComp_tupleGet_non_escape

/-- Theorem 3.3: Combined `RegionArena` non-escape soundness — every `TupleMake` consumer
    of an admitted value keeps the aggregate inside `m.values` (hence also non-escaping),
    and no admitted value or RC-managed projection escapes via `reg_results`. -/
theorem admitComp_full_non_escape (m : ArenaCompModel) (h : admitComp m = true)
    (v : Nat) (hv : v ∈ m.values) :
    v ∉ m.regResults ∧
      (∀ out, ArenaUse.tupleMake out ∈ m.uses v → out ∈ m.values ∧ out ∉ m.regResults) ∧
      (∀ out outUses, ArenaUse.tupleGet out true outUses ∈ m.uses v → out ∉ m.regResults) := by
  refine ⟨admitComp_no_direct_result_escape m h v hv, ?_, ?_⟩
  · intro out htm
    have hav : admitValue m v = true := List.all_eq_true.mp h v hv
    obtain ⟨isTuple, hall⟩ := admitValue_uses_admitted m v hav
    have hu : admitUse m isTuple (.tupleMake out) = true := hall _ htm
    have hout : out ∈ m.values := by
      simpa [admitUse] using hu
    exact ⟨hout, admitComp_no_direct_result_escape m h out hout⟩
  · intro out outUses htg
    exact (admitComp_tupleGet_non_escape m h v hv out outUses htg).1

/--
info: 'ZedVerify.UmpWave3Soundness.admitComp_full_non_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.admitComp_full_non_escape

/-- Negative Control: omitting the `reg_results` guard admits a `TupleMake` value whose
    only escape is `reg.results` (zero node uses), while Wave 3's `admitComp` rejects it. -/
theorem admitComp_regResults_guard_neg_control :
    let m : ArenaCompModel :=
      { values := [0]
        regResults := [0]
        repr := fun _ => .boxedWord
        needsRc := fun _ => false
        prodKind := fun _ => .tupleMake []
        uses := fun _ => []
        stackExcluded := fun _ => false
        skippedAlloc := fun _ => false
        hasReuseFrom := fun _ => false }
    admitValueBuggyNoRegResultsGuard m 0 = true ∧
      admitComp m = false ∧
      0 ∈ m.regResults := by
  decide

/--
info: 'ZedVerify.UmpWave3Soundness.admitComp_regResults_guard_neg_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.admitComp_regResults_guard_neg_control


/-! ### 4. `apply_alias_facts` `Unique` Sanitization Soundness (`rc_alias.rs`, `unique_alias.rs`) -/

/-- Alias classification mirroring `zed_zir::AliasClass`. -/
inductive AliasClass where
  | unknown
  | unique
  | borrowed
  | shared
  deriving DecidableEq, Repr

/-- Exact mirror of `rc_alias::input_alias`: strips untrusted `Unique` to `Unknown`. -/
def inputAlias : AliasClass → AliasClass
  | .unique => .unknown
  | other => other

/-- Unsanitized `apply_alias_facts` update: leaves `oldFact` untouched when `planAlias = Unknown`. -/
def applyAliasFactUnsanitized (oldFact planAlias : AliasClass) : AliasClass :=
  if planAlias == .unknown then oldFact else planAlias

/-- Sanitized `apply_alias_facts` update: strips stale/untrusted `Unique` when
    `planAlias = Unknown` while preserving proven plan aliases and non-`Unique` prior facts. -/
def applyAliasFactSanitized (oldFact planAlias : AliasClass) : AliasClass :=
  match planAlias with
  | .unknown => inputAlias oldFact
  | other => other

/-- Mirror of `unique_alias::downgrade_shared_container_aliases` /
    `ump_rc_spec_pass::downgrade_conflicting_unique_in_place`. -/
def downgradeConflictingUnique (a : AliasClass) (hasConflict : Bool) : AliasClass :=
  if a == .unique && hasConflict then .shared else a

/-- `inputAlias` never produces `AliasClass::Unique`. -/
theorem inputAlias_never_unique (a : AliasClass) : inputAlias a ≠ .unique := by
  cases a <;> decide

/--
info: 'ZedVerify.UmpWave3Soundness.inputAlias_never_unique' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.inputAlias_never_unique

/-- `inputAlias` is idempotent. -/
theorem inputAlias_idempotent (a : AliasClass) : inputAlias (inputAlias a) = inputAlias a := by
  cases a <;> rfl

/--
info: 'ZedVerify.UmpWave3Soundness.inputAlias_idempotent' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.inputAlias_idempotent

/-- Core Soundness Theorem: under sanitized `apply_alias_facts`, a post-application
    `EdgeFact` carries `AliasClass::Unique` if and only if the RC plan proved `Unique`. -/
theorem applyAliasFactSanitized_unique_iff_proved (oldFact planAlias : AliasClass) :
    applyAliasFactSanitized oldFact planAlias = .unique ↔ planAlias = .unique := by
  cases oldFact <;> cases planAlias <;> simp [applyAliasFactSanitized, inputAlias]

/--
info: 'ZedVerify.UmpWave3Soundness.applyAliasFactSanitized_unique_iff_proved' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.applyAliasFactSanitized_unique_iff_proved

/-- Proven non-`Unknown` plan aliases (`Unique`, `Borrowed`, `Shared`) are written verbatim. -/
theorem applyAliasFactSanitized_writes_proven (oldFact planAlias : AliasClass)
    (h : planAlias ≠ .unknown) :
    applyAliasFactSanitized oldFact planAlias = planAlias := by
  cases planAlias with
  | unknown => exact absurd rfl h
  | unique => rfl
  | borrowed => rfl
  | shared => rfl

/--
info: 'ZedVerify.UmpWave3Soundness.applyAliasFactSanitized_writes_proven' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.applyAliasFactSanitized_writes_proven

/-- Non-`Unique` prior facts (`Unknown`, `Borrowed`, `Shared`) are preserved when
    `planAlias = Unknown`. -/
theorem applyAliasFactSanitized_preserves_non_unique (oldFact : AliasClass)
    (h : oldFact ≠ .unique) :
    applyAliasFactSanitized oldFact .unknown = oldFact := by
  cases oldFact with
  | unique => exact absurd rfl h
  | unknown => rfl
  | borrowed => rfl
  | shared => rfl

/--
info: 'ZedVerify.UmpWave3Soundness.applyAliasFactSanitized_preserves_non_unique' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.applyAliasFactSanitized_preserves_non_unique

/-- Negative Control: unsanitized `apply_alias_facts` leaks a forged/stale `Unique`
    when `planAlias = Unknown`. -/
theorem applyAliasFactUnsanitized_leaks_forged_unique_neg_control :
    applyAliasFactUnsanitized .unique .unknown = .unique ∧
      applyAliasFactSanitized .unique .unknown = .unknown := by
  decide

/--
info: 'ZedVerify.UmpWave3Soundness.applyAliasFactUnsanitized_leaks_forged_unique_neg_control' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.applyAliasFactUnsanitized_leaks_forged_unique_neg_control

/-- End-to-end sanitization + conflict-downgrade soundness:
    any `Unique` surviving both passes was proven by the RC plan AND is conflict-free. -/
theorem sanitize_then_downgrade_unique_sound (oldFact planAlias : AliasClass) (hasConflict : Bool) :
    downgradeConflictingUnique (applyAliasFactSanitized oldFact planAlias) hasConflict = .unique ↔
      (planAlias = .unique ∧ hasConflict = false) := by
  cases oldFact <;> cases planAlias <;> cases hasConflict <;>
    simp [applyAliasFactSanitized, inputAlias, downgradeConflictingUnique]

/--
info: 'ZedVerify.UmpWave3Soundness.sanitize_then_downgrade_unique_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpWave3Soundness.sanitize_then_downgrade_unique_sound

end ZedVerify.UmpWave3Soundness
