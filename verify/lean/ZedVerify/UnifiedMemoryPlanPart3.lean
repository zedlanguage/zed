namespace ZedVerify.UnifiedMemoryPlanPart3

/-!
## Unified Memory Plan (UMP-8I): Multi-Carrier & Multi-Stage Codec Fusion Proofs

Machine-checked Lean 4 soundness proofs for UMP-8 Laws M5 & M6 and the
`--opt off` vs `--opt max` semantic equivalence contract:
1. Law M5 — Multi-Carrier Deforestation (Bytes, UTF-8 Strings, Arrays, Streams)
2. Law M6 — Multi-Stage Allocation-Less Push-Automaton Codec Composition
3. SROA Record Elision, Fallible Error Order, `@cryptosafe` Isolation & Opt-Off Contract
-/

/-! ### 1. Law M5 — Multi-Carrier Deforestation -/

/-- Clamped byte-buffer slice `[off, off + len)`. -/
def bytesSlice (b : List UInt8) (off len : Nat) : List UInt8 := (b.drop off).take len

/-- Clamped UTF-8 codepoint slice `[off, off + len)`. -/
def strSlice (s : List Char) (off len : Nat) : List Char := (s.drop off).take len

/-- Byte-buffer concatenation and length. -/
def bytesConcat (a b : List UInt8) : List UInt8 := a ++ b
def bytesLen (a : List UInt8) : Nat := a.length

/-- Left fold over a list/array carrier. -/
def arrayFold {α β : Type} (f : β → α → β) (init : β) (xs : List α) : β := xs.foldl f init

/-- Fused single-pass `.where` + `.map` + `.fold` (0 B intermediate list). -/
def fusedFilterMapFold {α β γ : Type} (p : α → Bool) (g : α → β) (f : γ → β → γ)
    (init : γ) : List α → γ
  | [] => init
  | x :: rest => fusedFilterMapFold p g f (if p x then f init (g x) else init) rest

/-- Fused short-circuiting `.where` + `.map` + `.any`. -/
def fusedFilterMapAny {α β : Type} (p : α → Bool) (g : α → β) (q : β → Bool) : List α → Bool
  | [] => false
  | x :: rest =>
      if p x then (if q (g x) then true else fusedFilterMapAny p g q rest)
      else fusedFilterMapAny p g q rest

/-- Fused short-circuiting `.where` + `.map` + `.all`. -/
def fusedFilterMapAll {α β : Type} (p : α → Bool) (g : α → β) (q : β → Bool) : List α → Bool
  | [] => true
  | x :: rest =>
      if p x then (if q (g x) then fusedFilterMapAll p g q rest else false)
      else fusedFilterMapAll p g q rest

/-- Fused short-circuiting `.where` + `.map` + `.find?`. -/
def fusedFilterMapFind {α β : Type} (p : α → Bool) (g : α → β) (q : β → Bool) :
    List α → Option β
  | [] => none
  | x :: rest =>
      if p x then (if q (g x) then some (g x) else fusedFilterMapFind p g q rest)
      else fusedFilterMapFind p g q rest

theorem list_slice_slice_eq {α : Type} (xs : List α) (off1 len1 off2 len2 : Nat) :
    (((xs.drop off1).take len1).drop off2).take len2 =
      (xs.drop (off1 + off2)).take (min (len1 - off2) len2) := by
  have hdt : ∀ (m n : Nat) (l : List α), (l.take n).drop m = (l.drop m).take (n - m) := by
    intro m; induction m with
    | zero => intro n l; rfl
    | succ m ih =>
        intro n l; cases l with
        | nil => simp
        | cons x rest =>
            cases n with
            | zero => simp
            | succ n' => simp only [List.take_succ_cons, List.drop_succ_cons,
                Nat.succ_sub_succ_eq_sub]; exact ih n' rest
  have hdd : ∀ (m n : Nat) (l : List α), (l.drop m).drop n = l.drop (m + n) := by
    intro m; induction m with
    | zero => intro n l; simp
    | succ m ih =>
        intro n l; cases l with
        | nil => simp
        | cons x rest => simp only [List.drop_succ_cons, Nat.succ_add]; exact ih n rest
  have htt : ∀ (m n : Nat) (l : List α), (l.take m).take n = l.take (min m n) := by
    intro m; induction m with
    | zero => intro n l; simp
    | succ m ih =>
        intro n l; cases l with
        | nil => simp
        | cons x rest =>
            cases n with
            | zero => simp
            | succ n' => simp only [List.take_succ_cons, Nat.succ_min_succ]; rw [ih n' rest]
  rw [hdt, hdd, htt]

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.list_slice_slice_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.list_slice_slice_eq

theorem bytes_slice_slice_eq (b : List UInt8) (off1 len1 off2 len2 : Nat) :
    bytesSlice (bytesSlice b off1 len1) off2 len2 =
      bytesSlice b (off1 + off2) (min (len1 - off2) len2) :=
  list_slice_slice_eq b off1 len1 off2 len2

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.bytes_slice_slice_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.bytes_slice_slice_eq

theorem str_slice_slice_eq (s : List Char) (off1 len1 off2 len2 : Nat) :
    strSlice (strSlice s off1 len1) off2 len2 =
      strSlice s (off1 + off2) (min (len1 - off2) len2) :=
  list_slice_slice_eq s off1 len1 off2 len2

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.str_slice_slice_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.str_slice_slice_eq

theorem bytes_len_concat_eq (a b : List UInt8) :
    bytesLen (bytesConcat a b) = bytesLen a + bytesLen b :=
  List.length_append

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.bytes_len_concat_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.bytes_len_concat_eq

theorem array_concat_fold_eq {α β : Type} (f : β → α → β) (init : β) (a b : List α) :
    arrayFold f init (a ++ b) = arrayFold f (arrayFold f init a) b :=
  List.foldl_append

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.array_concat_fold_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.array_concat_fold_eq

theorem stream_filter_map_fold_eq {α β γ : Type}
    (p : α → Bool) (g : α → β) (f : γ → β → γ) (init : γ) (xs : List α) :
    fusedFilterMapFold p g f init xs = ((xs.filter p).map g).foldl f init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
      simp only [fusedFilterMapFold, List.filter_cons]
      cases hp : p x
      · exact ih init
      · simp only [ite_true, List.map_cons, List.foldl_cons]; exact ih (f init (g x))

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.stream_filter_map_fold_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.stream_filter_map_fold_eq

theorem stream_short_circuit_any_eq {α β : Type}
    (p : α → Bool) (g : α → β) (q : β → Bool) (xs : List α) :
    fusedFilterMapAny p g q xs = ((xs.filter p).map g).any q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [fusedFilterMapAny, List.filter_cons]
      cases hp : p x
      · exact ih
      · simp only [ite_true, List.map_cons, List.any_cons]
        cases hq : q (g x)
        · simp only [Bool.false_eq_true, ite_false, Bool.false_or]; exact ih
        · rfl

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.stream_short_circuit_any_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.stream_short_circuit_any_eq

theorem stream_short_circuit_all_eq {α β : Type}
    (p : α → Bool) (g : α → β) (q : β → Bool) (xs : List α) :
    fusedFilterMapAll p g q xs = ((xs.filter p).map g).all q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [fusedFilterMapAll, List.filter_cons]
      cases hp : p x
      · exact ih
      · simp only [ite_true, List.map_cons, List.all_cons]
        cases hq : q (g x)
        · rfl
        · simp only [ite_true, Bool.true_and]; exact ih

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.stream_short_circuit_all_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.stream_short_circuit_all_eq

theorem stream_find_first_witness_eq {α β : Type}
    (p : α → Bool) (g : α → β) (q : β → Bool) (xs : List α) :
    fusedFilterMapFind p g q xs = ((xs.filter p).map g).find? q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [fusedFilterMapFind, List.filter_cons]
      cases hp : p x
      · exact ih
      · simp only [ite_true, List.map_cons, List.find?_cons]
        cases hq : q (g x)
        · exact ih
        · rfl

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.stream_find_first_witness_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.stream_find_first_witness_eq

/-! ### 2. Law M6 — Multi-Stage Push-Automaton Codec Composition -/

/-- A stateful push-automaton codec stage translating `I` into `0..N` outputs `O`. -/
structure PushStage (S I O : Type) where
  init : S
  step : S → I → S × List O

/-- An N-to-1 stateful decoder (e.g., 2-nibble hex, varint, or TLV frame decoder). -/
structure NToOneDecoder (S I O : Type) where
  init : S
  step : S → I → S × Option O

/-- Lift an N-to-1 decoder into a `PushStage` emitting `[]` or `[o]`. -/
def NToOneDecoder.toStage {S I O : Type} (d : NToOneDecoder S I O) : PushStage S I O where
  init := d.init
  step := fun s x =>
    let (s', opt) := d.step s x
    match opt with
    | none => (s', [])
    | some o => (s', [o])

/-- Execute a `PushStage` from explicit state `s` over input stream `xs`. -/
def runStageFrom {S I O : Type} (st : PushStage S I O) : S → List I → S × List O
  | s, [] => (s, [])
  | s, x :: xs =>
      let (s1, out1) := st.step s x
      let (s2, out2) := runStageFrom st s1 xs
      (s2, out1 ++ out2)

/-- Execute a `PushStage` from its initial state. -/
def runStage {S I O : Type} (st : PushStage S I O) (xs : List I) : List O :=
  (runStageFrom st st.init xs).2

/-- Allocation-less product composition `s1 ▷ s2` of two push-automaton stages. -/
def composeStage {A B I M O : Type}
    (s1 : PushStage A I M) (s2 : PushStage B M O) : PushStage (A × B) I O where
  init := (s1.init, s2.init)
  step := fun (a, b) x =>
    let (a', ms) := s1.step a x
    let (b', os) := runStageFrom s2 b ms
    ((a', b'), os)

/-- Fused 3-stage push-automaton composition `S1 ▷ S2 ▷ S3`. -/
def fuse3 {A B C I M1 M2 O : Type}
    (s1 : PushStage A I M1) (s2 : PushStage B M1 M2) (s3 : PushStage C M2 O) :
    PushStage ((A × B) × C) I O :=
  composeStage (composeStage s1 s2) s3

/-- Fused 1-to-N emitter directly feeding a fold consumer (0 B intermediate buffer). -/
def fusedOneToManyFold {I M C : Type} (emit : I → List M) (consume : C → M → C)
    (init : C) : List I → C
  | [] => init
  | x :: xs => fusedOneToManyFold emit consume ((emit x).foldl consume init) xs

theorem runStageFrom_append {S I O : Type} (st : PushStage S I O)
    (s : S) (xs ys : List I) :
    runStageFrom st s (xs ++ ys) =
      let r1 := runStageFrom st s xs
      let r2 := runStageFrom st r1.1 ys
      (r2.1, r1.2 ++ r2.2) := by
  induction xs generalizing s with
  | nil => simp [runStageFrom]
  | cons x rest ih =>
      simp only [List.cons_append, runStageFrom]
      rw [ih (st.step s x).1]
      simp [List.append_assoc]

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.runStageFrom_append' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.runStageFrom_append

theorem runStage_compose {A B I M O : Type}
    (s1 : PushStage A I M) (s2 : PushStage B M O) (xs : List I) :
    runStage (composeStage s1 s2) xs = runStage s2 (runStage s1 xs) := by
  have hmain : ∀ (l : List I) (a : A) (b : B),
      runStageFrom (composeStage s1 s2) (a, b) l =
        let r1 := runStageFrom s1 a l
        let r2 := runStageFrom s2 b r1.2
        ((r1.1, r2.1), r2.2) := by
    intro l; induction l with
    | nil => intro a b; rfl
    | cons x rest ih =>
        intro a b
        have hstep : (composeStage s1 s2).step (a, b) x =
            (((s1.step a x).1, (runStageFrom s2 b (s1.step a x).2).1),
              (runStageFrom s2 b (s1.step a x).2).2) := rfl
        simp only [runStageFrom, hstep]
        rw [ih (s1.step a x).1 (runStageFrom s2 b (s1.step a x).2).1]
        rw [runStageFrom_append s2 b (s1.step a x).2 (runStageFrom s1 (s1.step a x).1 rest).2]
  show (runStageFrom (composeStage s1 s2) (s1.init, s2.init) xs).2 = _
  rw [hmain xs s1.init s2.init]; rfl

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.runStage_compose' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.runStage_compose

theorem codec_one_to_many_compose_eq {I M C : Type}
    (emit : I → List M) (consume : C → M → C) (init : C) (xs : List I) :
    fusedOneToManyFold emit consume init xs = (xs.flatMap emit).foldl consume init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
      simp only [fusedOneToManyFold, List.flatMap_cons, List.foldl_append]
      exact ih ((emit x).foldl consume init)

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.codec_one_to_many_compose_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.codec_one_to_many_compose_eq

theorem codec_many_to_one_compose_eq {A B I M O : Type}
    (prod : PushStage A I M) (dec : NToOneDecoder B M O) (xs : List I) :
    runStage (composeStage prod dec.toStage) xs = runStage dec.toStage (runStage prod xs) :=
  runStage_compose prod dec.toStage xs

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.codec_many_to_one_compose_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.codec_many_to_one_compose_eq

theorem codec_three_stage_chain_eq {A B C I M1 M2 O : Type}
    (s1 : PushStage A I M1) (s2 : PushStage B M1 M2) (s3 : PushStage C M2 O)
    (raw : List I) :
    runStage (fuse3 s1 s2 s3) raw = runStage s3 (runStage s2 (runStage s1 raw)) := by
  unfold fuse3
  rw [runStage_compose, runStage_compose]

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.codec_three_stage_chain_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.codec_three_stage_chain_eq

theorem codec_stage_compose_assoc {A B C I M1 M2 O : Type}
    (s1 : PushStage A I M1) (s2 : PushStage B M1 M2) (s3 : PushStage C M2 O)
    (raw : List I) :
    runStage (composeStage (composeStage s1 s2) s3) raw =
      runStage (composeStage s1 (composeStage s2 s3)) raw := by
  rw [runStage_compose, runStage_compose, runStage_compose, runStage_compose]

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.codec_stage_compose_assoc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.codec_stage_compose_assoc

/-! ### 3. SROA Record Elision, Fallible Error Order, `@cryptosafe` & Opt-Off Contract -/

/-- Structured record emitted by an unscalarized codec stage. -/
structure CodecRecord (K V : Type) where
  tag : K
  payload : V

/-- Scalarized SROA fold passing `tag` and `payload` directly in registers. -/
def sroaRecordFold {I K V S : Type}
    (mkTag : I → K) (mkVal : I → V) (fScalar : S → K → V → S) (init : S) : List I → S
  | [] => init
  | x :: rest => sroaRecordFold mkTag mkVal fScalar (fScalar init (mkTag x) (mkVal x)) rest

theorem codec_sroa_record_elision_eq {I K V S : Type}
    (mkTag : I → K) (mkVal : I → V)
    (fRec : S → CodecRecord K V → S) (fScalar : S → K → V → S)
    (h_eq : ∀ s k v, fScalar s k v = fRec s ⟨k, v⟩) (init : S) (xs : List I) :
    sroaRecordFold mkTag mkVal fScalar init xs =
      (xs.map (fun x => CodecRecord.mk (mkTag x) (mkVal x))).foldl fRec init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
      simp only [sroaRecordFold, List.map_cons, List.foldl_cons, h_eq]
      exact ih (fRec init ⟨mkTag x, mkVal x⟩)

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.codec_sroa_record_elision_eq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.codec_sroa_record_elision_eq

/-- Sequential left-to-right fallible fold over a materialized list. -/
def foldExcept {E M C : Type} (step : C → M → Except E C) (init : C) : List M → Except E C
  | [] => Except.ok init
  | m :: ms =>
      match step init m with
      | Except.error e => Except.error e
      | Except.ok c' => foldExcept step c' ms

/-- Fused 1-to-N emitter feeding a fallible consumer without intermediate allocation. -/
def fusedFallibleFold {E I M C : Type}
    (emit : I → List M) (step : C → M → Except E C) (init : C) : List I → Except E C
  | [] => Except.ok init
  | x :: xs =>
      match foldExcept step init (emit x) with
      | Except.error e => Except.error e
      | Except.ok c' => fusedFallibleFold emit step c' xs

theorem foldExcept_append {E M C : Type} (step : C → M → Except E C)
    (init : C) (a b : List M) :
    foldExcept step init (a ++ b) =
      match foldExcept step init a with
      | Except.error e => Except.error e
      | Except.ok c' => foldExcept step c' b := by
  induction a generalizing init with
  | nil => rfl
  | cons m ms ih =>
      simp only [List.cons_append, foldExcept]
      cases h : step init m with
      | error e => rfl
      | ok c' => exact ih c'

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.foldExcept_append' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.foldExcept_append

theorem codec_error_order_preserved {E I M C : Type}
    (emit : I → List M) (step : C → M → Except E C) (init : C) (xs : List I) :
    fusedFallibleFold emit step init xs = foldExcept step init (xs.flatMap emit) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
      simp only [fusedFallibleFold, List.flatMap_cons, foldExcept_append]
      cases h : foldExcept step init (emit x) with
      | error e => rfl
      | ok c' => exact ih c'

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.codec_error_order_preserved' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.codec_error_order_preserved

/-- Carrier execution plan and `@cryptosafe` barrier descriptor. -/
inductive CarrierPlan where | materialized | fused deriving DecidableEq

structure FusionRegion where
  regionId : Nat
  isCryptosafe : Bool
  plan : CarrierPlan
  deriving DecidableEq

/-- UMP-8 carrier/codec fusion rewrite: never rewrites `@cryptosafe` regions. -/
def applyUmpFusion (optEnabled : Bool) (r : FusionRegion) : FusionRegion :=
  if r.isCryptosafe then r
  else if optEnabled then { r with plan := CarrierPlan.fused }
  else r

theorem codec_cryptosafe_barrier_isolated (optEnabled : Bool) (r : FusionRegion)
    (h_crypto : r.isCryptosafe = true) :
    applyUmpFusion optEnabled r = r := by
  simp [applyUmpFusion, h_crypto]

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.codec_cryptosafe_barrier_isolated' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.codec_cryptosafe_barrier_isolated

/-- Compiler optimization level for UMP allocation elision. -/
inductive OptLevel where | off | max deriving DecidableEq

/-- Evaluate a 3-stage codec pipeline under `--opt off` vs `--opt max`. -/
def evalPipeline {A B C I M1 M2 O : Type} (opt : OptLevel)
    (s1 : PushStage A I M1) (s2 : PushStage B M1 M2) (s3 : PushStage C M2 O)
    (raw : List I) : List O :=
  match opt with
  | OptLevel.off => runStage s3 (runStage s2 (runStage s1 raw))
  | OptLevel.max => runStage (fuse3 s1 s2 s3) raw

theorem opt_off_semantics_eq_max_opt {A B C I M1 M2 O : Type}
    (s1 : PushStage A I M1) (s2 : PushStage B M1 M2) (s3 : PushStage C M2 O)
    (raw : List I) :
    evalPipeline OptLevel.off s1 s2 s3 raw = evalPipeline OptLevel.max s1 s2 s3 raw :=
  (codec_three_stage_chain_eq s1 s2 s3 raw).symm

/--
info: 'ZedVerify.UnifiedMemoryPlanPart3.opt_off_semantics_eq_max_opt' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnifiedMemoryPlanPart3.opt_off_semantics_eq_max_opt

end ZedVerify.UnifiedMemoryPlanPart3
