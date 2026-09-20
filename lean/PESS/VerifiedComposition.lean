import PESS.WitnessVerification
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Executable selection of the first verified candidate

`firstVerified` inspects a supplied finite list of attempted outputs from left
to right, rejects failures and invalid values, and stops at its first verified
value. Its natural-number counter is exactly the number of list slots inspected
by this recursive implementation. The unconditional bound is about these slots;
it does not charge candidate generation, predicate evaluation, circuit gates,
or QRAQM accesses.

The probability statements use an explicit finite weighted sample space for the
entire list of outputs. They require no independence between candidate slots.
They derive selector success from an occurrence at a fixed slot or another
stated candidate-occurrence event; selector success itself is not assumed.
-/

open scoped BigOperators
namespace PESS.VerifiedComposition

structure ScanResult (α : Type*) where
  value : Option α
  inspected : ℕ

/-- Executable scan, including one inspected slot for each `none` or rejected
candidate before the first accepted value. -/
def firstVerified {α : Type*} (valid : α → Prop) [DecidablePred valid] :
    List (Option α) → ScanResult α
  | [] => ⟨none, 0⟩
  | none :: xs =>
      let r := firstVerified valid xs
      ⟨r.value, r.inspected + 1⟩
  | some a :: xs =>
      if valid a then ⟨some a, 1⟩ else
        let r := firstVerified valid xs
        ⟨r.value, r.inspected + 1⟩

variable {α : Type*} (valid : α → Prop) [DecidablePred valid]

theorem firstVerified_nil :
    firstVerified valid [] = ⟨none, 0⟩ := rfl

theorem firstVerified_accept_head (a : α) (xs : List (Option α)) (ha : valid a) :
    firstVerified valid (some a :: xs) = ⟨some a, 1⟩ := by
  simp [firstVerified, ha]

theorem firstVerified_reject_head (a : α) (xs : List (Option α)) (ha : ¬valid a) :
    firstVerified valid (some a :: xs) =
      ⟨(firstVerified valid xs).value, (firstVerified valid xs).inspected + 1⟩ := by
  simp [firstVerified, ha]

theorem firstVerified_sound (xs : List (Option α)) (a : α)
    (hout : (firstVerified valid xs).value = some a) : valid a := by
  induction xs with
  | nil => simp [firstVerified] at hout
  | cons x xs ih =>
      cases x with
      | none => exact ih (by simpa [firstVerified] using hout)
      | some b =>
          by_cases hb : valid b
          · have hba : b = a := by simpa [firstVerified, hb] using hout
            simpa [← hba] using hb
          · exact ih (by simpa [firstVerified, hb] using hout)

theorem firstVerified_mem (xs : List (Option α)) (a : α)
    (hout : (firstVerified valid xs).value = some a) : some a ∈ xs := by
  induction xs with
  | nil => simp [firstVerified] at hout
  | cons x xs ih =>
      cases x with
      | none =>
          exact List.mem_cons_of_mem _ (ih (by simpa [firstVerified] using hout))
      | some b =>
          by_cases hb : valid b
          · have hba : b = a := by simpa [firstVerified, hb] using hout
            simp [hba]
          · exact List.mem_cons_of_mem _
              (ih (by simpa [firstVerified, hb] using hout))

theorem firstVerified_complete (xs : List (Option α)) (a : α)
    (hmem : some a ∈ xs) (ha : valid a) :
    (firstVerified valid xs).value ≠ none := by
  induction xs with
  | nil => simp at hmem
  | cons x xs ih =>
      cases x with
      | none =>
          have ht : some a ∈ xs := by simpa using hmem
          simpa [firstVerified] using ih ht
      | some b =>
          by_cases hb : valid b
          · simp [firstVerified, hb]
          · have ht : some a ∈ xs := by
              rcases List.mem_cons.mp hmem with he | ht
              · have hab : a = b := Option.some.inj he
                exact False.elim (hb (hab ▸ ha))
              · exact ht
            simpa [firstVerified, hb] using ih ht

theorem firstVerified_success_iff (xs : List (Option α)) :
    (firstVerified valid xs).value ≠ none ↔
      ∃ a, some a ∈ xs ∧ valid a := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h
    exact ⟨a, firstVerified_mem valid xs a ha, firstVerified_sound valid xs a ha⟩
  · rintro ⟨a, hmem, ha⟩
    exact firstVerified_complete valid xs a hmem ha

theorem firstVerified_failure_iff (xs : List (Option α)) :
    (firstVerified valid xs).value = none ↔
      ∀ a, some a ∈ xs → ¬valid a := by
  constructor
  · intro hf a hm hv
    exact firstVerified_complete valid xs a hm hv hf
  · intro h
    by_contra hn
    obtain ⟨a, hm, hv⟩ := (firstVerified_success_iff valid xs).mp hn
    exact h a hm hv

/-- The scan inspects at most the supplied number of slots on every list,
including lists with no valid value or with arbitrarily many wrong guesses. -/
theorem firstVerified_slots_le_length (xs : List (Option α)) :
    (firstVerified valid xs).inspected ≤ xs.length := by
  induction xs with
  | nil => simp [firstVerified]
  | cons x xs ih =>
      cases x with
      | none => simpa [firstVerified] using Nat.succ_le_succ ih
      | some a =>
          by_cases ha : valid a
          · simp [firstVerified, ha]
          · simpa [firstVerified, ha] using Nat.succ_le_succ ih

theorem firstVerified_slots_on_failure (xs : List (Option α))
    (hf : (firstVerified valid xs).value = none) :
    (firstVerified valid xs).inspected = xs.length := by
  induction xs with
  | nil => simp [firstVerified]
  | cons x xs ih =>
      cases x with
      | none =>
          have ht : (firstVerified valid xs).value = none := by
            simpa [firstVerified] using hf
          simp [firstVerified, ih ht]
      | some a =>
          by_cases ha : valid a
          · simp [firstVerified, ha] at hf
          · have ht : (firstVerified valid xs).value = none := by
              simpa [firstVerified, ha] using hf
            simp [firstVerified, ha, ih ht]

theorem firstVerified_slots_positive (x : Option α) (xs : List (Option α)) :
    0 < (firstVerified valid (x :: xs)).inspected := by
  cases x with
  | none => simp [firstVerified]
  | some a =>
      by_cases ha : valid a <;> simp [firstVerified, ha]

/-- Skipping an entirely invalid prefix preserves the selected value and adds
exactly the prefix length to the inspected-slot counter. -/
theorem firstVerified_invalid_prefix (pre suffix : List (Option α))
    (hbad : ∀ a, some a ∈ pre → ¬valid a) :
    (firstVerified valid (pre ++ suffix)).value = (firstVerified valid suffix).value ∧
      (firstVerified valid (pre ++ suffix)).inspected =
        pre.length + (firstVerified valid suffix).inspected := by
  induction pre with
  | nil => simp
  | cons x pre ih =>
      have ht : ∀ a, some a ∈ pre → ¬valid a := by
        intro a ha
        exact hbad a (List.mem_cons_of_mem _ ha)
      obtain ⟨hv, hs⟩ := ih ht
      cases x with
      | none =>
          simp [firstVerified, hv, hs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      | some a =>
          have ha : ¬valid a := hbad a (by simp)
          simp [firstVerified, ha, hv, hs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- If a displayed pre has no valid candidate, the next valid candidate is
returned after exactly its one-based position many inspected slots. -/
theorem firstVerified_at_first_valid (pre suffix : List (Option α)) (a : α)
    (hbad : ∀ b, some b ∈ pre → ¬valid b) (ha : valid a) :
    (firstVerified valid (pre ++ some a :: suffix)).value = some a ∧
      (firstVerified valid (pre ++ some a :: suffix)).inspected = pre.length + 1 := by
  have h := firstVerified_invalid_prefix valid pre (some a :: suffix) hbad
  simpa [firstVerified, ha] using h

/-- An event describing an actually valid value in one fixed attempted slot.
Out-of-range slots cannot satisfy this predicate. -/
def validAtSlot (j : ℕ) (xs : List (Option α)) : Prop :=
  ∃ a, xs[j]? = some (some a) ∧ valid a

theorem firstVerified_success_of_slot (j : ℕ) (xs : List (Option α))
    (hslot : validAtSlot valid j xs) :
    (firstVerified valid xs).value ≠ none := by
  obtain ⟨a, ha, hv⟩ := hslot
  exact firstVerified_complete valid xs a (List.mem_of_getElem? ha) hv

noncomputable def eventMass {Ω : Type*} (s : Finset Ω) (q : Ω → ℝ)
    (event : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω ∈ s, if event ω then q ω else 0

noncomputable def successMass {Ω : Type*} (s : Finset Ω) (q : Ω → ℝ)
    (attempts : Ω → List (Option α)) : ℝ :=
  eventMass s q (fun ω => (firstVerified valid (attempts ω)).value ≠ none)

theorem eventMass_mono {Ω : Type*} (s : Finset Ω) (q : Ω → ℝ)
    (left right : Ω → Prop) (hq : ∀ ω ∈ s, 0 ≤ q ω)
    (himp : ∀ ω ∈ s, left ω → right ω) :
    eventMass s q left ≤ eventMass s q right := by
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro ω hω
  by_cases hl : left ω
  · simp [hl, himp ω hω hl]
  · by_cases hr : right ω
    · simpa [hl, hr] using hq ω hω
    · simp [hl, hr]

theorem eventMass_nonnegative {Ω : Type*} (s : Finset Ω) (q : Ω → ℝ)
    (event : Ω → Prop) (hq : ∀ ω ∈ s, 0 ≤ q ω) :
    0 ≤ eventMass s q event := by
  classical
  unfold eventMass
  apply Finset.sum_nonneg
  intro ω hω
  by_cases he : event ω
  · simpa [he] using hq ω hω
  · simp [he]

theorem eventMass_le_total {Ω : Type*} (s : Finset Ω) (q : Ω → ℝ)
    (event : Ω → Prop) (hq : ∀ ω ∈ s, 0 ≤ q ω) :
    eventMass s q event ≤ ∑ ω ∈ s, q ω := by
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro ω hω
  by_cases he : event ω
  · simp [he]
  · simpa [he] using hq ω hω

/-- Equality is derived from the recursive selector. It is not an assumed
success specification for an unspecified program. -/
theorem successMass_eq_valid_occurrence {Ω : Type*}
    (s : Finset Ω) (q : Ω → ℝ) (attempts : Ω → List (Option α)) :
    successMass valid s q attempts =
      eventMass s q (fun ω => ∃ a, some a ∈ attempts ω ∧ valid a) := by
  classical
  unfold successMass eventMass
  apply Finset.sum_congr rfl
  intro ω _
  dsimp only
  rw [firstVerified_success_iff]

/-- Any event that supplies a valid candidate contributes at least its weight
to selector success, regardless of correlations or competing candidates. -/
theorem occurrence_event_le_successMass {Ω : Type*}
    (s : Finset Ω) (q : Ω → ℝ) (attempts : Ω → List (Option α))
    (event : Ω → Prop) (hq : ∀ ω ∈ s, 0 ≤ q ω)
    (hocc : ∀ ω ∈ s, event ω → ∃ a, some a ∈ attempts ω ∧ valid a) :
    eventMass s q event ≤ successMass valid s q attempts := by
  apply eventMass_mono s q event _ hq
  intro ω hω he
  exact (firstVerified_success_iff valid (attempts ω)).mpr (hocc ω hω he)

theorem fixed_slot_mass_le_successMass {Ω : Type*}
    (s : Finset Ω) (q : Ω → ℝ) (attempts : Ω → List (Option α))
    (j : ℕ) (hq : ∀ ω ∈ s, 0 ≤ q ω) :
    eventMass s q (fun ω => validAtSlot valid j (attempts ω)) ≤
      successMass valid s q attempts := by
  apply eventMass_mono s q _ _ hq
  intro ω _ hslot
  exact firstVerified_success_of_slot valid j (attempts ω) hslot

/-- For normalized finite weights, a lower bound for one fixed slot is also a
lower bound for the implemented selector's success probability. -/
theorem fixed_slot_probability_bound {Ω : Type*}
    (s : Finset Ω) (q : Ω → ℝ) (attempts : Ω → List (Option α))
    (j : ℕ) (p : ℝ) (hq : ∀ ω ∈ s, 0 ≤ q ω)
    (hnorm : (∑ ω ∈ s, q ω) = 1)
    (hp : p ≤ eventMass s q (fun ω => validAtSlot valid j (attempts ω))) :
    p ≤ successMass valid s q attempts ∧
      0 ≤ successMass valid s q attempts ∧ successMass valid s q attempts ≤ 1 := by
  refine ⟨le_trans hp (fixed_slot_mass_le_successMass valid s q attempts j hq), ?_, ?_⟩
  · exact eventMass_nonnegative s q _ hq
  · have ht := eventMass_le_total s q
      (fun ω => (firstVerified valid (attempts ω)).value ≠ none) hq
    simpa [successMass, hnorm] using ht

/-- Instantiation with exact integer subset-sum verification. This certifies
only the selector's returned witness, not how its candidate list was produced. -/
theorem selected_pess_witness {n : ℕ} (w : Fin n → ℤ)
    (xs : List (Option (WitnessVerification.Pair n))) (p : WitnessVerification.Pair n)
    (hp : (firstVerified (WitnessVerification.Valid w) xs).value = some p) :
    WitnessVerification.Valid w p :=
  firstVerified_sound (WitnessVerification.Valid w) xs p hp

theorem selected_positive_pess_witness {n : ℕ} (w : Fin n → ℤ)
    (hw : ∀ i, 0 < w i) (xs : List (Option (WitnessVerification.Pair n)))
    (p : WitnessVerification.Pair n)
    (hp : (firstVerified (WitnessVerification.Valid w) xs).value = some p) :
    WitnessVerification.Valid w (WitnessVerification.cancel p) ∧
      Disjoint (WitnessVerification.cancel p).1 (WitnessVerification.cancel p).2 ∧
      (WitnessVerification.cancel p).1.Nonempty ∧
      (WitnessVerification.cancel p).2.Nonempty := by
  have hv := WitnessVerification.cancel_valid w p (selected_pess_witness w xs p hp)
  exact ⟨hv, WitnessVerification.cancel_disjoint p,
    WitnessVerification.valid_positive_nonempty w hw (WitnessVerification.cancel p) hv⟩

end PESS.VerifiedComposition
