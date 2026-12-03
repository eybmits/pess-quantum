module
public import PESS.DenseAlgorithmForward
public import PESS.DenseAlgorithmTrie

@[expose] public section

/-!
# Finite random tapes for the actual capped sampler

A tape is a finite nested product of independent primitive draws. The
rejection interpreter stops at the first eligible entry, and its exact law
is the already proved capped rejection law. No random-set oracle is used.
-/

namespace PESS.DenseAlgorithmTape

open scoped BigOperators
open PESS.DenseBin PESS.DenseAlgorithmLaw PESS.DenseAlgorithmRejection
open PESS.DenseAlgorithmForward PESS.ProbabilisticControl

@[reducible] def Tape (A : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => A × Tape A n

instance tapeFintype (A : Type) [Fintype A] (n : ℕ) : Fintype (Tape A n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (A × Tape A n))

instance tapeDecidableEq (A : Type) [DecidableEq A] (n : ℕ) : DecidableEq (Tape A n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih => exact inferInstanceAs (DecidableEq (A × Tape A n))

noncomputable section

attribute [local instance] Classical.propDecidable

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [DecidableEq B] in
theorem law_eq_of_weights (p q : Law B) (h : p.weight = q.weight) : p = q := by
  cases p
  cases q
  cases h
  rfl

theorem law_eq_of_expect (p q : Law B) (h : ∀f, p.expect f = q.expect f) : p = q := by
  have hw : p.weight = q.weight := by
    funext b
    have hh := h (fun x => if x = b then 1 else 0)
    simpa [Law.expect] using hh
  cases p
  cases q
  cases hw
  rfl

/-- Exact independent repetition of the primitive finite draw. -/
def tapeLaw (p : Law A) : (n : ℕ) → Law (Tape A n)
  | 0 => pureLaw ()
  | n + 1 => bindLaw p (fun a => mapLaw (tapeLaw p n) (fun rest => (a, rest)))

theorem tape_expect_succ (p : Law A) (n : ℕ) (f : Tape A (n + 1) → ℝ) :
    (tapeLaw p (n + 1)).expect f =
      p.expect (fun a => (tapeLaw p n).expect (fun rest => f (a, rest))) := by
  rw [tapeLaw, bind_expect]
  simp only [PESS.DenseAlgorithmLaw.map_expect]

omit [DecidableEq A] [DecidableEq B] in
theorem expect_comm (p : Law A) (q : Law B) (f : A → B → ℝ) :
    p.expect (fun a => q.expect (fun b => f a b)) =
      q.expect (fun b => p.expect (fun a => f a b)) := by
  simp only [Law.expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The literal cap is tape length; unused draws may safely be ignored. -/
def reject (E : A → Prop) [DecidablePred E] : {n : ℕ} → Tape A n → Option A
  | 0, _ => none
  | _ + 1, (a, rest) => if E a then some a else reject E rest


omit [Fintype A] [DecidableEq A] in
theorem reject_sound (E : A → Prop) [DecidablePred E] {n : ℕ} (tape : Tape A n)
    (a : A) (h : reject E tape = some a) : E a := by
  induction n with
  | zero => cases h
  | succ n ih =>
      rcases tape with ⟨x, rest⟩
      by_cases hx : E x
      · have he : x = a := Option.some.inj (by simpa [reject, hx] using h)
        exact he ▸ hx
      · exact ih rest (by simpa [reject, hx] using h)

theorem validated_expect (p : Law A) (E : A → Prop) [DecidablePred E]
    (f : Option A → ℝ) :
    (validatedDraw p E).expect f = p.expect (fun a => f (if E a then some a else none)) := by
  have heq : validatedDraw p E = mapLaw p (fun a => if E a then some a else none) := by
    have hw : (validatedDraw p E).weight = (mapLaw p (fun a => if E a then some a else none)).weight := by
      funext o
      rw [validatedDraw_pushforward]
      simp only [mapLaw, bindLaw, pureLaw]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> simp
    exact law_eq_of_weights _ _ hw
  rw [heq, PESS.DenseAlgorithmLaw.map_expect]

omit [DecidableEq A] in
theorem retry_expect_succ (p : Law (Option A)) (n : ℕ) (f : Option A → ℝ) :
    (retryLaw p (n + 1)).expect f =
      p.expect (fun o => match o with
        | none => (retryLaw p n).expect f
        | some a => f (some a)) := by
  simp only [Law.expect, Fintype.sum_option, retryLaw, retryWeight]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  ring

/-- The finite-tape interpreter has exactly the capped stopping law already analyzed. -/
theorem reject_law (p : Law A) (E : A → Prop) [DecidablePred E] (n : ℕ) :
    mapLaw (tapeLaw p n) (reject E) = cappedReject p E n := by
  induction n with
  | zero =>
      apply law_eq_of_expect
      intro f
      rw [PESS.DenseAlgorithmLaw.map_expect]
      simp only [tapeLaw, pure_expect, reject]
      simp [cappedReject, retryLaw, retryWeight, Law.expect, Fintype.sum_option]
  | succ n ih =>
      apply law_eq_of_expect
      intro f
      rw [PESS.DenseAlgorithmLaw.map_expect, tape_expect_succ]
      change _ = (retryLaw (validatedDraw p E) (n + 1)).expect f
      rw [retry_expect_succ, validated_expect]
      congr 1
      funext a
      by_cases ha : E a
      · simp [reject, ha, Law.expect_const]
      · simp only [reject, ha, ite_false]
        rw [← PESS.DenseAlgorithmLaw.map_expect, ih]
        rfl


variable [Nonempty A]

/-- The set-valued specification reads one capped block per accepted rank. -/
def sampleSet (domain : Finset A) (cap : ℕ) : {k : ℕ} → Tape (Tape A cap) k → Option (Finset A)
  | 0, _ => some ∅
  | _ + 1, (block, rest) =>
      (sampleSet domain cap rest).bind fun chosen =>
        (reject (fresh domain chosen) block).map (fun x => insert x chosen)

/-- A sequential tape interpreter, with no preselected subset, realizes the exact forward law. -/
theorem sampleSet_law (domain : Finset A) (cap k : ℕ) :
    mapLaw (tapeLaw (tapeLaw (PESS.PrimeHash.uniformLaw A) cap) k) (sampleSet domain cap) =
      forward domain cap k := by
  induction k with
  | zero =>
      apply law_eq_of_expect
      intro f
      rw [PESS.DenseAlgorithmLaw.map_expect]
      simp only [tapeLaw, pure_expect, sampleSet, forward]
  | succ k ih =>
      apply law_eq_of_expect
      intro f
      rw [PESS.DenseAlgorithmLaw.map_expect, tape_expect_succ, expect_comm]
      calc
        _ = (tapeLaw (tapeLaw (PESS.PrimeHash.uniformLaw A) cap) k).expect
            (fun rest => (grow domain cap (sampleSet domain cap rest)).expect f) := by
          congr 1
          funext rest
          cases hs : sampleSet domain cap rest with
          | none => simp [sampleSet, hs, grow, pure_expect, Law.expect_const]
          | some chosen =>
              have h := congrArg
                (fun p => (mapLaw p (Option.map (fun x => insert x chosen))).expect f)
                (reject_law (PESS.PrimeHash.uniformLaw A) (fresh domain chosen) cap)
              simpa only [PESS.DenseAlgorithmLaw.map_expect, sampleSet, hs, Option.bind_some, grow] using h
        _ = (mapLaw (tapeLaw (tapeLaw (PESS.PrimeHash.uniformLaw A) cap) k)
            (sampleSet domain cap)).expect (fun o => (grow domain cap o).expect f) :=
          by rw [PESS.DenseAlgorithmLaw.map_expect]
        _ = (forward domain cap (k + 1)).expect f := by
          rw [ih, ← bind_expect]
          rfl

/-- Full tape-level refinement of the law used in the probability and dense-bin proofs. -/
theorem sampleSet_eq_distinct (domain : Finset A) (cap k : ℕ) (hk : k ≤ domain.card) :
    mapLaw (tapeLaw (tapeLaw (PESS.PrimeHash.uniformLaw A) cap) k) (sampleSet domain cap) =
      PESS.DenseAlgorithmDistinct.distinctLaw domain cap k hk := by
  rw [sampleSet_law, forward_eq_distinct domain cap k hk]

end
end PESS.DenseAlgorithmTape
