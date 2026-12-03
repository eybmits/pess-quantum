module

public import PESS.CountingOrdinaryBridge
public import PESS.AlgorithmComposition

@[expose] public section

open scoped BigOperators

namespace PESS.CoreAlgorithmLaw

open PESS.CarryCore PESS.CoreProductEncoding PESS.DenseBin PESS.DenseAlgorithmLaw
open PESS.AlgorithmComposition PESS.StabilityBranchBudget

variable {X : Type*} [Fintype X] [DecidableEq X] {f : X → ℤ}

/-- Numeric mixed-radix enumeration, rather than a list supplied by an oracle. -/
def inputs (D : Description X f) : List X :=
  List.ofFn (fun z => D.encode.symm ((PESS.MixedRadix.rankEquiv D.radix).symm z))

omit [Fintype X] [DecidableEq X] in
theorem inputs_complete (D : Description X f) (x : X) : x ∈ inputs D := by
  simp only [inputs, List.mem_ofFn]
  exact ⟨PESS.MixedRadix.rankEquiv D.radix (D.encode x), by simp⟩

omit [Fintype X] [DecidableEq X] in
theorem inputs_nodup (D : Description X f) : (inputs D).Nodup := by
  apply List.nodup_ofFn.mpr
  exact D.encode.symm.injective.comp (PESS.MixedRadix.rankEquiv D.radix).symm.injective

omit [DecidableEq X] in
theorem inputs_length (D : Description X f) : (inputs D).length = Fintype.card X := by
  rw [inputs, List.length_ofFn]
  have h := Fintype.card_congr (D.encode.trans (PESS.MixedRadix.rankEquiv D.radix))
  simpa only [Fintype.card_fin] using h.symm

noncomputable def enumerate (D : Description X f) : Law (Option (X × X)) :=
  pureLaw (PESS.SortedDictionary.prepare f (inputs D)).collision

theorem enumerate_support (D : Description X f) (xy : X × X)
    (hbad : ¬(xy.1 ≠ xy.2 ∧ f xy.1 = f xy.2)) :
    (enumerate D).weight (some xy) = 0 := by
  unfold enumerate pureLaw
  apply ite_eq_right
  intro he
  exact hbad (PESS.SortedDictionary.prepare_sound f (inputs D) (inputs_nodup D) xy.1 xy.2 he).2.2

theorem enumerate_success (D : Description X f) (hF : 0 < totalExcess f) :
    success (enumerate D) = 1 := by
  cases hc : (PESS.SortedDictionary.prepare f (inputs D)).collision with
  | some pair => simp only [enumerate, hc, pure_success, Option.isSome_some, ite_true]
  | none =>
      have hinj : Function.Injective f := by
        intro x y hxy
        have hx := (PESS.SortedDictionary.lookup_correct f (inputs D) hc (f x) x).mpr
          ⟨inputs_complete D x, rfl⟩
        have hy := (PESS.SortedDictionary.lookup_correct f (inputs D) hc (f x) y).mpr
          ⟨inputs_complete D y, hxy.symm⟩
        exact Option.some.inj (hx.symm.trans hy)
      have hzero : totalExcess f = 0 := by
        simp only [totalExcess, excess, Finset.card_image_of_injective _ hinj, Nat.sub_self]
      omega

/-- The dense routine runs on the literal signed binary-place program and
decodes its two answers through the exact product equivalence. -/
noncomputable def dense (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card X) : Law (Option (X × X)) :=
  push (PESS.CountingBitSplit.denseSolver (PESS.CountingOrdinaryBridge.descriptionProgram D)
    S Delta hS (by simpa only [PESS.CountingOrdinaryBridge.description_card] using hSN))
    (fun xy => ((PESS.CountingOrdinaryBridge.descriptionEquiv D).symm xy.1,
      (PESS.CountingOrdinaryBridge.descriptionEquiv D).symm xy.2))

theorem dense_support (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card X) (xy : X × X)
    (hbad : ¬(xy.1 ≠ xy.2 ∧ f xy.1 = f xy.2)) :
    (dense D S Delta hS hSN).weight (some xy) = 0 := by
  apply push_support _ _
    (fun z => z.1 ≠ z.2 ∧ PESS.CountingBitAdditive.key _ z.1 = PESS.CountingBitAdditive.key _ z.2)
    (fun z => z.1 ≠ z.2 ∧ f z.1 = f z.2)
    (PESS.CountingBitSplit.denseSolver_support _ _ _ _ _)
  · intro z hz
    refine ⟨fun he => hz.1 ((PESS.CountingOrdinaryBridge.descriptionEquiv D).symm.injective he), ?_⟩
    have hx := PESS.CountingOrdinaryBridge.description_key D
      ((PESS.CountingOrdinaryBridge.descriptionEquiv D).symm z.1)
    have hy := PESS.CountingOrdinaryBridge.description_key D
      ((PESS.CountingOrdinaryBridge.descriptionEquiv D).symm z.2)
    simp only [Equiv.apply_symm_apply] at hx hy
    exact hx.symm.trans (hz.2.trans hy)
  · exact hbad

theorem dense_success (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card X) (hD : 0 < Delta)
    (hdense : Fintype.card X ≤ S * Delta) (hF : Delta ≤ totalExcess f) :
    (2 : ℝ) / 3 ≤ success (dense D S Delta hS hSN) := by
  rw [dense, push_success]
  apply PESS.CountingBitSplit.denseSolver_success _ _ _ _ _ hD
  · simpa only [PESS.CountingOrdinaryBridge.description_card] using hdense
  · have hf := hF
    rw [← PESS.CountingOrdinaryBridge.description_excess D] at hf
    simpa only [totalExcess, excess, Finset.card_univ] using hf

/-- Exact small-core enumeration, oversized-threshold skip, or dense solve. -/
noncomputable def candidate (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S) :
    Law (Option (X × X)) :=
  if hsmall : Fintype.card X ≤ S then enumerate D
  else if Fintype.card X ≤ Delta then PESS.QuantumUniformSolver.failLaw
  else dense D S Delta hS (by omega)

theorem candidate_support (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S)
    (xy : X × X) (hbad : ¬(xy.1 ≠ xy.2 ∧ f xy.1 = f xy.2)) :
    (candidate D S Delta hS).weight (some xy) = 0 := by
  unfold candidate
  split_ifs
  · exact enumerate_support D xy hbad
  · rfl
  · exact dense_support D S Delta hS _ xy hbad

theorem candidate_success (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S)
    (hD : 0 < Delta) (hDM : Delta < Fintype.card X)
    (hdense : Fintype.card X ≤ S * Delta) (hF : Delta ≤ totalExcess f) :
    (2 : ℝ) / 3 ≤ success (candidate D S Delta hS) := by
  unfold candidate
  split_ifs with hsmall hskip
  · rw [enumerate_success D (lt_of_lt_of_le hD hF)]
    norm_num
  · omega
  · exact dense_success D S Delta hS (by omega) hD hdense hF

theorem candidate_success_of_legal (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S)
    (hD : 0 < Delta) (hF : Delta ≤ totalExcess f)
    (hskip : candidateAction S (Fintype.card X) Delta ≠ .skip)
    (hlegal : candidateAction S (Fintype.card X) Delta = .dense → Fintype.card X ≤ S * Delta) :
    (2 : ℝ) / 3 ≤ success (candidate D S Delta hS) := by
  unfold candidate
  split_ifs with hsmall hlarge
  · rw [enumerate_success D (lt_of_lt_of_le hD hF)]
    norm_num
  · exact False.elim (hskip (by simp only [candidateAction, ite_eq_right hsmall, ite_eq_left hlarge]))
  · apply dense_success D S Delta hS (by omega) hD _ hF
    exact hlegal (by simp only [candidateAction, ite_eq_right hsmall, ite_eq_right hlarge])

end PESS.CoreAlgorithmLaw
