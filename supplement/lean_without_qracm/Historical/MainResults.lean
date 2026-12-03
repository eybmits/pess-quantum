import Historical.NoReadOriginal
import Historical.IntegerReduction

/-! The polynomial-space endpoint of the integer trade-off using the zero-read
modular execution. All scalar preprocessing is charged in this model. -/
namespace PESS.PaperMain

open scoped BigOperators
open CarryCore StabilityProfile HybridExecution DenseBin DenseAlgorithmLaw PaperModular
open PaperIntegerReduction PESSProof.Historical.ModularCost

/-- One initialization and one read/add pair per input coordinate. -/
def sumProgram : (n : ℕ) → (Fin n → ℕ) → ℕ × ℕ
  | 0, _ => (1,1)
  | n+1, a =>
    let r := sumProgram n (fun i => a i.castSucc)
    (r.1 + a (Fin.last n), r.2 + 2)

theorem sumProgram_spec (n : ℕ) (a : Fin n → ℕ) :
    (sumProgram n a).1 = modulus a ∧ (sumProgram n a).2 = 2*n+1 := by
  induction n with
  | zero => simp [sumProgram,modulus]
  | succ n ih =>
    obtain ⟨hv,hc⟩ := ih (fun i => a i.castSucc)
    simp only [sumProgram, hv,hc,modulus,Fin.sum_univ_castSucc]
    constructor <;> omega

/-- Integer PESS, same model as the modular endpoint, from the original
weights, preserving actual subset indices. The returned prefix length is m ≤ n.
Both coefficient functions in the displayed bounds are explicit polynomials. -/
theorem integer_without_qracm (n : ℕ) (a : Fin n → ℕ) (hp : modulus a < 2^n) :
    ∃ (m : ℕ) (hm : m ≤ n) (E : Execution (Option (PaperTradeoff.Mask m × PaperTradeoff.Mask m))),
      (∀ xy, ¬ (indices hm xy.1 ≠ indices hm xy.2 ∧
        (∑ i ∈ indices hm xy.1, a i) = ∑ i ∈ indices hm xy.2, a i) →
        E.output.weight (some xy) = 0) ∧
      (2:ℝ)/3 ≤ success E.output ∧
      E.WorkBound (((2*n+1:ℕ):ℝ) + (((5*m+1:ℕ):ℝ)+(initWork m:ℝ) +
        4*(262144*((m+2:ℕ):ℝ)*(2*Real.sqrt (2^n:ℕ)))*
        ((localWork m+PaperNoReadTarget.surcharge (queryScale m):ℕ):ℝ))) ∧
      E.SpaceBound (bitCap m+PaperNoReadTarget.surcharge (queryScale m)) (m+40*(m+1)+16) ∧
      (∀ z, (E.usage z).tableReads = 0) := by
  let q := (sumProgram n a).1
  have eq : q = modulus a := (sumProgram_spec n a).1
  have : NeZero q := eq ▸ nonzero_modulus a
  have hq : q < 2^n := eq ▸ hp
  let m := prefixLength q
  let hm := (prefix_bounds (NeZero.pos q) hq).1
  let d := fun _ : Fin m => 2
  let hd : ∀ i, 1 ≤ d i := fun _ => by decide
  have hP : 1 < boxPopulation d := (BinaryResourceBounds.binary_population m) ▸
    lt_of_le_of_lt (show 1 ≤ q from NeZero.pos q) (prefix_bounds (NeZero.pos q) hq).2.1
  let a' (i : Fin n) : ℤ := a i
  let r := prefixRun q m a'
  let w : Fin m → ZMod q := fun i => (r.data[i.val]! : ZMod q)
  let E := withPrefix r (PaperNoReadModular.small d w hd hP)
  let prep : Usage := {classicalOps := (sumProgram n a).2, retainedRecords := 1}
  obtain ⟨safe,hs,hw,hspace,hz⟩ := PaperNoReadOriginal.original_modular_no_reads n q a' hq
  change (∀ z:E.History, (E.usage z).tableReads = 0) at hz
  refine ⟨m,hm,E.prepend [] prep,?_,?_,?_,?_,?_⟩
  · intro xy bad
    rw [Execution.prepend_output]
    apply safe
    rintro ⟨hne,hval⟩
    apply bad
    refine ⟨hne,?_⟩
    have castEq : (∑ i ∈ indices hm xy.1, (a i : ZMod q)) =
        ∑ i ∈ indices hm xy.2, (a i : ZMod q) := by simpa [a'] using hval
    have transfer (s t : Finset (Fin n)) (h : (∑ i ∈ s, (a i : ZMod q)) = ∑ i ∈ t, (a i : ZMod q)) :
        (∑ i ∈ s, a i) = ∑ i ∈ t, a i := by
      rw [eq] at h
      exact (subsets_agree a s t).mp h
    exact transfer _ _ castEq
  · simpa only [Execution.prepend_output] using hs
  · apply Execution.workBound_mono _ (Execution.prepend_workBound E [] prep _ hw)
    have hsqrt : Real.sqrt (2*(q:ℝ)) ≤ 2*Real.sqrt (2^n:ℕ) := by
      have le : (q:ℝ) ≤ (2^n:ℕ) := by exact_mod_cast hq.le
      nlinarith [Real.sq_sqrt (show 0 ≤ 2*(q:ℝ) by positivity),
        Real.sq_sqrt (Nat.cast_nonneg (2^n)), Real.sqrt_nonneg (2*(q:ℝ)),
        Real.sqrt_nonneg (2^n:ℕ)]
    simp only [prep, Usage.work, Nat.add_zero, (sumProgram_spec n a).2]
    gcongr
  · apply Execution.prepend_space _ _ _ _ _ hspace
    exact ⟨Nat.zero_le _,by dsimp [prep]; omega⟩
  · intro z
    change 0 + (E.usage z).tableReads = 0
    exact (Nat.zero_add _).trans (hz z)

/-- Uniform polynomials for the two implementations. -/
def loadWork (n : ℕ) := localWork n + PaperNoReadTarget.surcharge (queryScale n)
def setup (n : ℕ) := (2*n+1) + (5*n+1) + initWork n
def workPoly (n : ℕ) := 10^100*(n+11)^80 + setup n + 8*262144*(n+2)*loadWork n
def bitPoly (n : ℕ) := 10^80*(n+11)^80 + bitCap n + PaperNoReadTarget.surcharge (queryScale n)
def recordPoly (n : ℕ) := 10^100*(n+11)^80 + n + 40*(n+1)+16

private theorem monotone_bounds {m n : ℕ} (h : m ≤ n) :
    initWork m ≤ initWork n ∧ loadWork m ≤ loadWork n ∧
    bitCap m + PaperNoReadTarget.surcharge (queryScale m) ≤ bitPoly n := by
  have hq : queryScale m ≤ queryScale n := by unfold queryScale; omega
  have hi : inputScale m ≤ inputScale n := by unfold inputScale; omega
  have hl : localWork m ≤ localWork n := by
    unfold localWork NativeSamplerCost.inputPolynomial queryWork
    gcongr
  have hb : bitCap m ≤ bitCap n := by
    unfold bitCap NativeSamplerSpace.inputPolynomial
    gcongr
  have H := PaperNoReadTarget.surcharge_mono hq
  refine ⟨by unfold initWork; gcongr, Nat.add_le_add hl H,?_⟩
  unfold bitPoly
  omega

private theorem full_indices {n : ℕ} (x : PaperTradeoff.Mask n) :
    indices (Nat.le_refl n) x = PaperTradeoff.subset x := by
  have h : embedIndex (Nat.le_refl n) = Function.Embedding.refl _ := by ext i; rfl
  simp [indices,h]

/-- The full integer time/space trade-off, including the zero-read
polynomial-space endpoint, in one quantified statement. -/
theorem integer_tradeoff (n : ℕ) (a : Fin n → ℕ) (ha : ∀ i, 0 < a i)
    (hp : modulus a < 2^n) (S : ℕ) (hS : 1 ≤ S) (h4 : S^4 ≤ 2^n) :
    ∃ (m : ℕ) (hm : m ≤ n) (E : Execution (Option (PaperTradeoff.Mask m × PaperTradeoff.Mask m))),
      (∀ xy, ¬ (indices hm xy.1 ≠ indices hm xy.2 ∧
        (∑ i ∈ indices hm xy.1, a i) = ∑ i ∈ indices hm xy.2, a i) →
        E.output.weight (some xy) = 0) ∧
      (2:ℝ)/3 ≤ success E.output ∧
      E.WorkBound ((workPoly n:ℝ)*(Real.sqrt (2^n:ℕ)/S)) ∧
      E.SpaceBound (bitPoly n) (S*recordPoly n) ∧
      (S=1 → ∀ z, (E.usage z).tableReads = 0) := by
  by_cases hs : S=1
  · subst S
    obtain ⟨m,hm,E,safe,succ,work,space,reads⟩ := integer_without_qracm n a hp
    obtain ⟨hi,hl,hb⟩ := monotone_bounds hm
    have hroot : (1:ℝ) ≤ Real.sqrt (2^n:ℕ) := by
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      exact_mod_cast (show (1:ℕ)^2 ≤ 2^n by
        simpa only [one_pow] using Nat.one_le_pow n 2 (by decide))
    refine ⟨m,hm,E,safe,succ,?_,?_,fun _ => reads⟩
    · apply Execution.workBound_mono _ work
      rw [Nat.cast_one, div_one]
      have hs0 : 2*n+1 + (5*m+1) + initWork m ≤ setup n := by unfold setup; omega
      have hpre : ((2*n+1:ℕ):ℝ)+((5*m+1:ℕ):ℝ)+(initWork m:ℝ) ≤ (setup n:ℝ)*Real.sqrt (2^n:ℕ) :=
        (show _ ≤ (setup n:ℝ) from by exact_mod_cast hs0).trans (le_mul_of_one_le_right (by positivity) hroot)
      have hterm : (8*262144*(m+2)*loadWork m : ℕ) ≤ 8*262144*(n+2)*loadWork n := by gcongr
      have hterm' := mul_le_mul_of_nonneg_right
        (show ((8*262144*(m+2)*loadWork m:ℕ):ℝ) ≤ ((8*262144*(n+2)*loadWork n:ℕ):ℝ) from by exact_mod_cast hterm)
        (Real.sqrt_nonneg (2^n:ℕ))
      have hnon : 0 ≤ ((10^100*(n+11)^80:ℕ):ℝ)*Real.sqrt (2^n:ℕ) := by positivity
      unfold workPoly
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hterm' hnon ⊢
      change _ ≤ _ at hpre
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hpre
      change _ ≤ _ at hterm'
      unfold loadWork at hterm' ⊢
      push_cast
      push_cast at hterm' hpre hnon
      linarith only [hpre,hterm',hnon]
    · apply Execution.space_mono _ space hb
      simp only [one_mul]
      unfold recordPoly
      omega
  · let d := fun _ : Fin n => 2
    let E := NativeIntegerExecution.run d a (fun _ => by decide) ha
      (NativeBinaryExecution.promise n a hp) S hS
    obtain ⟨safe,succ,work,space⟩ := PaperTradeoff.all_budgets n a ha hp S hS h4
    refine ⟨n,Nat.le_refl n,E,?_,succ,?_,?_,fun h => False.elim (hs h)⟩
    · intro xy bad
      apply safe
      rintro ⟨hne,heq⟩
      apply bad
      simpa only [full_indices] using And.intro hne (show
        (∑ i ∈ PaperTradeoff.subset xy.1, a i) = ∑ i ∈ PaperTradeoff.subset xy.2, a i from by exact_mod_cast heq)
    · apply Execution.workBound_mono _ work
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hx : 10^100*(n+11)^80 ≤ workPoly n := by unfold workPoly; omega
      exact_mod_cast hx
    · apply Execution.space_mono _ space
      · unfold bitPoly; omega
      · calc
          10^100*S*(n+11)^80 = S*(10^100*(n+11)^80) := by ring
          _ ≤ _ := Nat.mul_le_mul_left S (by unfold recordPoly; omega)

end PESS.PaperMain
