import Analysis.IntegerHeadlineCore
import Historical.IntegerHeadlineMasks
import Historical.IntegerHeadlineDense

/-! From the original weights to a useful concrete dense key and the raw
draw cap on that key, with the collision decoder expressed on literal masks.
The witness for the useful key is existential; this theorem is a reduction,
not an implementation that knows which member of the family succeeds. -/
namespace PESS.IntegerHeadlineOriginal

open IntegerStructure IntegerKey IntegerPermutation IntegerHeadlineBudget
open IntegerHeadlineThreshold IntegerHeadlineDense PivotAccess ResidueFamily
open PaperBirthday DenseBin PrimeHash ConcreteDense IntegerHeadlineBatches

theorem large_core {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n)
    (large : ((2^budgetBits n:ℕ):ℤ)^2*2^n < distance (weights (sorted a) n)^2) :
    ∃ m≤n+1, ∃ w : Fin m → ℕ, ∃ decode : Mask → Finset (Fin n),
      let ws := List.ofFn w
      (∀ x ∈ inputs ws, ∀ y ∈ inputs ws, x≠y → pivotKey ws x=pivotKey ws y →
        decode x≠decode y ∧ value a (decode x)=value a (decode y)) ∧
      (0 < threshold n m ∧ threshold n m ≤ IntegerHeadlineDense.excess ws) ∧
      ConcreteDense.samples m ws.sum.size (radiusCap (block n m)) (block n m) (threshold n m) ≤
        trialCap n m ws.sum.size := by
  obtain ⟨m,hm,w,decode,hdecode,_,a₁,a₂⟩ :=
    IntegerHeadlineCore.large_binary_source a promise (2^budgetBits n) large
  refine ⟨m,hm,w,fun x => decode (IntegerHeadlineMasks.positions m x),?_,
    ⟨(usable n m).1,?_⟩,draw_cap ..⟩
  · intro x hx y hy diff same
    obtain ⟨h₁,h₂⟩ := IntegerHeadlineMasks.mask_collision w hx hy diff same
    exact hdecode _ _ h₁ h₂
  · exact (within_excess _ _ _ a₁ a₂).trans_eq (IntegerHeadlineMasks.excess_ofFn w)

/-- On a useful member of the large-distance family the bounded concrete
dense experiment returns a collision of the original weights. Its budget
uses the same number of raw draws as its success proof. -/
theorem large_core_trial {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n)
    (large : ((2^budgetBits n:ℕ):ℤ)^2*2^n < distance (weights (sorted a) n)^2) :
    ∃ m≤n+1, ∃ w : Fin m → ℕ, ∃ decode : Mask → Finset (Fin n),
      let ws := List.ofFn w
      let h := block n ws.length
      let d := radii n ws
      let k := samples ws.length ws.sum.size (radiusCap h) h (threshold n ws.length)
      ∀ tested : ∀ i, PESSProof.Dictionary.balancedTest (ws.take i.val) (d i) = none,
      ∃ valid : ∀ i, d i ≤ (ws.take i.val).length,
        let B := fun i => (arms ws h d valid tested i).flatPlan
        let law := mixedTrial (fun i => (B i).History k) (uniformLaw (Fin (h+1))) (fun i => (B i).trialLaw k)
        let ok := fun hist : Σ i, (B i).History k => ∃ z,
          (finish (B hist.1) k (pivotKey ws) hist.2).1 = some z ∧
          z.1 ∈ inputs ws ∧ z.2 ∈ inputs ws ∧ z.1 ≠ z.2 ∧ pivotKey ws z.1 = pivotKey ws z.2
        let E := DenseAlgorithmRejection.cappedReject law ok (2*(100*(1+hashLoss ws.length ws.sum.size)*(h+1)))
        (2:ℝ)/3 ≤ DenseAlgorithmLaw.success E ∧
          (∀ hist, E.weight (some hist) ≠ 0 → ∃ z,
            (finish (B hist.1) k (pivotKey ws) hist.2).1 = some z ∧
            decode z.1 ≠ decode z.2 ∧ value a (decode z.1)=value a (decode z.2)) ∧
          k ≤ trialCap n ws.length ws.sum.size := by
  obtain ⟨m,hm,w,decode,lift,_,f,s⟩ :=
    IntegerHeadlineCore.large_binary_source a promise (2^budgetBits n) large
  let ws := List.ofFn w
  have f' : (2^ws.length)^2 ≤ 64^2*(2*n+1)^2*2^n*IntegerHeadlineDense.excess ws := by
    simpa only [ws,List.length_ofFn,← show IntegerHeadlineDense.excess (List.ofFn w)=_ from
      (IntegerHeadlineMasks.excess_ofFn w).symm] using f
  have s' : (2^ws.length)^2*(2^budgetBits n)^2 ≤ 64^2*(2*n+1)^4*2^n*(IntegerHeadlineDense.excess ws)^2 := by
    simpa only [ws,List.length_ofFn,← show IntegerHeadlineDense.excess (List.ofFn w)=_ from
      (IntegerHeadlineMasks.excess_ofFn w).symm] using s
  refine ⟨m,hm,w,fun x => decode (IntegerHeadlineMasks.positions m x),?_⟩
  dsimp only
  intro tested
  obtain ⟨valid,prob,sound,cap,_⟩ := with_visible_parameters n ws tested f' s'
  refine ⟨valid,prob,?_,cap⟩
  intro hist hit
  obtain ⟨z,eq,hx,hy,ne,same⟩ := sound hist hit
  obtain ⟨hn,he⟩ := IntegerHeadlineMasks.mask_collision w hx hy ne same
  exact ⟨z,eq,lift _ _ hn he⟩

end PESS.IntegerHeadlineOriginal
