import Analysis.IntegerVisibleFamily
import PESS.CoreResourceWidths

/-! The width of every tested key is controlled by the original weights,
including all tags whose density is too small for the success estimate. -/
namespace PESS.IntegerVisibleWidths
open IntegerStructure IntegerPermutation IntegerKey IntegerHeadlineStructure
open IntegerHeadlineCore IntegerVisibleFamily CoreFamilyUniform CoreProductEncoding

private theorem source_coordinate {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p)
    (ht : t∈tags p) (j : Fin (signedCore b p t ht).dimension) :
    ∃ i, (signedCore b p t ht).weight j =
      (familyDescription (two n) b (fun _ => Nat.le_succ 1) p t).weight i := ⟨_,rfl⟩

theorem candidate_weight {n : ℕ} (a : Fin n → ℕ) (p : Plan (two n)) (t : Tag p)
    (ht : t∈tags p) (j : Fin (candidate a p t ht).m) :
    (candidate a p t ht).weight j ≤ total a := by
  let b := weights (sorted a) n
  obtain ⟨i,hi⟩ := source_coordinate b p t ht j
  change ((signedCore b p t ht).weight j).natAbs ≤ total a
  rw [hi,←total_invariant a]
  simpa only [StabilityFourier.boxSpan,two,Nat.reduceSub,one_mul,total] using
    CoreResourceWidths.family_weight (two n) b (fun _ => le_rfl) p t i

theorem family_weight {n : ℕ} (a : Fin n → ℕ) (c : Candidate n) (hc : c∈family a)
    (j : Fin c.m) : c.weight j ≤ total a := by
  obtain ⟨tag,_,rfl⟩ := List.mem_map.mp hc
  exact candidate_weight a _ tag.val _ j

theorem family_span {n : ℕ} (a : Fin n → ℕ) (c : Candidate n) (hc : c∈family a) :
    (List.ofFn c.weight).sum ≤ (n+1)*total a := by
  rw [List.sum_ofFn]
  calc
    ∑ j, c.weight j ≤ ∑ _ : Fin c.m, total a := Finset.sum_le_sum (fun j _ => family_weight a c hc j)
    _ = c.m*total a := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (family_spec a c hc).1

theorem family_span_bits {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n)
    (c : Candidate n) (hc : c∈family a) : (List.ofFn c.weight).sum.size ≤ 2*n := by
  apply Nat.size_le.mpr
  have h₁ : total a < 2^n := by omega
  have h₂ : n+1 ≤ 2^n := Nat.lt_two_pow_self
  calc
    (List.ofFn c.weight).sum ≤ (n+1)*total a := family_span a c hc
    _ ≤ 2^n*total a := Nat.mul_le_mul_right _ h₂
    _ < 2^n*2^n := Nat.mul_lt_mul_of_pos_left h₁ (by positivity)
    _ = 2^(2*n) := by rw [two_mul,pow_add]

end PESS.IntegerVisibleWidths
