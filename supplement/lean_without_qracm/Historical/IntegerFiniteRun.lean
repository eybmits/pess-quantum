import Historical.IntegerHeadlineMasks
import PESS.DenseAlgorithmLaw

/-! Deterministic base case of the integer algorithm, in original coordinates. -/
namespace PESS.IntegerFiniteRun
open IntegerStructure IntegerHeadlineMasks DenseAlgorithmLaw DenseBin
open PESSProof.Integer PivotAccess ResidueFamily

abbrev Pair (n : ℕ) := Finset (Fin n) × Finset (Fin n)
def output {n : ℕ} (a : Fin n → ℕ) : Option (Pair n) :=
  (solve (List.ofFn a)).map fun z => (positions n z.1, positions n z.2)

theorem output_correct {n : ℕ} (a : Fin n → ℕ) (hp : total a + 1 < 2^n) :
    ∃ z, output a = some z ∧ z.1 ≠ z.2 ∧ value a z.1 = value a z.2 := by
  obtain ⟨p,found,hl,hr,ne,eq⟩ := solve_complete (List.ofFn a)
    (by simpa [Promise, total, List.sum_ofFn] using hp)
  refine ⟨(positions n p.1, positions n p.2),by simp [output,found],mask_collision a (mem_inputs.mpr hl) (mem_inputs.mpr hr) ne ?_⟩
  exact congrArg Int.ofNat eq

/-- At most 2^31 outer masks and 2^31 inner masks in the exhaustive base case. -/
theorem base_search_size {n : ℕ} (short : n < 32) : (masks n).length ^ 2 ≤ 2^62 := by
  rw [masks_length, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end PESS.IntegerFiniteRun
