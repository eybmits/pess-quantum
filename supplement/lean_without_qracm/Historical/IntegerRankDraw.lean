import PESS.SearchTrace
import PESS.DenseAlgorithmTape

/-! A capped fair-bit implementation of one finite rank draw. The input range
may depend on previous observations. A timeout is observable and all ranks
have exactly the same unconditional probability. -/
namespace PESS.IntegerRankDraw
open DenseBin DenseAlgorithmLaw DenseAlgorithmRejection DenseAlgorithmTape PrimeHash
open scoped BigOperators

abbrev Rank (m : ℕ) := Fin (2^m.size)
def accept (m : ℕ) (x : Rank m) : Prop := x.val < m
instance (m : ℕ) : DecidablePred (accept m) := fun _ => inferInstanceAs (Decidable (_ < _))

def tapeRead (m t : ℕ) (bits : Tape (Rank m) t) : Option (Rank m) := reject (accept m) bits

noncomputable def draw (m t : ℕ) : Law (Option (Rank m)) :=
  mapLaw (tapeLaw (SearchTrace.fairBitsLaw m.size) t) (tapeRead m t)

theorem draw_eq (m t : ℕ) :
    draw m t = cappedReject (uniformLaw (Rank m)) (accept m) t := by
  rw [draw,SearchTrace.fairBitsLaw_uniform]
  exact reject_law .. 

private theorem count (m : ℕ) [D : DecidablePred (accept m)] :
    (Finset.univ.filter (accept m)).card = m := by
  have space := (Nat.lt_size_self m).le
  let e := (Fin.castLEEmb space)
  have eq : Finset.univ.filter (accept m)=Finset.univ.map e := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro hx
      exact ⟨⟨x.val,hx⟩,Fin.ext rfl⟩
    · rintro ⟨y,rfl⟩
      exact y.isLt
  simp [eq]

theorem per_rank (m t : ℕ) (hm : 0<m) (x : Rank m) :
    (draw m t).weight (some x) =
      if accept m x then (1 - (draw m t).weight none) / m else 0 := by
  rw [draw_eq]
  convert capped_uniform_weight (accept m) t (by rw [count]; exact hm) x using 1
  simp only [count]

/-- A logarithmic timeout in the maximum number of calls bounds the total
probability loss allowed for this primitive, including non-dyadic ranges. -/
theorem timeout (m calls : ℕ) (hm : 0<m) :
    (calls+1:ℝ) * (draw m (rejectionCap calls)).weight none ≤ 1/32 := by
  rw [draw_eq]
  apply le_trans _ (rejectionCap_loss calls)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply capped_failure_bound
  rw [uniform_mass, count, Fintype.card_fin]
  have h : 2^m.size ≤ 2*m := by
    have pos := Nat.size_pos.mpr hm
    have one : m.size - 1 < m.size := by omega
    have prior := Nat.lt_size.mp one
    calc
      _ = 2^(m.size-1+1) := by congr 1; omega
      _ = 2*2^(m.size-1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left 2 prior
  have hd : (0:ℝ)<(2^m.size:ℕ) := by positivity
  apply (le_div_iff₀ hd).mpr
  have upper : ((2^m.size:ℕ):ℝ) ≤ 4*m := by exact_mod_cast (show 2^m.size ≤ 4*m by omega)
  linarith
end PESS.IntegerRankDraw
