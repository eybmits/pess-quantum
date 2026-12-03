import Historical.IntegerDenseFairRun
import Historical.IntegerFairBits

/-! Uniform upper bounds on the number and widths of the finite-rank calls
in the fair-bit dense solver. Counts include dummy padding and both complete
attempts. Pool widths are computed before their rank draws. -/
namespace PESS.IntegerDenseFairRun
open IntegerFairProgram IntegerDenseRun IntegerHeadlineThreshold ResidueFamily
open DenseAlgorithmRejection
noncomputable section

def armWidth {ws os : List ℕ} (C : Parameters ws os) :=
  1 + C.P.card.size + C.R.card.size + (C.P.sup Nat.size) + C.cap.size + C.addressSize.size

private theorem arm_fits {ws os : List ℕ} (C : Parameters ws os) (k w : ℕ) (h : armWidth C≤w)
    {A} (next : IntegerDenseFair.History C k → Program A 0) (hn : ∀ x,fits w (next x)) :
    fits w (IntegerDenseFair.arm C k next) := by
  unfold IntegerDenseFair.arm
  unfold armWidth at h
  apply fits_prime _ _ _ (by omega)
  intro p
  have hp : p.val.size≤C.P.sup Nat.size := Finset.le_sup p.property
  apply fits_vector _ _ _ _ (by omega)
  intro labels
  apply fits_prime _ _ _ (by omega)
  intro r
  refine ⟨by omega,?_⟩
  intro v
  apply fits_vector _ _ _ _ (by omega)
  intro l
  apply fits_vector _ _ _ _ (by omega)
  intro s
  exact hn _

def width (n : ℕ) (ws : List ℕ) (t : Tested n ws) :=
  1+(block n ws.length+1).size+Finset.univ.sup (fun i : Tag n ws => armWidth (params n ws t i))

theorem raw_fits (n : ℕ) (ws : List ℕ) (t : Tested n ws) :
    fits (width n ws t) (rawTagged n ws t) := by
  unfold rawTagged
  constructor
  · unfold width; omega
  · intro i
    apply fits_pad _ _ (by unfold width; omega)
    apply arm_fits
    · have h := Finset.le_sup (f:=fun j => armWidth (params n ws t j)) (Finset.mem_univ i)
      unfold width
      omega
    · exact fun _ => trivial

theorem tagged_fits (n : ℕ) (ws : List ℕ) (t : Tested n ws) :
    fits (width n ws t) (tagged n ws t) := fits_mapped _ _ (raw_fits n ws t)

def programWidth (n : ℕ) (ws : List ℕ) :=
  match h : early n ws with
  | some _ => 1
  | none => width n ws (tested_of_empty n ws h)

/-- The largest bit-tape reservation for the complete run, counting both
physical attempts. Success can only reduce consumption. -/
theorem full_bits (n : ℕ) (ws : List ℕ) :
    let p := program n ws
    2*bitCap p.1 p.2 ≤ 2*p.1*(rejectionCap p.1 * programWidth n ws) := by
  dsimp only
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left 2
  apply bit_bound
  by_cases h : early n ws=none
  · have W : programWidth n ws=width n ws (tested_of_empty n ws h) := by
      unfold programWidth
      split
      next _ ne => simp [h] at ne
      next => rfl
    rw [W]
    simp only [program,dite_eq_left h]
    exact fits_retry _ (by unfold width; omega) (tagged_fits ..) _
  · have W : programWidth n ws=1 := by
      unfold programWidth
      split
      next => rfl
      next ne => contradiction
    rw [W]
    simp only [program,dite_eq_right h]
    exact fits_dummy le_rfl _ _

end
end PESS.IntegerDenseFairRun
