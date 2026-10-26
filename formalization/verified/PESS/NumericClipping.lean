module

public import PESS.NumericCoefficient
public import PESS.QuantumSourceCircuit

@[expose] public section

/-! Rational safety clipping, including every unsuccessful scale guess. -/

namespace PESS.NumericClipping

open RationalComplex

def normSquare (x : Number) : ℚ := x.1 ^ 2 + x.2 ^ 2

theorem normSquare_value (x : Number) :
    (normSquare x : ℝ) = Complex.normSq (value x) := by
  simp [normSquare, value, Complex.normSq_apply]
  ring

/-- The branch is decided using only rational arithmetic. -/
def clip (x : Number) : Number := if normSquare x ≤ 4 / 9 then x else zero

theorem clip_bound (x : Number) : ‖value (clip x)‖ ≤ 2 / 3 := by
  unfold clip
  split_ifs with h
  · have hh : (normSquare x : ℝ) ≤ (4 / 9 : ℝ) := by
      have hc := (Rat.cast_le (K := ℝ)).mpr h
      norm_num at hc ⊢
      exact hc
    rw [normSquare_value, Complex.normSq_eq_norm_sq] at hh
    nlinarith [norm_nonneg (value x)]
  · norm_num

theorem clip_inactive {x : Number} {z : ℂ} {p : ℕ} (hp : 3 ≤ p)
    (hz : ‖z‖ ≤ 1 / 2) (he : ‖value x - z‖ ≤ (1 / 2 : ℝ) ^ p) : clip x = x := by
  have hs : (1 / 2 : ℝ) ^ p ≤ 1 / 8 := by
    have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hp
    norm_num at h
    exact h
  have hn : ‖value x‖ ≤ 5 / 8 := by
    have h := norm_add_le (value x - z) z
    rw [sub_add_cancel] at h
    linarith
  have hsq : (normSquare x : ℝ) ≤ 4 / 9 := by
    rw [normSquare_value, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (value x)]
  have hq : normSquare x ≤ 4 / 9 := by
    apply (Rat.cast_le (K := ℝ)).mp
    norm_num
    exact hsq
  exact ite_eq_left hq

def amplitude (p B : ℕ) {m q : ℕ} (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (k : ZMod q) : Number := clip (NumericCoefficient.amplitude p B d a k)

theorem amplitude_bound (p B : ℕ) {m q : ℕ} (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (k : ZMod q) :
    ‖value (amplitude p B d a k)‖ ≤ 2 / 3 := clip_bound _

theorem amplitude_error (p B : ℕ) (hp : 3 ≤ p) (hB : 0 < B)
    {m q : ℕ} [NeZero q] (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q)
    (hz : ‖FourierEvaluation.coefficient d a k / (4 * B : ℕ)‖ ≤ 1 / 2) :
    ‖value (amplitude p B d a k) - FourierEvaluation.coefficient d a k / (4 * B : ℕ)‖ ≤
      (1 / 2 : ℝ) ^ p := by
  have he := NumericCoefficient.amplitude_error p B hB d a k
  rw [amplitude, clip_inactive hp hz he]
  exact he

/-- Padded indices are rejected by an integer comparison. -/
def padded (p B : ℕ) {m q R : ℕ} (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (j : Fin R) : Number := if j.val < q then amplitude p B d a (j.val : ZMod q) else zero

theorem padded_bound (p B : ℕ) {m q R : ℕ} (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (j : Fin R) : ‖value (padded p B d a j)‖ ≤ 2 / 3 := by
  unfold padded
  split_ifs
  · exact amplitude_bound p B d a _
  · norm_num

end PESS.NumericClipping
