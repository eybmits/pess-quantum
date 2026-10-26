module

public import PESS.RawLoaderProgram

@[expose] public section

/-! Operation counts for the exact integer programs, including every digit,
rounding, residue, clipping, and padding branch.  The public precision bound
below depends on logarithms of the numerical digit sizes. -/

open scoped BigOperators

namespace PESS.RawCoefficientCost

open RawProgram RawNumeric RawNumericProgram RawCoefficientProgram

set_option maxHeartbeats 1500000

def digitBound (p D : ℕ) : ℕ :=
  300 * (NumericCoefficient.digitPrecision p D + 65) ^ 2 +
    95 * GeometricEvaluation.rounds D + 10

theorem digit_steps {n : ℕ} (p D q a : ℕ) (index : Fin n) :
    (RawCoefficientProgram.digit p D q a index).code.steps ≤ digitBound p D := by
  let r := residue q a index
  let c := RawNumericProgram.character (NumericCoefficient.digitPrecision p D) q r.result
  have hc := character_steps (NumericCoefficient.digitPrecision p D) q r.result
  change c.code.steps ≤ 300 * (NumericCoefficient.digitPrecision p D + 65) ^ 2 at hc
  have hg := geometric_steps (NumericCoefficient.digitPrecision p D) c.result D
  simp only [RawCoefficientProgram.digit, Build.append, Build.map, Program.steps_append]
  change r.code.steps + (c.code.steps + (geometric (NumericCoefficient.digitPrecision p D) c.result D).code.steps) ≤ _
  change 4 + (c.code.steps + (geometric (NumericCoefficient.digitPrecision p D) c.result D).code.steps) ≤ _
  unfold digitBound
  omega

def factorsBound (p : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  3 + (xs.map (fun da => digitBound p da.1 + 12)).sum

theorem factors_steps {n : ℕ} (p q : ℕ) (index : Fin n) (xs : List (ℕ × ℕ)) :
    (factors p q index xs).code.steps ≤ factorsBound p xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons da xs ih =>
      rcases da with ⟨D, a⟩
      let first := RawCoefficientProgram.digit p D q a index
      let rest := factors p q (Fin.castLE first.code.le index) xs
      have hf := digit_steps p D q a index
      have hr := ih (Fin.castLE first.code.le index)
      change first.code.steps ≤ digitBound p D at hf
      change rest.code.steps ≤ factorsBound p xs at hr
      rw [factors]
      simp only [Build.append, Program.steps_append]
      change first.code.steps + (rest.code.steps +
        (pairMulRounded p (first.result.lift rest.code) rest.result).code.steps) ≤ _
      rw [pairMulRounded_steps]
      simp only [factorsBound, List.map_cons, List.sum_cons] at hr ⊢
      omega

theorem coefficient_steps {n m q : ℕ} (p : ℕ) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (index : Fin n) :
    (coefficient p d a index).code.steps =
      (normalized (p + (∏ i, d i).log2 + 1) d a index).code.steps + 13 := by
  simp only [coefficient, Build.append, Program.steps_append, pairScaleConstant_steps,
    pairConstant, zeroTest, selectPair, Program.steps]

theorem padded_steps {n m q : ℕ} (p B : ℕ) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (index : Fin n) :
    (padded p B d a index).code.steps ≤
      factorsBound (p + (∏ i, d i).log2 + 1 + 2 * m + 1)
        (List.ofFn fun i : Fin m => (d i, (a i).val)) + 45 := by
  let r := residue q 1 index
  have hf := factors_steps (p + (∏ i, d i).log2 + 1 + 2 * m + 1) q r.result
    (List.ofFn fun i : Fin m => (d i, (a i).val))
  simp only [padded, amplitude, clip, Build.append, Program.steps_append,
    coefficient_steps, pairScaleConstant_steps, residue, outside, inside,
    pairConstant, selectPair, Program.steps]
  change _ ≤ _ at hf
  change 4 + (((normalized (p + (∏ i, d i).log2 + 1) d a (residue q 1 index).result).code.steps + 13 + 5) +
      ((9 + (3 + 3)) + (2 + (3 + 3)))) ≤ _
  change _ ≤ _ at hf
  dsimp only [normalized, r] at *
  omega

def roundsTotal {m : ℕ} (d : Fin m → ℕ) : ℕ := ∑ i, GeometricEvaluation.rounds (d i)

def parameter {m : ℕ} (p : ℕ) (d : Fin m → ℕ) : ℕ :=
  p + (∏ i, d i).log2 + 2 * m + 6 * roundsTotal d + 100

theorem parameter_pos {m : ℕ} (p : ℕ) (d : Fin m → ℕ) : 1 ≤ parameter p d := by
  unfold parameter
  omega

theorem digitBound_le {m : ℕ} (p : ℕ) (d : Fin m → ℕ) (i : Fin m) :
    digitBound (p + (∏ i, d i).log2 + 1 + 2 * m + 1) (d i) + 12 ≤
      400 * (parameter p d) ^ 2 := by
  have hr : GeometricEvaluation.rounds (d i) ≤ roundsTotal d :=
    Finset.single_le_sum (f := fun j => GeometricEvaluation.rounds (d j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hprec : NumericCoefficient.digitPrecision
      (p + (∏ i, d i).log2 + 1 + 2 * m + 1) (d i) + 65 ≤ parameter p d := by
    unfold NumericCoefficient.digitPrecision parameter
    omega
  have hsq := Nat.pow_le_pow_left hprec 2
  have hrp : GeometricEvaluation.rounds (d i) ≤ parameter p d := by
    unfold parameter
    omega
  have hp := parameter_pos p d
  have hp2 : parameter p d ≤ (parameter p d) ^ 2 := by nlinarith
  unfold digitBound
  nlinarith

theorem padded_polynomial_steps {n m q : ℕ} (p B : ℕ) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (index : Fin n) :
    (padded p B d a index).code.steps ≤ 500 * (m + 1) * (parameter p d) ^ 2 := by
  have h := padded_steps p B d a index
  have hs : ((List.ofFn fun i : Fin m => (d i, (a i).val)).map
      (fun da => digitBound (p + (∏ i, d i).log2 + 1 + 2 * m + 1) da.1 + 12)).sum ≤
      m * (400 * (parameter p d) ^ 2) := by
    rw [List.map_ofFn, List.sum_ofFn]
    calc
      _ ≤ ∑ _i : Fin m, 400 * (parameter p d) ^ 2 :=
        Finset.sum_le_sum (fun i _ => digitBound_le p d i)
      _ = _ := by simp
  have hp := parameter_pos p d
  have hp2 : 1 ≤ (parameter p d) ^ 2 := Nat.one_le_pow 2 _ hp
  unfold factorsBound at h
  nlinarith

theorem loader_polynomial_steps {n m q : ℕ} (p B : ℕ) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (index : Fin n) :
    (RawLoaderProgram.alpha p B d a index).code.steps ≤
      600 * (m + 1) * (parameter p d) ^ 2 ∧
    (RawLoaderProgram.beta p B d a index).code.steps ≤
      600 * (m + 1) * (parameter p d) ^ 2 := by
  have hs := padded_polynomial_steps p B d a index
  have hp : p ≤ parameter p d := by unfold parameter; omega
  have hu := parameter_pos p d
  have hsquare := Nat.pow_le_pow_left hp 2
  have hmono : parameter p d ≤ (parameter p d) ^ 2 := by nlinarith
  rw [RawLoaderProgram.alpha_steps, RawLoaderProgram.beta_steps]
  constructor <;> nlinarith

/-- With positive digit sizes the parameter is polynomial in their binary lengths. -/
theorem roundsTotal_eq {m : ℕ} (d : Fin m → ℕ) (hd : ∀i, 0 < d i) :
    roundsTotal d = ∑ i, ((d i).log2 + 1) := by
  exact Finset.sum_congr rfl (fun i _ => GeometricEvaluation.rounds_eq_log2_add_one (hd i))

end PESS.RawCoefficientCost
