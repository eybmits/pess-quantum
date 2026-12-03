module

public import PESS.RawLoaderSafeTrace

@[expose] public section

open scoped BigOperators

namespace PESS.LoaderWidthBound

open CoefficientSafeTrace CoefficientProgramSafe NumericSafeTrace RawLoaderSafeTrace

set_option maxHeartbeats 3000000

/-- A sum of precision and binary-size parameters. -/
def parameter {m q : ℕ} (p B R : ℕ) (d : Fin m → ℕ) : ℕ :=
  p + (∏ i, d i).log2 + B.log2 + q.log2 + R.log2 + 2 * m +
    6 * (∑ i, GeometricEvaluation.rounds (d i)) + 100

theorem log2_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr ((Nat.log2_self_le ha).trans h)

theorem log2_mul_le (a b : ℕ) : (a * b).log2 ≤ a.log2 + b.log2 + 2 := by
  have h : a * b ≤ 2 ^ (a.log2 + b.log2 + 2) := by
    have hh := Nat.mul_le_mul (Nat.lt_log2_self.le : a ≤ 2 ^ (a.log2 + 1))
      (Nat.lt_log2_self.le : b ≤ 2 ^ (b.log2 + 1))
    rw [← pow_add] at hh
    simpa only [show (a.log2 + 1) + (b.log2 + 1) = a.log2 + b.log2 + 2 by omega] using hh
  simpa only [Nat.log2_two_pow] using log2_mono h

theorem log2_le_rounds (D : ℕ) : D.log2 ≤ GeometricEvaluation.rounds D := by
  by_cases h : D = 0
  · simp [h]
  · rw [GeometricEvaluation.rounds_eq_log2_add_one (Nat.pos_of_ne_zero h)]
    omega

theorem characterBits_bound (s q T : ℕ) (hT : 1 ≤ T) (hs : s + 64 ≤ T) (hq : q.log2 ≤ T) :
    NumericOperandBounds.characterBits s q ≤ 641 * T ^ 5 := by
  have h2 : 13 * (s + 64) ^ 2 + q.log2 + 6 ≤ 20 * T ^ 2 := by
    have hh : (s + 64) ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hs 2
    nlinarith
  have h3 : (s + 64) ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left hs 3
  have hp : 1 ≤ T ^ 5 := one_le_pow₀ hT
  unfold NumericOperandBounds.characterBits
  calc
    _ ≤ 32 * (20 * T ^ 2) * T ^ 3 + 1 := by gcongr
    _ ≤ 641 * T ^ 5 := by nlinarith

theorem digitWidth_bound (p D q T : ℕ) (hT : 1 ≤ T)
    (hs : NumericCoefficient.digitPrecision p D + 64 ≤ T) (hq : q.log2 ≤ T) :
    digitWidth p D q ≤ 6000 * T ^ 5 := by
  have hc := characterBits_bound _ q T hT hs hq
  have hd := log2_le_rounds D
  have hp : NumericCoefficient.digitPrecision p D ≤ T := by omega
  have hu : D.log2 + 2 ≤ T := by unfold NumericCoefficient.digitPrecision at hs; omega
  have ht5 : T ≤ T ^ 5 := by simpa using Nat.pow_le_pow_right hT (by decide : 1 ≤ 5)
  have h15 : 1 ≤ T ^ 5 := one_le_pow₀ hT
  unfold digitWidth geometricWidth
  nlinarith

theorem digitProgramWidth_bound (p D q a T : ℕ) (hT : 1 ≤ T)
    (hs : NumericCoefficient.digitPrecision p D + 64 ≤ T)
    (hq : q.log2 ≤ T) (ha : a < q) :
    digitProgramWidth p D q a q ≤ 6100 * T ^ 5 := by
  have hd := digitWidth_bound p D q T hT hs hq
  have hal := log2_mono ha.le
  have hm := log2_mul_le a q
  have ht5 : T ≤ T ^ 5 := by simpa using Nat.pow_le_pow_right hT (by decide : 1 ≤ 5)
  have h15 : 1 ≤ T ^ 5 := one_le_pow₀ hT
  unfold digitProgramWidth residueWidth
  nlinarith

theorem factorsBits_bound (p T : ℕ) (xs : List (ℕ × ℕ)) (hT : 1 ≤ T) (hp : p ≤ T)
    (hs : ∀ da ∈ xs, NumericCoefficient.digitPrecision p da.1 + 64 ≤ T) :
    factorsBits p xs ≤ 4 * xs.length * T := by
  induction xs with
  | nil => simp [factorsBits]
  | cons da xs ih =>
    have hd := hs da (by simp)
    have ht := ih (by intro z hz; exact hs z (by simp [hz]))
    rcases da with ⟨D, a⟩
    simp only [factorsBits, List.length_cons]
    nlinarith

theorem factorsWidth_bound (p q T : ℕ) (xs : List (ℕ × ℕ)) (hT : 1 ≤ T)
    (hp : p ≤ T) (hq : q.log2 ≤ T) (hlen : xs.length ≤ T)
    (hs : ∀ da ∈ xs, NumericCoefficient.digitPrecision p da.1 + 64 ≤ T ∧ da.2 < q) :
    factorsWidth p q q xs ≤ 6200 * (xs.length + 1) * T ^ 5 := by
  induction xs with
  | nil =>
    have h15 : 1 ≤ T ^ 5 := one_le_pow₀ hT
    simp only [factorsWidth, List.length_nil]
    omega
  | cons da xs ih =>
    have hd := hs da (by simp)
    have hs' : ∀z ∈ xs, NumericCoefficient.digitPrecision p z.1 + 64 ≤ T ∧ z.2 < q := by
      intro z hz; exact hs z (by simp [hz])
    have ht := ih (by simp only [List.length_cons] at hlen; omega) hs'
    have hb := factorsBits_bound p T (da :: xs) hT hp (by intro z hz; exact (hs z hz).1)
    have hprog := digitProgramWidth_bound p da.1 q da.2 T hT hd.1 hq hd.2
    have h15 : 1 ≤ T ^ 5 := one_le_pow₀ hT
    have ht2 : T ^ 2 ≤ T ^ 5 := Nat.pow_le_pow_right hT (by decide)
    have hlen' : (da :: xs).length * T ≤ T ^ 2 := by nlinarith
    rcases da with ⟨D, a⟩
    simp only [factorsWidth, List.length_cons] at *
    nlinarith

theorem angleWidth_bound (p b T : ℕ) (hT : 1 ≤ T) (hp : p ≤ T) (hb : b ≤ T) :
    angleWidth p b ≤ 20 * T ^ 5 := by
  have hp2 : p ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hp 2
  have hraw : RawNumericBounds.rawAngleBits p b ≤ 8 * T ^ 3 := by
    unfold RawNumericBounds.rawAngleBits
    have h1 : (b + 2 * p + 2) * p ^ 2 ≤ (3 * T + 2) * T ^ 2 := by gcongr <;> omega
    nlinarith
  have ht5 : T ≤ T ^ 5 := by simpa using Nat.pow_le_pow_right hT (by decide : 1 ≤ 5)
  have ht3 : T ^ 3 ≤ T ^ 5 := Nat.pow_le_pow_right hT (by decide)
  have h15 : 1 ≤ T ^ 5 := one_le_pow₀ hT
  unfold angleWidth
  omega

/-- The common signed word width is polynomial in encoded input sizes and the
chosen precision. Its constant is deliberately loose. -/
theorem loaderWidth_polynomial {m q : ℕ} [NeZero q] (p B R : ℕ)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    loaderWidth p B R d a ≤ 30000 * (parameter (q := q) p B R d + 1) ^ 6 := by
  let K := parameter (q := q) p B R d + 1
  let N := ∏ i, d i
  let t := p + N.log2 + 1 + 2 * m + 1
  have hK : 100 ≤ K := by dsimp [K, parameter]; omega
  have hK1 : 1 ≤ K := by omega
  have hp : p ≤ K := by dsimp [K, parameter]; omega
  have hN : N.log2 ≤ K := by dsimp [K, N, parameter]; omega
  have hq : q.log2 ≤ K := by dsimp [K, parameter]; omega
  have hB : B.log2 ≤ K := by dsimp [K, parameter]; omega
  have hR : R.log2 ≤ K := by dsimp [K, parameter]; omega
  have hm : m ≤ K := by dsimp [K, parameter]; omega
  have ht : t ≤ K := by dsimp [K, t, N, parameter]; omega
  have hcoords : ∀ da ∈ coords d a, NumericCoefficient.digitPrecision t da.1 + 64 ≤ K ∧ da.2 < q := by
    intro da hda
    rcases List.mem_ofFn.mp hda with ⟨i, rfl⟩
    constructor
    · have hs : GeometricEvaluation.rounds (d i) ≤ ∑ j, GeometricEvaluation.rounds (d j) :=
        Finset.single_le_sum (f := fun j : Fin m => GeometricEvaluation.rounds (d j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp [NumericCoefficient.digitPrecision, K, t, N, parameter]
      omega
    · exact ZMod.val_lt _
  have hlen : (coords d a).length = m := by simp only [coords, List.length_ofFn]
  have hnb := factorsBits_bound t K (coords d a) hK1 ht (by intro z hz; exact (hcoords z hz).1)
  rw [hlen] at hnb
  have hnw := factorsWidth_bound t q K (coords d a) hK1 ht hq (by rw [hlen]; exact hm) hcoords
  rw [hlen] at hnw
  have hnBits : normalizedBits (p + N.log2 + 1) d a ≤ 4 * m * K := hnb
  have hnWidth : normalizedWidth (p + N.log2 + 1) d a ≤ 6200 * (m + 1) * K ^ 5 := hnw
  have ht5 : K ≤ K ^ 5 := by simpa using Nat.pow_le_pow_right hK1 (by decide : 1 ≤ 5)
  have h15 : 1 ≤ K ^ 5 := one_le_pow₀ hK1
  have hcb : coefficientBits p d a ≤ 10 * (m + 1) * K := by
    change N.log2 + q.log2 + normalizedBits (p + N.log2 + 1) d a + 3 ≤ _
    nlinarith
  have hab : amplitudeBits p B d a ≤ 14 * (m + 1) * K := by
    unfold amplitudeBits
    nlinarith
  have hcw : coefficientWidth p d a ≤ 6204 * (m + 1) * K ^ 5 := by
    change normalizedWidth (p + N.log2 + 1) d a + q.log2 + 3 ≤ _
    nlinarith
  have hres : residueWidth q 1 R ≤ 8 * K := by simp only [residueWidth, one_mul]; omega
  have hins : insideWidth q R ≤ 6 * K := by unfold insideWidth; omega
  have hscale : (m + 1) * K ≤ (m + 1) * K ^ 5 := Nat.mul_le_mul_left (m + 1) ht5
  have hpad : paddedWidth p B R d a ≤ 6250 * (m + 1) * K ^ 5 := by
    unfold paddedWidth
    nlinarith
  have hangleInput : NumericOperandBounds.amplitudeBits p B m N ≤ K := by
    dsimp [NumericOperandBounds.amplitudeBits, K, N, parameter]
    omega
  have hangle := angleWidth_bound p (NumericOperandBounds.amplitudeBits p B m N) K hK1 hp hangleInput
  have hword : QuantumAngleEncoding.width p ≤ 6 * K := by
    unfold QuantumAngleEncoding.width
    omega
  have hpower : K * K ^ 5 = K ^ 6 := by ring
  have hmscale : (m + 1) * K ^ 5 ≤ 2 * K ^ 6 := by
    have h := Nat.mul_le_mul_right (K ^ 5) (show m + 1 ≤ 2 * K by omega)
    nlinarith
  have hpowerle : K ^ 5 ≤ K ^ 6 := Nat.pow_le_pow_right hK1 (by decide)
  change _ ≤ 30000 * K ^ 6
  unfold loaderWidth
  change paddedWidth p B R d a + angleWidth p (NumericOperandBounds.amplitudeBits p B m N) +
    QuantumAngleEncoding.width p ≤ _
  nlinarith

end PESS.LoaderWidthBound
