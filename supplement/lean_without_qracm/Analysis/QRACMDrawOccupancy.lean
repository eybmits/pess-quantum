import Historical.Birthday
import PESS.DenseAlgorithmTape

/-!
# Occupancy of the repeated capped-search draws in Lemma 5.3

The tape law represents independent repetitions and includes failed draws.
Distinct witnesses can occur together across rounds, but they cannot be the
outcome of the same round. Their occupancy indicators therefore have
nonpositive covariance.
-/

namespace PESS.QRACMDraw

open scoped BigOperators
open DenseBin DenseAlgorithmLaw DenseAlgorithmTape DenseAlgorithmSampling

noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Collect the distinct outcomes of a finite drawing tape. -/
def observed : {n : ℕ} → Tape A n → Finset A
  | 0, _ => ∅
  | _ + 1, (a, rest) => insert a (observed rest)

omit [DecidableEq A] in
private theorem mass_compl (p : Law A) (E : A → Prop) :
    p.mass (fun a => ¬ E a) = 1 - p.mass E :=
  DenseAlgorithmRejection.mass_complement p E

omit [DecidableEq A] in
private theorem mass_expect (p : Law A) (E : A → Prop) [DecidablePred E] :
    p.mass E = p.expect (fun a => if E a then 1 else 0) := by
  unfold Law.mass Law.restricted
  congr 1
  funext a
  by_cases ha : E a <;> simp [ha]

omit [DecidableEq A] in
private theorem mass_union_add_inter (p : Law A) (E F : A → Prop) :
    p.mass (fun a => E a ∨ F a) + p.mass (fun a => E a ∧ F a) = p.mass E + p.mass F := by
  classical
  unfold Law.mass Law.restricted
  rw [← p.expect_add, ← p.expect_add]
  congr 1
  funext a
  by_cases hE : E a <;> by_cases hF : F a <;> simp [hE, hF]

private theorem mass_singleton (p : Law A) (a : A) :
    p.mass (· = a) = p.weight a := by
  simp [Law.mass, Law.restricted, Law.expect]

omit [DecidableEq A] in
private theorem mass_le_one (p : Law A) (E : A → Prop) : p.mass E ≤ 1 := by
  rw [← p.expect_const 1]
  apply p.expect_mono
  intro a
  classical
  by_cases ha : E a <;> simp [ha]

/-- Exact probability that every draw misses the target set. -/
theorem avoids_prob (p : Law A) (s : Finset A) (n : ℕ) :
    (tapeLaw p n).mass (fun t => Disjoint (observed t) s) =
      (1 - p.mass (· ∈ s)) ^ n := by
  induction n with
  | zero =>
      simp [mass_expect, tapeLaw, pure_expect, observed]
  | succ n ih =>
      rw [mass_expect, tape_expect_succ]
      rw [mass_expect] at ih
      have hterm (a : A) : (tapeLaw p n).expect (fun rest =>
          if Disjoint (observed (n := n + 1) (a, rest)) s then 1 else 0) =
          (1 - p.mass (· ∈ s)) ^ n * (if a ∉ s then 1 else 0) := by
        by_cases ha : a ∈ s
        · simp [observed, Finset.disjoint_insert_left, ha, Law.expect_const]
        · simpa [observed, Finset.disjoint_insert_left, ha] using ih
      simp_rw [hterm]
      rw [p.expect_mul_const, pow_succ]
      rw [← mass_expect p (· ∉ s), mass_compl]

theorem present_prob (p : Law A) (a : A) (n : ℕ) :
    (tapeLaw p n).mass (fun t => a ∈ observed t) = 1 - (1 - p.weight a) ^ n := by
  have hh := avoids_prob p {a} n
  simp only [Finset.disjoint_singleton_right, Finset.mem_singleton] at hh
  rw [mass_compl, mass_singleton] at hh
  linarith

/-- Distinct witness occupancies are negatively correlated for any primitive
finite law, including a capped quantum search with a failure outcome. -/
theorem present_pair (p : Law A) {a b : A} (hab : a ≠ b) (n : ℕ) :
    (tapeLaw p n).mass (fun t => a ∈ observed t ∧ b ∈ observed t) ≤
      (tapeLaw p n).mass (fun t => a ∈ observed t) *
      (tapeLaw p n).mass (fun t => b ∈ observed t) := by
  have habmass : p.mass (· ∈ ({a, b} : Finset A)) = p.weight a + p.weight b := by
    have hh := mass_union_add_inter p (· = a) (· = b)
    have hzero : p.mass (fun c => c = a ∧ c = b) = 0 := by
      have hno (c : A) : ¬ (c = a ∧ c = b) := fun h => hab (h.1.symm.trans h.2)
      simp [Law.mass, Law.restricted, Law.expect, hno]
    rw [hzero, add_zero, mass_singleton, mass_singleton] at hh
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hh
  have hboth := avoids_prob p {a, b} n
  simp only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right, habmass] at hboth
  have havoids :
      (fun t : Tape A n => a ∉ observed t ∧ b ∉ observed t) =
        (fun t => ¬ (a ∈ observed t ∨ b ∈ observed t)) := by
    funext t
    exact propext not_or.symm
  rw [havoids, mass_compl] at hboth
  have hp := mass_union_add_inter (tapeLaw p n) (fun t => a ∈ observed t) (fun t => b ∈ observed t)
  have hsum : 0 ≤ 1 - (p.weight a + p.weight b) := by
    have hh := mass_le_one p (· ∈ ({a, b} : Finset A))
    rw [habmass] at hh
    linarith
  have hsmall : 1 - (p.weight a + p.weight b) ≤ (1 - p.weight a) * (1 - p.weight b) := by
    nlinarith only [mul_nonneg (p.weight_nonneg a) (p.weight_nonneg b)]
  have hpow := pow_le_pow_left₀ hsum hsmall n
  rw [mul_pow] at hpow
  rw [present_prob, present_prob] at hp ⊢
  nlinarith only [hpow, hboth, hp]

/-- The expected number of distinct witnesses and its second-moment bound. -/
theorem witness_moments (p : Law A) (S : Finset A) (T : ℕ) (ρ : ℝ)
    (hweight : ∀ a ∈ S, p.weight a = ρ) :
    let v := 1 - (1 - ρ) ^ T
    let μ := (S.card : ℝ) * v
    (tapeLaw p T).expect (fun t => hits S (observed t)) = μ ∧
      (tapeLaw p T).expect (fun t => hits S (observed t) ^ 2) ≤ μ ^ 2 + μ := by
  let v := 1 - (1 - ρ) ^ T
  have hm (a : A) (ha : a ∈ S) :
      (tapeLaw p T).mass (fun t => a ∈ observed t) = v := by
    rw [present_prob, hweight a ha]
  refine ⟨?_, ?_⟩
  · rw [expect_hits]
    calc
      _ = ∑ _a ∈ S, v := Finset.sum_congr rfl hm
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, v]
  · rw [expect_hits_square]
    calc
      _ ≤ ∑ a ∈ S, ∑ b ∈ S, ((if a = b then v else 0) + v ^ 2) := by
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro b hb
        by_cases hab : a = b
        · subst b
          simp only [and_self, hm a ha, ↓reduceIte]
          exact le_add_of_nonneg_right (sq_nonneg v)
        · simpa only [hm a ha, hm b hb, hab, ite_false, zero_add, pow_two] using
            present_pair p hab T
      _ = _ := by simp [Finset.sum_add_distrib]; ring

omit [DecidableEq A] in
/-- If the mean is at least four, one quarter of it survives with
probability at least five ninths. -/
theorem quarter_mean_probability (p : Law A) (Z : A → ℝ) (μ : ℝ)
    (hμ : 4 ≤ μ) (hmean : p.expect Z = μ)
    (hsecond : p.expect (fun a => Z a ^ 2) ≤ μ ^ 2 + μ) :
    (5 : ℝ) / 9 ≤ p.mass (fun a => μ / 4 ≤ Z a) := by
  classical
  have hμpos : 0 < μ := by linarith
  have hcenter : p.expect (fun a => (Z a - μ) ^ 2) ≤ μ := by
    calc
      _ = p.expect (fun a => (Z a ^ 2 + (-2 * μ) * Z a) + μ ^ 2) := by
        congr 1
        funext a
        ring
      _ = p.expect (fun a => Z a ^ 2) + (-2 * μ) * p.expect Z + μ ^ 2 := by
        rw [p.expect_add, p.expect_add, p.expect_mul_const, p.expect_const]
      _ ≤ μ := by rw [hmean]; linarith
  let C := 9 * μ ^ 2 / 16
  have hC : 0 < C := by dsimp [C]; positivity
  have hpoint (a : A) : C * (if Z a < μ / 4 then (1 : ℝ) else 0) ≤ (Z a - μ) ^ 2 := by
    by_cases ha : Z a < μ / 4
    · simp only [ha, ite_true, mul_one]
      have hsq : (3 * μ / 4) ^ 2 ≤ (μ - Z a) ^ 2 :=
        (sq_le_sq₀ (by positivity) (by linarith)).2 (by linarith)
      dsimp [C]
      nlinarith only [hsq]
    · simp only [ha, ite_false, mul_zero]
      exact sq_nonneg _
  have hbad : p.mass (fun a => Z a < μ / 4) ≤ 4 / 9 := by
    apply (mul_le_mul_iff_right₀ hC).mp
    calc
      _ ≤ μ := by
        have h := (p.expect_mono hpoint).trans hcenter
        rw [p.expect_mul_const, ← mass_expect] at h
        simpa only [mul_comm] using h
      _ ≤ _ := by dsimp [C]; nlinarith [mul_nonneg hμpos.le (sub_nonneg.mpr hμ)]
  rw [show (fun a => Z a < μ / 4) = (fun a => ¬ μ / 4 ≤ Z a) by
    funext a
    exact propext not_le.symm, mass_compl] at hbad
  linarith

/-- The witness count threshold from a uniform lower bound on each draw's
weight. The per-round weight and the decoder are separate obligations. -/
theorem enough_observed (p : Law A) (S : Finset A) (T : ℕ) (ρ q : ℝ)
    (hρ : q ≤ ρ) (hρ₁ : ρ ≤ 1) (hq : 0 ≤ q) (hT : (T : ℝ) * q ≤ 1)
    (hweight : ∀ a ∈ S, p.weight a = ρ)
    (hμ : 4 ≤ (S.card : ℝ) * ((T : ℝ) * q / 2)) :
    (5 : ℝ) / 9 ≤ (tapeLaw p T).mass (fun t =>
      (S.card : ℝ) * ((T : ℝ) * q / 2) / 4 ≤ hits S (observed t)) := by
  have hρ₀ := hq.trans hρ
  have hTρ : (T : ℝ) * q ≤ (T : ℝ) * ρ := by gcongr
  have hprob := PaperBirthday.occupancy_lower ρ hρ₀ hρ₁ T
  have hmono : (T : ℝ) * q / (1 + (T : ℝ) * q) ≤
      (T : ℝ) * ρ / (1 + (T : ℝ) * ρ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [hTρ]
  have hhalf : (T : ℝ) * q / 2 ≤ (T : ℝ) * q / (1 + (T : ℝ) * q) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [mul_nonneg (show 0 ≤ (T : ℝ) * q by positivity) (sub_nonneg.mpr hT)]
  have hcount : (S.card : ℝ) * ((T : ℝ) * q / 2) ≤
      (S.card : ℝ) * (1 - (1 - ρ) ^ T) :=
    mul_le_mul_of_nonneg_left (hhalf.trans (hmono.trans hprob)) (by positivity)
  have moments := witness_moments p S T ρ hweight
  dsimp only at moments
  apply (quarter_mean_probability _ _ _ (hμ.trans hcount) moments.1 moments.2).trans
  apply mass_mono
  intro t ht
  linarith

/-- Lemma 5.3's threshold for the distinct first endpoints seen in the draws.
The hypotheses are the good-bin size and the per-address bound established
by the table and short-search steps of that proof. -/
theorem manuscript_witness_threshold (p : Law A) (S : Finset A) (T : ℕ)
    {P M K Δ ρ : ℝ} (hP : 1 ≤ P) (hM : 0 < M) (hK : 0 < K)
    (hT : (T : ℝ) * K ≤ M) (hsize : Δ / (64 * K) ≤ S.card)
    (hscale : 4096 * P ^ 2 * M ≤ (T : ℝ) * Δ)
    (hρ : K / (8 * P ^ 2 * M) ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hweight : ∀ a ∈ S, p.weight a = ρ) :
    (5 : ℝ) / 9 ≤ (tapeLaw p T).mass (fun t =>
      (T : ℝ) * Δ / (4096 * P ^ 2 * M) ≤ hits S (observed t)) := by
  have hPpos : 0 < P := by linarith
  let D := P ^ 2 * M
  have hD : 0 < D := by dsimp [D]; positivity
  let q := K / (8 * D)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqρ : q ≤ ρ := by simpa only [q, D, mul_assoc] using hρ
  have hqT : (T : ℝ) * q ≤ 1 := by
    dsimp only [q]
    rw [← mul_div_assoc]
    apply (div_le_one (by positivity)).2
    have hP2 : 1 ≤ P ^ 2 := by nlinarith [mul_nonneg hPpos.le (sub_nonneg.mpr hP)]
    have hMD : M ≤ D := by
      dsimp [D]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hP2 hM.le
    linarith
  have hlow : (T : ℝ) * Δ / (1024 * D) ≤ (S.card : ℝ) * ((T : ℝ) * q / 2) := calc
    _ = Δ / (64 * K) * ((T : ℝ) * q / 2) := by
      dsimp [q]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsize (by positivity)
  have hμ : 4 ≤ (T : ℝ) * Δ / (1024 * D) := by
    apply (le_div_iff₀ (by positivity)).2
    dsimp [D]
    linarith only [hscale]
  apply (enough_observed p S T ρ q hqρ hρ₁ hq hqT hweight (hμ.trans hlow)).trans
  apply mass_mono
  intro t ht
  calc
    _ = ((T : ℝ) * Δ / (1024 * D)) / 4 := by dsimp [D]; ring
    _ ≤ _ := (div_le_div_of_nonneg_right hlow (by norm_num)).trans ht

end
end PESS.QRACMDraw
