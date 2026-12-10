import Historical.BirthdayHash
import PESS.DenseAlgorithmLaw

/-! The random residue class lemma (Appendix A.3). The retained items and
the modulus may depend on the same table seed. Conditional on the seed,
the residue is drawn uniformly in the actual modulus. -/
namespace PESS.QRACMGoodClass

open scoped BigOperators
open DenseBin DenseAlgorithmLaw DenseAlgorithmSampling

noncomputable section

attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [Fintype Ω]

/-- Draw a fresh residue in `Fin (Q w)` after drawing the table seed `w`.
The containing type accommodates different moduli without padding the draw. -/
def withResidue (p : Law Ω) (Q : Ω → ℕ) (K : ℕ) (hK : 0<K)
    (bounds : ∀ w, K ≤ Q w ∧ Q w ≤ 8*K) : Law (Ω × Fin (8*K)) := by
  classical
  exact bindLaw p (fun w => by
    letI : Nonempty (Fin (Q w)) := ⟨⟨0,hK.trans_le (bounds w).1⟩⟩
    exact mapLaw (PrimeHash.uniformLaw (Fin (Q w))) fun r =>
      (w,⟨r.val,r.isLt.trans_le (bounds w).2⟩))

variable (p : Law Ω) (Q : Ω → ℕ) (K : ℕ) (hK : 0<K)
    (bounds : ∀ w, K ≤ Q w ∧ Q w ≤ 8*K)

local notation "joint" => withResidue p Q K hK bounds

/-- An eligible item consumes exactly one of the `Q w` labels of its seed. -/
theorem labelled_mass (eligible : Ω → Prop) (value : Ω → ℕ) :
    (joint).mass (fun z => eligible z.1 ∧ z.2.val = value z.1 % Q z.1) =
      p.expect (fun w => if eligible w then (1:ℝ)/(Q w : ℝ) else 0) := by
  classical
  rw [← one_mul ((joint).mass _),← HashMoments.expect_indicator,withResidue,bind_expect]
  apply congrArg p.expect
  funext w
  rw [DenseAlgorithmLaw.map_expect]
  by_cases hw : eligible w
  · have Qpos : 0<Q w := hK.trans_le (bounds w).1
    let r : Fin (Q w) := ⟨value w % Q w,Nat.mod_lt _ Qpos⟩
    have same (j : Fin (Q w)) : (j.val = value w % Q w) ↔ j = r := by
      change j.val = r.val ↔ j = r
      exact Fin.ext_iff.symm
    simp [hw,same,Law.expect,PrimeHash.uniformLaw]
  · simp [hw,Law.expect]

private theorem label_lower (eligible : Ω → Prop) (value : Ω → ℕ) :
    ((1:ℝ)/(8*K))*p.mass eligible ≤
      (joint).mass (fun z => eligible z.1 ∧ z.2.val = value z.1 % Q z.1) := by
  classical
  rw [labelled_mass,← HashMoments.expect_indicator]
  apply p.expect_mono
  intro w
  by_cases hw : eligible w
  · simp only [hw,ite_true]
    apply one_div_le_one_div_of_le
    · exact_mod_cast hK.trans_le (bounds w).1
    · exact_mod_cast (bounds w).2
  · simp [hw]

private theorem label_upper (eligible : Ω → Prop) (value : Ω → ℕ) :
    (joint).mass (fun z => eligible z.1 ∧ z.2.val = value z.1 % Q z.1) ≤
      ((1:ℝ)/K)*p.mass eligible := by
  classical
  rw [labelled_mass,← HashMoments.expect_indicator]
  apply p.expect_mono
  intro w
  by_cases hw : eligible w
  · simp only [hw,ite_true]
    exact one_div_le_one_div_of_le (by exact_mod_cast hK) (by exact_mod_cast (bounds w).1)
  · simp [hw]

variable {D : ℕ} (vals : Fin D → ℕ) (kept : Fin D → Ω → Prop)

def selected (z : Ω × Fin (8*K)) : Finset (Fin D) := by
  classical
  exact Finset.univ.filter (fun i => kept i z.1 ∧ z.2.val = vals i % Q z.1)

omit [Fintype Ω] in
private theorem selected_iff (z : Ω × Fin (8*K)) (i : Fin D) :
    i ∈ selected Q K vals kept z ↔ kept i z.1 ∧ z.2.val = vals i % Q z.1 := by
  classical
  simp [selected]

/-- Number of ordered pairs of distinct items with the same original value. -/
def equalPairs (vals : Fin D → ℕ) : ℕ :=
  (Finset.univ.filter (fun ij : Fin D × Fin D => ij.1 ≠ ij.2 ∧ vals ij.1 = vals ij.2)).card

private theorem first_moment (retention : ∀ i, (1:ℝ)/2 ≤ p.mass (kept i)) :
    (D:ℝ)/(16*K) ≤ (joint).expect (fun z => hits Finset.univ (selected Q K vals kept z)) := by
  rw [expect_hits]
  calc
    _ = ∑ _i : Fin D, (1:ℝ)/(16*K) := by simp; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have h := label_lower p Q K hK bounds (kept i) (fun _ => vals i)
      have hr := mul_le_mul_of_nonneg_left (retention i) (by positivity : 0≤(1:ℝ)/(8*K))
      simp only [selected_iff]
      convert hr.trans h using 1
      ring

private theorem single_upper (i : Fin D) :
    (joint).mass (fun z => i ∈ selected Q K vals kept z) ≤ (1:ℝ)/K := by
  calc
    _ ≤ (joint).mass (fun z => True ∧ z.2.val = vals i % Q z.1) := by
      apply mass_mono
      intro z hz
      exact ⟨trivial,((selected_iff Q K vals kept z i).mp hz).2⟩
    _ ≤ _ := by
      simpa [Law.mass,Law.restricted,Law.expect_const] using
        label_upper p Q K hK bounds (fun _ => True) (fun _ => vals i)

private theorem different_upper (C : ℝ)
    (hash : ∀ i j, vals i≠vals j → p.mass (fun w => vals i % Q w = vals j % Q w) ≤ C/K)
    (i j : Fin D) (hne : vals i≠vals j) :
    (joint).mass (fun z => i ∈ selected Q K vals kept z ∧ j ∈ selected Q K vals kept z) ≤ C/(K:ℝ)^2 := by
  calc
    _ ≤ (joint).mass (fun z => vals i % Q z.1 = vals j % Q z.1 ∧ z.2.val = vals i % Q z.1) := by
      apply mass_mono
      intro z hz
      have hi := ((selected_iff Q K vals kept z i).mp hz.1).2
      have hj := ((selected_iff Q K vals kept z j).mp hz.2).2
      exact ⟨hi.symm.trans hj,hi⟩
    _ ≤ ((1:ℝ)/K)*p.mass (fun w => vals i % Q w = vals j % Q w) :=
      label_upper p Q K hK bounds (fun w => vals i % Q w = vals j % Q w) (fun _ => vals i)
    _ ≤ ((1:ℝ)/K)*(C/K) := mul_le_mul_of_nonneg_left (hash i j hne) (by positivity)
    _ = _ := by ring

private theorem second_moment (C : ℝ) (hC : 0≤C) (hDK : K≤D)
    (repetition : (equalPairs vals:ℝ) ≤ (D:ℝ)^2/K)
    (hash : ∀ i j, vals i≠vals j → p.mass (fun w => vals i % Q w = vals j % Q w) ≤ C/K) :
    (joint).expect (fun z => (hits Finset.univ (selected Q K vals kept z))^2) ≤
      (C+2)*((D:ℝ)/K)^2 := by
  classical
  rw [expect_hits_square]
  let term (i j : Fin D) : ℝ :=
    (if i=j then (1:ℝ)/K else 0) + (if i≠j ∧ vals i=vals j then (1:ℝ)/K else 0) + C/(K:ℝ)^2
  have one (i j : Fin D) : (joint).mass (fun z =>
      i ∈ selected Q K vals kept z ∧ j ∈ selected Q K vals kept z) ≤ term i j := by
    have hsingle : (joint).mass (fun z =>
        i ∈ selected Q K vals kept z ∧ j ∈ selected Q K vals kept z) ≤ 1/K :=
      (mass_mono _ _ _ (fun _ hz => hz.1)).trans (single_upper p Q K hK bounds vals kept i)
    have hc : 0 ≤ C/(K:ℝ)^2 := by positivity
    by_cases h : i=j
    · simpa [term,h] using hsingle.trans (le_add_of_nonneg_right hc)
    · by_cases hv : vals i=vals j
      · simpa [term,h,hv] using hsingle.trans (le_add_of_nonneg_right hc)
      · simpa [term,h,hv] using different_upper p Q K hK bounds vals kept C hash i j hv
  have equal_term :
      (∑ i : Fin D, ∑ j : Fin D, if i≠j ∧ vals i=vals j then (1:ℝ)/K else 0)
      = (equalPairs vals:ℝ)/K := by
    rw [← Fintype.sum_prod_type (fun ij : Fin D × Fin D =>
      if ij.1≠ij.2 ∧ vals ij.1=vals ij.2 then (1:ℝ)/K else 0), ← Finset.sum_filter]
    simp [equalPairs,div_eq_mul_inv]
  have term_sum : (∑ i : Fin D, ∑ j : Fin D, term i j) =
      (D:ℝ)/K+(equalPairs vals:ℝ)/K+(D:ℝ)^2*(C/(K:ℝ)^2) := by
    simp only [term,Finset.sum_add_distrib,equal_term]
    simp [div_eq_mul_inv]
    ring
  calc
    _ ≤ ∑ i : Fin D, ∑ j : Fin D, term i j :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => one i j))
    _ = _ := term_sum
    _ ≤ (D:ℝ)/K+((D:ℝ)^2/K)/K+(D:ℝ)^2*(C/(K:ℝ)^2) :=
      add_le_add (add_le_add (le_refl _)
        (div_le_div_of_nonneg_right repetition (Nat.cast_nonneg K))) (le_refl _)
    _ ≤ _ := by
      have hd : (1:ℝ) ≤ (D:ℝ)/K :=
        (le_div_iff₀ (by exact_mod_cast hK)).2 (by simpa using (show (K:ℝ)≤D by exact_mod_cast hDK))
      calc
        _ = (D:ℝ)/K + ((D:ℝ)/K)^2 + C*((D:ℝ)/K)^2 := by ring
        _ ≤ ((D:ℝ)/K)^2 + ((D:ℝ)/K)^2 + C*((D:ℝ)/K)^2 := by
          have hr := mul_le_mul_of_nonneg_right hd (by positivity : 0≤(D:ℝ)/K)
          rw [one_mul,← pow_two] at hr
          linarith
        _ = _ := by ring

/-- Appendix A.3. If the hash collision bound is `C/K`, a fresh residue
has at least `D/(32K)` retained items with probability
`1/(1024(C+2))`. The collision bound is used only for different values. -/
theorem good_class (C : ℝ) (hC : 0≤C) (hDK : K≤D)
    (retention : ∀ i, (1:ℝ)/2 ≤ p.mass (kept i))
    (repetition : (equalPairs vals:ℝ) ≤ (D:ℝ)^2/K)
    (hash : ∀ i j, vals i≠vals j → p.mass (fun w => vals i % Q w = vals j % Q w) ≤ C/K) :
    1/(1024*(C+2)) ≤ (joint).mass (fun z => (D:ℝ)/(32*K) ≤ ((selected Q K vals kept z).card:ℝ)) := by
  classical
  let X := fun z => hits Finset.univ (selected Q K vals kept z)
  let μ : ℝ := (D:ℝ)/(16*K)
  let S : ℝ := (C+2)*((D:ℝ)/K)^2
  let good := fun z => μ/2 ≤ X z
  have μpos : 0<μ := by
    have hd : 0<D := hK.trans_le hDK
    dsimp [μ]
    positivity
  have mean : μ ≤ (joint).expect X := first_moment p Q K hK bounds vals kept retention
  have second : (joint).expect (fun z => X z ^ 2) ≤ S :=
    second_moment p Q K hK bounds vals kept C hC hDK repetition hash
  have clip : (joint).expect X ≤ (joint).restricted X good + μ/2 := by
    rw [← (joint).expect_const (μ/2)]
    unfold Law.restricted
    rw [← (joint).expect_add]
    apply (joint).expect_mono
    intro w
    by_cases h : μ/2 ≤ X w
    · simp [good,h]; linarith
    · simpa [good,h] using (le_of_not_ge h)
  have retained : μ/2 ≤ (joint).restricted X good := by linarith
  have hsq : (μ/2)^2 ≤ S * (joint).mass good :=
    (pow_le_pow_left₀ (by positivity) retained 2).trans
      (((joint).restricted_sq_le X good).trans (mul_le_mul_of_nonneg_right second ((joint).mass_nonneg _)))
  have geq : good = (fun z => (D:ℝ)/(32*K) ≤ ((selected Q K vals kept z).card:ℝ)) := by
    funext z
    dsimp [good,μ,X]
    rw [hits_eq_card, Finset.inter_univ]
    congr 1
    ring
  rw [← geq]
  have base : 0<((D:ℝ)/K)^2 := by
    have hd : 0<D := hK.trans_le hDK
    positivity
  have equal : (μ/2)^2 = ((D:ℝ)/K)^2/1024 := by dsimp [μ]; ring
  rw [equal] at hsq
  apply (div_le_iff₀ (by positivity : 0<1024*(C+2))).2
  apply (mul_le_mul_iff_right₀ base).mp
  calc
    _ = 1024*(((D:ℝ)/K)^2/1024) := by ring
    _ ≤ 1024*(S * (joint).mass good) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by dsimp [S]; ring


/-- The good class also has a controlled number of live addresses when the
whole experiment bounds their expected count. This is the simultaneous
event used before the draws in Lemma 5.3. -/
theorem good_class_bounded (C P : ℝ) (hC : 0≤C) (hP : 1024*(C+2)≤P) (hDK : K≤D)
    (retention : ∀ i, (1:ℝ)/2 ≤ p.mass (kept i))
    (repetition : (equalPairs vals:ℝ) ≤ (D:ℝ)^2/K)
    (hash : ∀ i j, vals i≠vals j → p.mass (fun w => vals i % Q w = vals j % Q w) ≤ C/K)
    (M : ℕ) (hM : 0<M) (live : Ω × Fin (8*K) → ℝ) (nonneg : ∀ z, 0≤live z)
    (expectation : (joint).expect live ≤ P*M/K) :
    1/(2*P) ≤ (joint).mass (fun z =>
      (D:ℝ)/(32*K) ≤ ((selected Q K vals kept z).card:ℝ) ∧ live z≤2*P^2*M/K) := by
  classical
  let popular (z : Ω × Fin (8*K)) := (D:ℝ)/(32*K) ≤ ((selected Q K vals kept z).card:ℝ)
  let cutoff : ℝ := 2*P^2*M/K
  have Ppos : 0<P := (by positivity : 0<1024*(C+2)).trans_le hP
  have cutoff_pos : 0<cutoff := by dsimp [cutoff]; positivity
  have likely : (1:ℝ)/P ≤ (joint).mass popular :=
    (one_div_le_one_div_of_le (by positivity) hP).trans
      (good_class p Q K hK bounds vals kept C hC hDK retention repetition hash)
  have few_large : (joint).mass (fun z => cutoff<live z) ≤ 1/(2*P) := by
    apply (mul_le_mul_iff_right₀ cutoff_pos).mp
    calc
      _ = cutoff * (joint).mass (fun z => cutoff<live z) := by ring
      _ ≤ P*M/K := ((joint).threshold_mul_mass_le live nonneg cutoff).trans expectation
      _ = _ := by dsimp [cutoff]; field_simp
  have covers : (joint).mass popular ≤ (joint).mass (fun z => popular z ∧ live z≤cutoff) +
      (joint).mass (fun z => cutoff<live z) := by
    simp only [DenseAlgorithmRejection.mass_eq_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : popular z <;> by_cases hc : live z≤cutoff
    · simp [hz,hc,not_lt_of_ge hc]
    · simp [hz,hc,lt_of_not_ge hc]
    · simp [hz,hc,not_lt_of_ge hc]
    · simp [hz,hc,lt_of_not_ge hc,(joint).weight_nonneg z]
  have reciprocal : (1:ℝ)/P = 2*(1/(2*P)) := by ring
  change _ ≤ (joint).mass (fun z => popular z ∧ live z≤cutoff)
  linarith

end
end PESS.QRACMGoodClass
