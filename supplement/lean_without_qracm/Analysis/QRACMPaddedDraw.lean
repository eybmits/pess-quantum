import Analysis.QRACMDrawBranches
import Historical.BirthdayHash

/-! The two QRACM draw branches for a fixed padded label space. The
padding adds outcomes without witnesses, preserving the fixed-pair
argument without a lower bound on each actual product modulus. -/
namespace PESS.QRACMPaddedDraw

open scoped BigOperators
open DenseBin DenseAlgorithmLaw DenseAlgorithmSampling SearchExecution QRACMDraw
open QRACMGoodClass QuantumUniformSolver ProbabilisticControl

noncomputable section


section Moments

variable {Ω : Type} [Fintype Ω] {D K : ℕ} [NeZero K]
variable (p : Law Ω) (vals : Fin D → ℕ) (label : Ω → ℕ → Fin (4*K))
variable (keep : Ω → Finset (Fin D))

local notation "joint" => HashMoments.withUniformLabel (T:=Fin (4*K)) p
local notation "selected" => PaperBirthday.inBin keep (fun w i => label w (vals i))

private theorem first (retained : ∀ i, (1:ℝ)/2 ≤ p.mass (fun w => i ∈ keep w)) :
    (D:ℝ)/(16*K) ≤ (joint).expect (fun z => hits Finset.univ (selected z)) := by
  rw [expect_hits]
  calc
    _ = ∑ _i : Fin D, (1:ℝ)/(16*K) := by simp; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have h := PaperBirthday.label_mass (T:=Fin (4*K)) p (fun w => i ∈ keep w)
        (fun w => label w (vals i))
      simp only [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at h
      rw [show (fun z => i ∈ selected z) = (fun z => i ∈ keep z.1 ∧ label z.1 (vals i)=z.2) by
        funext z; simp [PaperBirthday.inBin],h]
      have hret := div_le_div_of_nonneg_right (retained i) (by positivity : 0≤4*(K:ℝ))
      calc
        _ = (1/4:ℝ)/(4*K) := by ring
        _ ≤ _ := (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)/4≤1/2)
          (by positivity : 0≤4*(K:ℝ))).trans hret

private theorem pair_upper (i j : Fin D) :
    (joint).mass (fun z => i ∈ selected z ∧ j ∈ selected z) ≤ (1:ℝ)/(4*K) := by
  calc
    _ ≤ (joint).mass (fun z => True ∧ label z.1 (vals i)=z.2) := by
      apply mass_mono
      intro z hz
      exact ⟨trivial,(Finset.mem_filter.mp hz.1).2⟩
    _ = _ := by
      rw [PaperBirthday.label_mass p (fun _ => True) (fun w => label w (vals i))]
      simp [Law.mass,Law.restricted,Law.expect_const,Nat.cast_mul]

private theorem pair_different (C : ℝ)
    (hash : ∀ i j, vals i≠vals j → p.mass (fun w => label w (vals i)=label w (vals j)) ≤ C/K)
    (i j : Fin D) (hne : vals i≠vals j) :
    (joint).mass (fun z => i ∈ selected z ∧ j ∈ selected z) ≤ C/(K:ℝ)^2 := by
  have Kpos : (0:ℝ)<K := by exact_mod_cast NeZero.pos K
  have hp0 : 0 ≤ p.mass (fun w => label w (vals i)=label w (vals j)) := p.mass_nonneg _
  have C0 : 0≤C := by simpa using (le_div_iff₀ Kpos).mp (hp0.trans (hash i j hne))
  calc
    _ ≤ (joint).mass (fun z => label z.1 (vals i)=label z.1 (vals j) ∧ label z.1 (vals i)=z.2) := by
      apply mass_mono
      intro z hz
      have hi := (Finset.mem_filter.mp hz.1).2
      have hj := (Finset.mem_filter.mp hz.2).2
      exact ⟨hi.trans hj.symm,hi⟩
    _ = p.mass (fun w => label w (vals i)=label w (vals j))/(4*K) := by
      rw [PaperBirthday.label_mass p (fun w => label w (vals i)=label w (vals j))
        (fun w => label w (vals i))]
      simp only [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    _ ≤ (C/K)/(4*K) := div_le_div_of_nonneg_right (hash i j hne) (by positivity)
    _ = (1/4:ℝ)*(C/(K:ℝ)^2) := by ring
    _ ≤ _ := by nlinarith only [div_nonneg C0 (sq_nonneg (K:ℝ))]

private theorem second (C : ℝ) (hC : 0≤C) (hDK : K≤D)
    (repetition : (equalPairs vals:ℝ) ≤ (D:ℝ)^2/K)
    (hash : ∀ i j, vals i≠vals j → p.mass (fun w => label w (vals i)=label w (vals j)) ≤ C/K) :
    (joint).expect (fun z => (hits Finset.univ (selected z))^2) ≤ (C+2)*((D:ℝ)/K)^2 := by
  classical
  rw [expect_hits_square]
  let term (i j : Fin D) : ℝ :=
    (if i=j then (1:ℝ)/K else 0) + (if i≠j ∧ vals i=vals j then (1:ℝ)/K else 0) + C/(K:ℝ)^2
  have one (i j : Fin D) : (joint).mass (fun z =>
      i ∈ selected z ∧ j ∈ selected z) ≤ term i j := by
    have hc : 0≤C/(K:ℝ)^2 := by positivity
    have hs : (joint).mass (fun z => i ∈ selected z ∧ j ∈ selected z) ≤ 1/K := by
      apply (pair_upper p vals label keep i j).trans
      apply one_div_le_one_div_of_le (by exact_mod_cast NeZero.pos K)
      linarith [show (0:ℝ)≤K by positivity]
    by_cases h : i=j
    · simpa [term,h] using hs.trans (le_add_of_nonneg_right hc)
    · by_cases hv : vals i=vals j
      · simpa [term,h,hv] using hs.trans (le_add_of_nonneg_right hc)
      · simpa [term,h,hv] using pair_different p vals label keep C hash i j hv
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
        (le_div_iff₀ (by exact_mod_cast NeZero.pos K)).2 (by simpa using (show (K:ℝ)≤D by exact_mod_cast hDK))
      calc
        _ = (D:ℝ)/K + ((D:ℝ)/K)^2 + C*((D:ℝ)/K)^2 := by ring
        _ ≤ ((D:ℝ)/K)^2 + ((D:ℝ)/K)^2 + C*((D:ℝ)/K)^2 := by
          have hr := mul_le_mul_of_nonneg_right hd (by positivity : 0≤(D:ℝ)/K)
          rw [one_mul,← pow_two] at hr
          linarith
        _ = _ := by ring

/-- Fixed padding gives the same useful class probability as the variable
modulus law. Only the valid label a value actually hashes to receives it. -/
theorem good_class (C : ℝ) (hC : 0≤C) (hDK : K≤D)
    (retained : ∀ i, (1:ℝ)/2 ≤ p.mass (fun w => i ∈ keep w))
    (repetition : (equalPairs vals:ℝ) ≤ (D:ℝ)^2/K)
    (hash : ∀ i j, vals i≠vals j → p.mass (fun w => label w (vals i)=label w (vals j)) ≤ C/K) :
    1/(1024*(C+2)) ≤ (joint).mass (fun z => (D:ℝ)/(32*K) ≤ ((selected z).card:ℝ)) := by
  classical
  let X := fun z => hits Finset.univ (selected z)
  let μ : ℝ := (D:ℝ)/(16*K)
  let S : ℝ := (C+2)*((D:ℝ)/K)^2
  let good := fun z => μ/2 ≤ X z
  have Kpos : (0:ℝ)<K := by exact_mod_cast NeZero.pos K
  have Dpos : (0:ℝ)<D := by exact_mod_cast (NeZero.pos K).trans_le hDK
  have μpos : 0<μ := by dsimp [μ]; positivity
  have mean : μ ≤ (joint).expect X := first p vals label keep retained
  have second : (joint).expect (fun z => X z ^ 2) ≤ S :=
    second p vals label keep C hC hDK repetition hash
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
  have geq : good = (fun z => (D:ℝ)/(32*K) ≤ ((selected z).card:ℝ)) := by
    funext z
    dsimp [good,μ,X]
    rw [hits_eq_card, Finset.inter_univ]
    congr 1
    ring
  rw [← geq]
  have base : 0<((D:ℝ)/K)^2 := by positivity
  have equal : (μ/2)^2 = ((D:ℝ)/K)^2/1024 := by dsimp [μ]; ring
  rw [equal] at hsq
  apply (div_le_iff₀ (by positivity : 0<1024*(C+2))).2
  apply (mul_le_mul_iff_right₀ base).mp
  calc
    _ = 1024*(((D:ℝ)/K)^2/1024) := by ring
    _ ≤ 1024*(S * (joint).mass good) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by dsimp [S]; ring

end Moments


section Branches

variable {Ω X A : Type} [Fintype Ω] [Fintype X] [Fintype A]
  [LinearOrder X] [DecidableEq A] [Nonempty X] [Nonempty A] {K : ℕ} [NeZero K]

omit [Fintype X] [Fintype A] [LinearOrder X] [Nonempty X] in
private theorem construct_partners (key : X → ℤ) (read : A → Option X)
    {D : ℕ} (left right : Fin D → X) (leftInj : Function.Injective left)
    (rightInj : Function.Injective right)
    (valid : ∀ i, left i≠right i ∧ key (left i)=key (right i))
    (S : Finset (Fin D))
    (covered : ∀ i∈S, (∃ a, read a=some (left i)) ∧ (∃ a, read a=some (right i))) :
    ∃ W : Finset (Option A), ∃ mate : Option A → A,
      W.card=S.card ∧ FixedPartners key read W mate := by
  classical
  let I := {i // i ∈ S}
  let first (i : I) := (covered i.val i.property).1.choose
  let second (i : I) := (covered i.val i.property).2.choose
  have hf (i : I) : read (first i) = some (left i.val) := (covered i.val i.property).1.choose_spec
  have hs (i : I) : read (second i) = some (right i.val) := (covered i.val i.property).2.choose_spec
  have fi : Function.Injective first := by
    intro i j h
    exact Subtype.ext (leftInj (Option.some.inj ((hf i).symm.trans (h ▸ hf j))))
  have si : Function.Injective second := by
    intro i j h
    exact Subtype.ext (rightInj (Option.some.inj ((hs i).symm.trans (h ▸ hs j))))
  let f : I → Option A := fun i => some (first i)
  have injective : Function.Injective f := fun _ _ h => fi (Option.some.inj h)
  let W := Finset.univ.image f
  let mate (o : Option A) : A := if hit : ∃ i, f i=o then second hit.choose
    else Classical.choice inferInstance
  have hm (i : I) : mate (f i) = second i := by
    have hit : ∃ j, f j=f i := ⟨i,rfl⟩
    dsimp only [mate]
    rw [dite_eq_left hit,injective hit.choose_spec]
  refine ⟨W,mate,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_coe]
  · intro o ho o' ho' eq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show o∈W from ho)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (show o'∈W from ho')
    rw [hm,hm] at eq
    exact congrArg f (si eq)
  · intro o ho
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
    exact ⟨left i.val,right i.val,hf i,(hm i) ▸ hs i,(valid i.val).1,(valid i.val).2⟩

variable (p : Law Ω) (key : X → ℤ) (readResidue : Ω × Fin (4*K) → A → Option X)
  (label : Ω → ℕ → Fin (4*K))

def kept {D : ℕ} (vals : Fin D → ℕ) (left right : Fin D → X) (w : Ω) : Finset (Fin D) := by
  classical
  exact Finset.univ.filter fun i =>
    (∃ a, readResidue (w,label w (vals i)) a=some (left i)) ∧
    (∃ a, readResidue (w,label w (vals i)) a=some (right i))

omit [Fintype Ω] [Fintype X] [DecidableEq A] [Nonempty X] [Nonempty A] [NeZero K] in
theorem mem_kept {D : ℕ} (vals : Fin D → ℕ) (left right : Fin D → X) (i : Fin D) (w : Ω) :
    i∈kept readResidue label vals left right w ↔
      (∃ a, readResidue (w,label w (vals i)) a=some (left i)) ∧
      (∃ a, readResidue (w,label w (vals i)) a=some (right i)) := by
  classical
  simp [kept]

variable (readExact : Ω → ℤ → A → Option X)

def run (T P Δ R : ℕ) : Law (Option (X × X)) :=
  let M := Fintype.card X
  thenLaw (bindLaw p fun w =>
    directOnTable key (readExact w) (directCap M (Fintype.card A) K Δ))
    (bindLaw (HashMoments.withUniformLabel (T:=Fin (4*K)) p) fun z =>
      partnerAttempt key (readResidue z) T (shortDrawCap R) M P Δ)

theorem run_sound (T P Δ R : ℕ) (xy : X × X)
    (invalid : ¬(xy.1≠xy.2 ∧ key xy.1=key xy.2)) :
    (run p key readResidue readExact T P Δ R).weight (some xy) = 0 := by
  apply thenLaw_support _ _ (fun z => z.1≠z.2 ∧ key z.1=key z.2)
  · intro z hz
    exact direct_sound key readExact p _ (fun h => hz ((mem_orderedPairs key z).mp h))
  · intro z hz
    simp [bindLaw,partnerAttempt_sound key _ T (shortDrawCap R) _ P Δ hz]
  · exact invalid

private theorem next_success {D : ℕ} (vals : Fin D → ℕ)
    (left right : Fin D → X) (leftInj : Function.Injective left) (rightInj : Function.Injective right)
    (valid : ∀ i, left i≠right i ∧ key (left i)=key (right i))
    (C : ℝ) (hC : 0≤C) (T P Δ R : ℕ) (hP : 0<P)
    (boundP : 1024*(C+2)≤P) (hDK : K≤D) (ΔD : Δ≤2*D)
    (retained : ∀ i, (1:ℝ)/2 ≤ p.mass (fun w => i ∈ kept readResidue label vals left right w))
    (repetition : (equalPairs vals:ℝ) ≤ (D:ℝ)^2/K)
    (hash : ∀ i j, vals i≠vals j → p.mass (fun w => label w (vals i)=label w (vals j)) ≤ C/K)
    (hT : T*K≤Fintype.card X) (hscale : 4096*P^2*Fintype.card X≤T*Δ)
    (hB : (Fintype.card A:ℝ)≤P*R*Fintype.card X/K)
    (liveMean : (HashMoments.withUniformLabel (T:=Fin (4*K)) p).expect
      (fun z => (markedCount (fun a => (readResidue z a).isSome):ℝ)) ≤ P*Fintype.card X/K) :
    (5:ℝ)/(72*P) ≤ success (bindLaw (HashMoments.withUniformLabel (T:=Fin (4*K)) p) fun z =>
      partnerAttempt key (readResidue z) T (shortDrawCap R) (Fintype.card X) P Δ) := by
  classical
  let joint := HashMoments.withUniformLabel (T:=Fin (4*K)) p
  let M := Fintype.card X
  have Mpos : 0<M := Fintype.card_pos
  have Ppos : (0:ℝ)<P := by exact_mod_cast hP
  have Kpos : (0:ℝ)<K := by exact_mod_cast NeZero.pos K
  let S := PaperBirthday.inBin (kept readResidue label vals left right) (fun w i => label w (vals i))
  let live (z : Ω × Fin (4*K)) : ℝ := markedCount (fun a => (readResidue z a).isSome)
  let popular (z : Ω × Fin (4*K)) := (D:ℝ)/(32*K) ≤ (S z).card
  let cutoff : ℝ := 2*(P:ℝ)^2*M/K
  let good (z : Ω × Fin (4*K)) := popular z ∧ live z≤cutoff
  have likely : (1:ℝ)/P ≤ joint.mass popular :=
    (one_div_le_one_div_of_le (by positivity) boundP).trans
      (good_class p vals label _ C hC hDK retained repetition hash)
  have few_large : joint.mass (fun z => cutoff<live z) ≤ 1/(2*P) := by
    apply (mul_le_mul_iff_right₀ (by dsimp [cutoff]; positivity : 0<cutoff)).mp
    calc
      _ = cutoff * joint.mass (fun z => cutoff<live z) := by ring
      _ ≤ P*M/K := (joint.threshold_mul_mass_le live (by intro z; dsimp [live]; positivity) cutoff).trans liveMean
      _ = _ := by dsimp [cutoff]; field_simp
  have hgood : (1:ℝ)/(2*P) ≤ joint.mass good := by
    have union : joint.mass popular ≤ joint.mass good + joint.mass (fun z => cutoff<live z) := by
      simp only [DenseAlgorithmRejection.mass_eq_sum,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : popular z <;> by_cases hc : live z≤cutoff
      · simp [good,hz,hc,not_lt_of_ge hc]
      · simp [good,hz,hc,lt_of_not_ge hc]
      · simp [good,hz,hc,not_lt_of_ge hc]
      · simp [good,hz,hc,lt_of_not_ge hc,joint.weight_nonneg z]
    have reciprocal : (1:ℝ)/P = 2*(1/(2*P)) := by ring
    linarith
  have continuation (z : Ω × Fin (4*K)) (hz : good z) :
      (5:ℝ)/36 ≤ success (partnerAttempt key (readResidue z) T (shortDrawCap R) M P Δ) := by
    have covered (i : Fin D) (hi : i∈S z) :
        (∃ a, readResidue z a=some (left i)) ∧ (∃ a, readResidue z a=some (right i)) := by
      obtain ⟨ok,he⟩ := Finset.mem_filter.mp hi
      have seed : z=(z.1,label z.1 (vals i)) := Prod.ext rfl he.symm
      exact seed ▸ (mem_kept readResidue label vals left right i z.1).mp ok
    obtain ⟨W,mate,hcard,hfix⟩ := construct_partners key (readResidue z) left right leftInj rightInj valid
      (S z) covered
    have hs : (Δ:ℝ)/(64*K) ≤ W.card := calc
      _ ≤ (2*(D:ℝ))/(64*K) := div_le_div_of_nonneg_right (by exact_mod_cast ΔD) (by positivity)
      _ = (D:ℝ)/(32*K) := by ring
      _ ≤ (S z).card := hz.1
      _ = _ := by rw [hcard]
    exact partnerAttempt_success_in_bin key (readResidue z) W mate hfix T M P K Δ R
      hP Mpos (NeZero.pos K) hT hs hscale hB hz.2
  rw [bind_success]
  calc
    _ = (5/36:ℝ)*(1/(2*P)) := by ring
    _ ≤ (5/36:ℝ)*joint.mass good := mul_le_mul_of_nonneg_left hgood (by norm_num)
    _ = joint.expect (fun z => if good z then 5/36 else 0) := by
      rw [← HashMoments.expect_indicator]
      congr 1
      funext z
      by_cases hz : good z <;> simp [hz]
    _ ≤ _ := by
      apply joint.expect_mono
      intro z
      by_cases hz : good z
      · simpa only [hz,ite_true] using continuation z hz
      · simpa only [hz,ite_false] using success_nonneg (partnerAttempt key (readResidue z) T (shortDrawCap R) M P Δ)

/-- Both QRACM branches under a fixed padded table law. -/
theorem run_success {D : ℕ} (vals : Fin D → ℕ)
    (left right : Fin D → X) (leftInj : Function.Injective left) (rightInj : Function.Injective right)
    (valid : ∀ i, left i≠right i ∧ key (left i)=key (right i))
    (key_agrees : ∀ i, key (left i) = (vals i : ℤ))
    (C : ℝ) (hC : 0≤C) (T P Δ R : ℕ) (hP : 0<P) (hΔ : 0<Δ)
    (boundP : 1024*(C+2)≤P) (hDK : K≤D) (ΔD : Δ≤2*D)
    (exactMiss : ∀ x, p.mass (fun w => ¬covered key (readExact w) x) ≤ 1/4)
    (retained : ∀ i, (1:ℝ)/2 ≤ p.mass (fun w => i ∈ kept readResidue label vals left right w))
    (hash : ∀ i j, vals i≠vals j → p.mass (fun w => label w (vals i)=label w (vals j)) ≤ C/K)
    (hT : T*K≤Fintype.card X) (hscale : 4096*P^2*Fintype.card X≤T*Δ)
    (hB : (Fintype.card A:ℝ)≤P*R*Fintype.card X/K)
    (liveMean : (HashMoments.withUniformLabel (T:=Fin (4*K)) p).expect
      (fun z => (markedCount (fun a => (readResidue z a).isSome):ℝ)) ≤ P*Fintype.card X/K) :
    (5:ℝ)/(72*P) ≤ success (run p key readResidue readExact T P Δ R) := by
  let M := Fintype.card X
  let u := bindLaw p (fun w => directOnTable key (readExact w) (directCap M (Fintype.card A) K Δ))
  let v := bindLaw (HashMoments.withUniformLabel (T:=Fin (4*K)) p) fun z =>
    partnerAttempt key (readResidue z) T (shortDrawCap R) M P Δ
  have hu : success u ≤ success (thenLaw u v) := by
    simp only [success,attempt_sum_some]
    linarith only [thenLaw_failure_le_first u v]
  have hv : success v ≤ success (thenLaw u v) := by
    simp only [success,attempt_sum_some]
    linarith only [thenLaw_failure_le_second u v]
  change _ ≤ success (thenLaw u v)
  by_cases many : D^2 < (orderedPairs key).card*K
  · have threshold := direct_threshold (orderedPairs key).card D K Δ many ΔD
    have direct := direct_success key readExact p K Δ (NeZero.pos K) hΔ threshold exactMiss
    have const : (5:ℝ)/(72*P) ≤ 1/8 := by
      apply (div_le_iff₀ (by positivity)).2
      have h : (1:ℝ)≤P := by exact_mod_cast hP
      linarith
    exact const.trans (direct.trans hu)
  · have le := QRACMDrawBranches.equalPairs_le_ordered vals key left leftInj key_agrees
    have le' : (equalPairs vals:ℝ)*(K:ℝ) ≤ (D:ℝ)^2 := by
      exact_mod_cast (Nat.mul_le_mul_right K le).trans (le_of_not_gt many)
    have repetition := (le_div_iff₀ (by exact_mod_cast NeZero.pos K : (0:ℝ)<K)).2 le'
    exact (next_success p key readResidue label vals left right leftInj rightInj valid
      C hC T P Δ R hP boundP hDK ΔD retained repetition hash hT hscale hB liveMean).trans hv

end Branches
end
end PESS.QRACMPaddedDraw
