import Analysis.QRACMGoodClass
import Analysis.QRACMDrawShort

/-! Case 2 of Lemma 5.3 from a finite law of table seeds and a concrete
address decoder. The uniform residue uses each seed's actual modulus.
The fixed pairs and their addresses occur only in the probability proof. -/
namespace PESS.QRACMDrawCaseTwo

open DenseBin DenseAlgorithmLaw SearchExecution QRACMDraw QRACMGoodClass

noncomputable section

attribute [local instance] Classical.propDecidable

variable {Ω X A : Type} [Fintype Ω] [Fintype X] [Fintype A]
  [LinearOrder X] [DecidableEq A] [Nonempty A]
variable {D : ℕ} (vals : Fin D → ℕ) (Q : Ω → ℕ) (K : ℕ) (hK : 0<K)
variable (bounds : ∀ w, K ≤ Q w ∧ Q w ≤ 8*K)

private def ownResidue (w : Ω) (i : Fin D) : Fin (8*K) :=
  ⟨vals i % Q w,(Nat.mod_lt _ (hK.trans_le (bounds w).1)).trans_le (bounds w).2⟩

/-- Both fixed endpoints can be decoded at their own residue. This event
is decided by the table seed before sampling the common random residue. -/
def keptPair (read : Ω × Fin (8*K) → A → Option X) (left right : Fin D → X)
    (i : Fin D) (w : Ω) : Prop :=
  (∃ a, read (w,ownResidue vals Q K hK bounds w i) a = some (left i)) ∧
  (∃ a, read (w,ownResidue vals Q K hK bounds w i) a = some (right i))

omit [Fintype Ω] [Fintype X] [Fintype A] [LinearOrder X] in
private theorem fixedPartners_in_selected (read : Ω × Fin (8*K) → A → Option X)
    (key : X → ℤ) (left right : Fin D → X) (leftInj : Function.Injective left)
    (rightInj : Function.Injective right)
    (pairValid : ∀ i, left i≠right i ∧ key (left i)=key (right i)) (z : Ω × Fin (8*K)) :
    let S := selected Q K vals (keptPair vals Q K hK bounds read left right) z
    ∃ W : Finset (Option A), ∃ mate : Option A → A,
      W.card = S.card ∧ FixedPartners key (read z) W mate := by
  classical
  intro S
  let I := {i // i ∈ S}
  have get (i : I) : (∃ a, read z a = some (left i.val)) ∧
      (∃ a, read z a = some (right i.val)) := by
    have mem : i.val ∈ selected Q K vals (keptPair vals Q K hK bounds read left right) z := i.property
    unfold selected at mem
    obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp mem).2
    have label : z.2=ownResidue vals Q K hK bounds z.1 i.val := Fin.ext hr
    have seed : z=(z.1,ownResidue vals Q K hK bounds z.1 i.val) := Prod.ext rfl label
    exact seed ▸ hl
  let first (i : I) := (get i).1.choose
  let second (i : I) := (get i).2.choose
  have hf (i : I) : read z (first i) = some (left i.val) := (get i).1.choose_spec
  have hs (i : I) : read z (second i) = some (right i.val) := (get i).2.choose_spec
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
    exact ⟨left i.val,right i.val,hf i,(hm i) ▸ hs i,(pairValid i.val).1,(pairValid i.val).2⟩

variable (p : Law Ω) (key : X → ℤ) (read : Ω × Fin (8*K) → A → Option X)

def caseTwo (T M P Δ R : ℕ) : Law (Option (X × X)) :=
  bindLaw (withResidue p Q K hK bounds) fun z =>
    partnerAttempt key (read z) T (shortDrawCap R) M P Δ

theorem caseTwo_sound (T M P Δ R : ℕ) {xy : X × X}
    (invalid : ¬(xy.1≠xy.2 ∧ key xy.1=key xy.2)) :
    (caseTwo Q K hK bounds p key read T M P Δ R).weight (some xy) = 0 := by
  simp [caseTwo,bindLaw,partnerAttempt_sound key _ T (shortDrawCap R) M P Δ invalid]

/-- Compose the good-bin probability and the short-search success
probability on the same table seed and residue. -/
theorem caseTwo_success (left right : Fin D → X) (leftInj : Function.Injective left)
    (rightInj : Function.Injective right)
    (pairValid : ∀ i, left i≠right i ∧ key (left i)=key (right i))
    (C : ℝ) (hC : 0≤C) (T M P Δ R : ℕ) (hM : 0<M) (hP : 0<P)
    (boundP : 1024*(C+2)≤P) (hDK : K≤D) (ΔD : (Δ:ℝ)≤2*D)
    (retained : ∀ i, (1:ℝ)/2 ≤ p.mass (keptPair vals Q K hK bounds read left right i))
    (repetition : (equalPairs vals:ℝ) ≤ (D:ℝ)^2/K)
    (hash : ∀ i j, vals i≠vals j → p.mass (fun w => vals i % Q w = vals j % Q w) ≤ C/K)
    (hT : T*K≤M) (hscale : 4096*P^2*M≤T*Δ) (hB : (Fintype.card A:ℝ)≤P*R*M/K)
    (liveMean : (withResidue p Q K hK bounds).expect
      (fun z => (markedCount (fun a => (read z a).isSome):ℝ)) ≤ P*M/K) :
    (5:ℝ)/(72*P) ≤ success (caseTwo Q K hK bounds p key read T M P Δ R) := by
  classical
  let tables := withResidue p Q K hK bounds
  let live (z : Ω × Fin (8*K)) : ℝ := markedCount (fun a => (read z a).isSome)
  let S := selected Q K vals (keptPair vals Q K hK bounds read left right)
  let good (z : Ω × Fin (8*K)) := (D:ℝ)/(32*K) ≤ (S z).card ∧ live z≤2*(P:ℝ)^2*M/K
  have hgood : (1:ℝ)/(2*P) ≤ tables.mass good :=
    good_class_bounded p Q K hK bounds vals (keptPair vals Q K hK bounds read left right)
      C P hC boundP hDK retained repetition hash M hM live (fun _ => by positivity) liveMean
  have continuation (z : Ω × Fin (8*K)) (hz : good z) :
      (5:ℝ)/36 ≤ success (partnerAttempt key (read z) T (shortDrawCap R) M P Δ) := by
    obtain ⟨W,mate,hcard,hfix⟩ := fixedPartners_in_selected vals Q K hK bounds
      read key left right leftInj rightInj pairValid z
    have hs : (Δ:ℝ)/(64*K) ≤ W.card := calc
      _ ≤ (2*(D:ℝ))/(64*K) := div_le_div_of_nonneg_right ΔD (by positivity)
      _ = (D:ℝ)/(32*K) := by ring
      _ ≤ (S z).card := hz.1
      _ = _ := by rw [hcard]
    exact partnerAttempt_success_in_bin key (read z) W mate hfix T M P K Δ R
      hP hM hK hT hs hscale hB hz.2
  rw [caseTwo,bind_success]
  calc
    _ = (5/36:ℝ)*(1/(2*P)) := by ring
    _ ≤ (5/36:ℝ)*tables.mass good := mul_le_mul_of_nonneg_left hgood (by norm_num)
    _ = tables.expect (fun z => if good z then 5/36 else 0) := by
      rw [← HashMoments.expect_indicator]
      congr 1
      funext z
      by_cases hz : good z <;> simp [hz]
    _ ≤ _ := by
      apply tables.expect_mono
      intro z
      by_cases hz : good z
      · simpa only [hz,ite_true] using continuation z hz
      · simpa only [hz,ite_false] using success_nonneg (partnerAttempt key (read z) T (shortDrawCap R) M P Δ)

end
end PESS.QRACMDrawCaseTwo
