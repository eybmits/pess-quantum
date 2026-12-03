import Historical.IntegerLimitedConcrete
import Historical.IntegerLimitedPadding

/-! Success of the guarded, padded and storage-capped integer birthday
trial on actual weights. All blocks use one visible draw count. -/
namespace PESS.IntegerLimitedTrial

open DenseBin PaperBirthday ConcreteDense ResidueFamily PivotAccess
  IntegerLimitedBatch IntegerLimitedMean PESSProof.Dictionary PrimeHash
open scoped BigOperators
noncomputable section
open Classical

variable {ws os : List ℕ}

abbrev plan (C : Parameters ws os) (D : ℕ) :=
  IntegerLimitedPadding.plan (IntegerLimitedConcrete.plan C) (D-C.d)

theorem frequency_bound (C : Parameters ws os) (D : ℕ) (z : C.Settings)
    (cap : C.cap=4*2^ws.length) (le : C.d ≤ D) :
    frequency (plan C D) z ≤ 1/(4*(2:ℝ)^D) := by
  rw [IntegerLimitedPadding.frequency_scale (IntegerLimitedConcrete.plan C) (D-C.d) z]
  apply (div_le_div_of_nonneg_right (IntegerLimitedConcrete.frequency_bound C z cap) (by positivity)).trans_eq
  rw [div_div, mul_assoc, ←pow_add, Nat.add_sub_of_le le]

private theorem decoded (C : Parameters ws os) (D : ℕ) (t : (plan C D).Table)
    (v : (plan C D).Target) (a : (plan C D).Address) {x : Mask}
    (hit : (plan C D).decode t v a=some x) : x∈inputs (ws++os) := by
  change (if a.2=0 then (IntegerLimitedConcrete.plan C).decode t v a.1 else none)=some x at hit
  split at hit
  · exact IntegerLimitedConcrete.member C _ _ _ hit
  · contradiction

private theorem missed (C : Parameters ws os) (D : ℕ) (x : Mask) (hx : x.length=(ws++os).length) :
    (plan C D).tableLaw.mass (fun z => ¬((plan C D).early z≠none ∨ ∃ a,
      (plan C D).decode z ((plan C D).label z (pivotKey (ws++os) x)) a=some x)) ≤ (1:ℝ)/100 := by
  let B := IntegerLimitedConcrete.plan C
  change B.tableLaw.mass (fun z => ¬(B.early z≠none ∨ ∃ a,
    (IntegerLimitedPadding.plan B (D-C.d)).decode z (B.label z (pivotKey (ws++os) x)) a=some x)) ≤ _
  apply le_of_eq_of_le _ (IntegerLimitedConcrete.missed C x hx)
  apply congrArg B.tableLaw.mass
  funext z
  apply propext
  exact not_congr (or_congr Iff.rfl (IntegerLimitedPadding.witness B (D-C.d) z _ x))

abbrev Plans (weights : List ℕ) (h₀ D : ℕ) (d : Fin (h₀+1) → ℕ)
    (valid : ∀ i,d i≤(weights.take i.val).length)
    (tested : ∀ i,balancedTest (weights.take i.val) (d i)=none) (i : Fin (h₀+1)) :=
  plan (arms weights h₀ d valid tested i) D

theorem raw (weights : List ℕ) (h₀ D Δ : ℕ) (hrange : h₀≤weights.length)
    (d : Fin (h₀+1) → ℕ) (valid : ∀ i,d i≤(weights.take i.val).length)
    (radii : ∀ i,d i≤D) (tested : ∀ i,balancedTest (weights.take i.val) (d i)=none)
    (hΔ : 0<Δ) (deficit : Δ ≤ (inputs weights).card - ((inputs weights).image (pivotKey weights)).card) :
    let B := Plans weights h₀ D d valid tested
    let k := samples weights.length weights.sum.size D h₀ Δ
    let law := mixedTrial (fun i => (B i).History k) (uniformLaw (Fin (h₀+1))) (fun i => (B i).trialLaw k)
    1/(100*(1+(hashLoss weights.length weights.sum.size:ℝ)))/((h₀:ℝ)+1) ≤
      law.mass (fun h => ((IntegerHeadlineBatches.finish (B h.1) k (pivotKey weights) h.2).1).isSome) := by
  let C := arms weights h₀ d valid tested
  let B := Plans weights h₀ D d valid tested
  let k := samples weights.length weights.sum.size D h₀ Δ
  let H : ℝ := addressLoss weights.length weights.sum.size D
  let loss : ℝ := hashLoss weights.length weights.sum.size
  let I := inputs weights
  let key := pivotKey weights
  have same (i : Fin (h₀+1)) : (weights.take i.val).length=i.val :=
    List.length_take.trans (min_eq_left (by omega))
  have pop := input_count weights
  have sums (v : ℤ) (mem : v∈I.image key) : 0≤v ∧ v≤weights.sum := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr (PESSProof.Integer.selectedSum_le weights x)⟩
  have params := sample_budget weights.length weights.sum.size D h₀ Δ hΔ
  have work := integer_dense_birthday I key weights.length h₀ Δ k B pop.le hΔ deficit H 4 loss
    (by norm_num) (by dsimp [loss]; positivity)
  have per : 1/(25*4*(1+loss))/((h₀:ℝ)+1) ≤
      (mixedTrial (fun i => (B i).History k) (uniformLaw (Fin (h₀+1))) (fun i => (B i).trialLaw k)).mass
        (fun h => (B h.1).validIn I k key h.2) := by
    apply work
    · intro i
      let l := weights.take i.val
      let r := weights.drop i.val
      have ls : l.length≤weights.length := (same i).le.trans (by omega)
      have weight : l.sum≤weights.sum := by
        have e := congrArg List.sum (List.take_append_drop i.val weights)
        simp only [List.sum_append] at e; dsimp [l]; omega
      have a := address_bound l r (d i) weights.length weights.sum.size (d i) (valid i) (tested i)
        ls (Nat.size_le_size weight) le_rfl
      have sz : l.length+r.length=weights.length := by simpa only [List.length_append] using congrArg List.length (List.take_append_drop i.val weights)
      have cval : (C i).d=d i := rfl
      have join : 2^d i*2^(D-d i) = (2:ℕ)^D := by rw [←pow_add,Nat.add_sub_of_le (radii i)]
      have exactNat : (C i).addressSize * 2^(D-d i) * 2^i.val ≤ addressLoss weights.length weights.sum.size D * 2^weights.length := by
        calc
          _ = ((C i).addressSize * 2^l.length)*2^(D-d i) := by
            rw [show 2^l.length = (2:ℕ)^i.val from congrArg (fun t => 2^t) (same i)]; ring
          _ ≤ (addressLoss weights.length weights.sum.size (d i)*2^(l.length+r.length))*2^(D-d i) :=
            Nat.mul_le_mul_right _ a
          _ = _ := by rw [sz]; unfold addressLoss; rw [show ∀ a b c : ℕ, a*b*c*(2^(D-d i))=a*(b*2^(D-d i))*c by intros; ring,join]
      change (Fintype.card (IntegerLimitedPadding.plan (IntegerLimitedConcrete.plan (C i)) (D-(C i).d)).Address:ℝ)*_ ≤ _
      rw [IntegerLimitedPadding.address_count,cval]
      have card : Fintype.card (IntegerLimitedConcrete.plan (C i)).Address=(C i).addressSize := Fintype.card_fin _
      rw [card]
      change _ ≤ ((addressLoss weights.length weights.sum.size D):ℝ)*(inputs weights).card
      rw [pop]
      exact_mod_cast exactNat
    · intro i
      change (Fintype.card (Fin (4*2^(weights.take i.val).length)):ℝ) ≤ _
      rw [Fintype.card_fin,same]; push_cast; rfl
    · intro i x hx
      simpa only [List.take_append_drop] using missed (C i) D x
        (by simpa only [List.take_append_drop] using mem_inputs.mp hx)
    · intro i z ab hit
      simpa only [List.take_append_drop] using IntegerLimitedConcrete.early (C i) z hit
    · intro i t v a x hit
      simpa only [List.take_append_drop] using decoded (C i) D t v a hit
    · intro i v hv w hw ne
      have rv := sums v hv
      have rw := sums w hw
      have le : (w-v).natAbs < 2^weights.sum.size := Nat.lt_of_le_of_lt (by omega) (Nat.lt_size_self _)
      have hi : (weights.take i.val).length ≤ weights.length := (same i).le.trans (by omega)
      have hash := hash_bound (weights.take i.val) (weights.drop i.val) (d i) weights.length weights.sum.size
        (valid i) (tested i) hi
      exact (product_hash (s:=(C i).labels) (C i).primeP (C i).primeR (C i).upper ne le).trans
        (by simpa only [C,arms,same,loss] using hash)
    · simpa only [I,pop,H,k,Nat.cast_pow,Nat.cast_ofNat,show (100:ℝ)*4=400 by norm_num] using params.1
    · simpa only [I,pop,H,k,Nat.cast_pow,Nat.cast_ofNat,show (100:ℝ)*4=400 by norm_num] using params.2
  apply (show (1:ℝ)/(100*(1+loss))/((h₀:ℝ)+1) =
    1/(25*4*(1+loss))/((h₀:ℝ)+1) by norm_num).le.trans (per.trans ?_)
  apply DenseAlgorithmSampling.mass_mono
  rintro ⟨i,h⟩ yes
  obtain ⟨z,hit,_⟩ := IntegerHeadlineBatches.finish_valid_of_validIn (B i) k key I
    (fun t v a x hit => by simpa only [List.take_append_drop] using decoded (C i) D t v a hit) h yes
  exact Option.isSome_iff_exists.mpr ⟨z,hit⟩

/-- The retained-record cutoff scales with the draw count divided by its
address inflation. The inverse-probability factor is polynomial in the
visible key dimension and bit length. -/
def inverse (m bits h : ℕ) := 100*(1+hashLoss m bits)*(h+1)
def storage (m bits h k D : ℕ) := inverse m bits h * (k/2^D+1)

private theorem loss_bound (m bits h k D : ℕ) :
    (2*k:ℝ)*(1/(4*(2:ℝ)^D))/(storage m bits h k D:ℝ) ≤ 1/(2*(inverse m bits h:ℝ)) := by
  let v := inverse m bits h
  let c := storage m bits h k D
  have vc : 0<v := by dsimp [v,inverse]; positivity
  have sc : 0<c := Nat.mul_pos vc (Nat.succ_pos (k/2^D))
  have raw : k ≤ (k/2^D+1)*2^D := by
    have := Nat.lt_mul_div_succ k (show 0<(2:ℕ)^D by positivity)
    simpa only [Nat.mul_comm] using this.le
  have upper : k*v ≤ c*2^D :=
    (Nat.mul_le_mul_right v raw).trans_eq (by unfold c storage v; ring)
  have ub : (k:ℝ)*v ≤ (c:ℝ)*(2:ℝ)^D := by exact_mod_cast upper
  have vp : (0:ℝ)<v := by exact_mod_cast vc
  have cp : (0:ℝ)<c := by exact_mod_cast sc
  change (2*k:ℝ)*(1/(4*(2:ℝ)^D))/(c:ℝ) ≤ 1/(2*(v:ℝ))
  rw [div_le_div_iff₀ cp (by positivity)]
  field_simp
  linarith only [ub]

/-- In the actual key experiment the capped terminal scan retains at least
half of the inverse-polynomial success bound, including early hits and
unsuccessful tables. There is no conditioning on completed tables. -/
theorem capped_success (weights : List ℕ) (h₀ D Δ : ℕ) (hrange : h₀≤weights.length)
    (d : Fin (h₀+1) → ℕ) (valid : ∀ i,d i≤(weights.take i.val).length)
    (radii : ∀ i,d i≤D) (tested : ∀ i,balancedTest (weights.take i.val) (d i)=none)
    (hΔ : 0<Δ) (deficit : Δ ≤ (inputs weights).card - ((inputs weights).image (pivotKey weights)).card) :
    let B := Plans weights h₀ D d valid tested
    let k := samples weights.length weights.sum.size D h₀ Δ
    let cap := storage weights.length weights.sum.size h₀ k D
    let law := mixedTrial (fun i => (B i).History k) (uniformLaw (Fin (h₀+1))) (fun i => (B i).trialLaw k)
    1/(2*(inverse weights.length weights.sum.size h₀:ℝ)) ≤
      law.mass (fun h => (capped (B h.1) cap k (pivotKey weights) h.2).isSome) := by
  let C := arms weights h₀ d valid tested
  let B := Plans weights h₀ D d valid tested
  let k := samples weights.length weights.sum.size D h₀ Δ
  let cap := storage weights.length weights.sum.size h₀ k D
  let inv := inverse weights.length weights.sum.size h₀
  let base := uniformLaw (Fin (h₀+1))
  let before := fun i : Fin (h₀+1) => ((B i).trialLaw k).mass
    (fun y => ((IntegerHeadlineBatches.finish (B i) k (pivotKey weights) y).1).isSome)
  let after := fun i : Fin (h₀+1) => ((B i).trialLaw k).mass
    (fun y => (capped (B i) cap k (pivotKey weights) y).isSome)
  have e := raw weights h₀ D Δ hrange d valid radii tested hΔ deficit
  dsimp only at e
  rw [mixedTrial_mass (fun i => (B i).History k) base (fun i => (B i).trialLaw k)
    (fun i h => ((IntegerHeadlineBatches.finish (B i) k (pivotKey weights) h).1).isSome)] at e
  have b : 1/(inv:ℝ) ≤ base.expect before := by
    apply le_trans _ e
    dsimp only [inv,inverse]; push_cast; rw [div_div]
  have iv : 0 < inv := by dsimp [inv,inverse]; positivity
  have sc : 0<cap := Nat.mul_pos iv (Nat.succ_pos (k/2^D))
  have each (i : Fin (h₀+1)) : before i ≤ after i + 1/(2*(inv:ℝ)) := by
    have low (t : (B i).Table) : frequency (B i) t ≤ 1/(4*(2:ℝ)^D) :=
      frequency_bound (C i) D t rfl (radii i)
    have pr := capped_success_of_density (B i) cap k sc (pivotKey weights) (1/(4*(2:ℝ)^D)) low
    have err := loss_bound weights.length weights.sum.size h₀ k D
    change before i-_ ≤ after i at pr
    change _ / (cap:ℝ) ≤ 1/(2*(inv:ℝ)) at err
    linarith
  have av := base.expect_mono each
  rw [base.expect_add,base.expect_const] at av
  dsimp only
  rw [mixedTrial_mass (fun i => (B i).History k) base (fun i => (B i).trialLaw k)
    (fun i h => (capped (B i) cap k (pivotKey weights) h).isSome)]
  change 1/(2*(inv:ℝ)) ≤ base.expect after
  have half : (1:ℝ)/(inv:ℝ)=1/(2*(inv:ℝ))+1/(2*(inv:ℝ)) := by field_simp; ring
  linarith only [av,b,half]

end
end PESS.IntegerLimitedTrial
