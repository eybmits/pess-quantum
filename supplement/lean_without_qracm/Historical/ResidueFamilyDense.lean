import Historical.ResidueFamilyCoverage

/-! A single original integer input domain serves every choice of block
length. The actual table decoder is projected from its two pieces to the
original Boolean mask before executing the ordinary birthday scanner. -/
namespace PESS.ResidueFamily
open PaperBirthday PivotAccess CorrectionAccess DictionaryWords DenseBin PrimeHash
open PESSProof.Integer

def merge (x : MaskPair) := x.1++x.2

theorem selected_append (ws os : List ℕ) (x y : Mask) (hx : x.length=ws.length) :
    selectedSum (ws++os) (x++y) = selectedSum ws x + selectedSum os y := by
  induction ws generalizing x with
  | nil => obtain rfl : x=[] := List.length_eq_zero_iff.mp hx; simp [selectedSum]
  | cons w ws ih =>
    cases x with
    | nil => simp at hx
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at hx
      simp [selectedSum,ih bs hx,Nat.add_assoc]

theorem merge_key (ws os : List ℕ) (x : MaskPair) (hx : x.1.length=ws.length) :
    pivotKey (ws++os) (merge x)=fullKey ws os x := by
  simp [merge,pivotKey,fullKey,fullValue,selected_append ws os x.1 x.2 hx]

theorem merge_distinct {x y : MaskPair} {n : ℕ} (hx : x.1.length=n) (hy : y.1.length=n)
    (hne : x≠y) : merge x≠merge y := by
  intro eq
  apply hne
  apply Prod.ext
  · simpa only [merge,List.take_left' hx,List.take_left' hy] using congrArg (List.take n) eq
  · simpa only [merge,List.drop_left' hx,List.drop_left' hy] using congrArg (List.drop n) eq

namespace Parameters
variable {ws os : List ℕ} (C : Parameters ws os)

noncomputable def flatPlan : DensePlan Mask :=
  primePlan C.P C.R C.primeP C.primeR C.labels C.cap C.addressSize C.upper
    (fun z => (C.earlyPair z).map fun ab => (merge ab.1,merge ab.2))
    (fun z v a => (C.decode z v a).map merge)

private theorem flat_coverage (x : Mask) (hx : x.length=(ws++os).length) :
    C.flatPlan.tableLaw.mass (fun z => ¬(C.flatPlan.early z≠none ∨ ∃ a,
      C.flatPlan.decode z (C.flatPlan.label z (pivotKey (ws++os) x)) a=some x)) ≤ (1:ℝ)/100 := by
  let a := x.take ws.length
  let b := x.drop ws.length
  have al : a.length=ws.length := by simp [a,hx]
  have bl : b.length=os.length := by simp [b,hx]
  have eq : merge (a,b)=x := List.take_append_drop .. 
  have key : fullKey ws os (a,b)=pivotKey (ws++os) x := eq ▸ (merge_key ws os (a,b) al).symm
  rw [DenseAlgorithmRejection.mass_complement]
  have h := C.coverage (a,b) al bl
  suffices (99:ℝ)/100 ≤ C.flatPlan.tableLaw.mass (fun z => C.flatPlan.early z≠none ∨ ∃ a,
      C.flatPlan.decode z (C.flatPlan.label z (pivotKey (ws++os) x)) a=some x) by linarith
  apply h.trans
  apply DenseAlgorithmSampling.mass_mono
  intro z good
  rcases good with he | ⟨rank,hit⟩
  · exact Or.inl (by simpa [flatPlan,plan,primePlan] using he)
  · refine Or.inr ⟨rank,?_⟩
    change ((C.decode z (C.plan.label z (pivotKey (ws++os) x)) rank).map merge)=some x
    rw [← key,show C.decode z _ rank=some (a,b) from hit, Option.map_some,eq]

private theorem flat_early (z : C.flatPlan.Table) {ab : Mask × Mask} (h : C.flatPlan.early z=some ab) :
    ab.1.length=(ws++os).length ∧ ab.2.length=(ws++os).length ∧ ab.1 ≠ ab.2 ∧
    pivotKey (ws++os) ab.1=pivotKey (ws++os) ab.2 := by
  obtain ⟨xy,hit,eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨al,ar,bl,br,neq,key⟩ := C.early_sound z hit
  subst ab
  refine ⟨by simp [merge,al,ar],by simp [merge,bl,br],merge_distinct al bl neq,?_⟩
  exact (merge_key ws os xy.1 al).trans (key.trans (merge_key ws os xy.2 bl).symm)

private theorem flat_length (z : C.flatPlan.Table) (v : C.flatPlan.Target) (a : C.flatPlan.Address)
    {x : Mask} (h : C.flatPlan.decode z v a=some x) : x.length=(ws++os).length := by
  obtain ⟨pair,hit,eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hl,hr⟩ := C.decode_sound z v a hit
  subst x
  simp [merge,hl,hr]

end Parameters

def inputs (weights : List ℕ) := (masks weights.length).toFinset

theorem mem_inputs {weights : List ℕ} {x : Mask} : x ∈ inputs weights ↔ x.length=weights.length :=
  List.mem_toFinset.trans (mem_masks_iff ..)

theorem input_count (weights : List ℕ) : (inputs weights).card=2^weights.length :=
  (List.toFinset_card_of_nodup (masks_nodup weights.length)).trans (masks_length _)

/-- The sample trial on one unpartitioned input. The only remaining bounds
are arithmetic inequalities on explicit counts and the integer instance's
deficit. Every dictionary, success event and hash is fixed by the data. -/
theorem dense_integer (weights : List ℕ) (h₀ Δ k : ℕ)
    (C : (i : Fin (h₀+1)) → Parameters (weights.take i.val) (weights.drop i.val))
    (hΔ : 0<Δ) (deficit : Δ ≤ (inputs weights).card - ((inputs weights).image (pivotKey weights)).card)
    (H c d : ℝ) (hc : 0<c) (hd : 0≤d)
    (addresses : ∀ i, ((C i).addressSize:ℝ)*((2^i.val:ℕ):ℝ) ≤ H*2^weights.length)
    (targets : ∀ i, ((C i).cap:ℝ) ≤ c*((2^i.val:ℕ):ℝ))
    (primes : ∀ i, ((weights.sum.size:ℝ)/(C i).P.card)*((weights.sum.size:ℝ)/(C i).R.card)
      ≤ d/((2^i.val:ℕ):ℝ))
    (cap₁ : 100*c*(H*2^weights.length)^2*(2*((weights.length:ℝ)+1))^2
      ≤ (k:ℝ)^2*((2^h₀:ℕ):ℝ)*Δ)
    (cap₂ : 100*c*(H*2^weights.length)^2*(2*((weights.length:ℝ)+1))^2
      ≤ (k:ℝ)^2*(Δ:ℝ)^2) :
    let B := fun i => (C i).flatPlan
    (1/(25*c*(1+d)))/((h₀:ℝ)+1) ≤
      (mixedTrial (fun i => (B i).History k) (uniformLaw (Fin (h₀+1)))
        (fun i => (B i).trialLaw k)).mass (fun h => (B h.1).validIn (inputs weights) k (pivotKey weights) h.2) := by
  dsimp only
  have ic := input_count weights
  have he {v : ℤ} (hv : v∈(inputs weights).image (pivotKey weights)) : 0≤v ∧ v≤weights.sum := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (selectedSum_le weights x)⟩
  apply integer_dense_birthday (inputs weights) (pivotKey weights) weights.length h₀ Δ k
    (fun i => (C i).flatPlan) ic.le hΔ deficit H c d hc hd
  · intro i
    change (Fintype.card (Fin (C i).addressSize):ℝ)*_ ≤ _
    simpa only [Fintype.card_fin,ic,Nat.cast_pow,Nat.cast_ofNat] using addresses i
  · intro i
    change (Fintype.card (Fin (C i).cap):ℝ) ≤ _
    simpa only [Fintype.card_fin] using targets i
  · intro i x hx
    simpa only [List.take_append_drop] using (C i).flat_coverage x (by simpa only [List.take_append_drop] using mem_inputs.mp hx)
  · intro i z ab hab
    have h := (C i).flat_early z hab
    simpa only [List.take_append_drop,mem_inputs] using h
  · intro i z v a x hit
    apply mem_inputs.mpr
    simpa only [List.take_append_drop] using (C i).flat_length z v a hit
  · intro i v hv w hw ne
    have hv' := he hv
    have hw' := he hw
    have bound : (w-v).natAbs < 2^weights.sum.size :=
      Nat.lt_of_le_of_lt (by omega) (Nat.lt_size_self _)
    exact (product_hash (s:=(C i).labels) (C i).primeP (C i).primeR (C i).upper ne bound).trans (primes i)
  · simpa only [ic,Nat.cast_pow,Nat.cast_ofNat] using cap₁
  · simpa only [ic,Nat.cast_pow,Nat.cast_ofNat] using cap₂

end PESS.ResidueFamily
