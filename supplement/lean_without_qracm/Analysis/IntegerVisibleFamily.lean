import Analysis.IntegerHeadlineCore
import Analysis.IntegerHeadlineBudget

/-! The large-distance branch visits one visible plan in a fixed order. Each
candidate contains the actual nonnegative weights and its original-index decoder.
The successful tag appears only in the proof of the density guarantee. -/
namespace PESS.IntegerVisibleFamily

open IntegerHeadlineStructure IntegerHeadlineCore IntegerHeadlineBudget
open IntegerStructure IntegerPermutation IntegerKey CoreFamilyUniform CarryCore
open scoped BigOperators

def visit {n : ℕ} : (p : Plan (two n)) → List (Tag p)
  | .full => [()]
  | .split i b =>
    (.internal :: (List.finRange n).map CoreFamilyConstruction.Tag.carry).filter fun t =>
      decide (CoreFamilyConstruction.tagValid (two n) i b t)

theorem visit_mem {n : ℕ} (p : Plan (two n)) (t : Tag p) :
    t ∈ visit p ↔ t ∈ tags p := by
  cases p with
  | full => simp [visit,tags]
  | split i b =>
    cases t <;> simp [visit,tags,CoreFamilyConstruction.tags,CoreFamilyConstruction.tagValid]

theorem visit_length {n : ℕ} (p : Plan (two n)) : (visit p).length ≤ n+1 := by
  cases p with
  | full => simp [visit]
  | split i b =>
    apply (List.length_filter_le ..).trans
    simp

structure Candidate (n : ℕ) where
  m : ℕ
  weight : Fin m → ℕ
  decode : Finset (Fin m) → Finset (Fin n)

private abbrev coeff {n : ℕ} (a : Fin n → ℕ) (p : Plan (two n)) (t : Tag p)
    (valid : t∈tags p) := signedCore (weights (sorted a) n) p t valid

private def enc {n : ℕ} (a : Fin n → ℕ) (p : Plan (two n)) (t : Tag p)
    (valid : t∈tags p) :=
  let c := coeff a p t valid
  c.encode.trans (flipEquiv c.weight)

def candidate {n : ℕ} (a : Fin n → ℕ) (p : Plan (two n)) (t : Tag p)
    (valid : t∈tags p) : Candidate n :=
  let c := coeff a p t valid
  ⟨c.dimension, fun i => (c.weight i).natAbs, fun s => originalSubset a p t valid ((enc a p t valid).symm s)⟩

private theorem key_shift {n : ℕ} (a : Fin n → ℕ) (p : Plan (two n)) (t : Tag p)
    (ht : t∈tags p) (x : Input p t) :
    let c := coeff a p t ht
    (value (candidate a p t ht).weight (enc a p t ht x):ℤ) =
      key (two n) (weights (sorted a) n) p t x + ∑ i, if c.weight i<0 then -(c.weight i) else 0 := by
  let c := coeff a p t ht
  change (value (fun i => (c.weight i).natAbs) (flip c.weight (c.encode x)):ℤ)=_
  rw [flip_shift,c.preserves]

theorem candidate_lifts {n : ℕ} (a : Fin n → ℕ) (p : Plan (two n)) (t : Tag p)
    (ht : t∈tags p) :
    let c := candidate a p t ht
    ∀ s t, s≠t → value c.weight s=value c.weight t →
      c.decode s≠c.decode t ∧ value a (c.decode s)=value a (c.decode t) := by
  let e : Input p t ≃ Finset (Fin (candidate a p t ht).m) := enc a p t ht
  dsimp only
  intro s u hne he
  apply originalSubset_lifts a p t ht (e.symm s) (e.symm u) (fun hh => hne (e.symm.injective hh))
  have hs := key_shift a p t ht (e.symm s)
  have hu := key_shift a p t ht (e.symm u)
  change (value _ (e (e.symm s)):ℤ)=_ at hs
  change (value _ (e (e.symm u)):ℤ)=_ at hu
  rw [e.apply_symm_apply,he] at hs
  rw [e.apply_symm_apply] at hu
  exact add_right_cancel (hs.symm.trans hu)

theorem candidate_population {n : ℕ} (a : Fin n → ℕ) (p : Plan (two n)) (t : Tag p)
    (ht : t∈tags p) : Fintype.card (Input p t)=2^(candidate a p t ht).m := by
  simpa [candidate] using Fintype.card_congr (enc a p t ht)

theorem candidate_excess {n : ℕ} (a : Fin n → ℕ) (p : Plan (two n)) (t : Tag p)
    (ht : t∈tags p) :
    totalExcess (key (two n) (weights (sorted a) n) p t) =
      totalExcess (value (candidate a p t ht).weight) := by
  let c := candidate a p t ht
  let e : Input p t ≃ Finset (Fin c.m) := enc a p t ht
  let shift : ℤ := ∑ i, if (coeff a p t ht).weight i<0 then -((coeff a p t ht).weight i) else 0
  have image := excess_image_of_commuting (f:=key (two n) (weights (sorted a) n) p t)
    (g:=fun y => (value c.weight y:ℤ)) (φ:=e) (τ:=fun v : ℤ => v+shift) Finset.univ
    e.injective (fun _ _ heq => add_right_cancel heq) (key_shift a p t ht)
  rw [Finset.image_univ_of_surjective e.surjective] at image
  have castImage := excess_image_of_commuting (f:=value c.weight)
    (g:=fun y => (value c.weight y:ℤ)) (φ:=id) (τ:=fun v : ℕ => (v:ℤ)) Finset.univ
    Function.injective_id (fun _ _ eq => Int.ofNat_inj.mp eq) (fun _ => rfl)
  rw [Finset.image_id] at castImage
  exact image.symm.trans castImage

/-- Every valid tag in the plan is scheduled, including unhelpful ones. -/
def family {n : ℕ} (a : Fin n → ℕ) : List (Candidate n) :=
  let p := visiblePlan a
  (visit p).attach.map fun t => candidate a p t.val ((visit_mem p t.val).mp t.property)

theorem family_length {n : ℕ} (a : Fin n → ℕ) : (family a).length ≤ n+1 := by
  simpa [family] using visit_length (visiblePlan a)

theorem family_spec {n : ℕ} (a : Fin n → ℕ) (c : Candidate n) (hc : c∈family a) :
    c.m ≤ n+1 ∧ ∀ s t, s≠t → value c.weight s=value c.weight t →
      c.decode s≠c.decode t ∧ value a (c.decode s)=value a (c.decode t) := by
  obtain ⟨tag,_,rfl⟩ := List.mem_map.mp hc
  have ht := (visit_mem (visiblePlan a) tag.val).mp tag.property
  exact ⟨(coeff a _ tag.val ht).dimension_le,candidate_lifts a _ tag.val ht⟩

theorem family_dense {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n)
    (large : ((2^budgetBits n:ℕ):ℤ)^2*2^n < distance (weights (sorted a) n)^2) :
    ∃ c∈family a, let F := totalExcess (value c.weight)
      (2^c.m)^2 ≤ 64^2*(2*n+1)^2*2^n*F ∧
      (2^c.m)^2*(2^budgetBits n)^2 ≤ 64^2*(2*n+1)^4*2^n*F^2 := by
  obtain ⟨p,hp,_,_,_,_,t,ht,_,h₁,h₂⟩ := large_canonical a promise (2^budgetBits n) large
  subst p
  let p := visiblePlan a
  let tag : {u // u∈visit p} := ⟨t,(visit_mem p t).mpr ht⟩
  have he := candidate_excess a p t ht
  have hm := candidate_population a p t ht
  refine ⟨candidate a p t ht,List.mem_map.mpr ⟨tag,List.mem_attach _ _,rfl⟩,?_⟩
  change (Fintype.card (Input p t):ℤ)^2 ≤ _ at h₁
  change (Fintype.card (Input p t):ℤ)^2*((2^budgetBits n:ℕ):ℤ)^2 ≤ _ at h₂
  rw [he,hm] at h₁ h₂
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

end PESS.IntegerVisibleFamily
