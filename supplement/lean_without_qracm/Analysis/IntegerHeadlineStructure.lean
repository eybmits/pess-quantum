import Analysis.IntegerPermutation
import PESS.CoreFamilyUniform
import Mathlib.Tactic.Ring

/-! Structural part of the ordinary-RAM integer headline: on the actual
sorted binary instance, transfer a dense core to two subsets of the original
indices, and bound both dense sampling ratios without divisions or rounding. -/
namespace PESS.IntegerHeadlineStructure
open scoped BigOperators
open IntegerPermutation IntegerStructure IntegerKey CarryCore CoreFamilyUniform
open StabilityProfile KernelStructure CorePartition

abbrev two (n : ℕ) : Fin n → ℕ := fun _ => 2

private def digits {n : ℕ} (s : Finset (Fin n)) : DigitBox (two n) :=
  ⟨fun i => if i ∈ s then 1 else 0, fun i => by by_cases h : i ∈ s <;> simp [two,h]⟩

private def positions {n : ℕ} (x : DigitBox (two n)) :=
  Finset.univ.filter fun i => x.val i = 1

private theorem positions_digits {n : ℕ} (s : Finset (Fin n)) : positions (digits s)=s := by
  ext i
  by_cases h : i ∈ s <;> simp [digits,positions,h]

private theorem digits_positions {n : ℕ} (x : DigitBox (two n)) : digits (positions x)=x := by
  apply Subtype.ext
  funext i
  have hi : x.val i < 2 := x.property i
  by_cases h : x.val i=1
  · simp [digits,positions,h]
  · have hz : x.val i=0 := by omega
    simp [digits,positions,hz]

private theorem digit_value {n : ℕ} (a : Fin n → ℕ) (s : Finset (Fin n)) :
    weightedSum (fun i => (a i:ℤ)) (digits s).val = (value a s : ℤ) := by
  simp [weightedSum,digits,value,mul_ite]

private theorem integer_excess {n : ℕ} (a : Fin n → ℕ) :
    totalExcess (fun x : DigitBox (two n) => weightedSum (fun i => (a i:ℤ)) x.val) =
      deficit a := by
  classical
  have h := excess_image_of_commuting
    (f:=value a) (g:=fun x : DigitBox (two n) => weightedSum (fun i => (a i:ℤ)) x.val)
    (φ:=digits) (τ:=fun v : ℕ => (v:ℤ)) Finset.univ
    (Function.LeftInverse.injective positions_digits)
    (by intro x y h; exact Int.ofNat_inj.mp h) (digit_value a)
  rw [Finset.image_univ_of_surjective (fun x => ⟨positions x,digits_positions x⟩)] at h
  simpa only [totalExcess,excess,deficit,support,Finset.card_univ,Fintype.card_finset,
    Fintype.card_fin] using h

theorem binary_distance {n : ℕ} (a : Fin n → ℕ) : A (two n) a=distance a := by
  rw [A_formula]
  unfold distance
  apply Finset.sum_congr rfl
  intro i _
  have he : (Finset.univ.filter (fun j : Fin n => j < i)) = Finset.Iio i := by ext; simp
  simp [eta,place,two,he,offset,Fin.card_Iio]

private theorem dense_plan {n : ℕ} (a : Fin n → ℕ) (p : Plan (two n)) (hp : Good (two n) a p)
    (hA : 1 ≤ A (two n) a)
    (hF : A (two n) a ≤ (2*n+1:ℤ) * (deficit a:ℤ)) :
    ∃ tag ∈ tags p, A (two n) a ^ 2 ≤
      (2*n+1:ℤ)^2 * (2:ℤ)^n * (totalExcess (key (two n) a p tag):ℤ) := by
  let C : ℤ := 2*n+1
  have hc : 1≤C := by dsimp [C]; omega
  have hFN : (deficit a : ℤ) ≤ (2:ℤ)^n := by
    exact_mod_cast (show deficit a ≤ 2^n from Nat.sub_le _ _)
  cases p with
  | full =>
    refine ⟨(),Finset.mem_univ _,?_⟩
    change A (two n) a ^ 2 ≤ C^2 * 2^n * (totalExcess (fun x : DigitBox (two n) => weightedSum (fun i => (a i:ℤ)) x.val) :ℤ)
    rw [integer_excess]
    change A (two n) a ≤ C * (deficit a:ℤ) at hF
    have hN := mul_le_mul_of_nonneg_left hFN (show 0≤C by omega)
    have hp := mul_le_mul hF (hF.trans hN) (show 0≤A (two n) a by omega)
      (show 0≤C*(deficit a:ℤ) by positivity)
    nlinarith only [hp]
  | split i b =>
    obtain ⟨hlo,hhi,hK⟩ := hp
    have hlarge : A (two n) a < ((place (two n) i * b.t : ℕ):ℤ) := by omega
    obtain ⟨tag,ht,he⟩ := CoreFamilyConstruction.exists_dense_core (two n) a
      (fun _ => le_rfl) i b hlarge hK
    refine ⟨tag,ht,?_⟩
    let K := blockCount (two n) i b
    let L := place (two n) i * b.t
    let E := totalExcess (key (two n) a (.split i b) tag)
    have hcount : (K:ℤ)*(L:ℤ) ≤ (2:ℤ)^n := by
      exact_mod_cast (show K*L ≤ 2^n by
        simpa [K,L,two,boxPopulation] using block_count_bound (two n) i b)
    have hE : deficit a ≤ K*E := by
      rw [integer_excess] at he
      exact he.trans (Nat.mul_le_mul_right E (Nat.sub_le _ _))
    have hf : (deficit a:ℤ) ≤ (K:ℤ)*(E:ℤ) := by exact_mod_cast hE
    have hprod : (deficit a:ℤ)*(L:ℤ) ≤ (2:ℤ)^n * (E:ℤ) := by
      have h1 := mul_le_mul_of_nonneg_right hf (Int.natCast_nonneg L)
      have h2 := mul_le_mul_of_nonneg_right hcount (Int.natCast_nonneg E)
      nlinarith only [h1,h2]
    have h1 := mul_le_mul hF (le_of_lt hlarge) (show 0 ≤ A (two n) a by omega)
      (show 0 ≤ (2*(n:ℤ)+1)*(deficit a:ℤ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (2*(n:ℤ)+1) by positivity)
    have h3 := mul_le_mul_of_nonneg_right
      (show C ≤ C^2 by nlinarith only [hc,sq_nonneg (C-1)])
      (show 0≤(2:ℤ)^n * (E:ℤ) by positivity)
    change _ ≤ C^2*2^n*(E:ℤ)
    change A (two n) a * A (two n) a ≤ C * (deficit a:ℤ) * (L:ℤ) at h1
    change C * _ ≤ C * _ at h2
    nlinarith only [h1,h2,h3]


private theorem ratios {M F S N A C : ℤ} (hn : 0<N) (hm : 0≤M)
    (size : M≤64*A) (rank : A^2≤C^2*N*F) (large : S^2*N≤A^2) :
    M^2 ≤ 64^2*C^2*N*F ∧ M^2*S^2 ≤ 64^2*C^4*N*F^2 := by
  have hMM := pow_le_pow_left₀ hm size 2
  have hL := mul_le_mul_of_nonneg_left rank (by decide : (0:ℤ)≤64^2)
  constructor
  · nlinarith only [hMM,hL]
  · have hT := mul_le_mul large hMM (sq_nonneg M) (sq_nonneg A)
    have hS := pow_le_pow_left₀ (sq_nonneg A) rank 2
    have hV := mul_le_mul_of_nonneg_left hS (by decide : (0:ℤ)≤64^2)
    have result : N*(M^2*S^2) ≤ N*(64^2*C^4*N*F^2) := by
      nlinarith only [hT,hV]
    exact le_of_mul_le_mul_left result hn

/-- Convert an actual family key's collision to a collision of original
subset indices. The map includes the inverse of the sorting permutation. -/
def originalSubset {n : ℕ} (a : Fin n → ℕ) (p : Plan (two n)) (tag : Tag p)
    (ht : tag∈tags p) (x : Input p tag) : Finset (Fin n) :=
  back a (positions (lift (two n) (fun _ => le_rfl) p tag ht x))

theorem originalSubset_lifts {n : ℕ} (a : Fin n → ℕ) (p : Plan (two n)) :
    ∀ t (ht : t∈tags p) (x y : Input p t), x≠y →
      key (two n) (weights (sorted a) n) p t x=key (two n) (weights (sorted a) n) p t y →
      originalSubset a p t ht x≠originalSubset a p t ht y ∧
      value a (originalSubset a p t ht x)=value a (originalSubset a p t ht y) := by
  intro t ht x y ne eq
  obtain ⟨ne',eq'⟩ := collision_lifts _ _ (fun _ => le_rfl) p t ht x y ne eq
  have pinj : Function.Injective (@positions n) := Function.LeftInverse.injective digits_positions
  refine ⟨fun h => ne' (pinj (back_injective a h)),?_⟩
  unfold originalSubset
  rw [back_value,back_value]
  apply Int.ofNat_inj.mp
  simpa only [← digit_value,digits_positions] using eq'

private theorem sorted_excess {n : ℕ} (a : Fin n → ℕ) :
    deficit (weights (sorted a) n) = deficit a := by simp [deficit,support_invariant]

/-- The only plan used by the large-distance algorithm. The fallback gives
a total definition even on inputs outside the large-distance branch. -/
def visiblePlan {n : ℕ} (a : Fin n → ℕ) : Plan (two n) :=
  let b := weights (sorted a) n
  if ha : 1 ≤ A (two n) b then (construct (two n) b (fun _ => le_rfl) ha).val else .full

/-- The full large-distance structural branch on unordered positive PESS
inputs. The polynomial-size family is computed from its visible weights.
For its useful key with M inputs and excess F the last two inequalities
are the division-free squared bounds needed for M/(S sqrt F) and M/F. -/
theorem large_canonical {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n)
    (S : ℕ) (large : (S:ℤ)^2*2^n < distance (weights (sorted a) n)^2) :
    let b := weights (sorted a) n
    let N := (2:ℤ)^n
    let C := 2*(n:ℤ)+1
    ∃ p : Plan (two n), p = visiblePlan a ∧ Good (two n) b p ∧ (tags p).card≤n+1 ∧
      (∀ tag, (Fintype.card (Input p tag):ℤ)<64*distance b) ∧
      (∀ tag (ht : tag∈tags p) (x y : Input p tag), x≠y →
        key (two n) b p tag x=key (two n) b p tag y →
        originalSubset a p tag ht x≠originalSubset a p tag ht y ∧
        value a (originalSubset a p tag ht x)=value a (originalSubset a p tag ht y)) ∧
      ∃ tag∈tags p, let M : ℤ := Fintype.card (Input p tag)
                    let F : ℤ := totalExcess (key (two n) b p tag)
                    0<F ∧ M^2≤64^2*C^2*N*F ∧ M^2*(S:ℤ)^2≤64^2*C^4*N*F^2 := by
  let b := weights (sorted a) n
  let AA := distance b
  have ha0 : 0≤AA := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hh : 0≤ (S:ℤ)^2*2^n := by positivity
  have ha : 1≤AA := by
    by_contra! h
    have hz : AA=0 := by omega
    change (S:ℤ)^2*2^n < AA^2 at large
    rw [hz] at large
    linarith only [large,hh]
  have ha' : 1≤ A (two n) b := (binary_distance b).symm ▸ ha
  let p := (construct (two n) b (fun _ => le_rfl) ha').val
  have good : Good (two n) b p := (construct (two n) b (fun _ => le_rfl) ha').property
  have size := all_populations_small _ _ (fun _ => le_rfl) ha' p good
  have hF := original_structure a promise
  rw [← sorted_excess a] at hF
  change distance b≤_ at hF
  obtain ⟨tag,ht,hden⟩ := dense_plan b p good ha' ((binary_distance b).symm ▸ hF)
  have selected : p = visiblePlan a := by change p = (if h : 1 ≤ A (two n) b then _ else _); rw [dite_eq_left ha']
  refine ⟨p,selected,good,family_card_bound _ _,?_,?_,tag,ht,?_⟩
  · simpa only [binary_distance] using size
  · exact originalSubset_lifts a p
  · change (0:ℤ)<_ ∧ _ ∧ _
    have hf : 0 < (totalExcess (key (two n) b p tag):ℤ) := by
      by_contra! h
      have hz : (totalExcess (key (two n) b p tag):ℤ)=0 := le_antisymm h (by positivity)
      rw [hz,mul_zero] at hden
      nlinarith only [hden,ha']
    refine ⟨hf,?_⟩
    have hs := ratios (S:=(S:ℤ)) (N:=(2:ℤ)^n) (C:=2*n+1) (by positivity)
      (Int.natCast_nonneg _) (le_of_lt (size tag)) hden
      (show _≤A (two n) b^2 from binary_distance b ▸ large.le)
    exact hs


theorem large_from_original {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n)
    (S : ℕ) (large : (S:ℤ)^2*2^n < distance (weights (sorted a) n)^2) :
    let b := weights (sorted a) n
    let N := (2:ℤ)^n
    let C := 2*(n:ℤ)+1
    ∃ p : Plan (two n), Good (two n) b p ∧ (tags p).card≤n+1 ∧
      (∀ tag, (Fintype.card (Input p tag):ℤ)<64*distance b) ∧
      (∀ tag (ht : tag∈tags p) (x y : Input p tag), x≠y →
        key (two n) b p tag x=key (two n) b p tag y →
        originalSubset a p tag ht x≠originalSubset a p tag ht y ∧
        value a (originalSubset a p tag ht x)=value a (originalSubset a p tag ht y)) ∧
      ∃ tag∈tags p, let M : ℤ := Fintype.card (Input p tag)
                    let F : ℤ := totalExcess (key (two n) b p tag)
                    0<F ∧ M^2≤64^2*C^2*N*F ∧ M^2*(S:ℤ)^2≤64^2*C^4*N*F^2 := by
  obtain ⟨p,_,hp⟩ := large_canonical a promise S large
  exact ⟨p,hp⟩

/-- Complementary branch of precisely the same squared threshold. With 64 S² ≤ N,
the modular reduction is available and the derived domain satisfies
M² < 256 N S². Every successful collision on that key lifts to the original input. -/
theorem small_from_original {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n)
    (S : ℕ) (budget : 64*(S:ℤ)^2 ≤ 2^n)
    (small : distance (weights (sorted a) n)^2 ≤ (S:ℤ)^2*2^n) :
    ∃ l≤n, ∃ q : ℕ, 0<q ∧ q<2^l ∧
      ((2:ℤ)^l)^2<256*2^n*(S:ℤ)^2 ∧
      ∃ liftPair : Finset (Fin l) → Finset (Fin l) → Finset (Fin n) × Finset (Fin n),
        ∀ s t, s≠t →
          value (weights (sorted a) l) s%q=value (weights (sorted a) l) t%q →
          (liftPair s t).1≠(liftPair s t).2 ∧
          value a (liftPair s t).1=value a (liftPair s t).2 := by
  let N : ℤ := 2^n
  let AA := distance (weights (sorted a) n)
  have nn : 0≤N := by dsimp [N]; positivity
  change AA^2≤(S:ℤ)^2*N at small
  change 64*(S:ℤ)^2≤N at budget
  have hs : 8*AA≤N := by
    by_contra! bad
    have sq := mul_self_lt_mul_self nn bad
    have bound := mul_le_mul_of_nonneg_right budget nn
    nlinarith only [sq,bound,small]
  obtain ⟨l,hl,q,g,_,mmax,hq,hql,_,lift⟩ := from_input a promise hs
  refine ⟨l,hl,q,hq,hql,?_,g,lift⟩
  change ((2:ℤ)^l)^2 < 256*N*(S:ℤ)^2
  change (2:ℤ)^l<16*AA at mmax
  have hh := mul_self_lt_mul_self (show 0≤(2:ℤ)^l by positivity) mmax
  nlinarith only [small,hh]

/-- For all n≥32 the dyadic word budget S=2^(⌊9n/32⌋) meets the small-branch
requirement 64 S² ≤ 2^n. Finite lower n can be covered by direct enumeration. -/
theorem headline_budget {n : ℕ} (hn : 32≤n) :
    64*((2:ℤ)^(9*n/32))^2 ≤ (2:ℤ)^n := by
  have h : 6 + (9*n/32)*2 ≤ n := by omega
  have := pow_le_pow_right₀ (show (1:ℤ)≤2 by decide) h
  simpa only [pow_add, pow_mul, show (2:ℤ)^6=64 by decide] using this

end PESS.IntegerHeadlineStructure
