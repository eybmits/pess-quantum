module

public import PESS.DenseAlgorithmSampling
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! An ordinary-memory birthday bound for a fixed residue bin. A tape consists
of independent uniform address draws with replacement. Two independent tapes
test disjoint halves of the designated witnesses of every good key. -/
namespace PESS.PaperBirthday

set_option linter.unusedSectionVars false

open scoped BigOperators
open DenseBin DenseAlgorithmSampling

noncomputable section

variable {A V W : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

/-- Probability of a finite event under the uniform distribution. -/
def freq {Ω : Type*} [Fintype Ω] (s : Finset Ω) : ℝ := s.card / (Fintype.card Ω : ℝ)

theorem freq_nonneg {Ω : Type*} [Fintype Ω] (s : Finset Ω) : 0 ≤ freq s := by
  unfold freq; positivity

theorem freq_le_one (s : Finset A) : freq s ≤ 1 := by
  apply (div_le_one (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card A)).2
  exact_mod_cast s.card_le_univ

theorem freq_union_add (s t : Finset A) :
    freq (s ∪ t) + freq (s ∩ t) = freq s + freq t := by
  have h : ((s ∪ t).card : ℝ) + (s ∩ t).card = s.card + t.card := by
    exact_mod_cast Finset.card_union_add_card_inter s t
  simpa [freq, ← add_div] using congrArg (fun x : ℝ => x / Fintype.card A) h

theorem freq_prod {B : Type*} [Fintype B] (s : Finset A) (t : Finset B) :
    freq (s ×ˢ t) = freq s * freq t := by
  simp only [freq, Finset.card_product, Fintype.card_prod, Nat.cast_mul]
  ring

theorem freq_mass (s : Finset A) :
    (PrimeHash.uniformLaw A).mass (· ∈ s) = freq s := by
  classical
  simp only [Law.mass, Law.restricted, Law.expect, PrimeHash.uniformLaw, ← Finset.mul_sum,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, freq]
  ring

def seen (k : ℕ) (s : Finset A) : Finset (Fin k → A) :=
  (Fintype.piFinset (fun _ : Fin k => sᶜ))ᶜ

theorem mem_seen (k : ℕ) (s : Finset A) (x : Fin k → A) :
    x ∈ seen k s ↔ ∃ i, x i ∈ s := by
  simp [seen, Fintype.mem_piFinset]

theorem seen_union (k : ℕ) (s t : Finset A) :
    seen k (s ∪ t) = seen k s ∪ seen k t := by
  ext x
  simp only [mem_seen, Finset.mem_union, mem_seen]
  exact exists_or

theorem seen_freq (k : ℕ) (s : Finset A) : freq (seen k s) = 1 - (1 - freq s)^k := by
  have hd : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hs := s.card_le_univ
  have hc := (Fintype.piFinset fun _ : Fin k => sᶜ).card_le_univ
  unfold seen freq
  rw [Finset.card_compl, Nat.cast_sub hc, Fintype.card_piFinset_const,
    Fintype.card_pi_const, Finset.card_compl]
  simp only [Nat.cast_pow, Nat.cast_sub hs]
  rw [sub_div, div_self (pow_ne_zero k hd.ne'), ← div_pow, sub_div, div_self hd.ne']

/-- Occupancies of distinct key groups on one tape have nonpositive covariance. -/
theorem seen_pair (k : ℕ) (s t : Finset A) (hst : Disjoint s t) :
    freq (seen k s ∩ seen k t) ≤ freq (seen k s) * freq (seen k t) := by
  have hu : freq (s ∪ t) = freq s + freq t := by
    simp only [freq, Finset.card_union_of_disjoint hst, Nat.cast_add, add_div]
  have hi := freq_union_add (seen k s) (seen k t)
  rw [← seen_union, seen_freq, seen_freq, seen_freq, hu] at hi
  rw [seen_freq, seen_freq]
  have hz : 0 ≤ 1 - (freq s + freq t) := by linarith [freq_le_one (s ∪ t)]
  have hsmall : 1 - (freq s + freq t) ≤ (1 - freq s) * (1 - freq t) := by
    nlinarith [mul_nonneg (freq_nonneg s) (freq_nonneg t)]
  have hpow := pow_le_pow_left₀ hz hsmall k
  rw [mul_pow] at hpow
  nlinarith only [hi, hpow]

private def hitKeys {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {J : ℕ}
    (c : Fin J → Finset Ω) (w : Ω) := Finset.univ.filter (fun i => w ∈ c i)

/-- A family of equal-probability, pairwise negatively correlated finite
events has union probability at least μ/(1+μ), where μ is their total mass. -/
theorem union_lower {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {J : ℕ} (c : Fin J → Finset Ω) (v : ℝ) (hm : 0 < (J : ℝ)*v)
    (single : ∀ i, freq (c i) = v)
    (pair : ∀ i j, i ≠ j → freq (c i ∩ c j) ≤ v^2) :
    (J*v)/(1+J*v) ≤ (PrimeHash.uniformLaw Ω).mass (fun w => ∃ i, w ∈ c i) := by
  classical
  let p := PrimeHash.uniformLaw Ω
  let X := fun w => hits Finset.univ (hitKeys c w)
  let E := fun w => ∃ i, w ∈ c i
  have hmean : p.expect X = J*v := by
    unfold X
    rw [expect_hits]
    simp only [hitKeys, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [p, freq_mass, single]
  have hsecond : p.expect (fun w => X w ^ 2) ≤ J*v + (J*v)^2 := by
    unfold X
    rw [expect_hits_square]
    simp only [hitKeys, Finset.mem_filter, Finset.mem_univ, true_and]
    calc
      _ ≤ ∑ i : Fin J, ∑ j : Fin J, ((if i = j then v else 0) + v^2) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        change (PrimeHash.uniformLaw Ω).mass (fun w => w ∈ c i ∧ w ∈ c j) ≤ _
        simp_rw [← Finset.mem_inter]
        rw [freq_mass]
        by_cases hij : i=j
        · subst j
          simp only [Finset.inter_self, single, ↓reduceIte]
          nlinarith [sq_nonneg v]
        · simpa [hij] using pair i j hij
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  have hrest : p.restricted X E = p.expect X := by
    unfold Law.restricted
    congr 1
    funext w
    by_cases h : E w
    · simp [h]
    · have hn : ∀ i, w ∉ c i := not_exists.mp h
      simp [h, X, hits, hitKeys, hn]
  have hc := p.restricted_sq_le X E
  rw [hrest, hmean] at hc
  have hfin := hc.trans (mul_le_mul_of_nonneg_right hsecond (p.mass_nonneg E))
  apply (div_le_iff₀ (by linarith : 0 < 1+(J:ℝ)*v)).2
  change (J:ℝ)*v ≤ p.mass E * _
  apply le_of_mul_le_mul_right (a := (J:ℝ)*v) _ hm
  nlinarith only [hfin]

/-- Exact success parameter for one of the two independent batches. -/
def batchHit (L a k : ℕ) : ℝ := 1 - (1 - (a : ℝ)/L)^k

/-- A pair of uniform tapes suffices to hit distinct designated witnesses of
the same value. Different values have disjoint designated sets on each side.
No independence between the occupancy events for different values is assumed. -/
theorem two_tape_birthday {J : ℕ} (k a : ℕ) (left right : Fin J → Finset A)
    (hl : ∀ i, (left i).card = a) (hr : ∀ i, (right i).card = a)
    (hdl : ∀ i j, i ≠ j → Disjoint (left i) (left j))
    (hdr : ∀ i j, i ≠ j → Disjoint (right i) (right j))
    (hm : 0 < (J : ℝ) * batchHit (Fintype.card A) a k ^ 2) :
    let μ := (J : ℝ) * batchHit (Fintype.card A) a k ^ 2
    μ / (1 + μ) ≤ (PrimeHash.uniformLaw ((Fin k → A) × (Fin k → A))).mass
      (fun w => ∃ i x y, w.1 x ∈ left i ∧ w.2 y ∈ right i) := by
  classical
  let c := fun i => seen k (left i) ×ˢ seen k (right i)
  let t := batchHit (Fintype.card A) a k
  have l (i) : freq (seen k (left i)) = t := by rw [seen_freq]; simp [freq, hl, t, batchHit]
  have r (i) : freq (seen k (right i)) = t := by rw [seen_freq]; simp [freq, hr, t, batchHit]
  have h1 (i) : freq (c i) = t^2 := by dsimp [c]; rw [freq_prod, l, r, pow_two]
  have h2 (i j) (h : i ≠ j) : freq (c i ∩ c j) ≤ (t^2)^2 := by
    have he : c i ∩ c j = (seen k (left i) ∩ seen k (left j)) ×ˢ
        (seen k (right i) ∩ seen k (right j)) := by
      ext w
      simp only [c, Finset.mem_inter, Finset.mem_product]
      tauto
    rw [he, freq_prod, pow_two (t^2)]
    apply mul_le_mul _ _ (freq_nonneg _) (sq_nonneg t)
    · simpa only [l, pow_two] using seen_pair k _ _ (hdl i j h)
    · simpa only [r, pow_two] using seen_pair k _ _ (hdr i j h)
  apply (union_lower c (t^2) hm h1 h2).trans
  apply mass_mono
  rintro w ⟨i, hi⟩
  obtain ⟨hl',hr'⟩ := Finset.mem_product.mp hi
  obtain ⟨x,hx⟩ := (mem_seen k _ _).mp hl'
  obtain ⟨y,hy⟩ := (mem_seen k _ _).mp hr'
  exact ⟨i,x,y,hx,hy⟩

theorem occupancy_lower (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) (k : ℕ) :
    (k:ℝ)*z / (1+(k:ℝ)*z) ≤ 1-(1-z)^k := by
  have h0 : 0 ≤ 1-z := by linarith
  have h1 : 0 ≤ (1-z)*(1+z) := mul_nonneg h0 (by linarith)
  have h2 : (1-z)*(1+z) ≤ 1 := by nlinarith [sq_nonneg z]
  have h3 : (1-z)^k * (1+k*z) ≤ 1 := calc
    _ ≤ (1-z)^k * (1+z)^k := mul_le_mul_of_nonneg_left
      (one_add_mul_le_pow (by linarith : -2 ≤ z) k) (pow_nonneg h0 k)
    _ = ((1-z)*(1+z))^k := (mul_pow _ _ _).symm
    _ ≤ 1 := by simpa using pow_le_pow_left₀ h1 h2 k
  apply (div_le_iff₀ (by positivity : 0 < 1+(k:ℝ)*z)).2
  nlinarith only [h3]

/-- If k·a√J ≥ L then the two-batch collision probability is at least 1/5. -/
theorem birthday_witnesses {J : ℕ} (hJ : 0 < J) (k a : ℕ) (left right : Fin J → Finset A)
    (hl : ∀ i, (left i).card = a) (hr : ∀ i, (right i).card = a)
    (hdl : ∀ i j, i ≠ j → Disjoint (left i) (left j))
    (hdr : ∀ i j, i ≠ j → Disjoint (right i) (right j))
    (budget : (Fintype.card A)^2 ≤ J*(k*a)^2)
    (decode : A → Option W) (key : W → V)
    (good : ∀ i x, x ∈ left i → ∀ y, y ∈ right i → ∃ X Y,
      decode x = some X ∧ decode y = some Y ∧ X ≠ Y ∧ key X = key Y) :
    (1:ℝ)/5 ≤ (PrimeHash.uniformLaw ((Fin k → A) × (Fin k → A))).mass
      (fun w => ∃ i j X Y, decode (w.1 i) = some X ∧ decode (w.2 j) = some Y ∧
        X ≠ Y ∧ key X = key Y) := by
  classical
  let L : ℝ := Fintype.card A
  let z : ℝ := (a : ℝ) / L
  let v : ℝ := k*z
  let u := batchHit (Fintype.card A) a k
  have hL : 0 < L := by dsimp [L]; exact_mod_cast Fintype.card_pos
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := by
    have hh := (left ⟨0,hJ⟩).card_le_univ
    rw [hl] at hh
    exact (div_le_one hL).2 (by dsimp [L]; exact_mod_cast hh)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hu : v / (1+v) ≤ u := occupancy_lower z hz hz1 k
  have hup : 0 ≤ u := (div_nonneg hv (by positivity)).trans hu
  have hJr : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hbudget : 1 ≤ J*v^2 := by
    have hh : L^2 ≤ J*((k:ℝ)*a)^2 := by dsimp [L]; exact_mod_cast budget
    dsimp [v,z]
    rw [← mul_div_assoc, div_pow, ← mul_div_assoc]
    exact (le_div_iff₀ (sq_pos_of_pos hL)).2 (by simpa using hh)
  have hquarter : (1:ℝ)/4 ≤ J*u^2 := by
    have hu' := (div_le_iff₀ (by linarith : 0 < 1+v)).mp hu
    by_cases hv1 : v ≤ 1
    · have h2 : v ≤ 2*u := hu'.trans (by nlinarith [mul_nonneg hup (sub_nonneg.mpr hv1)])
      have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv h2 2) (by positivity : 0 ≤ (J:ℝ))
      nlinarith only [sq, hbudget]
    · have hhalf : (1:ℝ)/2 ≤ u := by
        apply le_trans _ hu
        apply (le_div_iff₀ (by linarith : 0 < 1+v)).2
        linarith
      have sq := mul_le_mul hJr (pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)/2) hhalf 2)
        (by norm_num) (by positivity)
      nlinarith only [sq]
  have hpos : 0 < (J:ℝ)*u^2 := by linarith
  have prob := two_tape_birthday k a left right hl hr hdl hdr hpos
  have lower : (1:ℝ)/5 ≤ ((J:ℝ)*u^2) / (1+(J:ℝ)*u^2) := by
    apply (le_div_iff₀ (by linarith)).2
    linarith
  apply (lower.trans prob).trans
  apply mass_mono
  rintro w ⟨i,x,y,hx,hy⟩
  obtain ⟨X,Y,hX,hY,hne,he⟩ := good i _ hx _ hy
  exact ⟨x,y,X,Y,hX,hY,hne,he⟩

/-- A bin with J disjoint groups of u covered inputs suffices. One address
per covered input is designated. Splitting each group into two disjoint
parts of size ⌊u/2⌋ ensures a repeated address is never a witness. -/
theorem covered_bin_birthday {J u k : ℕ} (hJ : 0 < J)
    (group : Fin J → Finset A) (size : ∀ i, u ≤ (group i).card)
    (separate : ∀ i j, i ≠ j → Disjoint (group i) (group j))
    (budget : (Fintype.card A)^2 ≤ J*(k*(u/2))^2)
    (decode : A → Option W) (key : W → V)
    (groupSound : ∀ i x, x ∈ group i → ∀ y, y ∈ group i → x ≠ y →
      ∃ X Y, decode x = some X ∧ decode y = some Y ∧ X ≠ Y ∧ key X = key Y) :
    (1:ℝ)/5 ≤ (PrimeHash.uniformLaw ((Fin k → A) × (Fin k → A))).mass
      (fun w => ∃ i j X Y, decode (w.1 i) = some X ∧ decode (w.2 j) = some Y ∧
        X ≠ Y ∧ key X = key Y) := by
  classical
  have ls (i : Fin J) := Finset.exists_subset_card_eq
    (s := group i) (n := u/2) (by have := size i; omega)
  choose left hl hlc using ls
  have rs (i : Fin J) := Finset.exists_subset_card_eq
    (s := group i \ left i) (n := u/2) (by
      rw [Finset.card_sdiff_of_subset (hl i), hlc]
      have := size i; omega)
  choose right hr hrc using rs
  have hrsub (i : Fin J) : right i ⊆ group i := fun _ hx => (Finset.mem_sdiff.mp (hr i hx)).1
  apply birthday_witnesses hJ k (u/2) left right hlc hrc
    (fun i j hij => (separate i j hij).mono (hl i) (hl j))
    (fun i j hij => (separate i j hij).mono (hrsub i) (hrsub j))
    budget decode key
  intro i x hx y hy
  apply groupSound i x (hl i hx) y (hrsub i hy)
  intro h
  exact (Finset.mem_sdiff.mp (hr i hy)).2 (h ▸ hx)

end
end PESS.PaperBirthday
