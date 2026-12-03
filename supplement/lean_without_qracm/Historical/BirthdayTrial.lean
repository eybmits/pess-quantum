module

public import Historical.BirthdayBin
public import Historical.BirthdayScan
public import Historical.BirthdayTier

@[expose] public section

/-! A random dictionary and bin followed by independent ordinary address
samples. The distribution of the dictionary is arbitrary subject to its
displayed coverage and pair-hashing bounds. -/
namespace PESS.PaperBirthday

open scoped BigOperators
open DenseBin PrimeHash DenseAlgorithmSampling

noncomputable section

variable {Ω T A W : Type*} [Fintype Ω] [Fintype T] [Nonempty T]

/-- Append one independent uniform ticket after an arbitrary outer trial. -/
theorem joint_mass (p : Law Ω) (ev : Ω → T → Prop) :
    (HashMoments.withUniformLabel (T := T) p).mass (fun t => ev t.1 t.2) =
    p.expect (fun w => (uniformLaw T).mass (ev w)) := by
  classical
  simp only [Law.mass, Law.restricted, Law.expect, HashMoments.withUniformLabel,
    uniformLaw, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> ring

theorem conditional_hit (p : Law Ω) (good : Ω → Prop) (ev : Ω → T → Prop)
    (δ s : ℝ) (hs : 0 ≤ s) (outer : δ ≤ p.mass good)
    (inside : ∀ w, good w → s ≤ (uniformLaw T).mass (ev w)) :
    δ*s ≤ (HashMoments.withUniformLabel (T := T) p).mass (fun t => ev t.1 t.2) := by
  classical
  rw [joint_mass]
  calc
    _ ≤ p.mass good * s := mul_le_mul_of_nonneg_right outer hs
    _ = p.expect (fun w => s*(if good w then (1:ℝ) else 0)) := by
      rw [p.expect_mul_const, mul_comm]; rfl
    _ ≤ _ := by
      apply p.expect_mono
      intro w
      by_cases h : good w
      · simpa [h] using inside w h
      · simpa [h] using (uniformLaw T).mass_nonneg (ev w)

variable [Fintype A] [DecidableEq A] [Nonempty A] [DecidableEq W]

/-- The classical dense branch at one tried block size, conditioned only on
the indicated dictionary guarantees. An early dictionary answer counts
directly; otherwise a real ordinary-map scan returns two distinct inputs. -/
theorem dense_trial (p : Law Ω) {m u k : ℕ} (selected : Ω → Finset (Fin m))
    (lo hi pair : ℝ) (hmean : 0 < (m:ℝ)*lo) (hlo : 0 ≤ lo) (hpair : 0 ≤ pair)
    (hD : 0 < (m:ℝ)*hi + (m:ℝ)^2*pair)
    (single : ∀ i, lo ≤ p.mass (fun w => i ∈ selected w) ∧
      p.mass (fun w => i ∈ selected w) ≤ hi)
    (both : ∀ i j, i ≠ j → p.mass (fun w => i ∈ selected w ∧ j ∈ selected w) ≤ pair)
    (budget : (Fintype.card A : ℝ)^2 ≤ ((m:ℝ)*lo/2)*((k*(u/2) : ℕ) : ℝ)^2)
    (early : Ω → Option (W × W)) (decode : Ω → A → Option W) (key : W → Int)
    (earlySound : ∀ w z, early w = some z → z.1 ≠ z.2 ∧ key z.1 = key z.2)
    (group : Ω → Fin m → Finset A)
    (size : ∀ w, early w = none → ∀ i ∈ selected w, u ≤ (group w i).card)
    (separate : ∀ w, early w = none → ∀ i ∈ selected w, ∀ j ∈ selected w, i ≠ j →
      Disjoint (group w i) (group w j))
    (sound : ∀ w, early w = none → ∀ i ∈ selected w, ∀ x ∈ group w i, ∀ y ∈ group w i, x ≠ y →
      ∃ X Y, decode w x = some X ∧ decode w y = some Y ∧ X ≠ Y ∧ key X = key Y) :
    ((m:ℝ)*lo)^2/(20*((m:ℝ)*hi + (m:ℝ)^2*pair)) ≤
      (HashMoments.withUniformLabel (T := (Fin k → A) × (Fin k → A)) p).mass
        (fun trial => ∃ z, ((early trial.1).orElse
          (fun _ => findWitnessPair key (decodedTapes (decode trial.1) trial.2))) = some z ∧
          z.1 ≠ z.2 ∧ key z.1 = key z.2) := by
  classical
  let E := fun w => (m:ℝ)*lo/2 ≤ ((selected w).card : ℝ)
  let D := (m:ℝ)*hi + (m:ℝ)^2*pair
  have Hout := many_good_keys p selected lo hi pair hlo hpair hD single both
  have hrewrite : ((m:ℝ)*lo)^2/(20*D) = (((m:ℝ)*lo)^2/(4*D)) * ((1:ℝ)/5) := by rw [show (20:ℝ)*D = 5*(4*D) by ring, div_mul_eq_div_div_swap]; ring
  rw [show ((m:ℝ)*lo)^2/(20*((m:ℝ)*hi + (m:ℝ)^2*pair)) = _ from hrewrite]
  apply conditional_hit p E (fun w t => ∃ z, ((early w).orElse (fun _ =>
    findWitnessPair key (decodedTapes (decode w) t))) = some z ∧ z.1 ≠ z.2 ∧ key z.1 = key z.2)
    _ ((1:ℝ)/5) (by norm_num) Hout
  intro w hw
  cases h : early w with
  | some z =>
    have hsuccess := earlySound w z h
    have hevent : (fun t : (Fin k → A) × (Fin k → A) => ∃ z',
        ((early w).orElse (fun _ => findWitnessPair key (decodedTapes (decode w) t))) =
        some z' ∧ z'.1 ≠ z'.2 ∧ key z'.1 = key z'.2) = (fun _ => True) := by
      funext t
      simp [h,hsuccess]
    rw [h] at hevent
    rw [hevent]
    norm_num [Law.mass, Law.restricted, Law.expect_const]
  | none =>
    let J := (selected w).card
    let j := (selected w).orderEmbOfFin (k:=J) rfl
    have hj (i : Fin J) : j i ∈ selected w := (selected w).orderEmbOfFin_mem rfl i
    have hw' : (m:ℝ)*lo/2 ≤ (J:ℝ) := hw
    have hJ : 0 < J := by
      have hr : (0:ℝ) < J := by linarith
      exact_mod_cast hr
    have hb : (Fintype.card A)^2 ≤ J*(k*(u/2))^2 := by
      exact_mod_cast budget.trans (mul_le_mul_of_nonneg_right hw' (sq_nonneg _))
    have hs := scan_birthday hJ (fun i => group w (j i)) (fun i => size w h _ (hj i))
      (fun i l hil => separate w h _ (hj i) _ (hj l) (fun he => hil (j.injective he))) hb
      (decode w) key (fun i => sound w h _ (hj i))
    apply hs.trans
    apply mass_mono
    intro t hsome
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨_,_,hne,he⟩ := findWitnessPair_sound key _ hz
    exact ⟨z,by simpa [h] using hz,hne,he⟩

end
end PESS.PaperBirthday
