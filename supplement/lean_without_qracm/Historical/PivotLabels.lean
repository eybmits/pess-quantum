import Historical.PrimeLabels
import Mathlib.Data.Nat.Size
import PESSProof.Dictionary

namespace PESS.PaperPivotLabels

open scoped BigOperators
open PESSProof.Dictionary PESSProof.Integer

private theorem commute (x y : List Bool) : dist x y = dist y x := by
  unfold PESSProof.Dictionary.dist
  congr 1
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys => cases a <;> cases b <;> simp [xorWord,ih]

def sphere (x : List Bool) (d : ℕ) :=
  ((masks x.length).filter (fun u => decide (dist x u = d))).toFinset

def values (ws : List ℕ) (x : List Bool) (d : ℕ) :=
  (sphere x d).image (fun u => (selectedSum ws u : ℤ))

theorem binom_eq_choose (n r : ℕ) : binom n r = n.choose r := by
  induction n generalizing r with
  | zero => cases r <;> rfl
  | succ n ih =>
    cases r with
    | zero => rfl
    | succ r => simp [binom,Nat.choose_succ_succ,ih]

theorem card_eq (ws : List ℕ) (x : List Bool) (d : ℕ) (hx : x.length = ws.length)
    (ok : balancedTest ws d = none) : (values ws x d).card = x.length.choose d := by
  have near {u} (h : u ∈ sphere x d) : u ∈ ball x d := by
    have hu : u ∈ masks x.length ∧ dist x u = d := by simpa [sphere] using h
    apply (mem_ball ..).mpr
    exact ⟨(mem_masks_iff ..).mp hu.1, by rw [commute,hu.2]⟩
  calc
    _ = (sphere x d).card := by
      apply Finset.card_image_of_injOn
      intro u hu v hv he
      apply ball_injective hx ((balancedTest_none_iff ..).mp ok) (near hu) (near hv)
      change (selectedSum ws u : ℤ) = (selectedSum ws v : ℤ) at he
      exact_mod_cast he
    _ = binom x.length d := by
      unfold sphere
      rw [List.toFinset_card_of_nodup ((masks_nodup _).filter _), ← List.countP_eq_length_filter]
      exact sphere_count x d
    _ = _ := binom_eq_choose _ _

private theorem values_bound (ws : List ℕ) (x : List Bool) (d : ℕ) (u : ℤ)
    (hu : u ∈ values ws x d) : 0 ≤ u ∧ u ≤ (ws.sum : ℤ) := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu
  exact ⟨by positivity, by exact_mod_cast selectedSum_le ws v⟩

/-- Actual radius-d pivot sums after the constructed split detector. The
power-product bound holds over any specified finite family of distinct primes. -/
theorem energy_bound (ws : List ℕ) (x : List Bool) (d : ℕ) (hx : x.length = ws.length)
    (ok : balancedTest ws d = none) (P : Finset ℕ) (prime : ∀ p ∈ P, p.Prime) :
    let R := x.length.choose d
    ∑ p ∈ P, PaperPrimeLabels.energy (values ws x d) p ≤
      R*(P.card + R*ws.sum.size) := by
  have hb (u) (hu : u ∈ values ws x d) (v) (hv : v ∈ values ws x d) :
      (u-v).natAbs < 2^ws.sum.size := by
    have h1 := values_bound _ _ _ _ hu
    have h2 := values_bound _ _ _ _ hv
    have h3 : (u-v).natAbs ≤ ws.sum := by omega
    exact Nat.lt_of_le_of_lt h3 (Nat.lt_size_self _)
  have h := PaperPrimeLabels.prime_energy (values ws x d) P _ prime hb
  rwa [card_eq ws x d hx ok] at h

end PESS.PaperPivotLabels
