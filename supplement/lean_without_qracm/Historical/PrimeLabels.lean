import PESS.PrimeHash
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Occupancy of the residue labels of distinct integer pivot sums. -/
namespace PESS.PaperPrimeLabels
open scoped BigOperators

def energy (V : Finset ℤ) (p : ℕ) :=
  ∑ u ∈ V, ∑ v ∈ V, if v % (p:ℤ) = u % (p:ℤ) then 1 else 0

theorem prime_energy (V : Finset ℤ) (P : Finset ℕ) (L : ℕ)
    (pr : ∀ p ∈ P, p.Prime) (hb : ∀ u ∈ V, ∀ v ∈ V, (u-v).natAbs < 2^L) :
    ∑ p ∈ P, energy V p ≤ V.card*(P.card + V.card*L) := by
  unfold energy
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ u ∈ V, (P.card + V.card*L) := by
      apply Finset.sum_le_sum
      intro u hu
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ v ∈ V, ((if u=v then P.card else 0)+L) := by
          apply Finset.sum_le_sum
          intro v hv
          by_cases he : u=v
          · subst v; simp
          · rw [ite_eq_right he, zero_add, Finset.sum_boole]
            exact (PrimeHash.collision_primes_card_lt P pr (Ne.symm he) (hb u hu v hv)).le
        _ = _ := by simp [Finset.sum_add_distrib,Finset.sum_ite_eq,hu]
    _ = _ := by simp

theorem occupancy (V : Finset ℤ) (p : ℕ) :
    V.card^2 ≤ (V.image (fun u => u % (p:ℤ))).card * energy V p := by
  let tag (u : ℤ) := u % (p:ℤ)
  let load (k : ℤ) := (V.filter (fun v => tag v = k)).card
  have total : V.card = ∑ k ∈ V.image tag, load k := Finset.card_eq_sum_card_image tag V
  have group : energy V p = ∑ k ∈ V.image tag, (load k)^2 := by
    unfold energy
    simp_rw [Finset.sum_boole]
    change ∑ u ∈ V, load (tag u) = _
    rw [← Finset.sum_fiberwise_of_maps_to (g:=tag) (s:=V) (t:=V.image tag)
      (fun i hi => Finset.mem_image_of_mem tag hi)]
    apply Finset.sum_congr rfl
    intro k _
    calc
      _ = ∑ _i ∈ V.filter (fun v => tag v = k), load k := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by simp [load, pow_two]
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (V.image tag)
    (r:=load) (f:=fun _ => 1) (g:=fun k => (load k)^2)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun _ _ => by simp)
  rw [total, group]
  simpa using cs

/-- A finite Markov bound on the count of poor prime choices. -/
theorem bad_primes (V : Finset ℤ) (P : Finset ℕ) (L T : ℕ)
    (pr : ∀ p ∈ P, p.Prime) (hb : ∀ u ∈ V, ∀ v ∈ V, (u-v).natAbs < 2^L) :
    (P.filter (fun p => T ≤ energy V p)).card*T ≤ V.card*(P.card+V.card*L) := by
  let bad := P.filter (fun p => T ≤ energy V p)
  apply Nat.le_trans _ (prime_energy V P L pr hb)
  calc
    _ = ∑ _ ∈ bad, T := by simp [bad]
    _ ≤ ∑ p ∈ bad, energy V p := Finset.sum_le_sum (fun p hp => (Finset.mem_filter.mp hp).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end PESS.PaperPrimeLabels
