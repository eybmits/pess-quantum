import Historical.DictionaryCoverage

/-! Truncating the second-prime competitor list after fixing a retained
first-stage pivot. A repeated actual integer value must already have been
detected by the first-stage dictionary. -/
namespace PESS.DictionarySecondPrime
open scoped BigOperators

def competitors (v : ℤ) (others : Finset ℤ) (p : ℕ) :=
  others.filter (fun u => u%(p:ℤ)=v%(p:ℤ))

theorem sum_competitors (v : ℤ) (others : Finset ℤ) (fresh : v ∉ others)
    (P : Finset ℕ) (prime : ∀ p ∈ P, p.Prime) (D : ℕ)
    (bits : ∀ u ∈ others, (v-u).natAbs < 2^D) :
    (∑ p ∈ P, (competitors v others p).card) ≤ others.card*D := by
  have eq (p : ℕ) : (competitors v others p).card = ∑ u ∈ others, if u%(p:ℤ) = v%(p:ℤ) then 1 else 0 := by
    simp [competitors, Finset.sum_boole]
  simp_rw [eq]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ ∈ others, D := by
      apply Finset.sum_le_sum
      intro u hu
      rw [Finset.sum_boole]
      exact (PrimeHash.collision_primes_card_lt P prime (u:=u) (v:=v) (fun e => fresh (e ▸ hu)) (bits u hu)).le
    _ = _ := by simp

theorem retention (v : ℤ) (others : Finset ℤ) (fresh : v ∉ others)
    (P : Finset ℕ) (nonempty : P.Nonempty) (prime : ∀ p ∈ P, p.Prime)
    (D T : ℕ) (hT : 0<T) (bits : ∀ u ∈ others, (v-u).natAbs < 2^D)
    (budget : 1000*others.card*D ≤ T*P.card) :
    (999:ℝ)/1000 ≤ ((P.filter (fun p => (competitors v others p).card < T)).card:ℝ)/P.card := by
  let bad := P.filter (fun p => T ≤ (competitors v others p).card)
  have Hb : bad.card*T ≤ others.card*D := by
    apply le_trans _ (sum_competitors v others fresh P prime D bits)
    calc
      _ = ∑ _ ∈ bad, T := by simp
      _ ≤ ∑ p ∈ bad, (competitors v others p).card := Finset.sum_le_sum
        (fun p h => (Finset.mem_filter.mp h).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hb : 1000*bad.card ≤ P.card := Nat.le_of_mul_le_mul_right (by
    calc (1000*bad.card)*T = 1000*(bad.card*T) := by ring
         _ ≤ _ := Nat.mul_le_mul_left 1000 Hb
         _ ≤ P.card*T := by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using budget) hT
  have sizes := Finset.card_filter_add_card_filter_not (s:=P) (fun p => T ≤ (competitors v others p).card)
  simp only [not_le] at sizes
  change bad.card+_=P.card at sizes
  have pos : (0:ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr nonempty
  apply (le_div_iff₀ pos).mpr
  have hn : 999*P.card ≤ 1000*(P.filter (fun p => (competitors v others p).card < T)).card := by omega
  have hz : (999:ℝ)*P.card ≤ 1000*(P.filter (fun p => (competitors v others p).card<T)).card := by exact_mod_cast hn
  linarith

/-- Uniformly successful second-stage retention composes even if the selected
pivot, its integer value and its competitor list all depend on the first draw. -/
theorem independent_extension {X : Type*} [DecidableEq X] (settings : Finset X) (mass : X → ℝ)
    (first : Finset X) (P : Finset ℕ) (nonempty : P.Nonempty) (prime : ∀ p ∈ P, p.Prime)
    (v : X → ℤ) (others : X → Finset ℤ) (D T : ℕ) (hT : 0<T)
    (hn : ∀ x ∈ first, 0 ≤ mass x) (isFirst : first ⊆ settings)
    (firstHit : (999:ℝ)/1001 ≤ ∑ x ∈ first, mass x)
    (fresh : ∀ x ∈ first, v x ∉ others x)
    (bits : ∀ x ∈ first, ∀ u ∈ others x, (v x-u).natAbs < 2^D)
    (budget : ∀ x ∈ first, 1000*(others x).card*D ≤ T*P.card) :
    (99:ℝ)/100 ≤ ∑ x ∈ settings, if x ∈ first then
       mass x * (((P.filter (fun p => (competitors (v x) (others x) p).card < T)).card:ℝ)/P.card)
      else 0 := by
  classical
  let passed (x : X) := (((P.filter (fun p => (competitors (v x) (others x) p).card<T)).card:ℝ)/P.card)
  have h (x : X) (hx : x ∈ first) : mass x*(999/1000) ≤ mass x*passed x :=
    mul_le_mul_of_nonneg_left (retention _ _ (fresh x hx) _ nonempty prime D T hT (bits x hx) (budget x hx)) (hn x hx)
  have H := Finset.sum_le_sum h
  rw [← Finset.sum_mul] at H
  have sub : settings.filter (· ∈ first) = first := by ext x; simp only [Finset.mem_filter]; exact ⟨And.right,fun hx => ⟨isFirst hx,hx⟩⟩
  rw [← Finset.sum_filter,sub]
  change (99:ℝ)/100 ≤ ∑ x ∈ first, mass x*passed x
  linarith
end PESS.DictionarySecondPrime
