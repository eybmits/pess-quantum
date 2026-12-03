import Analysis.RandomFilteredDigits

/-! Exact counting of the integer collision events by their low digits, and
the local limit theorem for the filtered high-digit fibers. -/
namespace PESSAnalysis.RandomFilteredProbability
open RandomFilteredDigits Finset
open scoped BigOperators
open Classical

noncomputable def eventMass {A : Type*} (E : A → Prop) : ℚ :=
  (Nat.card {a // E a}:ℚ) / Nat.card A

theorem eventMass_sum {A : Type*} [Fintype A] (E : A → Prop) :
    eventMass E = (∑ a, if E a then (1:ℚ) else 0) / Fintype.card A := by
  classical
  simp only [eventMass,Nat.card_eq_fintype_card, Fintype.card_subtype,Finset.sum_boole]

theorem eventMass_congr {A : Type*} (E F : A → Prop) (h : ∀ a, E a ↔ F a) :
    eventMass E = eventMass F := by
  rw [funext (fun a => propext (h a))]

theorem originalMass {I : Type*} [Fintype I] (N : ℕ) (E : (I → Fin N) → Prop) :
    RandomOriginal.probability N E = eventMass E := by
  simp [RandomOriginal.probability,eventMass,Nat.card_eq_fintype_card]

/-- Finite disintegration for arbitrary events under a product bijection.
It holds also when some sample space is empty under the stated zero convention. -/
theorem product_average {W L H : Type*} [Fintype W] [Fintype L] [Fintype H]
    (e : (L×H) ≃ W) (E : W → Prop) :
    eventMass E = (∑ l : L, eventMass (fun h : H => E (e (l,h)))) / Fintype.card L := by
  simp_rw [eventMass_sum]
  rw [← e.sum_comp (fun w => if E w then (1:ℚ) else 0),Fintype.sum_prod_type,
    ← Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  ring

/-- Independent high digits conditional on any event of the low digits.
Both predicates here are arbitrary finite events. -/
theorem digits_independent {I : Type*} [Fintype I] (P r : ℕ)
    (L : (I → Fin P) → Prop) (H : (I → Fin r) → Prop) :
    RandomOriginal.probability (P*r) (fun a => L ((join I P r).symm a).1 ∧ H ((join I P r).symm a).2) =
      RandomOriginal.probability P L * RandomOriginal.probability r H := by
  simp_rw [originalMass]
  rw [product_average (join I P r)]
  simp_rw [Equiv.symm_apply_apply]
  have each (l : I → Fin P) :
      eventMass (fun h => L l ∧ H h) = (if L l then (1:ℚ) else 0)*eventMass H := by
    by_cases hL : L l
    · simp [hL]
    · simp [hL,eventMass_sum]
  simp_rw [each]
  rw [← Finset.sum_mul,eventMass_sum L]
  ring

def hit {I J : Type*} [Fintype I] [Fintype J] (p q : ℕ)
    (M : Masks I J) (a : I⊕J → ℤ) : Prop :=
  passes p q M a ∧ dot M.x a = dot M.y a

/-- Exact probability of both six-filter systems and both integer equalities
on the original uniform inputs in 1,...,p q rho. -/
theorem filtered_probability {I J : Type*} [Fintype I] [Fintype J] {p q r : ℕ}
    (hpq : p.Coprime q) (hn : 0 < p*q) (M S : Masks I J) :
    RandomOriginal.probability (p*q*r) (fun a : I⊕J → Fin (p*q*r) =>
      hit p q M (fun i => positive (a i)) ∧ hit p q S (fun i => positive (a i))) =
    (∑ l : I⊕J → Fin (p*q),
        if passes p q M (fun i => positive (l i)) ∧ passes p q S (fun i => positive (l i)) then
          RandomModularLaw.fiberMass (fun h : I⊕J → Fin r =>
            (RandomInversion.total M.diff h,RandomInversion.total S.diff h)) (shift M.diff l,shift S.diff l)
        else 0) / Fintype.card (I⊕J → Fin (p*q)) := by
  rw [originalMass,product_average (join (I⊕J) (p*q) r)]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have hs (B : Masks I J) (h : I⊕J → Fin r) :
      passes p q B (fun i => positive (join _ (p*q) r (l,h) i)) ↔ passes p q B (fun i => positive (l i)) := by
    unfold passes; rw [filters_join]
  by_cases hh : passes p q M (fun i => positive (l i)) ∧ passes p q S (fun i => positive (l i))
  · simp only [hh]
    apply eventMass_congr
    intro h
    simp only [hit,hs,hh.1,hh.2,true_and,Prod.mk.injEq]
    exact and_congr (equality_iff_high hpq hn M l h hh.1) (equality_iff_high hpq hn S l h hh.2)
  · simp only [hh,ite_false]
    rw [eventMass_sum]
    have no (h : I⊕J → Fin r) :
        ¬(hit p q M (fun i => positive (join _ (p*q) r (l,h) i)) ∧
          hit p q S (fun i => positive (join _ (p*q) r (l,h) i))) :=
      fun hhit => hh ⟨(hs M h).mp hhit.1.1,(hs S h).mp hhit.2.1⟩
    simp [no]

/-- The corresponding one-pair probability, obtained on the same finite
sample space without assuming independence of the two subset sums. -/
theorem filtered_single_probability {I J : Type*} [Fintype I] [Fintype J] {p q r : ℕ}
    (hpq : p.Coprime q) (hn : 0 < p*q) (M : Masks I J) :
    RandomOriginal.probability (p*q*r) (fun a : I⊕J → Fin (p*q*r) =>
      hit p q M (fun i => positive (a i))) =
    (∑ l : I⊕J → Fin (p*q),
      if passes p q M (fun i => positive (l i)) then
        RandomModularLaw.fiberMass (fun h : I⊕J → Fin r => RandomInversion.total M.diff h) (shift M.diff l)
      else 0) / Fintype.card (I⊕J → Fin (p*q)) := by
  have h := filtered_probability (r:=r) hpq hn M M
  simpa [RandomModularLaw.fiberMass] using h

/-- The uniform relative two-dimensional LLT for the concrete probability
of both true integer equalities on every fixed accepted low-digit fiber. -/
theorem uniform_accepted_fiber (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J], N ≤ Fintype.card (I⊕J) →
    ∀ {p q r : ℕ}, p.Coprime q → 0 < p*q → Fintype.card (I⊕J) ≤ r →
    ∀ (M S : Masks I J), (∑ i,M.diff i)=0 → (∑ i,S.diff i)=0 →
      (∀ i, |M.diff i| ≤ 1) → (∀ i, |S.diff i| ≤ 1) →
      γ*(Fintype.card (I⊕J):ℝ) ≤ RandomPlane.occurrences M.diff S.diff →
      γ*(Fintype.card (I⊕J):ℝ) ≤ RandomPlane.occurrences S.diff M.diff →
    ∀ (l : I⊕J → Fin (p*q)), passes p q M (fun i => positive (l i)) → passes p q S (fun i => positive (l i)) →
      ‖(eventMass (fun h : I⊕J → Fin r =>
        let a := fun i => positive (join _ (p*q) r (l,h) i)
        dot M.x a = dot M.y a ∧ dot S.x a = dot S.y a) : ℂ) -
        (RandomCentralRates.paperMain r M.diff S.diff : ℂ)‖ /
        RandomCentralRates.paperMain r M.diff S.diff < ε := by
  obtain ⟨N,H⟩ := RandomCentralRates.uniform_two γ ε hγ hε
  refine ⟨N,?_⟩
  intro I J fi fj hn p q r hpq hpos hnr M S hM hS bM bS oM oS l pM pS
  have exactEq : eventMass (fun h : I⊕J → Fin r =>
      let a := fun i => positive (join _ (p*q) r (l,h) i)
      dot M.x a = dot M.y a ∧ dot S.x a = dot S.y a) =
      RandomModularLaw.fiberMass (fun h : I⊕J → Fin r => (RandomInversion.total M.diff h,
      RandomInversion.total S.diff h)) (shift M.diff l,shift S.diff l) := by
    apply eventMass_congr
    intro h
    simp only [Prod.mk.injEq]
    exact and_congr (equality_iff_high hpq hpos M l h pM) (equality_iff_high hpq hpos S l h pS)
  rw [exactEq]
  apply H hn r hnr M.diff S.diff hM hS (fun i => by exact_mod_cast bM i)
    (fun i => by exact_mod_cast bS i) oM oS
  · exact_mod_cast shift_bound hpq hpos M l bM pM
  · exact_mod_cast shift_bound hpq hpos S l bS pS

end PESSAnalysis.RandomFilteredProbability
