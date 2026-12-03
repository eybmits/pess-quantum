module

public import PESS.DenseAlgorithmTape

@[expose] public section

namespace PESS.SequentialPairLaw

open scoped BigOperators
open DenseBin DenseAlgorithmLaw

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

noncomputable def pairLaw (p : Law (Option A)) (q : A → Law (Option B)) : Law (Option (A × B)) :=
  bindLaw p (fun o => match o with
    | none => pureLaw none
    | some x => mapLaw (q x) (Option.map (fun y => (x, y))))

theorem map_pair_some (q : Law (Option B)) (x a : A) (b : B) :
    (mapLaw q (Option.map (fun y => (x, y)))).weight (some (a, b)) =
      if x = a then q.weight (some b) else 0 := by
  by_cases h : x = a
  · subst x
    simp [mapLaw, bindLaw, pureLaw, Fintype.sum_option]
  · simp [mapLaw, bindLaw, pureLaw, Fintype.sum_option, h]

theorem pairLaw_some (p : Law (Option A)) (q : A → Law (Option B)) (a : A) (b : B) :
    (pairLaw p q).weight (some (a, b)) = p.weight (some a) * (q a).weight (some b) := by
  simp only [pairLaw, bindLaw, Fintype.sum_option, pureLaw, Option.noConfusion,
    ↓reduceIte, mul_zero, zero_add]
  simp_rw [map_pair_some]
  simp

theorem law_eq_of_some {A : Type*} [Fintype A] (p q : Law (Option A))
    (hs : ∀a, p.weight (some a) = q.weight (some a)) : p = q := by
  have hn : p.weight none = q.weight none := by
    have hp := p.weight_sum
    have hq := q.weight_sum
    rw [Fintype.sum_option] at hp hq
    simp_rw [hs] at hp
    linarith
  have he : p.weight = q.weight := by
    funext o
    cases o with
    | none => exact hn
    | some a => exact hs a
  cases p
  cases q
  cases he
  rfl

end PESS.SequentialPairLaw
