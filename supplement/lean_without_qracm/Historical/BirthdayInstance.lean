module

public import Historical.BirthdayCovered
public import PESS.DenseAlgorithmFibers

@[expose] public section

/-! Selecting the analysis witnesses from an actual integer-key instance. -/
namespace PESS.PaperBirthday

open DenseAlgorithmFibers

/-- The value and witness arrays needed by `coverage_to_collision` exist for
every integer key with positive excess. They are selected in the proof of the
algorithm's success and do not have to be computed by the algorithm. -/
theorem integer_tier_representatives {W : Type*} [DecidableEq W]
    (domain : Finset W) (key : W → Int) (n : ℕ) (hn : domain.card ≤ 2^n)
    (hF : 0 < domain.card - (domain.image key).card) :
    ∃ (j : Fin (n+1)) (m : ℕ) (values : Fin m ↪ Int)
      (witness : Fin m → Fin (2^(j:ℕ)) ↪ W),
      0 < m ∧ 2 ≤ 2^(j:ℕ) ∧
      domain.card - (domain.image key).card ≤ 2*(n+1)*m*2^(j:ℕ) ∧
      (∀ i, count key domain (values i) < 2*2^(j:ℕ)) ∧
      (∀ i l, witness i l ∈ domain ∧ key (witness i l) = values i) := by
  classical
  let f := profile key domain
  have bound (v : Keys key domain) : f v ≤ 2^n := (Finset.card_filter_le _ _).trans hn
  have HF : 0 < ExcessProfile.excess f := (excess_eq_card_sub key domain) ▸ hF
  obtain ⟨j,hne,hb,hsize⟩ := dyadic_tier f n bound HF
  let m := (tier f j).card
  let value0 : Fin m ↪ Keys key domain := ((tier f j).orderEmbOfFin rfl).toEmbedding
  let values : Fin m ↪ Int := value0.trans (Function.Embedding.subtype _)
  have hmem (i : Fin m) : value0 i ∈ tier f j := (tier f j).orderEmbOfFin_mem rfl i
  let fiber := fun i : Fin m => domain.filter (fun x => key x = values i)
  have enough (i : Fin m) : Nonempty (Fin (2^(j:ℕ)) ↪ (fiber i)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fin,Fintype.card_coe]
    exact (tier_bounds (hmem i)).2.1
  let pick (i : Fin m) := (enough i).some
  refine ⟨j,m,values,(fun i => (pick i).trans (Function.Embedding.subtype _)),
    Finset.card_pos.mpr hne,hb,?_,?_,?_⟩
  · simpa only [f,excess_eq_card_sub] using hsize
  · intro i
    exact (tier_bounds (hmem i)).2.2
  · intro i l
    exact Finset.mem_filter.mp (pick i l).property

end PESS.PaperBirthday
