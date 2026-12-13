import FibresMap
import Typical

/-! The number of graphs is uniform in the input length. A separate
bound for each graph can therefore be summed before taking the limit. -/
namespace PESS.ClassicalBridge.Matrices.Pairs
open ClassicalMass SparseProjection Fibre Typical Finset Classical
noncomputable section
set_option maxHeartbeats 600000
variable {m : ℕ}

abbrev Graph := Set ((Fin 16 → ℚ) × ℚ)
def graph (w v : Columns m) : Graph := lifts (A v) (A w) 1

theorem finite_graphs : ∃ G : Finset Graph, ∀ {m : ℕ} (w v : Columns m), graph w v ∈ G := by
  let f (z : Column) (x : Fin 16 → ℚ) := ∑ i, x i * (z i).val
  obtain ⟨T,ht,h⟩ := finite_lifts (fun z : Column × Column => f z.1)
    (fun z => f z.2) (1 : Fin 16 → ℚ)
  refine ⟨ht.toFinset, fun {m} w v => ht.mem_toFinset.mpr ?_⟩
  exact h (A v) (A w) (fun j => (v j,w j)) (fun _ _ => rfl) (fun _ _ => rfl)

theorem weighted (s : Finset (Columns m)) (f : Columns m → ℝ)
    (δ : ℝ) (hd : 0 ≤ δ) (hf : ∀ x ∈ s, f x ≤ δ) :
    ∑ x ∈ s, prob x * f x ≤ δ := by
  calc
    _ ≤ ∑ x ∈ s, prob x * δ :=
      sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hf x hx) (prob_nonneg x))
    _ ≤ ∑ x : Columns m, prob x * δ := sum_le_sum_of_subset_of_nonneg
      (subset_univ s) fun x _ _ => mul_nonneg (prob_nonneg x) hd
    _ = _ := by rw [← sum_mul, prob_total,one_mul]

def group (s : Finset (Columns m)) (w v : Columns m) :=
  s.filter (fun z => graph w z = graph w v)

theorem by_graph (s : Finset (Columns m)) (w : Columns m)
    (G : Finset Graph) (hg : ∀ v ∈ s, graph w v ∈ G)
    (f : Columns m → ℝ) (δ ε : ℝ) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hf : ∀ v ∈ s, f v ≤ δ ∨ (group s w v).card * (prob v * f v) ≤ ε) :
    (∑ v ∈ s, prob v * f v) ≤ δ + G.card * ε := by
  let excess (v : Columns m) := prob v * f v - prob v * δ
  have bound (g : Graph) : (∑ v ∈ s with graph w v = g, excess v) ≤ ε := by
    let T := s.filter (fun z => graph w z = g)
    by_cases h : T.Nonempty
    · have hp : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr h
      apply le_of_mul_le_mul_left _ hp
      rw [mul_sum]
      apply le_trans (b := ∑ _v ∈ T, ε)
      · apply sum_le_sum
        intro v hv
        obtain ⟨hv,heq⟩ := mem_filter.mp hv
        rcases hf v hv with h₁ | h₂
        · exact (mul_nonpos_of_nonneg_of_nonpos hp.le
            (sub_nonpos.mpr (mul_le_mul_of_nonneg_left h₁ (prob_nonneg _)))).trans he
        · have hs : group s w v = T := by unfold group; rw [heq]
          rw [hs] at h₂
          exact (mul_le_mul_of_nonneg_left
            (sub_le_self _ (mul_nonneg (prob_nonneg _) hd)) hp.le).trans h₂
      · rw [sum_const,nsmul_eq_mul]
    · change ∑ v ∈ T, excess v ≤ ε
      rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
      exact he
  have h := sum_le_sum (s := G) (fun g _ => bound g)
  rw [sum_fiberwise_of_maps_to hg, sum_const, nsmul_eq_mul] at h
  simp only [excess, sum_sub_distrib] at h
  have h' := weighted s (fun _ => δ) δ hd (fun _ _ => le_rfl)
  linarith

set_option pp.fullNames true
#print axioms finite_graphs
#print axioms weighted
#print axioms by_graph
end
end PESS.ClassicalBridge.Matrices.Pairs
