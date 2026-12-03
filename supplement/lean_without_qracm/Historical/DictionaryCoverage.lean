import Historical.TruncatedLabels

/-! Prime and label averages for a fixed input. All truncations are evaluated
on the same prime and the same target. This is pointwise table coverage. -/
namespace PESS.DictionaryCoverage
open scoped BigOperators
open PESSProof.Dictionary PESSProof.Integer PaperPivotLabels TruncatedLabels

def acceptable {Z : Type*} (ws : List ℕ) (x : List Bool) (d : ℕ)
    (z : Finset Z) (cost : Z → ℤ) (t : ℤ) (p : ℕ) (hp : 0<p) (w L : ℕ) :=
  let tag := PrimeHash.residueLabel p p hp le_rfl
  let pivots := (masks ws.length).toFinset
  eligible (labels (values ws x d) p hp)
    (load pivots (fun u => tag (selectedSum ws u))) (load z (fun v => tag (t-cost v)))
    (x.length.choose d) w pivots.card L

theorem mem_acceptable {Z : Type*} (ws : List ℕ) (x : List Bool) (d : ℕ)
    (z : Finset Z) (cost : Z → ℤ) (t : ℤ) (p : ℕ) (hp : 0<p) (w L : ℕ) (j : Fin p) :
    j ∈ acceptable ws x d z cost t p hp w L ↔
      (∃ u ∈ sphere x d, PrimeHash.residueLabel p p hp le_rfl (selectedSum ws u) = j) ∧
      (x.length.choose d) * load (masks ws.length).toFinset
        (fun u => PrimeHash.residueLabel p p hp le_rfl (selectedSum ws u)) j ≤
          8*w*(masks ws.length).toFinset.card ∧
      load z (fun v => PrimeHash.residueLabel p p hp le_rfl (t-cost v)) j ≤ 8*w*L := by
  simp [acceptable,eligible,heavy,labels,values,Finset.image_image,Finset.mem_image,not_or]

noncomputable def hit {Z : Type*} (ws : List ℕ) (x : List Bool) (d : ℕ)
    (z : Finset Z) (cost : Z → ℤ) (t : ℤ) (p w L : ℕ) : ℝ := by
  by_cases hp : 0<p
  · letI : NeZero p := ⟨hp.ne'⟩
    exact PaperBirthday.freq (PaperBirthday.seen (4000*w) (acceptable ws x d z cost t p hp w L))
  · exact 0

private theorem hit_nonneg {Z : Type*} (ws : List ℕ) (x : List Bool) (d : ℕ)
    (z : Finset Z) (cost : Z → ℤ) (t : ℤ) (p w L : ℕ) : 0 ≤ hit ws x d z cost t p w L := by
  unfold hit
  split <;> first | exact PaperBirthday.freq_nonneg _ | exact le_rfl

/-- Probability at least 999/1001 over a uniform prime from P and a tape of
4000w independent labels uniform modulo that prime. The explicit numerical
hypothesis chooses the truncation multiplier from the prime-family cardinality
and the bit length of the instance. The correction domain can be any finite
collection obeying the stated count bound. -/
theorem fixed_input_retention {Z : Type*} (ws : List ℕ) (x : List Bool) (d : ℕ)
    (hx : x.length = ws.length) (ok : balancedTest ws d = none)
    (z : Finset Z) (cost : Z → ℤ) (t : ℤ) (w L : ℕ)
    (P : Finset ℕ) (nonempty : P.Nonempty) (pr : ∀ p ∈ P, p.Prime)
    (short : ∀ p ∈ P, p ≤ 2*x.length.choose d) (hL : 0<L)
    (hR : 0<x.length.choose d) (hZ : z.card ≤ x.length.choose d*L)
    (mult : 1000*(P.card+x.length.choose d*ws.sum.size) ≤ w*P.card) :
    (999:ℝ)/1001 ≤ (∑ p ∈ P, hit ws x d z cost t p w L) / P.card := by
  let R := x.length.choose d
  let bad := P.filter (fun p => w*R < PaperPrimeLabels.energy (values ws x d) p)
  let good := P \ bad
  have hPc := Finset.card_pos.mpr nonempty
  have hw : 0 < w := by
    have lhs : 0 < 1000*(P.card+x.length.choose d*ws.sum.size) :=
      Nat.mul_pos (by decide) (by omega)
    have rhs := lt_of_lt_of_le lhs mult
    by_contra! hn
    have hzero : w = 0 := by omega
    rw [hzero,Nat.zero_mul] at rhs
    omega
  have hE := energy_bound ws x d hx ok P pr
  have hB : bad.card*(w*R) ≤ R*(P.card+R*ws.sum.size) := by
    apply le_trans _ hE
    calc
      _ = ∑ _ ∈ bad, w*R := by simp
      _ ≤ ∑ p ∈ bad, PaperPrimeLabels.energy (values ws x d) p := Finset.sum_le_sum
        (fun p hp => (Finset.mem_filter.mp hp).2.le)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hB' : bad.card*w ≤ P.card+R*ws.sum.size := Nat.le_of_mul_le_mul_right
    (by calc (bad.card*w)*R = bad.card*(w*R) := by ring
             _ ≤ _ := hB
             _ = (P.card+R*ws.sum.size)*R := by ring) hR
  have hscale : 1000*bad.card ≤ P.card := Nat.le_of_mul_le_mul_right (by
    calc (1000*bad.card)*w = 1000*(bad.card*w) := by ring
         _ ≤ _ := (Nat.mul_le_mul_left 1000 hB').trans mult
         _ = P.card*w := by ring) hw
  have sizes := Finset.card_sdiff_add_card_inter P bad
  rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at sizes
  change good.card+bad.card=P.card at sizes
  have surv : 999*P.card ≤ 1000*good.card := by omega
  have point (p : ℕ) (hp : p ∈ good) : (1000:ℝ)/1001 ≤ hit ws x d z cost t p w L := by
    obtain ⟨hmem,hn⟩ := Finset.mem_sdiff.mp hp
    have hp := (pr p hmem).pos
    have hlow : PaperPrimeLabels.energy (values ws x d) p ≤ w*R := by
      by_contra! h; exact hn (Finset.mem_filter.mpr ⟨hmem,h⟩)
    let _ : NeZero p := ⟨hp.ne'⟩
    unfold hit
    rw [dite_eq_left hp]
    apply draw_labels
    exact pointwise ws x d hx ok z cost t p w L hp hL hR (short p hmem) hZ hlow
  have a := Finset.sum_le_sum point
  simp only [Finset.sum_const,nsmul_eq_mul] at a
  have b : (∑ p ∈ good, hit ws x d z cost t p w L) ≤ ∑ p ∈ P, hit ws x d z cost t p w L :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i _ _ => hit_nonneg ..)
  have s : (999:ℝ)*P.card ≤ 1000*good.card := by exact_mod_cast surv
  apply (le_div_iff₀ (by exact_mod_cast hPc)).mpr
  linarith [show (0:ℝ) ≤ P.card by positivity]
end PESS.DictionaryCoverage
