import JointInformation

/-! Conditional entropy for every child and every individual row. -/
namespace PESS.ClassicalBridge.Matrices.Typical

open ClassicalMass Concentration Encoding Finset Classical ColumnRates
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem split_info {B C : Type} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]
    (g : Column → B) (h : Column → C)
    {n m : ℕ} (hn : n+m ≤ 16) (o : ℕ)
    (hg : (∀ x y, g y = g x ↔ totalAt (window n o y) = totalAt (window n o x)) ∨
      (∀ x y, g y = g x ↔ totalAt (window m (o+n) y) = totalAt (window m (o+n) x)))
    (hh : ∀ x y, h y = h x ↔ totalAt (window (n+m) o y) = totalAt (window (n+m) o x)) :
    conditionalEntropy g h law =
      (info false n + info false m - info false (n+m)) / Real.log 2 := by
  apply conditional_info g h hn o _ hh
  intro x y
  rw [Prod.mk.injEq, hh, append_window, append_window n m o x, append_total, append_total]
  rcases hg with h | h <;> rw [h] <;> omega

private theorem eq_sum (k j : ℕ) (x y : Column) :
    summed k j y = summed k j x ↔
      totalAt (window (2^k) (j*2^k) y) = totalAt (window (2^k) (j*2^k) x) := by
  rw [← window_sum, ← window_sum]
  exact Subtype.ext_iff

theorem child_info (k j : ℕ) (hk : 2^k + 2^k ≤ 16) :
    conditionalEntropy (summed k j) (summed (k+1) (j/2)) law =
      (info false (2^k) + info false (2^k) - info false (2^k+2^k)) / Real.log 2 := by
  apply split_info _ _ hk ((j/2)*2^(k+1))
  · rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with he|he
    · left
      rw [show j/2*2^(k+1) = j*2^k by
        rw [pow_succ]
        conv_rhs => rw [he]
        ring]
      exact eq_sum _ _
    · right
      rw [show j/2*2^(k+1)+2^k = j*2^k by
        rw [pow_succ]
        conv_rhs => rw [he]
        ring]
      exact eq_sum _ _
  · intro x y
    rw [eq_sum]
    have he : 2^(k+1) = 2^k + 2^k := by rw [pow_succ,Nat.mul_two]
    rw [← he]

theorem total_window (o : ℕ) (c : Column) :
    totalAt (window 16 o c) = total c := by
  let p := Equiv.addLeft (⟨o%16, Nat.mod_lt _ (by decide)⟩ : Fin 16)
  have he : window 16 o c = c ∘ p := by
    funext i
    unfold window row
    apply congrArg c
    apply Fin.ext
    change (o+i.val)%16 = (o%16 + i.val)%16
    omega
  rw [he]
  exact Equiv.sum_comp p (fun i => (c i).val)

theorem given_info (j : ℕ) :
    conditionalEntropy (summed 0 j) (summed 4 0) law =
      (info false 1 + info false 15 - info false 16) / Real.log 2 := by
  apply split_info _ _ (show 1+15 ≤ 16 by decide) j
  · left
    intro x y
    rw [eq_sum]
    rw [show j * 2^0 = j by simp]
    rfl
  · intro x y
    rw [eq_sum]
    change totalAt (window 16 0 y) = totalAt (window 16 0 x) ↔
      totalAt (window 16 j y) = totalAt (window 16 j x)
    simp only [total_window]

set_option pp.fullNames true
#print axioms child_info
#print axioms given_info

end
end PESS.ClassicalBridge.Matrices.Typical
