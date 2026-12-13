import Seed
import Transfer
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
## Conditional success over the full legal domain

Split a rectangular box into the m prefix offsets and the six mixed-radix
seed offsets. The proof uses the search contract and three moment bounds
to control high-mass failure inside each box, then transfers to legal lists.
-/

namespace PESS.ClassicalBridge

open ClassicalMass ClassicalMass.Transfer ClassicalSurvival ClassicalSurvival.SixSeed
open Filter Topology

noncomputable section
set_option maxHeartbeats 800000

structure Params where
  U : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  [hU : NeZero U]
  [ha : NeZero a]
  [hb : NeZero b]
  [hc : NeZero c]
  [hd : NeZero d]

attribute [instance] Params.hU Params.ha Params.hb Params.hc Params.hd

variable (P : Params) {m : ℕ}

abbrev Prefix (m : ℕ) := Fin m → Fin P.U
abbrev Seed := Offsets P.a P.b P.c P.d
abbrev Label := Labels P.a P.b P.c P.d

def radix : Point 6 := ![P.a^5, P.a^5, P.a^5, P.b^5, P.c^3*P.b^2, P.d]
def side (m : ℕ) : Point (m+6) := Fin.append (fun _ : Fin m => P.U) (radix P)

theorem side_pos (m : ℕ) (i : Fin (m+6)) : 0 < side P m i := by
  cases i using Fin.addCases with
  | left i => simpa [side] using NeZero.pos P.U
  | right j =>
    rw [side, Fin.append_right]
    have ha := NeZero.pos P.a
    have hb := NeZero.pos P.b
    have hc := NeZero.pos P.c
    have hd := NeZero.pos P.d
    fin_cases j
    · exact pow_pos ha _
    · exact pow_pos ha _
    · exact pow_pos ha _
    · exact pow_pos hb _
    · exact Nat.mul_pos (pow_pos hc _) (pow_pos hb _)
    · exact hd

def seedVector (u : Seed P) : Offset (radix P) := by
  intro i
  exact ⟨![u.1.1.val,u.1.2.1.val,u.1.2.2.val,u.2.1.val,u.2.2.1.val,u.2.2.2.val] i, by
    fin_cases i
    · exact u.1.1.isLt
    · exact u.1.2.1.isLt
    · exact u.1.2.2.isLt
    · exact u.2.1.isLt
    · exact u.2.2.1.isLt
    · exact u.2.2.2.isLt⟩

def six : Seed P ≃ Offset (radix P) where
  toFun := seedVector P
  invFun v := ((v 0,v 1,v 2),v 3,v 4,v 5)
  left_inv _ := rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

def assembly (z : Prefix P m × Seed P) : Offset (side P m) := Fin.addCases
    (fun i => (z.1 i).cast (Fin.append_left _ _ i).symm)
    (fun j => (six P z.2 j).cast (Fin.append_right _ _ j).symm)

/-- The box consists of exactly one copy of each prefix/seed pair. -/
def layout (m : ℕ) : Prefix P m × Seed P ≃ Offset (side P m) where
  toFun := assembly P
  invFun v := (fun i => (v (Fin.castAdd 6 i)).cast (Fin.append_left _ _ i),
    (six P).symm (fun j => (v (Fin.natAdd m j)).cast (Fin.append_right _ _ j)))
  left_inv z := by
    apply Prod.ext
    · funext i
      apply Fin.ext
      simp only [assembly, Fin.addCases_left]; rfl
    · apply (six P).injective
      rw [Equiv.apply_symm_apply]
      funext j
      apply Fin.ext
      simp only [assembly, Fin.addCases_right]; rfl
  right_inv v := by
    funext i
    apply Fin.ext
    cases i using Fin.addCases with
    | left i => simp only [assembly, Fin.addCases_left]; rfl
    | right j => simp only [assembly, Fin.addCases_right, Equiv.apply_symm_apply]; rfl

def first (x : Point (m+6)) (i : Fin m) := x (Fin.castAdd 6 i)

def lastSix (x : Point (m+6)) : Weights :=
  let v (i : Fin 6) := x (Fin.natAdd m i)
  ((v 0,v 1,v 2),v 3,v 4,v 5)

def sample (q : Point (m+6)) (u : Prefix P m) (i : Fin m) : ℕ :=
  entry (first q i) (u i)

def input (q : Point (m+6)) (z : Prefix P m × Seed P) : Point (m+6) :=
  point (side P m) q (layout P m z)

theorem input_first (q : Point (m+6)) (z : Prefix P m × Seed P) :
    first (input P q z) = sample P q z.1 := by
  funext i
  change side P m (Fin.castAdd 6 i) * q _ + (assembly P z (Fin.castAdd 6 i)).val + 1 = _
  simp only [assembly, Fin.addCases_left, sample, entry, first, side, Fin.append_left]
  rw [add_comm (P.U * _)]
  rfl

theorem input_last (q : Point (m+6)) (z : Prefix P m × Seed P) :
    lastSix (input P q z) = atBox P.a P.b P.c P.d (lastSix q) z.2 := by
  have he (j : Fin 6) : input P q z (Fin.natAdd m j) =
      entry (q (Fin.natAdd m j)) (six P z.2 j) := by
    change side P m (Fin.natAdd m j) * q _ + (assembly P z (Fin.natAdd m j)).val + 1 = _
    simp only [assembly, Fin.addCases_right, entry, side, Fin.append_right]
    rw [add_comm (radix P j * _)]
    rfl
  unfold lastSix
  simp only [he]
  rfl

/-- The search sees the retained weights and labels computed from the six
reserved coordinates. Success can include solutions outside the typical set. -/
def failed (run : Point m → Label P → Prop) (x : Point (m+6)) : Prop :=
  ¬run (first x) (decode P.a P.b P.c P.d (lastSix x))

variable {R : Type} [Fintype R]

/-- The trial uses the actual unfiltered sixteen-row mass and the threshold
1/(20L). Every positive witness whose label is met must yield success within
the stated work budget. -/
structure Contract (run : Point m → Label P → Prop) (q : Point (m+6))
    (T : Trial (Prefix P m) R (Label P)) : Prop where
  scale : T.τ = 1 / (20 * (population m : ℝ))
  raw : ∀ u, T.raw u = solvedWeight (sample P q u) total (mixture total base)
  witness : ∀ u l r, 0 < T.w u r → T.label u r = l → T.work u l ≤ T.cap →
    run (sample P q u) l

open Classical in
theorem count_avg {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    (p : B → Prop) :
    count p / (Fintype.card B : ℝ) = avg (fun x => ind (p (e x))) := by
  unfold avg count ind
  rw [Fintype.sum_equiv e _ (fun y => if p y then (1:ℝ) else 0) (fun _ => rfl),
    Fintype.card_congr e, Fintype.card_subtype p, Finset.sum_boole]

open Classical in
theorem box_bound (run : Point m → Label P → Prop) (q : Point (m+6))
    (T : Trial (Prefix P m) R (Label P)) (h : Contract P run q T) :
    count (fun v => failed P run (point (side P m) q v) ∧
      goodMass (point (side P m) q v)) ≤
      (T.waste + T.second + T.overflow) * Fintype.card (Offset (side P m)) := by
  let _ : Nonempty (Offset (side P m)) := ⟨fun i => ⟨0, side_pos P m i⟩⟩
  have hp : (0:ℝ) < Fintype.card (Offset (side P m)) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← div_le_iff₀ hp, count_avg (layout P m)]
  refine le_trans (avg_mono ?_) (high_mass_bound P.a P.b P.c P.d (lastSix q) T)
  intro z
  change ind (failed P run (input P q z) ∧ goodMass (input P q z)) ≤ _
  by_cases hb : failed P run (input P q z) ∧ goodMass (input P q z)
  · rw [ind_true hb]
    obtain ⟨hf,hg⟩ := hb
    unfold failed at hf
    rw [input_first, input_last] at hf
    change 1 / (10 * (population m : ℝ)) ≤
      solvedWeight (first (input P q z)) total (mixture total base) at hg
    rw [input_first] at hg
    have hc : 2 * T.τ ≤ T.raw z.1 := by
      rw [h.scale, h.raw]
      refine le_trans (le_of_eq ?_) hg
      have hpop : 0 < (population m : ℝ) := by unfold population; positivity
      field_simp
      ring
    rw [ind_true hc, one_mul, miss]
    apply le_of_eq
    symm
    apply ind_true
    by_cases hw : T.cap < T.work z.1
      (decode P.a P.b P.c P.d (atBox P.a P.b P.c P.d (lastSix q) z.2))
    · exact Or.inl hw
    · right
      rintro ⟨r, hr, hl⟩
      exact hf (h.witness _ _ r hr hl (le_of_not_gt hw))
  · rw [ind_false hb]
    exact mul_nonneg (ind_nonneg _) (ind_nonneg _)

open Classical in
/-- Uniform vanishing bounds for discarded mass, the conditional second
moment and normalized work imply vanishing failure over ordered legal lists.
The bound for each moment is required on every box meeting the legal region,
including the portions of those boxes outside it. -/
theorem legal_search_limit
    (Q : ℕ → Params) (run : ∀ m : ℕ, Point m → Label (Q m) → Prop)
    (waste variance work : ℕ → ℝ)
    (hw : Tendsto waste atTop (𝓝 0)) (hv : Tendsto variance atTop (𝓝 0))
    (ho : Tendsto work atTop (𝓝 0))
    (hside : ∀ᶠ m in atTop, ∀ i, side (Q m) m i * (m+6)^4 ≤ budget m)
    (hbox : ∀ᶠ m in atTop, ∀ q ∈ boxes (side (Q m) m) (budget m),
      ∃ (C : Type) (_ : Fintype C) (T : Trial (Prefix (Q m) m) C (Label (Q m))),
        Contract (Q m) (run m) q T ∧
        T.waste ≤ waste m ∧ T.second ≤ variance m ∧ T.overflow ≤ work m) :
    Tendsto (fun m => fraction (fun a : Legal (m+6) (budget m) =>
      failed (Q m) (run m) a.val)) atTop (𝓝 0) := by
  let ε (m : ℕ) := |waste m + variance m + work m|
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [zero_add, abs_zero] using ((hw.add hv).add ho).abs
  apply uniform_legal_limit (fun m => side (Q m) m)
    (fun m => failed (Q m) (run m)) ε hε
  filter_upwards [hside, hbox] with m hs hb
  refine ⟨side_pos (Q m) m, hs, abs_nonneg _, ?_⟩
  intro q hq
  obtain ⟨C, f, T, hc, h₁, h₂, h₃⟩ := hb q hq
  have he : T.waste + T.second + T.overflow ≤ ε m :=
    (add_le_add (add_le_add h₁ h₂) h₃).trans (le_abs_self _)
  exact (box_bound (Q m) (run m) q T hc).trans
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

end
end PESS.ClassicalBridge

#print axioms PESS.ClassicalBridge.layout
#print axioms PESS.ClassicalBridge.input_first
#print axioms PESS.ClassicalBridge.input_last
#print axioms PESS.ClassicalBridge.box_bound
#print axioms PESS.ClassicalBridge.legal_search_limit
