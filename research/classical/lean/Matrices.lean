import Bridge
import TreeTrial

/-!
## A trial indexed by the actual sixteen-row matrices

The analysis may choose a typical set, a conversion from column form to
tree form, and a label assignment for each candidate. Any candidate lost
to a failed shape, exactness or label check is charged to discarded mass.
The work observable is the tree's peak number of generated matches.
-/

namespace PESS.ClassicalBridge.Matrices
open ClassicalMass ClassicalMass.Transfer ClassicalSurvival ClassicalSurvival.SixSeed
open ClassicalTree Filter Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

abbrev Columns (m : ℕ) := Fin m → Column
abbrev left (m : ℕ) := m / 2
abbrev right (m : ℕ) := m - m / 2

theorem lengths (m : ℕ) : left m + right m = m := by unfold left right; omega

/-- Only the cap is used at run time. The remaining fields describe
the analysis of representations. -/
structure Plan (P : Params) (m : ℕ) where
  cap : ℕ
  cap_pos : 0 < cap
  typical : Columns m → Prop
  encode : Columns m → Block (left m) (right m) 4
  label : Point m → Columns m → Label P

variable {P : Params} {m : ℕ}

def read (l : Label P) : ℕ → ℕ → ℕ
  | 0,j => if h : j < 16 then (l.1.val ⟨j,h⟩).val else 0
  | 1,j => if h : j < 8 then (l.2.1.val ⟨j,h⟩).val else 0
  | 2,j => if h : j < 4 then (l.2.2.1.val ⟨j,h⟩).val else 0
  | 3,j => if h : j < 2 then (l.2.2.2.val ⟨j,h⟩).val else 0
  | _,_ => 0

def modulus (P : Params) : ℕ → ℕ
  | 0 => P.a
  | 1 => P.b
  | 2 => P.c
  | 3 => P.d
  | _ => 1

/-- The suffix is used only for decoding. Every selected subset lies
in the prefix, so the tree may store zeros at the suffix positions. -/
def treeInput (P : Params) (x : Point m) : Input (left m) (right m) where
  a := Fin.append (fun i => x (Fin.cast (lengths m) i)) (fun _ : Fin 6 => 0)
  modulus := modulus P
  label := fun _ _ => 0

def labelled (x : Point m) (l : Label P) :=
  {treeInput P x with label := read l}

def prob (v : Columns m) : ℝ := ∏ i, mixture ClassicalMass.total base (v i)

theorem prob_nonneg (v : Columns m) : 0 ≤ prob v := by
  apply Finset.prod_nonneg
  intro i _
  unfold mixture
  refine mul_nonneg (base_pos _).le (div_nonneg ?_ ?_)
  · unfold ClassicalMass.ternary
    split_ifs <;> norm_num
  · apply Finset.sum_nonneg
    intro x _
    split
    · exact (base_pos x).le
    · exact le_rfl

variable (D : Plan P m)

def eligible (x : Point m) (v : Columns m) : Prop :=
  solves x (ClassicalMass.total ∘ v) ∧ D.typical v ∧
  supported (treeInput P x) (D.encode v) ∧
  prescribed (labelled x (D.label x v)) (D.encode v)

def weight (x : Point m) (v : Columns m) : ℝ :=
  if eligible D x v then prob v else 0

theorem eligible_of_pos (x : Point m) (v : Columns m) (h : 0 < weight D x v) :
    eligible D x v := by
  by_contra he
  simp [weight, he] at h

theorem discard (x : Point m) : mass (weight D x) ≤
    solvedWeight x ClassicalMass.total (mixture ClassicalMass.total base) := by
  apply Finset.sum_le_sum
  intro v _
  unfold weight
  by_cases h : eligible D x v
  · rw [ite_eq_left h, ite_eq_left h.1]
    exact le_rfl
  · rw [ite_eq_right h]
    split
    · exact prob_nonneg v
    · exact le_rfl

def trial (q : Point (m+6)) : Trial (Prefix P m) (Columns m) (Label P) where
  w u := weight D (sample P q u)
  label u := D.label (sample P q u)
  work u l := (root (labelled (sample P q u) l)).peak
  law _ _ := 1 / Fintype.card (Label P)
  raw u := solvedWeight (sample P q u) ClassicalMass.total (mixture ClassicalMass.total base)
  τ := 1 / (20 * (population m : ℝ))
  cap := D.cap
  weight_pos u v := by unfold weight; split; exact prob_nonneg v; exact le_rfl
  work_pos _ _ := Nat.cast_nonneg _
  law_pos _ _ := by positivity
  law_total _ := by
    let _ : Nonempty (Label P) := ⟨(pack P.a P.b P.c P.d).symm default⟩
    have hc : (0:ℝ) < Fintype.card (Label P) := Nat.cast_pos.mpr Fintype.card_pos
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']
  discard_pos u := discard D (sample P q u)
  scale_pos := by unfold population; positivity
  cap_pos := Nat.cast_pos.mpr D.cap_pos

def treeModel (q : Point (m+6)) : Model (left m) (right m) (trial D q) where
  input u := treeInput P (sample P q u)
  read := read
  matrix := D.encode
  cap := D.cap
  cap_eq := rfl
  work_le _ _ := le_rfl
  exact_on_support u v h := (eligible_of_pos D (sample P q u) v h).2.2.1
  label_on_support u v h := (eligible_of_pos D (sample P q u) v h).2.2.2

def success (x : Point m) (l : Label P) : Prop :=
  ∃ b ∈ capped (labelled x l) D.cap, collision (labelled x l) b

theorem contract (q : Point (m+6)) : Contract P (success D) q (trial D q) where
  scale := rfl
  raw _ := rfl
  witness u l v hw hl hc := ⟨D.encode v, (treeModel D q).positive_hit u l v hw hl hc⟩

/-- The selected positions are valid indices in the original input. -/
def answer (x : Block (left m) (right m) 4) (s : ℤ) : Finset (Fin (m+6)) :=
  (positions (ClassicalTree.total 4 x) s).map
    (finCongr (congrArg (fun n => n+6) (lengths m))).toEmbedding

theorem answer_sum (a : Point (m+6)) (l : Label P)
    (x : Block (left m) (right m) 4) (s : ℤ) :
    ∑ i ∈ answer x s, a i =
      ∑ i ∈ positions (ClassicalTree.total 4 x) s, (labelled (first a) l).a i := by
  simp only [answer, positions, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  change a _ = Fin.append (fun j => first a (Fin.cast (lengths m) j))
    (fun _ : Fin 6 => 0) (Fin.castAdd 6 i)
  rw [Fin.append_left]
  rfl

/-- A successful search gives an exact collision on the original list,
including when the seed weights are nonzero. -/
theorem recover_input (a : Point (m+6)) (h : ¬ failed P (success D) a) :
    ∃ x ∈ capped (labelled (first a) (decode P.a P.b P.c P.d (lastSix a))) D.cap,
      Disjoint (answer x 1) (answer x (-1)) ∧ answer x 1 ≠ answer x (-1) ∧
      ∑ i ∈ answer x 1, a i = ∑ i ∈ answer x (-1), a i := by
  obtain ⟨x, hx, hd, hn, he⟩ := not_not.mp h
  refine ⟨x, hx, (Finset.disjoint_map _).mpr hd, mt Finset.map_inj.mp hn, ?_⟩
  let l := decode P.a P.b P.c P.d (lastSix a)
  rw [answer_sum a l, answer_sum a l]
  exact he

/-- Conditional legal-input theorem for the binary tree with deterministic
mixed-radix labels, peak cap, support and entropy tests, and exact recovery.
The analytic obligations are uniform bounds on the three displayed quantities
and the asymptotic side-length condition. -/
theorem matrix_search_limit (Q : ℕ → Params) (plans : ∀ m : ℕ, Plan (Q m) m)
    (waste variance work : ℕ → ℝ)
    (hw : Tendsto waste atTop (𝓝 0)) (hv : Tendsto variance atTop (𝓝 0))
    (ho : Tendsto work atTop (𝓝 0))
    (hside : ∀ᶠ m in atTop, ∀ i, side (Q m) m i * (m+6)^4 ≤ budget m)
    (hbox : ∀ᶠ m in atTop, ∀ q ∈ boxes (side (Q m) m) (budget m),
      (trial (plans m) q).waste ≤ waste m ∧
      (trial (plans m) q).second ≤ variance m ∧
      (trial (plans m) q).overflow ≤ work m) :
    Tendsto (fun m => fraction (fun a : Legal (m+6) (budget m) =>
      failed (Q m) (success (plans m)) a.val)) atTop (𝓝 0) := by
  apply legal_search_limit Q (fun m => success (plans m)) waste variance work
    hw hv ho hside
  filter_upwards [hbox] with m hm
  intro q hq
  exact ⟨Columns m, inferInstance, trial (plans m) q, contract (plans m) q, hm q hq⟩

end
end PESS.ClassicalBridge.Matrices

#print axioms PESS.ClassicalBridge.Matrices.discard
#print axioms PESS.ClassicalBridge.Matrices.treeModel
#print axioms PESS.ClassicalBridge.Matrices.contract
#print axioms PESS.ClassicalBridge.Matrices.matrix_search_limit

#print axioms PESS.ClassicalBridge.Matrices.recover_input
