import Matrices
import Discard
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.ZMod.Defs

/-!
## From independent columns to an ordered binary tree

The encoding stores rows in order and splits each row between two half lists.
Every nonzero exact solution having a ternary total and passing the shape
tests prescribes a balanced array of labels. We bound the discarded mass
over a full box by an unconditioned product-law probability.
-/

namespace PESS.ClassicalBridge.Matrices.Encoding
open ClassicalMass ClassicalMass.Transfer ClassicalSurvival ClassicalTree
open Finset Filter Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {m : ℕ}

theorem trit_cases (x : Trit) : x.val = -1 ∨ x.val = 0 ∨ x.val = 1 := by
  simpa only [mem_insert, mem_singleton] using x.property

def digit (x : Trit) : Fin 3 :=
  ⟨(x.val+1).toNat, by
    have h := trit_cases x
    omega⟩

@[simp] theorem sign_digit (x : Trit) : sign (digit x) = x.val := by
  have h := trit_cases x
  unfold sign digit
  dsimp only
  omega

@[simp] theorem digit_ne_one (x : Trit) : digit x ≠ 1 ↔ x.val ≠ 0 := by
  rw [← sign_digit x]
  generalize digit x = y
  fin_cases y <;> norm_num [sign]

def leftEmb (m : ℕ) : Fin (left m) ↪ Fin m :=
  (Fin.castAddEmb (right m)).trans (finCongr (lengths m)).toEmbedding

def rightEmb (m : ℕ) : Fin (right m) ↪ Fin m :=
  ⟨fun i => (Fin.natAdd (left m) i).cast (lengths m), by
    intro i j h
    have h' := congrArg Fin.val h
    apply Fin.ext
    simpa using h'⟩

def row (c : Column) (j : ℕ) : Trit := c ⟨j%16, Nat.mod_lt _ (by decide)⟩

def symbol : (k j : ℕ) → Column → List (Fin 3)
  | 0,j,c => [digit (row c j)]
  | k+1,j,c => symbol k (2*j) c ++ symbol k (2*j+1) c

def node (v : Columns m) : (k j : ℕ) → Block (left m) (right m) k
  | 0,j => (fun i => digit (row (v (leftEmb m i)) j),
            fun i => digit (row (v (rightEmb m i)) j))
  | k+1,j => (node v k (2*j), node v k (2*j+1))

def encode (v : Columns m) := node v 4 0

theorem node_column (v : Columns m) (k j : ℕ) (i : Fin (left m + right m)) :
    column k (node v k j) i = symbol k j (v (Fin.cast (lengths m) i)) := by
  induction k generalizing j with
  | zero =>
    cases i using Fin.addCases with
    | left i => simp only [column, node, Fin.append_left]; rfl
    | right i => simp only [column, node, Fin.append_right]; rfl
  | succ k ih => simp only [column, node, symbol, ih]

/-- Transport the empirical test across the equality of the two lengths. -/
private theorem entropy_cast {n : ℕ} (e : n = m) (x : Fin m → List (Fin 3))
    (r : ℕ) (h : entropy x r) : entropy (fun i => x (Fin.cast e i)) r := by
  subst n
  exact h

theorem node_entropy (v : Columns m) (k j r : ℕ)
    (h : entropy (fun i => symbol k j (v i)) r) :
    entropy (column k (node v k j)) r := by
  have he : column k (node v k j) =
      fun i => symbol k j (v (Fin.cast (lengths m) i)) := funext (node_column v k j)
  rw [he]
  exact entropy_cast (lengths m) _ _ h

theorem shape_of_tests (v : Columns m)
    (hl : ∀ j < 16, sparse (fun i => digit (row (v (leftEmb m i)) j)))
    (hr : ∀ j < 16, sparse (fun i => digit (row (v (rightEmb m i)) j)))
    (hp : ∀ j < 8, entropy (fun i => symbol 1 j (v i)) 77131)
    (hq : ∀ j < 4, entropy (fun i => symbol 2 j (v i)) 153929) :
    shape 4 (encode v) := by
  have aux (k j : ℕ) (h : (j+1)*2^k ≤ 16) : shape k (node v k j) := by
    induction k generalizing j with
    | zero =>
      have hj : j < 16 := by simpa using h
      exact ⟨hl j hj, hr j hj⟩
    | succ k ih =>
      have ha : (2*j+1+1)*2^k = (j+1)*2^(k+1) := by ring
      have hb : (2*j+1)*2^k ≤ (2*j+1+1)*2^k := Nat.mul_le_mul_right _ (by omega)
      refine ⟨⟨ih _ (hb.trans (ha.le.trans h)), ih _ (ha.le.trans h)⟩, ?_⟩
      constructor
      · intro e
        have hk : k = 0 := by omega
        subst k
        exact node_entropy v 1 j _ (hp j (by omega))
      · intro e
        have hk : k = 1 := by omega
        subst k
        exact node_entropy v 2 j _ (hq j (by omega))
  exact aux 4 0 (by decide)

/-- Every value at a node is a sum over a consecutive range of leaves. -/
private theorem range_tree (f : ℕ → ℕ → ℤ)
    (pair : ∀ k j, f (k+1) j = f k (2*j) + f k (2*j+1)) (k d j : ℕ) :
    f (k+d) j = ∑ i ∈ range (2^d), f k (j * 2^d + i) := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, pair, ih, ih, pow_succ, Nat.mul_two, sum_range_add]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i _
      congr 1
      ring
    · apply sum_congr rfl
      intro i _
      congr 1
      ring

theorem total_root (v : Columns m) (i : Fin (left m + right m)) :
    ClassicalTree.total 4 (encode v) i =
      ClassicalMass.total (v (Fin.cast (lengths m) i)) := by
  let c := v (Fin.cast (lengths m) i)
  let f (k j : ℕ) := ClassicalTree.total k (node v k j) i
  have leaf (j : ℕ) : f 0 j = (row c j).val := by
    unfold f
    rw [← column_sum, node_column]
    simp [symbol, c]
  have pair (k j : ℕ) : f (k+1) j = f k (2*j) + f k (2*j+1) := rfl
  change f (0+4) 0 = ∑ j : Fin 16, (c j).val
  rw [range_tree f pair 0 4 0]
  simp only [zero_mul, zero_add, leaf]
  change (∑ i ∈ range 16, (row c i).val) = _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp [row, Nat.mod_eq_of_lt j.isLt]

theorem root_weight (P : Params) (x : Point m) (v : Columns m) :
    wt (treeInput P x) 4 (encode v) = ∑ i, ClassicalMass.total (v i) * (x i:ℤ) := by
  unfold wt ClassicalTree.dot
  apply Fintype.sum_equiv (finCongr (lengths m))
  intro i
  simp only [treeInput, Fin.append_left, total_root]
  rw [mul_comm]
  rfl

/-! ### Balanced labels -/

/-- The total weight of each level is the weight of the root. -/
theorem sum_level (P : Params) (x : Point m) (v : Columns m) (k d n : ℕ)
    (hd : k+d = 4) (hn : n = 2^d) :
    (∑ i : Fin n, wt (treeInput P x) k (node v k i.val)) =
      wt (treeInput P x) 4 (encode v) := by
  let f (k j : ℕ) := wt (treeInput P x) k (node v k j)
  have pair (k j : ℕ) : f (k+1) j = f k (2*j) + f k (2*j+1) :=
    wt_pair (treeInput P x) k (node v (k+1) j)
  change (∑ i : Fin n, f k i.val) = f 4 0
  rw [← hd, range_tree f pair k d 0, Fin.sum_univ_eq_sum_range, hn]
  simp only [zero_mul, zero_add]

section
open scoped Fin.CommRing
/-- Cast the integer weights to residues. Use the zero array if their sum
is nonzero modulo p. This fallback is irrelevant on exact solutions. -/
def balance (p n : ℕ) [NeZero p] (f : ℕ → ℤ) : Balanced (Fin n) (Fin p) :=
  if h : ∑ i : Fin n, (f i.val : Fin p) = 0 then ⟨fun i => f i.val, h⟩
  else ⟨fun _ => 0, by simp⟩

theorem balance_apply (p n : ℕ) [NeZero p] (f : ℕ → ℤ)
    (hf : ∑ i : Fin n, f i.val = 0) (j : Fin n) :
    ((balance p n f).val j).val = (f j.val % (p:ℤ)).toNat := by
  have he : ∑ i : Fin n, (f i.val : Fin p) = 0 := by
    rw [← Int.cast_sum, hf, Int.cast_zero]
  rw [balance, dite_eq_left he]
  exact Fin.val_intCast _

end
def levels (P : Params) (x : Point m) (v : Columns m) (k p n : ℕ) [NeZero p] :
    Balanced (Fin n) (Fin p) :=
  balance p n (fun j => wt (treeInput P x) k (node v k j))

def labels (P : Params) (x : Point m) (v : Columns m) : Label P :=
  (levels P x v 0 P.a 16, levels P x v 1 P.b 8,
    levels P x v 2 P.c 4, levels P x v 3 P.d 2)

private theorem level_weight (P : Params) (x : Point m) (v : Columns m)
    (hw : wt (treeInput P x) 4 (encode v) = 0)
    (k d n p : ℕ) [NeZero p] (hd : k+d = 4) (hn : n = 2^d) (j : ℕ) (hj : j < n) :
    wt (treeInput P x) k (node v k j) % (p:ℤ) =
      ((levels P x v k p n).val ⟨j,hj⟩).val := by
  unfold levels
  rw [balance_apply _ _ _ ((sum_level P x v k d n hd hn).trans hw)]
  exact (Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne p))).symm

theorem agrees_node (P : Params) (x : Point m) (v : Columns m)
    (hw : wt (treeInput P x) 4 (encode v) = 0)
    (k j : ℕ) (hk : k < 4) (hj : (j+1)*2^k ≤ 16) :
    agrees (labelled x (labels P x v)) k j (node v k j) := by
  have h (n p d : ℕ) [NeZero p] (hd : k+d = 4) (hn : n = 2^d) (hj' : j < n) :=
    level_weight P x v hw k d n p hd hn j hj'
  unfold agrees
  change wt (treeInput P x) k (node v k j) % (modulus P k : ℤ) =
    read (labels P x v) k j
  interval_cases k
  · have h₀ : j < 16 := by omega
    simp only [modulus, labels, read, dite_eq_left h₀]
    exact h 16 P.a 4 rfl rfl h₀
  · have h₁ : j < 8 := by omega
    simp only [modulus, labels, read, dite_eq_left h₁]
    exact h 8 P.b 3 rfl rfl h₁
  · have h₂ : j < 4 := by omega
    simp only [modulus, labels, read, dite_eq_left h₂]
    exact h 4 P.c 2 rfl rfl h₂
  · have h₃ : j < 2 := by omega
    simp only [modulus, labels, read, dite_eq_left h₃]
    exact h 2 P.d 1 rfl rfl h₃

theorem labels_prescribed (P : Params) (x : Point m) (v : Columns m)
    (hs : solves x (ClassicalMass.total ∘ v)) :
    prescribed (labelled x (labels P x v)) (encode v) := by
  have hw : wt (treeInput P x) 4 (encode v) = 0 := (root_weight P x v).trans hs.2
  have aux (k j : ℕ) (hk : k < 4) (hj : (j+1)*2^k ≤ 16) :
      residues (labelled x (labels P x v)) k j (node v k j) := by
    induction k generalizing j with
    | zero => exact agrees_node P x v hw 0 j hk hj
    | succ k ih =>
      have ha : (2*j+1+1)*2^k = (j+1)*2^(k+1) := by ring
      have hb : (2*j+1)*2^k ≤ (2*j+1+1)*2^k := Nat.mul_le_mul_right _ (by omega)
      exact ⟨⟨ih _ (by omega) (hb.trans (ha.le.trans hj)),
        ih _ (by omega) (ha.le.trans hj)⟩, agrees_node P x v hw _ j hk hj⟩
  exact ⟨aux 3 0 (by decide) (by decide), aux 3 1 (by decide) (by decide)⟩


/-! ### Eligibility of exact solutions -/

theorem root_ternary (v : Columns m) (hp : 0 < prob v) :
    ClassicalTree.ternary (ClassicalTree.total 4 (encode v)) := by
  intro i
  rw [total_root]
  let j := Fin.cast (lengths m) i
  by_contra he
  have h : ¬ (ClassicalMass.total (v j) = -1 ∨
      ClassicalMass.total (v j) = 0 ∨ ClassicalMass.total (v j) = 1) := he
  push Not at h
  have hz : mixture ClassicalMass.total base (v j) = 0 := by
    simp [mixture, ClassicalMass.ternary, h]
  exact hp.ne' (prod_eq_zero (mem_univ j) hz)

theorem supported_of_shape (P : Params) (x : Point m) (v : Columns m)
    (hs : solves x (ClassicalMass.total ∘ v)) (hp : 0 < prob v)
    (hshape : shape 4 (encode v)) : supported (treeInput P x) (encode v) := by
  refine ⟨hshape.1, (root_weight P x v).trans hs.2, root_ternary v hp, ?_⟩
  intro h
  apply hs.1
  funext j
  obtain ⟨i,rfl⟩ := (finCongr (lengths m)).surjective j
  exact (total_root v i).symm.trans (congrFun h i)

/-- The only analytical choice left in this plan is the typical set. -/
def plan (P : Params) (cap : ℕ) (hc : 0 < cap) (typical : Columns m → Prop) :
    Plan P m where
  cap := cap
  cap_pos := hc
  typical := typical
  encode := encode
  label := labels P

theorem eligible_of_shape (P : Params) (cap : ℕ) (hc : 0 < cap)
    (typical : Columns m → Prop) (x : Point m) (v : Columns m)
    (hs : solves x (ClassicalMass.total ∘ v)) (hp : 0 < prob v)
    (ht : typical v) (hshape : shape 4 (encode v)) :
    eligible (plan P cap hc typical) x v :=
  ⟨hs, ht, supported_of_shape P x v hs hp hshape, labels_prescribed P x v hs⟩

end
end PESS.ClassicalBridge.Matrices.Encoding

#print axioms PESS.ClassicalBridge.Matrices.Encoding.node_column
#print axioms PESS.ClassicalBridge.Matrices.Encoding.shape_of_tests
#print axioms PESS.ClassicalBridge.Matrices.Encoding.total_root
#print axioms PESS.ClassicalBridge.Matrices.Encoding.root_weight
#print axioms PESS.ClassicalBridge.Matrices.Encoding.sum_level
#print axioms PESS.ClassicalBridge.Matrices.Encoding.labels_prescribed
#print axioms PESS.ClassicalBridge.Matrices.Encoding.eligible_of_shape
