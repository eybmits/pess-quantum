import Matrices
import Discard

/-!
# Work of the concrete sixteen-row joins

For each candidate, two accepting assignments must agree at all descendants.
Encode the remaining coordinates after dropping an unused anchor per level.
This counts fibers without any independence assumption between candidates.
-/

namespace PESS.ClassicalBridge.Matrices.Peak
open ClassicalTree ClassicalMass.Transfer ClassicalSurvival ClassicalSurvival.SixSeed
open Classical Finset
noncomputable section
set_option maxHeartbeats 1500000

theorem compress (p n s w : ℕ) [NeZero p] (hw : w < n) (hs : s + w ≤ n) :
    ∃ f : Balanced (Fin n) (Fin p) → Fin (p ^ (n - 1 - w)),
      ∀ x y, f x = f y →
      (∀ i : Fin n, s ≤ i.val → i.val < s + w → x.val i = y.val i) → x = y := by
  let e : Fin w ↪ Fin n :=
    ⟨fun i => ⟨s + i.val, by omega⟩, by
      intro i j h
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let S := univ.map e
  have hc : S.card = w := by simp [S]
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset (Fin n)).card by simpa [hc])
  let T := univ \ insert a S
  have hT : Fintype.card (↥T → Fin p) = p ^ (n - 1 - w) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    unfold T
    rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem ha,
      card_univ, Fintype.card_fin, hc]
    congr 1
    omega
  let F := Fintype.equivFinOfCardEq hT
  refine ⟨fun x => F (fun i => x.val i.val), ?_⟩
  intro x y heq hi
  apply (freeLabels a).injective
  funext i
  change x.val i.val = y.val i.val
  by_cases h : i.val ∈ S
  · obtain ⟨j, _, hj⟩ := mem_map.mp h
    have hu : s + j.val = i.val.val := congrArg Fin.val hj
    exact hi _ (by omega) (by omega)
  · have hm : i.val ∈ T := by simp [T, i.property, h]
    exact congrFun (F.injective heq) ⟨i.val,hm⟩

def width (k i : ℕ) := if i ≤ k then 2^(k-i) else 0

theorem width_succ (k i : ℕ) (h : i ≠ k+1) : width (k+1) i = 2 * width k i := by
  by_cases hi : i ≤ k
  · simp [width, hi, show i ≤ k+1 by omega, show k+1-i = k-i+1 by omega, pow_succ']
  · simp [width, hi, show ¬ i ≤ k+1 by omega]

variable {m : ℕ} {P : Params}

abbrev B (m k : ℕ) := Block (left m) (right m) k

theorem agree (x : Point m) (l r : Label P) (k j : ℕ) (v : B m k)
    (hl : residues (labelled x l) k j v) (hr : residues (labelled x r) k j v)
    (i n : ℕ) (lo : j * width k i ≤ n) (hi : n < j * width k i + width k i) :
    read l i n = read r i n := by
  induction k generalizing j with
  | zero =>
    have h : i = 0 := by
      by_contra hn
      simp [width, hn] at hi lo
    subst i
    simp [width] at lo hi
    have hn : n = j := by omega
    subst n
    rw [residues, agrees] at hl hr
    exact Int.ofNat_inj.mp (hl.symm.trans hr)
  | succ k ih =>
    rw [residues] at hl hr
    by_cases h : i = k+1
    · subst i
      simp [width] at lo hi
      have hn : n = j := by omega
      subst n
      exact Int.ofNat_inj.mp (hl.2.symm.trans hr.2)
    rw [width_succ k i h, ← Nat.mul_assoc, Nat.mul_comm j 2] at lo hi
    by_cases hc : n < 2*j * width k i + width k i
    · exact ih (2*j) v.1 hl.1.1 hr.1.1 lo hc
    · apply ih (2*j+1) v.2 hl.1.2 hr.1.2 <;> rw [Nat.add_mul, one_mul] <;> omega


def denom (P : Params) (k : ℕ) :=
  P.a ^ width k 0 * P.b ^ width k 1 * P.c ^ width k 2 * P.d ^ width k 3

theorem denom_pos (P : Params) (k : ℕ) : 0 < denom P k := by
  unfold denom
  have ha := NeZero.pos P.a
  have hb := NeZero.pos P.b
  have hc := NeZero.pos P.c
  have hd := NeZero.pos P.d
  positivity

theorem fiber (S : Finset (Label P)) (s w : ℕ → ℕ)
    (h₀ : w 0 < 16 ∧ s 0 + w 0 ≤ 16) (h₁ : w 1 < 8 ∧ s 1 + w 1 ≤ 8)
    (h₂ : w 2 < 4 ∧ s 2 + w 2 ≤ 4) (h₃ : w 3 < 2 ∧ s 3 + w 3 ≤ 2)
    (he : ∀ l ∈ S, ∀ r ∈ S, ∀ i n, i ≤ 3 → s i ≤ n → n < s i + w i →
      read l i n = read r i n) :
    S.card * (P.a ^ w 0 * P.b ^ w 1 * P.c ^ w 2 * P.d ^ w 3) ≤ Fintype.card (Label P) := by
  obtain ⟨f,hf⟩ := compress P.a 16 _ _ h₀.1 h₀.2
  obtain ⟨g,hg⟩ := compress P.b 8 _ _ h₁.1 h₁.2
  obtain ⟨h,hh⟩ := compress P.c 4 _ _ h₂.1 h₂.2
  obtain ⟨z,hz⟩ := compress P.d 2 _ _ h₃.1 h₃.2
  let code := fun l : ↥S => (f l.val.1, g l.val.2.1, h l.val.2.2.1, z l.val.2.2.2)
  have hc : Function.Injective code := by
    intro l r e
    have H := he l.val l.property r.val r.property
    simp only [code, Prod.mk.injEq] at e
    apply Subtype.ext
    refine Prod.ext (hf _ _ e.1 ?_) (Prod.ext (hg _ _ e.2.1 ?_)
      (Prod.ext (hh _ _ e.2.2.1 ?_) (hz _ _ e.2.2.2 ?_)))
    · intro i hi hj
      exact Fin.ext (by simpa [read, i.isLt] using H 0 i.val (by decide) hi hj)
    · intro i hi hj
      exact Fin.ext (by simpa [read, i.isLt] using H 1 i.val (by decide) hi hj)
    · intro i hi hj
      exact Fin.ext (by simpa [read, i.isLt] using H 2 i.val (by decide) hi hj)
    · intro i hi hj
      exact Fin.ext (by simpa [read, i.isLt] using H 3 i.val (by decide) hi hj)
  have H := Fintype.card_le_of_injective code hc
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at H
  refine (Nat.mul_le_mul_right _ H).trans ?_
  rw [card_labels]
  have ha := Nat.sub_add_cancel (show w 0 ≤ 16 - 1 by omega)
  have hb := Nat.sub_add_cancel (show w 1 ≤ 8 - 1 by omega)
  have hc' := Nat.sub_add_cancel (show w 2 ≤ 4 - 1 by omega)
  have hd := Nat.sub_add_cancel (show w 3 ≤ 2 - 1 by omega)
  apply le_of_eq
  conv_rhs =>
    rw [show (15:ℕ) = _ from ha.symm, show (7:ℕ) = _ from hb.symm,
      show (3:ℕ) = _ from hc'.symm, ← pow_one P.d, congrArg (fun z => P.d ^ z) (show (1:ℕ) = _ from hd.symm)]
  simp only [pow_add]
  ac_rfl

theorem proper_fiber (x : Point m) (k j : ℕ) (hk : k ≤ 3) (hj : j < 2^(4-k))
    (v : B m k) (S : Finset (Label P)) (hs : ∀ l ∈ S, residues (labelled x l) k j v) :
    S.card * denom P k ≤ Fintype.card (Label P) := by
  refine fiber S (fun i => j * width k i) (width k) ?_ ?_ ?_ ?_
    (fun l hl r hr i n _ => agree x l r k j v (hs l hl) (hs r hr) i n)
  all_goals
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl | rfl | rfl | rfl <;>
      norm_num [width] at hj ⊢ <;> omega

theorem root_fiber (x : Point m) (v : B m 4) (S : Finset (Label P))
    (hs : ∀ l ∈ S, prescribed (labelled x l) v) :
    S.card * Fintype.card (Label P) ≤ Fintype.card (Label P) := by
  let w (i : ℕ) := 2 * width 3 i - 1
  have he (l) (hl : l ∈ S) (r) (hr : r ∈ S) (i n : ℕ) (_ : i ≤ 3)
      (_ : 0 ≤ n) (hn : n < 0 + w i) : read l i n = read r i n := by
    by_cases h : n < width 3 i
    · exact agree x l r 3 0 v.1 (hs l hl).1 (hs r hr).1 i n (by simp) (by simpa)
    · unfold w at hn
      exact agree x l r 3 1 v.2 (hs l hl).2 (hs r hr).2 i n (by simpa using le_of_not_gt h)
        (by rw [one_mul]; omega)
  have f := fiber S (fun _ => 0) w (by decide) (by decide) (by decide) (by decide) he
  rw [card_labels]
  rw [card_labels] at f
  norm_num [w, width] at f
  exact f


/-- Label-independent candidates at a join, before this node's extra
test. Children have already passed every type test below the join. -/
def pool (m : ℕ) : (k : ℕ) → Finset (B m k)
  | 0 => half (left m) ×ˢ half (right m)
  | k+1 => let t := (pool m k).filter (passes k)
           t ×ˢ t

theorem pool_shape (k : ℕ) (v : B m k) :
    v ∈ (pool m k).filter (passes k) ↔ shape k v := by
  induction k with
  | zero => simp [pool, shape, half, passes]
  | succ k ih =>
    rw [mem_filter, pool, shape]
    simp only [mem_product, ih]

theorem pool_succ_card (m k : ℕ) :
    (pool m (k+1)).card = ((pool m k).filter (passes k)).card ^ 2 := by
  rw [pool, sq, card_product]

def pending (x : Point m) (l : Label P) (k j : ℕ) :=
  (pool m k).filter fun v => residues (labelled x l) k j v

theorem pending_zero (x : Point m) (l : Label P) (j : ℕ) :
    (search (labelled x l) 0 j).peak = (pending x l 0 j).card := by
  simp [search, join, pending, pool, residues]
  rfl

theorem pending_succ (x : Point m) (l : Label P) (k j : ℕ) :
    (search (labelled x l) (k+1) j).peak =
    max (pending x l (k+1) j).card
      (max (search (labelled x l) k (2*j)).peak (search (labelled x l) k (2*j+1)).peak) := by
  rw [search]
  unfold join
  dsimp only
  congr 2
  ext v
  have hs (y : B m k) : shape k y ↔ y ∈ pool m k ∧ passes k y := by rw [← pool_shape, mem_filter]
  simp only [hs, pending, pool, mem_filter, mem_product, mem_search, valid_iff, residues,
    agrees, wt_pair, and_assoc, and_left_comm, and_comm]

theorem mean_count {R L : Type} [Fintype L] [Nonempty L] (t : Finset R)
    (event : L → R → Prop) (n : ℕ) (hn : 0 < n)
    (hf : ∀ r ∈ t, (univ.filter fun l => event l r).card * n ≤ Fintype.card L) :
    avg (fun l => ((t.filter (event l)).card : ℝ)) ≤ t.card / (n:ℝ) := by
  have hp : (0:ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  have hn' := Nat.cast_pos (α:=ℝ) |>.mpr hn
  rw [avg, div_le_div_iff₀ hp hn']
  simp_rw [← Finset.sum_boole (s := t)]
  rw [sum_comm, sum_mul]
  calc
    _ ≤ ∑ _r ∈ t, (Fintype.card L : ℝ) := by
      apply sum_le_sum
      intro r hr
      rw [sum_boole]
      exact_mod_cast hf r hr
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem expected_node (P : Params) (x : Point m) (k j : ℕ)
    (hk : k ≤ 3) (hj : j < 2^(4-k)) :
    avg (fun l : Label P => ((pending x l k j).card : ℝ)) ≤
      (pool m k).card / (denom P k : ℝ) := by
  let _ : Nonempty (Label P) := ⟨(pack P.a P.b P.c P.d).symm default⟩
  apply mean_count (pool m k) (fun l v => residues (labelled x l) k j v) _ (denom_pos P k)
  exact fun v _ => proper_fiber x k j hk hj v _ (fun _ hl => (mem_filter.mp hl).2)


def subtreeCost (P : Params) (m : ℕ) : ℕ → ℝ
  | 0 => (pool m 0).card / (denom P 0 : ℝ)
  | k+1 => (pool m (k+1)).card / (denom P (k+1) : ℝ) + 2 * subtreeCost P m k

theorem max_three (a b c : ℕ) :
    (↑(max a (max b c)) : ℝ) ≤ a + ((b:ℝ) + c) := by
  exact_mod_cast (show max a (max b c) ≤ a + (b + c) by omega)

theorem expected_subtree (P : Params) (x : Point m) (k j : ℕ)
    (hk : k ≤ 3) (hj : j < 2^(4-k)) :
    avg (fun l : Label P => ((search (labelled x l) k j).peak : ℝ)) ≤
      subtreeCost P m k := by
  induction k generalizing j with
  | zero =>
    simp_rw [pending_zero]
    exact expected_node P x 0 j hk hj
  | succ k ih =>
    simp_rw [pending_succ]
    refine le_trans (avg_mono fun l => max_three _ _ _) ?_
    rw [avg_add, avg_add, subtreeCost, two_mul (subtreeCost P m k)]
    have hn : 2*j+1 < 2^(4-k) := by
      rw [show 4-k = (4-(k+1))+1 by omega, pow_succ]
      omega
    exact add_le_add (expected_node P x (k+1) j hk hj)
      (add_le_add (ih (2*j) (by omega) (by omega)) (ih (2*j+1) (by omega) hn))

def exactPool (P : Params) (x : Point m) :=
  (pool m 4).filter fun v => wt (treeInput P x) 4 v = 0

def generated (x : Point m) (l : Label P) :=
  (exactPool P x).filter (prescribed (labelled x l))

theorem pending_root (x : Point m) (l : Label P) :
    (root (labelled x l)).peak =
    max (generated x l).card
      (max (search (labelled x l) 3 0).peak (search (labelled x l) 3 1).peak) := by
  unfold root join
  dsimp only
  congr 2
  ext v
  simp only [mem_filter, mem_product, generated, exactPool, wt_pair _ 3, prescribed]
  rw [mem_search _ 3 0 v.1, mem_search _ 3 1 v.2, valid_iff, valid_iff]
  have hp : (v : B m 4) ∈ pool m 4 ↔ shape 3 v.1 ∧ shape 3 v.2 := by
    rw [pool, mem_product, pool_shape, pool_shape]
  rw [hp]
  simp only [wt, labelled, and_assoc, and_left_comm, and_comm]

theorem fixed_peak (P : Params) (x : Point m) :
    avg (fun l : Label P => ((root (labelled x l)).peak : ℝ)) ≤
      (exactPool P x).card / (Fintype.card (Label P) : ℝ) + 2 * subtreeCost P m 3 := by
  let _ : Nonempty (Label P) := ⟨(pack P.a P.b P.c P.d).symm default⟩
  simp_rw [pending_root]
  refine le_trans (avg_mono fun l => max_three _ _ _) ?_
  rw [avg_add, avg_add, two_mul]
  refine add_le_add ?_ (add_le_add (expected_subtree P x 3 0 (by decide) (by decide))
    (expected_subtree P x 3 1 (by decide) (by decide)))
  apply mean_count (exactPool P x) (fun l => prescribed (labelled x l)) _ Fintype.card_pos
  exact fun v _ => root_fiber x v _ (fun _ hl => (mem_filter.mp hl).2)


/-! ## Exact matches at the root and peak work over a full box -/

def differenceWord (v : B m 4) (i : Fin m) :=
  total 4 v (Fin.cast (lengths m).symm i)

def shift (P : Params) (q : Point (m+6)) (i : Fin m) : ℤ :=
  (P.U : ℤ) * (first q i : ℤ) + 1

theorem root_equation (q : Point (m+6)) (u : Prefix P m) (v : B m 4) :
    wt (treeInput P (sample P q u)) 4 v = Box.dot (shift P q) (differenceWord v) u := by
  unfold wt dot Box.dot
  apply Fintype.sum_equiv (finCongr (lengths m))
  intro i
  simp only [treeInput, Fin.append_left, sample, entry, differenceWord, shift,
    finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  ring

def zeros (m : ℕ) := (pool m 4).filter fun v => differenceWord v = 0

theorem avg_sum {A X : Type} [Fintype A] (s : Finset X) (f : A → X → ℝ) :
    avg (fun a => ∑ x ∈ s, f a x) = ∑ x ∈ s, avg (fun a => f a x) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

theorem expected_exact (P : Params) (q : Point (m+6)) :
    avg (fun u : Prefix P m => ((exactPool P (sample P q u)).card : ℝ)) ≤
      (zeros m).card + (pool m 4).card / (P.U:ℝ) := by
  have aux (u : Prefix P m) : ((exactPool P (sample P q u)).card : ℝ) =
      ∑ v ∈ pool m 4, if Box.dot (shift P q) (differenceWord v) u = 0 then (1:ℝ) else 0 := by
    rw [sum_boole]
    unfold exactPool
    simp_rw [root_equation]
  simp_rw [aux]
  rw [avg_sum]
  calc
    _ ≤ ∑ v ∈ pool m 4, ((if differenceWord v = 0 then (1:ℝ) else 0) + 1 / P.U) := by
      apply sum_le_sum
      intro v _
      split
      · exact le_add_of_le_of_nonneg (by
          conv_rhs => rw [← avg_const (A := Prefix P m) 1]
          apply avg_mono
          intro u
          split <;> norm_num) (by positivity)
      · rename_i h
        rw [zero_add]
        exact Box.exact_fraction (shift P q) _ h P.U
    _ = _ := by
      rw [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      rfl

def workBound (P : Params) (m : ℕ) : ℝ :=
  ((zeros m).card + (pool m 4).card / (P.U:ℝ)) / Fintype.card (Label P) +
    2 * subtreeCost P m 3

/-- Finite bound for the actual peak observable. It is independent of
the box position, the analytical typical-set filter, and the encoding
of representations used to lower-bound success. -/
theorem overflow (D : Plan P m) (q : Point (m+6)) :
    (trial D q).overflow ≤ workBound P m / D.cap := by
  unfold Trial.overflow
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (avg_mono (fun u : Prefix P m => fixed_peak P (sample P q u))).trans ?_
  rw [avg_add, avg_const, avg_div]
  exact add_le_add_left (div_le_div_of_nonneg_right (expected_exact P q) (Nat.cast_nonneg _)) _

set_option pp.fullNames true
#print axioms compress
#print axioms agree
#print axioms fiber
#print axioms proper_fiber
#print axioms root_fiber
#print axioms pool_shape
#print axioms pool_succ_card
#print axioms expected_node
#print axioms expected_subtree
#print axioms fixed_peak
#print axioms root_equation
#print axioms expected_exact
#print axioms overflow

end
end PESS.ClassicalBridge.Matrices.Peak
