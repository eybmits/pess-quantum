import Likelihood

/-! Marginal laws on aligned blocks of the sixteen-row column. -/
namespace PESS.ClassicalBridge.Matrices.Typical

open ClassicalMass Concentration Encoding Finset Classical ColumnRates
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192


abbrev Vec (n : ℕ) := Fin n → Trit

def window (n o : ℕ) (x : Column) : Vec n := fun i => row x (o+i.val)

def bias (d : ℤ) := ternary d / fibre total base d

def tail (n : ℕ) (d : ℤ) := ∑ x : Vec (16-n), baseAt x * bias (d + totalAt x)

def blockLaw (n : ℕ) (d : ℤ) := independent n d * tail n d

theorem append_base {n m : ℕ} (x : Vec n) (y : Vec m) :
    baseAt (Fin.append x y) = baseAt x * baseAt y := by
  unfold baseAt
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem append_total {n m : ℕ} (x : Vec n) (y : Vec m) :
    totalAt (Fin.append x y) = totalAt x + totalAt y := by
  unfold totalAt
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem append_window (n m o : ℕ) (x : Column) :
    window (n + m) o x = Fin.append (window n o x) (window m (o+n) x) := by
  funext i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; rfl
  | right i =>
    rw [Fin.append_right]
    change row x (o + (n+i.val)) = row x (o+n+i.val)
    rw [add_assoc]

theorem window_sum (k j : ℕ) (x : Column) :
    sumValue k j x = totalAt (window (2^k) (j*2^k) x) := by
  induction k generalizing j with
  | zero => simp [sumValue, symbol, totalAt, window]
  | succ k ih =>
    have h : sumValue (k+1) j x = sumValue k (2*j) x + sumValue k (2*j+1) x := by
      simp only [sumValue, symbol, List.map_append, List.sum_append]
    rw [h, ih, ih, pow_succ, Nat.mul_two, append_window, append_total]
    rw [show 2*j*2^k = j*(2^k+2^k) by ring, show (2*j+1)*2^k = j*(2^k+2^k)+2^k by ring]

private theorem prefix_average {n : ℕ} (hn : n ≤ 16) (f : Vec n → ℝ) :
    average (fun c => f (window n 0 c)) law =
      ∑ x : Vec n, baseAt x * tail n (totalAt x) * f x := by
  let e := finCongr (show n+(16-n)=16 by omega)
  let a := (Fin.appendEquiv (α := Trit) n (16-n)).trans
    (Equiv.arrowCongr e (Equiv.refl Trit))
  unfold average
  rw [← a.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  unfold tail
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro y _
  have hw : window n 0 (a (x,y)) = x := by
    funext i
    change Fin.append x y (e.symm ⟨(0+i.val)%16, Nat.mod_lt _ (by decide)⟩) = x i
    rw [show e.symm ⟨(0+i.val)%16, Nat.mod_lt _ (by decide)⟩ = i.castAdd (16-n) from
      Fin.ext (by change (0+i.val)%16 = i.val; omega), Fin.append_left]
  have hb : base (a (x,y)) = baseAt (Fin.append x y) :=
    Equiv.prod_comp e.symm (fun i => tritWeight ((Fin.append x y) i).val)
  have ht : total (a (x,y)) = totalAt (Fin.append x y) :=
    Equiv.sum_comp e.symm (fun i => ((Fin.append x y) i).val)
  dsimp only
  rw [hw, law, mixture, ht, hb, append_base, append_total]
  unfold bias
  ring

theorem window_average {n : ℕ} (hn : n ≤ 16) (o : ℕ) (f : Vec n → ℝ) :
    average (fun c => f (window n o c)) law =
      ∑ x : Vec n, baseAt x * tail n (totalAt x) * f x := by
  let p := Equiv.addLeft (⟨o%16, Nat.mod_lt _ (by decide)⟩ : Fin 16)
  let e := Equiv.arrowCongr p.symm (Equiv.refl Trit)
  rw [← prefix_average hn f]
  unfold average
  rw [← Equiv.sum_comp e (fun c => law c * f (window n 0 c))]
  apply sum_congr rfl
  intro x _
  change law x * f (window n o x) = law (x ∘ p) * f (window n 0 (x ∘ p))
  rw [law_permute]
  have hw : window n o x = window n 0 (x ∘ p) := by
    funext i
    unfold window row
    rw [Function.comp_apply]
    apply congrArg x
    apply Fin.ext
    change (o+i.val)%16 = (o%16 + ((0+i.val)%16))%16
    omega
  rw [hw]

theorem sum_bounds {n : ℕ} (x : Vec n) : totalAt x ∈ Icc (-(n : ℤ)) n := by
  have hl := sum_le_sum (s := univ) (fun (i : Fin n) _ =>
    show (-1 : ℤ) ≤ (x i).val by have := trit_cases (x i); omega)
  have hu := sum_le_sum (s := univ) (fun (i : Fin n) _ =>
    show (x i).val ≤ (1 : ℤ) by have := trit_cases (x i); omega)
  rw [mem_Icc]
  simpa [totalAt] using And.intro hl hu

theorem sum_average {n : ℕ} (hn : n ≤ 16) (o : ℕ) (f : ℤ → ℝ) :
    average (fun c => f (totalAt (window n o c))) law =
      ∑ d ∈ Icc (-(n : ℤ)) n, blockLaw n d * f d := by
  rw [window_average hn o (fun x => f (totalAt x))]
  rw [← sum_fiberwise_of_maps_to (s := univ) (fun x _ => sum_bounds (n := n) x)]
  apply sum_congr rfl
  intro d _
  unfold blockLaw independent fibre
  rw [← sum_filter, sum_mul, sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

theorem ordered_at {B : Type} [DecidableEq B] (g : Column → B)
    {n : ℕ} (hn : n ≤ 16) (o : ℕ) (x : Column)
    (hg : ∀ y, g y = g x ↔ window n o y = window n o x) :
    marginal g law (g x) = baseAt (window n o x) * tail n (totalAt (window n o x)) := by
  unfold marginal
  simp_rw [hg]
  rw [window_average hn o (fun v => if v = window n o x then 1 else 0)]
  simp [mul_ite]

theorem sum_at {B : Type} [DecidableEq B] (g : Column → B)
    {n : ℕ} (hn : n ≤ 16) (o : ℕ) (x : Column)
    (hg : ∀ y, g y = g x ↔ totalAt (window n o y) = totalAt (window n o x)) :
    marginal g law (g x) = blockLaw n (totalAt (window n o x)) := by
  unfold marginal
  simp_rw [hg]
  rw [sum_average hn o (fun d => if d = totalAt (window n o x) then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', ite_eq_left (sum_bounds _)]

theorem double_average {n m : ℕ} (hn : n + m ≤ 16) (o : ℕ) (f : Vec n → Vec m → ℝ) :
    average (fun c => f (window n o c) (window m (o+n) c)) law =
      ∑ x : Vec n, ∑ y : Vec m, baseAt x * baseAt y * tail (n+m) (totalAt x + totalAt y) * f x y := by
  let g (v : Vec (n+m)) := f (fun i => v (Fin.castAdd m i)) (fun i => v (Fin.natAdd n i))
  have hg (x : Vec n) (y : Vec m) : g (Fin.append x y) = f x y := by
    simp only [g, Fin.append_left, Fin.append_right]
  have hw (c : Column) : f (window n o c) (window m (o+n) c) = g (window (n+m) o c) := by
    rw [append_window, hg]
  simp_rw [hw]
  rw [window_average hn o g, ← (Fin.appendEquiv (α := Trit) n m).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change baseAt (Fin.append x y) * tail _ (totalAt (Fin.append x y)) * g (Fin.append x y) = _
  rw [append_base, append_total, hg]

theorem double_at {B : Type} [DecidableEq B] (g : Column → B)
    {n m : ℕ} (hn : n + m ≤ 16) (o : ℕ) (x : Column)
    (hg : ∀ y, g y = g x ↔ totalAt (window n o y) = totalAt (window n o x) ∧
      totalAt (window m (o+n) y) = totalAt (window m (o+n) x)) :
    marginal g law (g x) =
      independent n (totalAt (window n o x)) * independent m (totalAt (window m (o+n) x)) *
        tail (n+m) (totalAt (window n o x) + totalAt (window m (o+n) x)) := by
  unfold marginal
  simp_rw [hg]
  rw [double_average hn o (fun u v =>
    if totalAt u = totalAt (window n o x) ∧ totalAt v = totalAt (window m (o+n) x) then 1 else 0)]
  unfold independent fibre
  rw [sum_mul, sum_mul]
  refine sum_congr rfl ?_
  intro u _
  rw [mul_sum, sum_mul]
  refine sum_congr rfl ?_
  intro v _
  by_cases hu : totalAt u = totalAt (window n o x) <;>
    by_cases hv : totalAt v = totalAt (window m (o+n) x) <;>
    simp [hu, hv]

/-- The suffix can complete the block to exactly three possible totals. -/
theorem tail_formula (n : ℕ) (d : ℤ) :
    tail n d = independent (16-n) (-d) * bias 0 +
      independent (16-n) (1-d) * bias 1 + independent (16-n) (-1-d) * bias (-1) := by
  unfold tail independent fibre
  rw [sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases h : d + totalAt y = 0
  · rw [h, ite_eq_left (show totalAt y = -d by omega),
      ite_eq_right (show totalAt y ≠ 1-d by omega), ite_eq_right (show totalAt y ≠ -1-d by omega)]
    ring
  by_cases h' : d + totalAt y = 1
  · rw [h', ite_eq_right (show totalAt y ≠ -d by omega),
      ite_eq_left (show totalAt y = 1-d by omega), ite_eq_right (show totalAt y ≠ -1-d by omega)]
    ring
  by_cases h'' : d + totalAt y = -1
  · rw [h'', ite_eq_right (show totalAt y ≠ -d by omega),
      ite_eq_right (show totalAt y ≠ 1-d by omega), ite_eq_left (show totalAt y = -1-d by omega)]
    ring
  simp [bias, ternary, h,h',h'', show totalAt y ≠ -d by omega,
    show totalAt y ≠ 1-d by omega, show totalAt y ≠ -1-d by omega]

def factor (t : Bool) (n : ℕ) (d : ℤ) := if t then tail n d else independent n d

def info (t : Bool) (n : ℕ) : ℝ :=
  -(∑ d ∈ Icc (-(n : ℤ)) n, blockLaw n d * Real.log (factor t n d))

set_option pp.fullNames true
#print axioms window_average
#print axioms double_at
#print axioms sum_at
#print axioms ordered_at
#print axioms tail_formula

end
end PESS.ClassicalBridge.Matrices.Typical
