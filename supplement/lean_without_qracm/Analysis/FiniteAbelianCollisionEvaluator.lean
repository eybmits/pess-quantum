import Analysis.FiniteAbelianCollisionLiteral
import Analysis.FiniteAbelianDigitProgram

/-! Compute the group sum directly on the original list coordinates.
Each source list is scanned as literal instruction data before the
coordinate sum is reduced modulo its own invariant factor. -/
namespace PESS.FiniteAbelianCollision

open scoped BigOperators
open RawProgram RawWordLowering NumericSafeTrace FiniteAbelianCoefficients
set_option maxHeartbeats 85000
set_option maxRecDepth 3500

variable {k m : ℕ} (q : Fin k → ℕ) [∀ j, NeZero (q j)]
variable (d : Fin m → ℕ) (a : ∀ i, Fin (d i) → Group q)

def entries (j : Fin k) (i : Fin m) : List (ℤ × ℤ) :=
  (List.finRange (d i)).map fun x => (x.val, (a i x j).val)

theorem entries_value (j : Fin k) (i : Fin m) (x : Fin (d i)) :
    ((entries q d a j i).map (fun row => if (x.val:ℤ) = row.1 then row.2 else 0)).sum =
      (a i x j).val := by
  simp only [entries,List.map_map]
  rw [←List.ofFn_eq_map,List.sum_ofFn]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hxy
    have ne : (x.val:ℤ) ≠ y.val := fun e => hxy.symm (Fin.ext (Int.ofNat_inj.mp e))
    simp [ne]
  · simp

def sumLists (j : Fin k) : List (Fin m) → {n : ℕ} → (Fin m → Fin n) → Fin n → Build n Fin
  | [],_,_,acc => .pure acc
  | i::is,_,reg,acc =>
    let step := literalScan (entries q d a j i) (reg i) acc
    step.append (sumLists j is (fun x => Fin.castLE step.code.le (reg x)) step.result)

theorem sum_lists_value (j : Fin k) (is : List (Fin m)) {n : ℕ} (reg : Fin m → Fin n) (acc : Fin n)
    (v : Fin n → ℤ) (x : ∀ i, Fin (d i)) (data : ∀ i, v (reg i) = (x i).val) :
    let run := sumLists q d a j is reg acc
    run.code.eval v run.result = v acc+(is.map fun i => ((a i (x i) j).val:ℤ)).sum := by
  induction is generalizing n with
  | nil => simp [sumLists,Build.pure,Program.eval]
  | cons i is ih =>
    let step := literalScan (entries q d a j i) (reg i) acc
    have tail := ih (fun x => Fin.castLE step.code.le (reg x)) step.result (step.code.eval v)
      (fun r => (Program.eval_prefix ..).trans (data r))
    dsimp only at tail
    simp only [sumLists,Build.append,Program.eval_append,List.map_cons,List.sum_cons]
    rw [tail,literal_scan_value,data i,entries_value,Int.add_assoc]

/-- Word width accommodates every literal index, the sum before
reduction, and the positive divisor for that coordinate. -/
noncomputable def scalarCap := (m+1)*(List.ofFn q).prod+(List.ofFn d).sum+2

omit [∀ j, NeZero (q j)] in
theorem scalar_cap_eq : scalarCap q d = (m+1)*(∏ j,q j)+(∑ i,d i)+2 := by
  simp [scalarCap,List.prod_ofFn,List.sum_ofFn]
noncomputable def width := (scalarCap q d).size+2

omit [∀ j, NeZero (q j)] in
theorem scalar_fits (z : ℕ) (h : z ≤ scalarCap q d) : SignedWord.Fits (width q d) (z:ℤ) := by
  apply fits_of_natAbs_le_pow (b:=(scalarCap q d).size) le_rfl
  exact h.trans (Nat.lt_size_self _).le

omit [∀ j, NeZero (q j)] in
theorem radix_le_cap (i : Fin m) : d i ≤ scalarCap q d := by
  have one : d i ≤ ∑ j,d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
  rw [scalar_cap_eq]
  omega

private theorem factor_le_product (j : Fin k) : q j ≤ ∏ i,q i :=
  Nat.le_of_dvd (Finset.prod_pos fun i _ => NeZero.pos (q i))
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))

private theorem sum_bound (j : Fin k) (x : ∀ i, Fin (d i)) :
    (∑ i,(a i (x i) j).val) ≤ scalarCap q d := by
  have h : (∑ i,(a i (x i) j).val) ≤ ∑ _ : Fin m, ∏ t,q t :=
    Finset.sum_le_sum (fun i _ => (a i (x i) j).val_lt.le.trans (factor_le_product q j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [scalar_cap_eq]
  exact h.trans ((Nat.mul_le_mul_right (∏ t,q t) (Nat.le_succ m)).trans
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))

omit [∀ j, NeZero (q j)] in
theorem sum_lists_safe (j : Fin k) (is : List (Fin m)) {n : ℕ} (reg : Fin m → Fin n) (acc : Fin n)
    (v : Fin n → ℤ) (x : ∀ i, Fin (d i)) (data : ∀ i, v (reg i) = (x i).val) :
    SafeTrace (width q d) (sumLists q d a j is reg acc).code v := by
  induction is generalizing n with
  | nil => trivial
  | cons i is ih =>
    let step := literalScan (entries q d a j i) (reg i) acc
    simp only [sumLists,Build.append,NumericSafeTrace.safe_append]
    refine ⟨literal_scan_safe _ _ _ _ ?_ ?_,ih _ _ _ (fun j => (Program.eval_prefix ..).trans (data j))⟩
    · rw [data i]
      exact scalar_fits q d (x i).val ((x i).isLt.le.trans (radix_le_cap q d i))
    · intro row mem
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
      exact scalar_fits q d u.val (u.isLt.le.trans (radix_le_cap q d i))

private def reduce {n : ℕ} (sum : Fin n) (p : ℕ) : Build n Fin :=
  ⟨n+2,.step (.const p) (.step (.remainder sum.castSucc (Fin.last n)) (.done _)),Fin.last (n+1)⟩

private theorem reduce_value {n : ℕ} (sum : Fin n) (p : ℕ) (v : Fin n → ℤ) :
    (reduce sum p).code.eval v (reduce sum p).result = v sum % p := by simp [reduce,Program.eval,Op.eval]

def coordinate (j : Fin k) {n : ℕ} (reg : Fin m → Fin n) : Build n Fin :=
  let zero := Build.emit (Op.const 0 : Op n)
  let sum := sumLists q d a j (List.finRange m) (fun i => Fin.castLE zero.code.le (reg i)) zero.result
  zero.append (sum.append (reduce sum.result (q j)))

private theorem unreduced_value (j : Fin k) (x : ∀ i, Fin (d i)) :
    ((∑ i, (a i (x i) j).val : ℕ) : ZMod (q j)) = FiniteAbelianExcess.value d a x j := by
  simp [FiniteAbelianExcess.value, Finset.sum_apply]

theorem coordinate_value (j : Fin k) {n : ℕ} (reg : Fin m → Fin n) (v : Fin n → ℤ)
    (x : ∀ i, Fin (d i)) (data : ∀ i, v (reg i) = (x i).val) :
    let run := coordinate q d a j reg
    run.code.eval v run.result = ((FiniteAbelianExcess.value d a x j).val:ℤ) := by
  let zero := Build.emit (Op.const 0 : Op n)
  have initialized (i : Fin m) : zero.code.eval v (Fin.castLE zero.code.le (reg i)) = (x i).val :=
    (Program.eval_prefix ..).trans (data i)
  have counted := sum_lists_value q d a j (List.finRange m) (fun i => Fin.castLE zero.code.le (reg i))
    zero.result (zero.code.eval v) x initialized
  let sum := sumLists q d a j (List.finRange m) (fun i => Fin.castLE zero.code.le (reg i)) zero.result
  have total : sum.code.eval (zero.code.eval v) sum.result = ((∑ i,(a i (x i) j).val:ℕ):ℤ) := by
    simpa only [sum,zero,Build.emit_value,Op.eval,zero_add,←List.ofFn_eq_map,List.sum_ofFn,Nat.cast_sum] using counted
  simp only [coordinate,Build.append,Program.eval_append]
  change (reduce sum.result (q j)).code.eval (sum.code.eval (zero.code.eval v)) (reduce sum.result (q j)).result = _
  rw [reduce_value,total,←unreduced_value q d a j x,ZMod.val_natCast,Int.natCast_mod]

theorem coordinate_safe (j : Fin k) {n : ℕ} (reg : Fin m → Fin n) (v : Fin n → ℤ)
    (x : ∀ i, Fin (d i)) (data : ∀ i, v (reg i) = (x i).val) :
    SafeTrace (width q d) (coordinate q d a j reg).code v := by
  let zero := Build.emit (Op.const 0 : Op n)
  let sum := sumLists q d a j (List.finRange m) (fun i => Fin.castLE zero.code.le (reg i)) zero.result
  have initialized (i : Fin m) : zero.code.eval v (Fin.castLE zero.code.le (reg i)) = (x i).val :=
    (Program.eval_prefix ..).trans (data i)
  have counted := sum_lists_value q d a j (List.finRange m) (fun i => Fin.castLE zero.code.le (reg i))
    zero.result (zero.code.eval v) x initialized
  have qcap : q j ≤ scalarCap q d := (factor_le_product q j).trans (by
    rw [scalar_cap_eq]
    exact (Nat.le_mul_of_pos_left (∏ t,q t) (Nat.succ_pos m)).trans
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  have qt := (scalar_fits q d (q j) qcap).2
  have qword : (q j:ℤ)<(2:ℤ)^width q d := qt.trans_le
    (pow_le_pow_right₀ (by decide) (Nat.sub_le ..))
  change SafeTrace (width q d) ((zero.code.append (sum.code.append (reduce sum.result (q j)).code))) v
  rw [NumericSafeTrace.safe_append,NumericSafeTrace.safe_append]
  refine ⟨by trivial,sum_lists_safe q d a j (List.finRange m) _ _ _ x initialized,?_⟩
  have total : sum.code.eval (zero.code.eval v) sum.result = ((∑ i,(a i (x i) j).val:ℕ):ℤ) := by
    simpa only [sum,zero,Build.emit_value,Op.eval,zero_add,←List.ofFn_eq_map,List.sum_ofFn,Nat.cast_sum] using counted
  simp only [reduce,SafeTrace,OpSafe,Op.eval,extend_old,extend_last,true_and,and_true,total]
  exact ⟨scalar_fits q d _ (sum_bound q d a j x),by exact_mod_cast NeZero.pos (q j),qword⟩
/-- The selected coordinate residue fits the same signed-word range. -/
theorem residue_fits (j : Fin k) (v : ZMod (q j)) : SignedWord.Fits (width q d) (v.val:ℤ) := by
  apply scalar_fits q d v.val
  have cap : (∏ t,q t) ≤ scalarCap q d := by
    rw [scalar_cap_eq]
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)).trans
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  exact v.val_lt.le.trans ((factor_le_product q j).trans cap)

omit [∀ j, NeZero (q j)] in
theorem sum_lists_steps (j : Fin k) (is : List (Fin m)) {n : ℕ} (reg : Fin m → Fin n) (acc : Fin n) :
    (sumLists q d a j is reg acc).code.steps = 9*(is.map d).sum := by
  induction is generalizing n with
  | nil => rfl
  | cons i is ih =>
    simp only [sumLists,Build.append,Program.steps_append,ih,literal_scan_steps,entries,List.length_map,
      List.length_finRange,List.map_cons,List.sum_cons,Nat.mul_add]

omit [∀ j, NeZero (q j)] in
theorem coordinate_steps (j : Fin k) {n : ℕ} (reg : Fin m → Fin n) :
    (coordinate q d a j reg).code.steps = 9*(List.ofFn d).sum+3 := by
  simp only [coordinate,Build.append,Program.steps_append,Build.emit,Program.single,Program.steps,
    sum_lists_steps,reduce,←List.ofFn_eq_map]
  omega


end PESS.FiniteAbelianCollision
