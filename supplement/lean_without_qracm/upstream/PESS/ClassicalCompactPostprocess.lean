module

public import PESS.ClassicalFixedLookup
public import PESS.ClassicalRecovery
public import PESS.CompactWordKey
public import PESS.QuantumCompactSampler

@[expose] public section

/-!
# Counted captured compact witness recovery

This is the actual postmeasurement map: compute the right key, search the
captured array, read and decode the selected record, and validate the two
full witnesses.  Keys are computed from the records at each probe, so the
bound does not assume an uncharged table of precomputed keys.
-/

namespace PESS.ClassicalCompactPostprocess

open scoped BigOperators
open ClassicalCoordinates ClassicalRecovery CarryCore CompactBoxSplit KernelDomain

set_option maxHeartbeats 1500000

variable {m q : ℕ} [NeZero q]

def weightedNat (a x : Fin m → ℕ) : Run ℕ :=
  let terms : Run (Fin m → ℕ) := collect (fun j =>
    ⟨a j * x j, [.read, .read, .multiply, .write]⟩)
  let total := ClassicalCoordinates.sum (List.ofFn terms.value)
  ⟨total.value, terms.trace ++ total.trace⟩

theorem weightedNat_value (a x : Fin m → ℕ) :
    (weightedNat a x).value = ∑j, a j * x j := by
  simp only [weightedNat, sum_value, List.sum_ofFn, collect]

theorem weightedNat_cost (a x : Fin m → ℕ) : (weightedNat a x).cost = 7 * m := by
  have hc := collect_cost (fun j : Fin m =>
    (⟨a j * x j, [.read, .read, .multiply, .write]⟩ : Run ℕ))
  have hs := sum_cost (List.ofFn (fun j : Fin m => a j * x j))
  simp only [Run.cost, List.length_ofFn, List.length_cons, List.length_nil,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hc hs
  unfold weightedNat Run.cost
  rw [List.length_append]
  change _ + (ClassicalCoordinates.sum (List.ofFn (fun j : Fin m => a j * x j))).trace.length = _
  rw [hc, hs]
  omega

def modularValue (a : Fin m → ZMod q) (x : Fin m → ℕ) : Run ℕ :=
  let total := weightedNat (fun j => (a j).val) x
  ⟨total.value % q, total.trace ++ [.read, .remainder, .write]⟩

theorem modularValue_value (a : Fin m → ZMod q) (x : Fin m → ℕ) :
    (modularValue a x).value = (CompactBoxSplit.value a x).val := by
  have hc : ((weightedNat (fun j => (a j).val) x).value : ZMod q) =
      CompactBoxSplit.value a x := by
    rw [weightedNat_value, Nat.cast_sum]
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val, CompactBoxSplit.value, nsmul_eq_mul]
    apply Finset.sum_congr rfl
    intro j hj
    exact mul_comm _ _
  simpa only [modularValue, ZMod.val_natCast] using congrArg ZMod.val hc

theorem modularValue_cost (a : Fin m → ZMod q) (x : Fin m → ℕ) :
    (modularValue a x).cost = 7 * m + 3 := by
  have h := weightedNat_cost (fun j => (a j).val) x
  simp only [modularValue, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def rightWeightsRun (a : Fin m → ZMod q) (i : Fin m) (h : ℕ) : Run (Fin m → ZMod q) :=
  collect (fun j => ⟨if j = i then (((h * (a i).val) % q : ℕ) : ZMod q) else a j,
    [.compare, .read, .multiply, .remainder, .write]⟩)

theorem rightWeightsRun_value (a : Fin m → ZMod q) (i : Fin m) (h : ℕ) :
    (rightWeightsRun a i h).value = rightWeights a i h := by
  funext j
  simp only [rightWeightsRun, collect, rightWeights]
  split_ifs
  · simp [ZMod.natCast_mod, nsmul_eq_mul]
  · rfl

theorem rightWeightsRun_cost (a : Fin m → ZMod q) (i : Fin m) (h : ℕ) :
    (rightWeightsRun a i h).cost = 5 * m := by
  rw [rightWeightsRun, collect_cost]
  simp [Run.cost, Nat.mul_comm]

def rightKey (a : Fin m → ZMod q) (i : Fin m) (h : ℕ) (x : Fin m → ℕ) : Run ℕ :=
  let weights := rightWeightsRun a i h
  let result := modularValue weights.value x
  ⟨result.value, weights.trace ++ result.trace⟩

theorem rightKey_value (a : Fin m → ZMod q) (i : Fin m) (h : ℕ) (x : Fin m → ℕ) :
    (rightKey a i h x).value = (CompactBoxSplit.value (rightWeights a i h) x).val := by
  simp only [rightKey, modularValue_value, rightWeightsRun_value]

theorem rightKey_cost (a : Fin m → ZMod q) (i : Fin m) (h : ℕ) (x : Fin m → ℕ) :
    (rightKey a i h x).cost = 12 * m + 3 := by
  have hw := rightWeightsRun_cost a i h
  have hr := modularValue_cost (rightWeightsRun a i h).value x
  simp only [rightKey, Run.cost, List.length_append] at *
  omega

def targetKey (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (target : ZMod q) (x : Fin m → ℕ) : Run ℤ :=
  let rhs := rightKey a i h x
  ⟨((target.val + q - rhs.value) % q : ℕ),
    rhs.trace ++ [.read, .read, .add, .subtract, .remainder, .write]⟩

theorem targetKey_value (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (target : ZMod q) (x : Fin m → ℕ) :
    (targetKey a i h target x).value =
      ModularBoxSchedule.code (target - CompactBoxSplit.value (rightWeights a i h) x) := by
  have he := CompactWordKey.modular_difference target
    (CompactBoxSplit.value (rightWeights a i h) x).val
  simp only [Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val] at he
  simp only [targetKey, rightKey_value, ModularBoxSchedule.code, he]

theorem targetKey_cost (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (target : ZMod q) (x : Fin m → ℕ) :
    (targetKey a i h target x).cost = 12 * m + 9 := by
  have hr := rightKey_cost a i h x
  simp only [targetKey, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def recordKey (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (table : SortedDictionary.Prepared (LowDigits d i h)) (j : Fin table.data.size) : Run ℤ :=
  let result := modularValue a table.data[j].val
  ⟨result.value, [.read] ++ result.trace⟩

theorem recordKey_value (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (hh : 0 < h) (table : SortedDictionary.Prepared (LowDigits d i h)) (j : Fin table.data.size) :
    (recordKey d a i h table j).value =
      SortedDictionary.tableKey (fun l => ModularBoxSchedule.code ((split d a i h hh).leftKey l)) table j := by
  simp only [recordKey, modularValue_value, SortedDictionary.tableKey,
    ModularBoxSchedule.code, split]

theorem recordKey_cost (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (table : SortedDictionary.Prepared (LowDigits d i h)) (j : Fin table.data.size) :
    (recordKey d a i h table j).cost = 7 * m + 4 := by
  have hr := modularValue_cost a table.data[j].val
  simp only [recordKey, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def recover (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (table : SortedDictionary.Prepared (LowDigits d i h)) (target : ZMod q) (r : Right d i h) :
    Run (Option (DigitBox d)) :=
  let key := targetKey a i h target r.val
  let found := ClassicalFixedLookup.lookup (recordKey d a i h table) key.value
  let decoded : Run (Option (DigitBox d)) := match found.value.index with
    | none => ⟨none, [.write]⟩
    | some j =>
      let result := compactDecode d i h (table.data[j], r)
      ⟨result.value, [.read] ++ result.trace⟩
  ⟨decoded.value, key.trace ++ found.trace ++ decoded.trace⟩

theorem recover_correct (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (hh : 0 < h) (table : SortedDictionary.Prepared (LowDigits d i h))
    (target : ZMod q) (r : Right d i h) :
    (recover d a i h table target r).value =
      QuantumCompactSampler.capturedRecover (split d a i h hh) ModularBoxSchedule.code table target r := by
  simp only [recover, ClassicalFixedLookup.lookup_value, targetKey_value,
    recordKey_value d a i h hh, QuantumCompactSampler.capturedRecover, QuantumCompactAccess.query]
  let found := FixedLookup.lookup
    (SortedDictionary.tableKey (fun l => ModularBoxSchedule.code ((split d a i h hh).leftKey l)) table)
    (ModularBoxSchedule.code (target - CompactBoxSplit.value (rightWeights a i h) r.val))
  change (match found.index with
    | none => (⟨none, [.write]⟩ : Run (Option (DigitBox d)))
    | some j => let result := compactDecode d i h (table.data[j], r)
      (⟨result.value, [Operation.read] ++ result.trace⟩ : Run (Option (DigitBox d)))).value =
    (found.index.map (fun j => table.data[j])).bind (fun l => CompactBoxSplit.decode d i h (l, r))
  cases found.index with
  | none => rfl
  | some j => exact compactDecode_correct d i h (table.data[j], r)

theorem recover_cost (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (table : SortedDictionary.Prepared (LowDigits d i h)) (target : ZMod q) (r : Right d i h) :
    (recover d a i h table target r).cost ≤
      50 * (m + 1) * (table.data.size.log2 + 1) := by
  have hk := targetKey_cost a i h target r.val
  have hf := ClassicalFixedLookup.lookup_cost (recordKey d a i h table)
    (fun j => (recordKey_cost d a i h table j).le) (targetKey a i h target r.val).value
  have hd : (match (ClassicalFixedLookup.lookup (recordKey d a i h table)
      (targetKey a i h target r.val).value).value.index with
    | none => (⟨none, [.write]⟩ : Run (Option (DigitBox d)))
    | some j => let result := compactDecode d i h (table.data[j], r)
      (⟨result.value, [Operation.read] ++ result.trace⟩ : Run (Option (DigitBox d)))).cost ≤ 7 * m + 9 := by
    split
    · simp [Run.cost]
    · have h := compactDecode_cost d i h (table.data[‹Fin table.data.size›], r)
      simp only [Run.cost, List.length_append, List.length_cons, List.length_nil] at *
      omega
  simp only [recover, Run.cost, List.length_append] at hk hf hd ⊢
  nlinarith [Nat.zero_le (m * table.data.size.log2)]

def differences (x y : Fin m → ℕ) : List (Fin m) → Run Bool
  | [] => ⟨false, [.write]⟩
  | j :: js =>
    if x j = y j then
      let rest := differences x y js
      ⟨rest.value, [.read, .read, .compare, .write] ++ rest.trace⟩
    else ⟨true, [.read, .read, .compare, .write]⟩

theorem differences_value (x y : Fin m → ℕ) (js : List (Fin m)) :
    (differences x y js).value = true ↔ ∃j ∈ js, x j ≠ y j := by
  induction js with
  | nil => simp [differences]
  | cons j js ih =>
    unfold differences
    split_ifs with h
    · simp [ih, h]
    · simp [h]

theorem differences_cost (x y : Fin m → ℕ) (js : List (Fin m)) :
    (differences x y js).cost ≤ 4 * js.length + 1 := by
  induction js with
  | nil => simp [differences, Run.cost]
  | cons j js ih =>
    unfold differences
    split_ifs <;>
      simp only [Run.cost, List.length_append, List.length_cons, List.length_nil] at * <;> omega

def different (x y : Fin m → ℕ) : Run Bool := differences x y (List.finRange m)

theorem different_value (x y : Fin m → ℕ) : (different x y).value = true ↔ x ≠ y := by
  rw [different, differences_value]
  simp only [List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩ he
    exact hj (congrFun he j)
  · intro he
    by_contra! h
    exact he (funext h)

theorem different_cost (x y : Fin m → ℕ) : (different x y).cost ≤ 4 * m + 1 := by
  simpa only [different, List.length_finRange] using differences_cost x y (List.finRange m)

def validate (d : Fin m → ℕ) (a : Fin m → ZMod q) (x y : DigitBox d) :
    Run (Option (DigitBox d × DigitBox d)) :=
  let dx := different x.val y.val
  let vx := modularValue a x.val
  let vy := modularValue a y.val
  ⟨if dx.value = true ∧ vx.value = vy.value then some (x, y) else none,
    dx.trace ++ vx.trace ++ vy.trace ++ [.compare, .compare, .write]⟩

theorem validate_value (d : Fin m → ℕ) (a : Fin m → ZMod q) (x y : DigitBox d) :
    (validate d a x y).value =
      if x ≠ y ∧ CompactBoxSplit.value a x.val = CompactBoxSplit.value a y.val then some (x, y) else none := by
  have hv : (CompactBoxSplit.value a x.val).val = (CompactBoxSplit.value a y.val).val ↔
      CompactBoxSplit.value a x.val = CompactBoxSplit.value a y.val :=
    (ZMod.val_injective q).eq_iff
  have hn : x.val ≠ y.val ↔ x ≠ y := not_congr Subtype.val_inj
  simp only [validate, different_value, modularValue_value, hv, hn]

theorem validate_cost (d : Fin m → ℕ) (a : Fin m → ZMod q) (x y : DigitBox d) :
    (validate d a x y).cost ≤ 18 * m + 10 := by
  have hd := different_cost x.val y.val
  have hx := modularValue_cost a x.val
  have hy := modularValue_cost a y.val
  simp only [validate, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def recoverPair (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (table : SortedDictionary.Prepared (LowDigits d i h)) (target : ZMod q) (r s : Right d i h) :
    Run (Option (DigitBox d × DigitBox d)) :=
  let first := recover d a i h table target r
  let second := recover d a i h table target s
  let checked := match first.value, second.value with
    | some x, some y => validate d a x y
    | _, _ => ⟨none, [.write]⟩
  ⟨checked.value, first.trace ++ second.trace ++ [.compare, .compare] ++ checked.trace⟩

theorem recoverPair_correct (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (hh : 0 < h) (table : SortedDictionary.Prepared (LowDigits d i h))
    (target : ZMod q) (r s : Right d i h) :
    (recoverPair d a i h table target r s).value =
      QuantumCompactSampler.capturedRecoverPair (split d a i h hh)
        ModularBoxSchedule.code table target r s := by
  simp only [recoverPair, recover_correct d a i h hh,
    QuantumCompactSampler.capturedRecoverPair]
  cases h₁ : QuantumCompactSampler.capturedRecover (split d a i h hh)
    ModularBoxSchedule.code table target r <;>
    cases h₂ : QuantumCompactSampler.capturedRecover (split d a i h hh)
      ModularBoxSchedule.code table target s <;>
      simp only [validate_value, split] <;> rfl

theorem recoverPair_cost (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (table : SortedDictionary.Prepared (LowDigits d i h))
    (target : ZMod q) (r s : Right d i h) :
    (recoverPair d a i h table target r s).cost ≤
      150 * (m + 1) * (table.data.size.log2 + 1) := by
  have h₁ := recover_cost d a i h table target r
  have h₂ := recover_cost d a i h table target s
  have hc : (match (recover d a i h table target r).value,
      (recover d a i h table target s).value with
    | some x, some y => validate d a x y
    | _, _ => (⟨none, [.write]⟩ : Run (Option (DigitBox d × DigitBox d)))).cost ≤ 18 * m + 10 := by
    split
    · exact validate_cost d a _ _
    · simp [Run.cost]
  have hp : m + 1 ≤ (m + 1) * (table.data.size.log2 + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  simp only [Run.cost] at h₁ h₂
  cases hr : (recover d a i h table target r).value <;>
    cases hs : (recover d a i h table target s).value
  all_goals simp only [recoverPair, hr, hs, Run.cost, List.length_append,
    List.length_cons, List.length_nil]
  all_goals first | nlinarith | skip
  rename_i x y
  have hv := validate_cost d a x y
  simp only [Run.cost] at hv
  nlinarith

end PESS.ClassicalCompactPostprocess
