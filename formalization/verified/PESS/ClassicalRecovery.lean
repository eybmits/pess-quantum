module

public import PESS.ClassicalCoordinates
public import PESS.KernelLifting
public import PESS.CoreProductEncoding

@[expose] public section

/-!
# Counted classical recovery of the selected witnesses

These routines execute only after a search returns measured ranks. They
implement the compact boundary check, mixed-digit recombination, inverse
coordinate ordering, and both kernel-lifting formulas. Each is paired with
its concrete arithmetic trace and an equality to the existing output map.
-/

namespace PESS.ClassicalRecovery

open scoped BigOperators
open ClassicalCoordinates CarryCore KernelLifting CompactBoxSplit

set_option maxHeartbeats 1200000

variable {m : ℕ}

def combineCoordinate (i : Fin m) (h : ℕ) (u v : Fin m → ℕ) (j : Fin m) : Run ℕ :=
  if j < i then ⟨u j, [.compare, .read, .write]⟩
  else if j = i then ⟨u i + h * v i,
    [.compare, .compare, .read, .read, .multiply, .add, .write]⟩
  else ⟨v j, [.compare, .compare, .read, .write]⟩

theorem combineCoordinate_value (i : Fin m) (h : ℕ) (u v : Fin m → ℕ) (j : Fin m) :
    (combineCoordinate i h u v j).value = CompactBoxSplit.combine i h u v j := by
  unfold combineCoordinate CompactBoxSplit.combine
  split_ifs <;> rfl

theorem combineCoordinate_cost (i : Fin m) (h : ℕ) (u v : Fin m → ℕ) (j : Fin m) :
    (combineCoordinate i h u v j).cost ≤ 7 := by
  unfold combineCoordinate
  split_ifs <;> norm_num [Run.cost]

def combine (i : Fin m) (h : ℕ) (u v : Fin m → ℕ) : Run (Fin m → ℕ) :=
  collect (combineCoordinate i h u v)

theorem combine_value (i : Fin m) (h : ℕ) (u v : Fin m → ℕ) :
    (combine i h u v).value = CompactBoxSplit.combine i h u v :=
  funext (combineCoordinate_value i h u v)

theorem combine_cost (i : Fin m) (h : ℕ) (u v : Fin m → ℕ) :
    (combine i h u v).cost ≤ 7 * m := by
  simpa [combine, Nat.mul_comm] using collect_cost_le (combineCoordinate i h u v) 7
    (combineCoordinate_cost i h u v)

/-- Validate the truncated crossing digit, then materialize the full witness. -/
def compactDecode (d : Fin m → ℕ) (i : Fin m) (h : ℕ)
    (uv : LowDigits d i h × Right d i h) : Run (Option (DigitBox d)) :=
  let guardTrace : List Operation := [.read, .read, .read, .multiply, .add, .read, .compare]
  if hb : uv.1.val i + h * uv.2.val i < d i then
    let out := combine i h uv.1.val uv.2.val
    ⟨some ⟨out.value, by rw [combine_value]; exact combine_valid d i h uv.1 uv.2 hb⟩,
      guardTrace ++ out.trace ++ [.write]⟩
  else ⟨none, guardTrace ++ [.write]⟩

theorem compactDecode_correct (d : Fin m → ℕ) (i : Fin m) (h : ℕ)
    (uv : LowDigits d i h × Right d i h) :
    (compactDecode d i h uv).value = CompactBoxSplit.decode d i h uv := by
  unfold compactDecode CompactBoxSplit.decode
  split_ifs with hb
  · apply congrArg some
    apply Subtype.ext
    exact combine_value i h uv.1.val uv.2.val
  · rfl

theorem compactDecode_cost (d : Fin m → ℕ) (i : Fin m) (h : ℕ)
    (uv : LowDigits d i h × Right d i h) :
    (compactDecode d i h uv).cost ≤ 7 * m + 8 := by
  have hc := combine_cost i h uv.1.val uv.2.val
  unfold compactDecode
  split_ifs <;>
    simp only [Run.cost, List.length_append, List.length_cons, List.length_nil] at * <;> omega

def compactPair (d : Fin m → ℕ) (i : Fin m) (h : ℕ)
    (uv xy : LowDigits d i h × Right d i h) : Run (Option (DigitBox d × DigitBox d)) :=
  let first := compactDecode d i h uv
  let second := compactDecode d i h xy
  ⟨first.value.bind (fun x => second.value.map (fun y => (x, y))),
    first.trace ++ second.trace ++ [.write]⟩

theorem compactPair_correct (d : Fin m → ℕ) (i : Fin m) (h : ℕ)
    (uv xy : LowDigits d i h × Right d i h) :
    (compactPair d i h uv xy).value =
      (CompactBoxSplit.decode d i h uv).bind
        (fun x => (CompactBoxSplit.decode d i h xy).map (fun y => (x, y))) := by
  simp only [compactPair, compactDecode_correct]

theorem compactPair_cost (d : Fin m → ℕ) (i : Fin m) (h : ℕ)
    (uv xy : LowDigits d i h × Right d i h) :
    (compactPair d i h uv xy).cost ≤ 14 * m + 17 := by
  have h₁ := compactDecode_cost d i h uv
  have h₂ := compactDecode_cost d i h xy
  simp only [compactPair, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

/-- The inverse coordinate permutation is an explicit finite-array read and
write loop. The supplied permutation is stored by the ordering stage. -/
def reorder (p : Equiv.Perm (Fin m)) (x : Fin m → ℕ) : Run (Fin m → ℕ) :=
  collect (fun j => ⟨x (p.symm j), [.read, .read, .write]⟩)

theorem reorder_correct (d : Fin m → ℕ) (p : Equiv.Perm (Fin m))
    (x : DigitBox (fun j => d (p j))) :
    (reorder p x.val).value = (StabilityReductions.undoOrder d p x).val := rfl

theorem reorder_cost (p : Equiv.Perm (Fin m)) (x : Fin m → ℕ) :
    (reorder p x).cost = 3 * m := by
  rw [reorder, collect_cost]
  simp [Run.cost, Nat.mul_comm]

def signedSum : List ℤ → Run ℤ
  | [] => ⟨0, []⟩
  | x :: xs =>
    let r := signedSum xs
    ⟨x + r.value, [.read] ++ r.trace ++ [.add, .write]⟩

theorem signedSum_value (xs : List ℤ) : (signedSum xs).value = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [signedSum, List.sum_cons, ih]

theorem signedSum_cost (xs : List ℤ) : (signedSum xs).cost = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [signedSum, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
    omega

def weighted (a : Fin m → ℤ) (x : Fin m → ℕ) : Run ℤ :=
  let terms : Run (Fin m → ℤ) := collect (fun j =>
    ⟨a j * (x j : ℤ), [.read, .read, .multiply, .write]⟩)
  let total := signedSum (List.ofFn terms.value)
  ⟨total.value, terms.trace ++ total.trace⟩

theorem weighted_value (a : Fin m → ℤ) (x : Fin m → ℕ) :
    (weighted a x).value = weightedSum a x := by
  simp only [weighted, signedSum_value, List.sum_ofFn, collect, weightedSum]

theorem weighted_cost (a : Fin m → ℤ) (x : Fin m → ℕ) :
    (weighted a x).cost = 7 * m := by
  simp only [weighted, Run.cost, List.length_append]
  have hc := collect_cost (fun j : Fin m =>
    (⟨a j * (x j : ℤ), [.read, .read, .multiply, .write]⟩ : Run ℤ))
  have hs := signedSum_cost (List.ofFn (fun j : Fin m => a j * (x j : ℤ)))
  simp only [Run.cost, List.length_ofFn, List.length_cons, List.length_nil,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hc hs
  change _ + (signedSum (List.ofFn (fun j : Fin m => a j * (x j : ℤ)))).trace.length = _
  rw [hc, hs]
  omega

/-- Both offset subtractions are evaluated explicitly; the branch selects
which values contribute to the carry. -/
def beforeCoordinate (d : Fin m → ℕ) (i j : Fin m) (s : ℕ) (k : Fin m) : Run ℕ :=
  let left := d i - s
  let middle := d k - 1
  ⟨(if k = i then left else 0) + (if i < k ∧ k < j then middle else 0),
    [.read, .subtract, .read, .subtract, .compare, .compare, .compare, .compare, .add, .write]⟩

theorem beforeCoordinate_value (d : Fin m → ℕ) (i j : Fin m) (s : ℕ) (k : Fin m) :
    (beforeCoordinate d i j s k).value = beforeOffset d i j s k := rfl

def before (d : Fin m → ℕ) (i j : Fin m) (s : ℕ) : Run (Fin m → ℕ) :=
  collect (beforeCoordinate d i j s)

theorem before_value (d : Fin m → ℕ) (i j : Fin m) (s : ℕ) :
    (before d i j s).value = beforeOffset d i j s := rfl

theorem before_cost (d : Fin m → ℕ) (i j : Fin m) (s : ℕ) :
    (before d i j s).cost = 10 * m := by
  rw [before, collect_cost]
  simp [beforeCoordinate, Run.cost, Nat.mul_comm]

def carryCoordinate (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (x : Fin m → ℕ) (z : Bool) (k : Fin m) : Run ℕ :=
  let offset := if z then (⟨if k = j then 1 else 0, [.compare, .write]⟩ : Run ℕ)
    else beforeCoordinate d i j s k
  ⟨x k + offset.value, [.compare] ++ offset.trace ++ [.read, .add, .write]⟩

theorem carryCoordinate_value (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (x : Fin m → ℕ) (z : Bool) (k : Fin m) :
    (carryCoordinate d i j s x z k).value = carryCoords d i j s x z k := by
  cases z <;> rfl

theorem carryCoordinate_cost (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (x : Fin m → ℕ) (z : Bool) (k : Fin m) :
    (carryCoordinate d i j s x z k).cost ≤ 14 := by
  cases z <;> norm_num [carryCoordinate, beforeCoordinate, Run.cost]

def carry (d : Fin m → ℕ) (i j : Fin m) (s : ℕ) (x : Fin m → ℕ) (z : Bool) :
    Run (Fin m → ℕ) := collect (carryCoordinate d i j s x z)

theorem carry_value (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (x : Fin m → ℕ) (z : Bool) :
    (carry d i j s x z).value = carryCoords d i j s x z :=
  funext (carryCoordinate_value d i j s x z)

theorem carryMap_correct (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (hd : ∀k, 2 ≤ d k) (hij : i < j) (hs : s ≤ d i)
    (x : LowDigits d i s × Bool) :
    (carry d i j s x.1.val x.2).value = (carryMap d i j s hd hij hs x).val :=
  carry_value d i j s x.1.val x.2

theorem carry_cost (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (x : Fin m → ℕ) (z : Bool) : (carry d i j s x z).cost ≤ 14 * m := by
  simpa [carry, Nat.mul_comm] using collect_cost_le (carryCoordinate d i j s x z) 14
    (carryCoordinate_cost d i j s x z)

def selector (a : Fin m → ℤ) (d : Fin m → ℕ) (i j : Fin m) (s : ℕ) : Run ℤ :=
  let offsets := before d i j s
  let total := weighted a offsets.value
  ⟨a j - total.value, offsets.trace ++ total.trace ++ [.read, .subtract, .write]⟩

theorem selector_value (a : Fin m → ℤ) (d : Fin m → ℕ) (i j : Fin m) (s : ℕ) :
    (selector a d i j s).value = selectorWeight a d i j s := by
  simp only [selector, weighted_value, before_value]
  rfl

theorem selector_cost (a : Fin m → ℤ) (d : Fin m → ℕ) (i j : Fin m) (s : ℕ) :
    (selector a d i j s).cost = 17 * m + 3 := by
  have hb := before_cost d i j s
  have hw := weighted_cost a (before d i j s).value
  simp only [selector, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def oriented (a : Fin m → ℤ) (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (x y : LowDigits d i s) : Run ((LowDigits d i s × Bool) × (LowDigits d i s × Bool)) :=
  let u := weighted a x.val
  let v := weighted a y.val
  let c := selector a d i j s
  let equal := decide (u.value = v.value)
  let shifted := decide (u.value + c.value = v.value)
  ⟨if equal then ((x, false), (y, false))
    else if shifted then ((x, true), (y, false)) else ((y, true), (x, false)),
    u.trace ++ v.trace ++ c.trace ++ [.compare, .add, .compare, .write, .write]⟩

theorem oriented_value (a : Fin m → ℤ) (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (x y : LowDigits d i s) :
    (oriented a d i j s x y).value = orientedCorePair a d i j s x y := by
  simp only [oriented, weighted_value, selector_value, decide_eq_true_eq]
  rfl

theorem oriented_cost (a : Fin m → ℤ) (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (x y : LowDigits d i s) : (oriented a d i j s x y).cost = 31 * m + 8 := by
  have hu := weighted_cost a x.val
  have hv := weighted_cost a y.val
  have hc := selector_cost a d i j s
  simp only [oriented, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def kernelCarry (a : Fin m → ℤ) (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (x y : LowDigits d i s) : Run ((Fin m → ℕ) × (Fin m → ℕ)) :=
  let p := oriented a d i j s x y
  let left := carry d i j s p.value.1.1.val p.value.1.2
  let right := carry d i j s p.value.2.1.val p.value.2.2
  ⟨(left.value, right.value), p.trace ++ left.trace ++ right.trace ++ [.write]⟩

theorem kernelCarry_correct (a : Fin m → ℤ) (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (hd : ∀k, 2 ≤ d k) (hij : i < j) (hs : s ≤ d i) (x y : LowDigits d i s) :
    (kernelCarry a d i j s x y).value =
      ((liftKernelPair a d i j s hd hij hs x y).1.val,
        (liftKernelPair a d i j s hd hij hs x y).2.val) := by
  simp only [kernelCarry, carry_value, oriented_value, liftKernelPair, carryMap]

theorem kernelCarry_cost (a : Fin m → ℤ) (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (x y : LowDigits d i s) : (kernelCarry a d i j s x y).cost ≤ 59 * m + 9 := by
  have hp := oriented_cost a d i j s x y
  have hl := carry_cost d i j s (oriented a d i j s x y).value.1.1.val
    (oriented a d i j s x y).value.1.2
  have hr := carry_cost d i j s (oriented a d i j s x y).value.2.1.val
    (oriented a d i j s x y).value.2.2
  simp only [kernelCarry, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def append (i : Fin m) (x : Fin m → ℕ) (r : ℕ) : Run (Fin m → ℕ) :=
  collect (fun j => ⟨x j + if j = i then r else 0, [.read, .compare, .add, .write]⟩)

theorem append_value (i : Fin m) (x : Fin m → ℕ) (r : ℕ) :
    (append i x r).value = appendPrefixCoords i x r := rfl

theorem append_cost (i : Fin m) (x : Fin m → ℕ) (r : ℕ) :
    (append i x r).cost = 4 * m := by
  rw [append, collect_cost]
  simp [Run.cost, Nat.mul_comm]

def kernelPrefix (a : Fin m → ℤ) (i : Fin m) (x y : Fin m → ℕ) :
    Run ((Fin m → ℕ) × (Fin m → ℕ)) :=
  let sx := weighted a x
  let sy := weighted a y
  let left := append i x (sy.value / a i).toNat
  let right := append i y (sx.value / a i).toNat
  ⟨(left.value, right.value), sx.trace ++ sy.trace ++
    [.read, .divide, .write, .read, .divide, .write] ++ left.trace ++ right.trace ++ [.write]⟩

theorem kernelPrefix_correct (a : Fin m → ℤ) (d : Fin m → ℕ) (i : Fin m)
    (hd : ∀j, 2 ≤ d j) (x y : LowDigits d i 1) (hc : 0 < a i)
    (hx0 : 0 ≤ weightedSum a x.val) (hy0 : 0 ≤ weightedSum a y.val)
    (hxd : weightedSum a x.val < (d i : ℤ) * a i)
    (hyd : weightedSum a y.val < (d i : ℤ) * a i) :
    (kernelPrefix a i x.val y.val).value =
      ((liftPrefixPair a d i hd x y hc hx0 hy0 hxd hyd).1.val,
        (liftPrefixPair a d i hd x y hc hx0 hy0 hxd hyd).2.val) := by
  simp only [kernelPrefix, append_value, weighted_value, liftPrefixPair, appendPrefix, quotientDigit]

theorem kernelPrefix_cost (a : Fin m → ℤ) (i : Fin m) (x y : Fin m → ℕ) :
    (kernelPrefix a i x y).cost = 22 * m + 7 := by
  have hx := weighted_cost a x
  have hy := weighted_cost a y
  have hl := append_cost i x ((weighted a y).value / a i).toNat
  have hr := append_cost i y ((weighted a x).value / a i).toNat
  simp only [kernelPrefix, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

end PESS.ClassicalRecovery
