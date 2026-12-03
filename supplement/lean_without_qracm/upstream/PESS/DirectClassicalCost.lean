module

public import PESS.DirectWordSemantics
public import PESS.FixedPredicateExecution
public import PESS.DirectBitBounds

@[expose] public section

/-! Executed classical key, captured-record preparation, and direct recovery costs. -/

namespace PESS.DirectClassicalCost

open scoped BigOperators
open CarryCore CompactBoxSplit CountingBitAdditive CountingBitSplit CountingBitBridge
open CountingResource DirectBitRank DirectBitBounds

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

/-- A cached list length is decremented, so every coefficient traversal has
constant work per visited place. -/
def coefficientAux : List (Bool × ℤ) → ℕ → ℕ → ℤ × ℕ
  | [], _, _ => (0, 1)
  | a :: rest, len, bit =>
      if bit < len - 1 then
        let r := coefficientAux rest (len - 1) bit
        (r.1, r.2 + 3)
      else if bit = len - 1 then (a.2, 3) else (0, 3)

theorem coefficientAux_output (places : List (Bool × ℤ)) (bit : ℕ) :
    (coefficientAux places places.length bit).1 = coefficient places bit := by
  induction places with
  | nil => rfl
  | cons a rest ih =>
      simp only [coefficientAux, coefficient, List.length_cons, Nat.add_sub_cancel]
      split_ifs <;> simp_all

theorem coefficientAux_work (places : List (Bool × ℤ)) (bit : ℕ) :
    (coefficientAux places places.length bit).2 ≤ 3 * places.length + 1 := by
  induction places with
  | nil => simp [coefficientAux]
  | cons a rest ih =>
      simp only [coefficientAux, List.length_cons, Nat.add_sub_cancel]
      split_ifs <;> simp only <;> omega

def coefficientWithCost (places : List (Bool × ℤ)) (bit : ℕ) : ℤ × ℕ :=
  let r := coefficientAux places places.length bit
  (r.1, r.2 + places.length)

theorem coefficient_output (places : List (Bool × ℤ)) (bit : ℕ) :
    (coefficientWithCost places bit).1 = coefficient places bit := coefficientAux_output places bit

theorem coefficient_work (places : List (Bool × ℤ)) (bit : ℕ) :
    (coefficientWithCost places bit).2 ≤ 4 * places.length + 1 := by
  have h := coefficientAux_work places bit
  change (coefficientAux places places.length bit).2 + places.length ≤ _
  omega

def bitValueWithCost (places : List (Bool × ℤ)) (start : ℕ) : ℕ → ℕ → ℤ × ℕ
  | 0, _ => (0, 1)
  | ell + 1, x =>
      let r := bitValueWithCost places start ell x
      let c := coefficientWithCost places (start + ell)
      (r.1 + if x.testBit ell then c.1 else 0, r.2 + c.2 + 4)

theorem bitValue_output (places : List (Bool × ℤ)) (start ell x : ℕ) :
    (bitValueWithCost places start ell x).1 =
      CompactBitSplit.bitValue ell (fun bit => coefficient places (start + bit)) x := by
  induction ell with
  | zero => simp [bitValueWithCost, CompactBitSplit.bitValue]
  | succ ell ih =>
      simp only [bitValueWithCost, coefficient_output, ih, CompactBitSplit.bitValue, Finset.sum_range_succ]

theorem bitValue_work (places : List (Bool × ℤ)) (start ell x : ℕ) :
    (bitValueWithCost places start ell x).2 ≤ ell * (4 * places.length + 5) + 1 := by
  induction ell with
  | zero => simp [bitValueWithCost]
  | succ ell ih =>
      have hc := coefficient_work places (start + ell)
      simp only [bitValueWithCost]
      nlinarith

def digitWithCost (program : Program) (j : Dim program) (x : ℕ) : ℤ × ℕ :=
  let d := digit program j
  let b := FixedPredicateExecution.encodeWithCost d.length x
  let v := FixedPredicateExecution.placeWithCost d b.1
  (v.1, b.2 + v.2 + j.val + d.length + 2)

theorem digit_output (program : Program) (j : Dim program) (x : ℕ) :
    (digitWithCost program j x).1 = digitFunction program j x := by
  simp only [digitWithCost, FixedPredicateExecution.place_output, FixedPredicateExecution.encode_output, digitFunction]

def descriptionSize (program : Program) : ℕ := (programBounds program).length + programBits program + 2

theorem description_pos (program : Program) : 2 ≤ descriptionSize program := by unfold descriptionSize; omega

theorem digit_work (program : Program) (j : Dim program) (x : ℕ) :
    (digitWithCost program j x).2 ≤ 10 * descriptionSize program := by
  have hp := FixedPredicateExecution.place_work (digit program j)
    (FixedPredicateExecution.encodeWithCost (digit program j).length x).1
  have hj := j.isLt
  have hl := digit_length program j
  simp only [digitWithCost, FixedPredicateExecution.encode_work]
  unfold descriptionSize
  omega

def leftKeyWithCost (program : Program) (i : Dim program) (k : ℕ) (l : Dim program → ℕ) : ℤ × ℕ :=
  let entries := fun j : Dim program =>
    if j < i then digitWithCost program j (l j)
    else if j = i then bitValueWithCost (digit program i) 0 k (l i) else (0, 1)
  (∑ j, (entries j).1, (∑ j, ((entries j).2 + 3)) + 1)

theorem leftKey_output (program : Program) (i : Dim program) (h k : ℕ)
    (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length) (l : LowDigits (radix program) i h) :
    (leftKeyWithCost program i k l.val).1 = (fixedSplit program i h k hh hk).leftKey l := by
  change _ = generalLeft (digitFunction program) i (CompactBitSplit.bitValue k (coefficient (digit program i))) l.val
  simp only [leftKeyWithCost, generalLeft]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> simp only [digit_output, bitValue_output, Nat.zero_add]

def rightKeyWithCost (program : Program) (i : Dim program) (k : ℕ) (r : Dim program → ℕ) : ℤ × ℕ :=
  let entries := fun j : Dim program =>
    if i < j then digitWithCost program j (r j)
    else if j = i then bitValueWithCost (digit program i) k ((digit program i).length - k) (r i) else (0, 1)
  (∑ j, (entries j).1, (∑ j, ((entries j).2 + 3)) + 1)

theorem rightKey_output (program : Program) (i : Dim program) (h k : ℕ)
    (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length) (r : Right (radix program) i h) :
    (rightKeyWithCost program i k r.val).1 = (fixedSplit program i h k hh hk).rightKey r := by
  change _ = generalRight (digitFunction program) i
    (CompactBitSplit.bitValue ((digit program i).length - k) (fun j => coefficient (digit program i) (k + j))) r.val
  simp only [rightKeyWithCost, generalRight]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> simp only [digit_output, bitValue_output]

theorem bitValue_program_work (program : Program) (i : Dim program) (start ell x : ℕ)
    (hl : ell ≤ (digit program i).length) :
    (bitValueWithCost (digit program i) start ell x).2 ≤ 10 * descriptionSize program ^ 2 := by
  have h := bitValue_work (digit program i) start ell x
  have hd := digit_length program i
  have hp := description_pos program
  unfold descriptionSize at *
  nlinarith

theorem leftKey_work (program : Program) (i : Dim program) (k : ℕ)
    (hk : k ≤ (digit program i).length) (l : Dim program → ℕ) :
    (leftKeyWithCost program i k l).2 ≤ 16 * descriptionSize program ^ 3 := by
  have hp := description_pos program
  have hdim : (programBounds program).length ≤ descriptionSize program := by unfold descriptionSize; omega
  have hsq : descriptionSize program ≤ descriptionSize program ^ 2 := Nat.le_self_pow (by decide) _
  have hs : (∑ j : Dim program, ((if j < i then digitWithCost program j (l j)
      else if j = i then bitValueWithCost (digit program i) 0 k (l i) else (0, 1)).2 + 3)) ≤
      (programBounds program).length * (10 * descriptionSize program ^ 2 + 3) := by
    calc
      _ ≤ ∑ _j : Dim program, (10 * descriptionSize program ^ 2 + 3) := by
        apply Finset.sum_le_sum
        intro j hj
        split_ifs
        · have hh := digit_work program j (l j); omega
        · have hh := bitValue_program_work program i 0 k (l i) hk; omega
        · simp only; nlinarith
      _ = _ := by simp [Dim]
  have hm := Nat.mul_le_mul_right (10 * descriptionSize program ^ 2 + 3) hdim
  change _ + 1 ≤ _
  nlinarith

theorem rightKey_work (program : Program) (i : Dim program) (k : ℕ) (r : Dim program → ℕ) :
    (rightKeyWithCost program i k r).2 ≤ 16 * descriptionSize program ^ 3 := by
  have hp := description_pos program
  have hdim : (programBounds program).length ≤ descriptionSize program := by unfold descriptionSize; omega
  have hsq : descriptionSize program ≤ descriptionSize program ^ 2 := Nat.le_self_pow (by decide) _
  have hs : (∑ j : Dim program, ((if i < j then digitWithCost program j (r j)
      else if j = i then bitValueWithCost (digit program i) k ((digit program i).length - k) (r i) else (0, 1)).2 + 3)) ≤
      (programBounds program).length * (10 * descriptionSize program ^ 2 + 3) := by
    calc
      _ ≤ ∑ _j : Dim program, (10 * descriptionSize program ^ 2 + 3) := by
        apply Finset.sum_le_sum
        intro j hj
        split_ifs
        · have hh := digit_work program j (r j); omega
        · have hh := bitValue_program_work program i k ((digit program i).length - k) (r i) (Nat.sub_le _ _); omega
        · simp only; nlinarith
      _ = _ := by simp [Dim]
  have hm := Nat.mul_le_mul_right (10 * descriptionSize program ^ 2 + 3) hdim
  change _ + 1 ≤ _
  nlinarith

def productWithCost : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | x :: xs => let r := productWithCost xs; (x * r.1, r.2 + 2)

theorem product_output (xs : List ℕ) : (productWithCost xs).1 = xs.prod := by
  induction xs <;> simp_all [productWithCost]

theorem product_work (xs : List ℕ) : (productWithCost xs).2 = 2 * xs.length + 1 := by
  induction xs <;> simp_all [productWithCost] <;> omega

def rankWithCost (program : Program) (l : Dim program → ℕ) : ℕ × ℕ :=
  let entries := fun j : Dim program =>
    let p := productWithCost (List.ofFn (fun a : Fin j.val => radix program (Fin.castLE j.isLt.le a)))
    (p.1 * l j, p.2 + j.val + 3)
  (∑ j, (entries j).1, (∑ j, (entries j).2) + 1)

theorem rank_output (program : Program) (l : Dim program → ℕ) :
    (rankWithCost program l).1 = naturalRank (radix program) l := by
  simp only [rankWithCost, product_output, List.prod_ofFn, naturalRank, MixedRadix.prefix_product]
  rfl

theorem rank_work (program : Program) (l : Dim program → ℕ) :
    (rankWithCost program l).2 ≤ 8 * descriptionSize program ^ 2 := by
  have hm : (programBounds program).length ≤ descriptionSize program := by unfold descriptionSize; omega
  have hp := description_pos program
  have hs : (∑ j : Dim program, (3 * j.val + 4)) ≤
      (programBounds program).length * (3 * (programBounds program).length + 4) := by
    calc
      _ ≤ ∑ _j : Dim program, (3 * (programBounds program).length + 4) := by
        apply Finset.sum_le_sum
        intro j hj
        have := j.isLt
        omega
      _ = _ := by simp [Dim]
  simp only [rankWithCost, product_work, List.length_ofFn]
  have he : (∑ j : Dim program, (2 * j.val + 1 + j.val + 3)) =
      ∑ j : Dim program, (3 * j.val + 4) := by
    apply Finset.sum_congr rfl
    intro j hj
    omega
  rw [he]
  nlinarith

variable (program : Program) (i : Dim program) (h k : ℕ)
variable (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length)
variable (table : SortedDictionary.Prepared (LowDigits (radix program) i h))

/-- The three fields required by a direct query are built once, from each
actual retained left witness. All loops and copies are charged. -/
def materialize : Vector (ℤ × ℕ × ℕ) table.data.size × ℕ :=
  let entries := Vector.ofFn (fun j : Fin table.data.size =>
    let key := leftKeyWithCost program i k table.data[j].val
    let rank := rankWithCost program table.data[j].val
    ((key.1, table.data[j].val i, rank.1), key.2 + rank.2 + 2))
  (entries.map Prod.fst, (∑ j : Fin table.data.size, entries[j].2) + 3 * table.data.size)

theorem materialize_entry (j : Fin table.data.size) :
    (materialize program i h k table).1[j] =
      ((fixedSplit program i h k hh hk).leftKey table.data[j], table.data[j].val i,
        naturalRank (radix program) table.data[j].val) := by
  simp only [materialize, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn,
    leftKey_output program i h k hh hk, rank_output]

include hk in
theorem materialize_work : (materialize program i h k table).2 ≤
    32 * descriptionSize program ^ 3 * table.data.size := by
  have hp := description_pos program
  have h23 : descriptionSize program ^ 2 ≤ descriptionSize program ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have hs : (∑ j : Fin table.data.size,
      ((leftKeyWithCost program i k table.data[j].val).2 + (rankWithCost program table.data[j].val).2 + 2)) ≤
      table.data.size * (16 * descriptionSize program ^ 3 + 8 * descriptionSize program ^ 2 + 2) := by
    calc
      _ ≤ ∑ _j : Fin table.data.size, (16 * descriptionSize program ^ 3 + 8 * descriptionSize program ^ 2 + 2) := by
        apply Finset.sum_le_sum
        intro j hj
        have hl := leftKey_work program i k hk table.data[j].val
        have hr := rank_work program table.data[j].val
        omega
      _ = _ := by simp
  have hf : 16 * descriptionSize program ^ 3 + 8 * descriptionSize program ^ 2 + 5 ≤
      32 * descriptionSize program ^ 3 := by nlinarith
  have hm := Nat.mul_le_mul_left table.data.size hf
  simp only [Fin.getElem_fin] at hs
  simp only [materialize, Fin.getElem_fin, Vector.getElem_ofFn]
  nlinarith

def recoverWithCost (u : InputBox program × Right (radix program) i h) :
    Option (InputBox program × InputBox program) × ℕ :=
  let xkey := FixedPredicateExecution.keyWithCost program (CountingBox.toList u.1)
  let rkey := rightKeyWithCost program i k u.2.val
  let found := FixedPredicateExecution.fixedLookup (DirectWordSemantics.data program i h k hh hk table).keys (xkey.1 - rkey.1)
  let decoded := (found.1.index.map (fun j => table.data[j])).bind (fun l => (fixedSplit program i h k hh hk).decode (l, u.2))
  let base := xkey.2 + rkey.2 + found.2 + 6 * (programBounds program).length + 8
  match decoded with
  | none => (none, base)
  | some y =>
      let ykey := FixedPredicateExecution.keyWithCost program (CountingBox.toList y)
      (if u.1 ≠ y ∧ xkey.1 = ykey.1 then some (u.1, y) else none, base + ykey.2)

theorem recover_output (u : InputBox program × Right (radix program) i h) :
    (recoverWithCost program i h k hh hk table u).1 =
      DenseAlgorithmDirect.capturedRecoverPair (fixedSplit program i h k hh hk) id table u := by
  simp only [recoverWithCost, FixedPredicateExecution.key_output, rightKey_output program i h k hh hk,
    FixedPredicateExecution.fixedLookup_output, DirectWordSemantics.keys_eq]
  unfold DenseAlgorithmDirect.capturedRecoverPair QuantumCompactAccess.query
  dsimp only [id_eq]
  have hv (x : InputBox program) : (fixedSplit program i h k hh hk).value x = listKey program (CountingBox.toList x) := rfl
  simp only [hv]
  split <;> simp_all only [FixedPredicateExecution.key_output, DenseAlgorithmDirect.key, id_eq, hv]

theorem recover_work (u : InputBox program × Right (radix program) i h) :
    (recoverWithCost program i h k hh hk table u).2 ≤
      64 * descriptionSize program ^ 3 + 8 * (table.data.size.log2 + 1) + 9 := by
  have hx := FixedPredicateExecution.key_work program (CountingBox.toList u.1)
  have hr := rightKey_work program i k u.2.val
  have hl := FixedPredicateExecution.fixedLookup_work
    (DirectWordSemantics.data program i h k hh hk table).keys
    ((FixedPredicateExecution.keyWithCost program (CountingBox.toList u.1)).1 -
      (rightKeyWithCost program i k u.2.val).1)
  have hp := description_pos program
  have hm : program.length = (programBounds program).length := by simp [programBounds]
  have hd : (programBounds program).length ≤ descriptionSize program := by unfold descriptionSize; omega
  have hlin : descriptionSize program ≤ descriptionSize program ^ 3 := Nat.le_self_pow (by decide) _
  have hx' : (FixedPredicateExecution.keyWithCost program (CountingBox.toList u.1)).2 ≤
      16 * descriptionSize program := by unfold descriptionSize; omega
  unfold recoverWithCost
  dsimp only
  split
  · dsimp only
    omega
  · rename_i y he
    have hy := FixedPredicateExecution.key_work program (CountingBox.toList y)
    have hy' : (FixedPredicateExecution.keyWithCost program (CountingBox.toList y)).2 ≤
        16 * descriptionSize program := by unfold descriptionSize; omega
    dsimp only
    omega

end PESS.DirectClassicalCost
