module

public import PESS.FixedLookupWordExecution

@[expose] public section

/-! Final captured-rank read, bin-membership check and unequal-witness marker. -/

namespace PESS.RankRecoveryWordProgram

open PESS.TableWordProgram PESS.SignedWordProgram

set_option maxRecDepth 3000
set_option maxHeartbeats 2500000

def rankTable (w : ℕ) {N : ℕ} (ranks : Vector ℕ N) : Table w where
  size := N + 1
  entries := Vector.ofFn (fun i : Fin (N + 1) =>
    if h : i.val = 0 then 0 else BitVec.ofNat w (ranks[i.val - 1]'(by have := i.isLt; omega)))

theorem rankTable_read {w N : ℕ} (ranks : Vector ℕ N) (hN : N + 1 < 2 ^ w)
    (found : Option (Fin N)) :
    (rankTable w ranks).read (BitVec.ofNat w (PESS.FixedLookupLoop.encodedIndex found)) =
      BitVec.ofNat w ((found.map (fun i => ranks[i])).getD 0) := by
  cases found with
  | none => simp [rankTable, Table.read, PESS.FixedLookupLoop.encodedIndex]
  | some i =>
      have hi : i.val + 1 < 2 ^ w := by have := i.isLt; omega
      have hN' : i.val + 1 < N + 1 := by have := i.isLt; omega
      simp [rankTable, Table.read, PESS.FixedLookupLoop.encodedIndex, Nat.mod_eq_of_lt hi, hN',
        Fin.getElem_fin]

def code {w n N : ℕ} (ranks : Vector ℕ N) (size : ℕ) (rank found : Fin n) : Program w n (n + 10) :=
  .step (.read (rankTable w ranks) found) <|
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.equal (old found 2) (fresh (n := n) (k := 2) 1 (by decide)))) <|
  .step (.arithmetic (.equal (old rank 3) (fresh (n := n) (k := 3) 0 (by decide)))) <|
  .step (.arithmetic (.const 1)) <|
  .step (.arithmetic (.select (fresh (n := n) (k := 5) 3 (by decide))
    (fresh (n := n) (k := 5) 1 (by decide)) (fresh (n := n) (k := 5) 4 (by decide)))) <|
  .step (.arithmetic (.select (fresh (n := n) (k := 6) 2 (by decide))
    (fresh (n := n) (k := 6) 1 (by decide)) (fresh (n := n) (k := 6) 5 (by decide)))) <|
  .step (.arithmetic (.const (BitVec.ofNat w size))) <|
  .step (.arithmetic (.less (old rank 8) (fresh (n := n) (k := 8) 7 (by decide)))) <|
  .step (.arithmetic (.select (fresh (n := n) (k := 9) 8 (by decide))
    (fresh (n := n) (k := 9) 6 (by decide)) (fresh (n := n) (k := 9) 1 (by decide)))) <|
  .done _

def result {n : ℕ} : Fin (n + 10) := fresh 9 (by decide)

theorem code_value {w n N : ℕ} (hw : 0 < w) (ranks : Vector ℕ N) (size : ℕ)
    (rank found : Fin n) (values : Fin n → BitVec w) :
    ((code ranks size rank found).eval values result).getLsbD 0 =
      (((values rank).ult (BitVec.ofNat w size) && !(values found == 0)) &&
        !(values rank == (rankTable w ranks).read (values found))) := by
  simp only [code, Program.eval, Op.eval, PESS.WordArithmeticProgram.Op.eval, result,
    snoc_old (n := n) (k := 0), snoc_old (n := n) (k := 1), snoc_old (n := n) (k := 2),
    snoc_old (n := n) (k := 3), snoc_old (n := n) (k := 4), snoc_old (n := n) (k := 5),
    snoc_old (n := n) (k := 6), snoc_old (n := n) (k := 7), snoc_old (n := n) (k := 8),
    snoc_fresh (n := n) (k := 0), snoc_fresh (n := n) (k := 1),
    snoc_fresh (n := n) (k := 2), snoc_fresh (n := n) (k := 3),
    snoc_fresh (n := n) (k := 4), snoc_fresh (n := n) (k := 5),
    snoc_fresh (n := n) (k := 6), snoc_fresh (n := n) (k := 7),
    snoc_fresh (n := n) (k := 8), snoc_fresh (n := n) (k := 9),
    old_zero, Nat.reduceLT, ↓reduceDIte, booleanWord_lsb hw]
  cases (values rank).ult (BitVec.ofNat w size) <;> cases values found == 0 <;>
    cases values rank == (rankTable w ranks).read (values found) <;> simp [hw]

theorem nat_eq {w : ℕ} (x y : ℕ) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    (BitVec.ofNat w x == BitVec.ofNat w y) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hn
  · intro h
    exact congrArg (BitVec.ofNat w) h

theorem code_correct {w n N : ℕ} (hw : 0 < w) (ranks : Vector ℕ N)
    (hN : N + 1 < 2 ^ w) (hranks : ∀ i : Fin N, ranks[i] < 2 ^ w)
    (size z : ℕ) (hsize : size < 2 ^ w) (hz : z < 2 ^ w) (foundValue : Option (Fin N))
    (rank found : Fin n) (values : Fin n → BitVec w)
    (hr : values rank = BitVec.ofNat w z)
    (hf : values found = BitVec.ofNat w (PESS.FixedLookupLoop.encodedIndex foundValue)) :
    ((code ranks size rank found).eval values result).getLsbD 0 =
      (decide (z < size) && (foundValue.map (fun i => decide (z ≠ ranks[i]))).getD false) := by
  rw [code_value hw, hr, hf, rankTable_read ranks hN]
  have hvalid : (BitVec.ofNat w z).ult (BitVec.ofNat w size) = decide (z < size) := by
    simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hsize]
  rw [hvalid]
  cases foundValue with
  | none => simp [PESS.FixedLookupLoop.encodedIndex]
  | some i =>
      have hi : i.val + 1 < 2 ^ w := by have := i.isLt; omega
      have hzero : 0 < 2 ^ w := by positivity
      simp only [PESS.FixedLookupLoop.encodedIndex, Option.map_some, Option.getD_some]
      have he := nat_eq z ranks[i] hz (hranks i)
      have hn := nat_eq (w := w) (i.val + 1) 0 hi hzero
      change (BitVec.ofNat w (i.val + 1) == 0) = decide (i.val + 1 = 0) at hn
      rw [hn, he]
      by_cases h : z = ranks[i] <;> simp [h]

end PESS.RankRecoveryWordProgram
