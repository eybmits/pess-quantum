module

public import PESS.RankRecoveryWordProgram
public import PESS.CompactWordArithmetic

@[expose] public section

/-! The compact decoder's boundary test and padded-search guards as literal words. -/

namespace PESS.CompactBoundaryWord

open PESS.TableWordProgram PESS.SignedWordProgram

set_option maxRecDepth 2000
set_option maxHeartbeats 2500000

def code {w n N : ℕ} (boundary : Vector ℕ N) (h d : ℕ)
    (digit found : Fin n) : Program w n (n + 9) :=
  .step (.read (PESS.RankRecoveryWordProgram.rankTable w boundary) found) <|
  .step (.arithmetic (.const (BitVec.ofNat w h))) <|
  .step (.arithmetic (.multiply (fresh (n := n) (k := 2) 1 (by decide)) (old digit 2))) <|
  .step (.arithmetic (.add (fresh (n := n) (k := 3) 0 (by decide))
    (fresh (n := n) (k := 3) 2 (by decide)))) <|
  .step (.arithmetic (.const (BitVec.ofNat w d))) <|
  .step (.arithmetic (.less (fresh (n := n) (k := 5) 3 (by decide))
    (fresh (n := n) (k := 5) 4 (by decide)))) <|
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.equal (old found 7) (fresh (n := n) (k := 7) 6 (by decide)))) <|
  .step (.arithmetic (.select (fresh (n := n) (k := 8) 7 (by decide))
    (fresh (n := n) (k := 8) 6 (by decide)) (fresh (n := n) (k := 8) 5 (by decide)))) <|
  .done _

def result {n : ℕ} : Fin (n + 9) := fresh 8 (by decide)

theorem code_value {w n N : ℕ} (hw : 0 < w) (boundary : Vector ℕ N) (h d : ℕ)
    (digit found : Fin n) (values : Fin n → BitVec w) :
    ((code boundary h d digit found).eval values result).getLsbD 0 =
      (!(values found == 0) &&
        ((PESS.RankRecoveryWordProgram.rankTable w boundary).read (values found) +
          BitVec.ofNat w h * values digit).ult (BitVec.ofNat w d)) := by
  simp only [code, Program.eval, Op.eval, PESS.WordArithmeticProgram.Op.eval, result,
    snoc_old (n := n) (k := 0), snoc_old (n := n) (k := 1), snoc_old (n := n) (k := 2),
    snoc_old (n := n) (k := 3), snoc_old (n := n) (k := 4), snoc_old (n := n) (k := 5),
    snoc_old (n := n) (k := 6), snoc_old (n := n) (k := 7),
    snoc_fresh (n := n) (k := 0), snoc_fresh (n := n) (k := 1),
    snoc_fresh (n := n) (k := 2), snoc_fresh (n := n) (k := 3),
    snoc_fresh (n := n) (k := 4), snoc_fresh (n := n) (k := 5),
    snoc_fresh (n := n) (k := 6), snoc_fresh (n := n) (k := 7),
    snoc_fresh (n := n) (k := 8), old_zero, Nat.reduceLT, ↓reduceDIte, booleanWord_lsb hw]
  cases values found == 0 <;>
    cases ((PESS.RankRecoveryWordProgram.rankTable w boundary).read (values found) +
      BitVec.ofNat w h * values digit).ult (BitVec.ofNat w d) <;>
      simp [hw, PESS.WordArithmeticProgram.booleanWord]

theorem code_correct {w n N : ℕ} (hw : 0 < w) (boundary : Vector ℕ N)
    (h d z : ℕ) (hN : N + 1 < 2 ^ w) (hd : d < 2 ^ w)
    (hbound : ∀ i : Fin N, boundary[i] + h * z < 2 ^ w)
    (foundValue : Option (Fin N)) (digit found : Fin n) (values : Fin n → BitVec w)
    (hz : values digit = BitVec.ofNat w z)
    (hf : values found = BitVec.ofNat w (PESS.FixedLookupLoop.encodedIndex foundValue)) :
    ((code boundary h d digit found).eval values result).getLsbD 0 =
      (foundValue.map (fun i => decide (boundary[i] + h * z < d))).getD false := by
  rw [code_value hw, hf, hz, PESS.RankRecoveryWordProgram.rankTable_read boundary hN]
  cases foundValue with
  | none => simp [PESS.FixedLookupLoop.encodedIndex]
  | some i =>
      have hi : i.val + 1 < 2 ^ w := by have := i.isLt; omega
      have he := PESS.RankRecoveryWordProgram.nat_eq (w := w) (i.val + 1) 0 hi (by positivity)
      change (BitVec.ofNat w (i.val + 1) == 0) = decide (i.val + 1 = 0) at he
      simp only [PESS.FixedLookupLoop.encodedIndex, Option.map_some, Option.getD_some,
        he, Nat.add_eq_zero_iff, Nat.succ_ne_zero, and_false, decide_false, Bool.not_false,
        Bool.true_and, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hbound i), Nat.mod_eq_of_lt hd]

def guardCode {w n : ℕ} (size : ℕ) (excluded : Option ℕ) (rank tag flag : Fin n) :
    Program w n (n + 11) :=
  .step (.arithmetic (.const (BitVec.ofNat w size))) <|
  .step (.arithmetic (.less (old rank 1) (fresh (n := n) (k := 1) 0 (by decide)))) <|
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.equal (old tag 3) (fresh (n := n) (k := 3) 2 (by decide)))) <|
  .step (.arithmetic (.const (BitVec.ofNat w (excluded.getD 0)))) <|
  .step (.arithmetic (.equal (old rank 5) (fresh (n := n) (k := 5) 4 (by decide)))) <|
  .step (.arithmetic (.const (PESS.WordArithmeticProgram.booleanWord w excluded.isSome))) <|
  .step (.arithmetic (.select (fresh (n := n) (k := 7) 6 (by decide))
    (fresh (n := n) (k := 7) 5 (by decide)) (fresh (n := n) (k := 7) 2 (by decide)))) <|
  .step (.arithmetic (.select (fresh (n := n) (k := 8) 7 (by decide))
    (fresh (n := n) (k := 8) 2 (by decide)) (old flag 8))) <|
  .step (.arithmetic (.select (fresh (n := n) (k := 9) 3 (by decide))
    (fresh (n := n) (k := 9) 8 (by decide)) (fresh (n := n) (k := 9) 2 (by decide)))) <|
  .step (.arithmetic (.select (fresh (n := n) (k := 10) 1 (by decide))
    (fresh (n := n) (k := 10) 9 (by decide)) (fresh (n := n) (k := 10) 2 (by decide)))) <|
  .done _

def guardResult {n : ℕ} : Fin (n + 11) := fresh 10 (by decide)

theorem guard_value {w n : ℕ} (hw : 0 < w) (size : ℕ) (excluded : Option ℕ)
    (rank tag flag : Fin n) (values : Fin n → BitVec w) :
    ((guardCode size excluded rank tag flag).eval values guardResult).getLsbD 0 =
      (((values rank).ult (BitVec.ofNat w size) && (values tag == 0)) &&
        (!(excluded.isSome && (values rank == BitVec.ofNat w (excluded.getD 0))) &&
          (values flag).getLsbD 0)) := by
  simp only [guardCode, Program.eval, Op.eval, PESS.WordArithmeticProgram.Op.eval, guardResult,
    snoc_old (n := n) (k := 0), snoc_old (n := n) (k := 1), snoc_old (n := n) (k := 2),
    snoc_old (n := n) (k := 3), snoc_old (n := n) (k := 4), snoc_old (n := n) (k := 5),
    snoc_old (n := n) (k := 6), snoc_old (n := n) (k := 7), snoc_old (n := n) (k := 8),
    snoc_old (n := n) (k := 9),
    snoc_fresh (n := n) (k := 0), snoc_fresh (n := n) (k := 1),
    snoc_fresh (n := n) (k := 2), snoc_fresh (n := n) (k := 3),
    snoc_fresh (n := n) (k := 4), snoc_fresh (n := n) (k := 5),
    snoc_fresh (n := n) (k := 6), snoc_fresh (n := n) (k := 7),
    snoc_fresh (n := n) (k := 8), snoc_fresh (n := n) (k := 9),
    snoc_fresh (n := n) (k := 10), old_zero, Nat.reduceLT, ↓reduceDIte, booleanWord_lsb hw]
  cases (values rank).ult (BitVec.ofNat w size) <;> cases values tag == 0 <;>
    cases excluded.isSome <;> cases values rank == BitVec.ofNat w (excluded.getD 0) <;>
      simp [hw, PESS.WordArithmeticProgram.booleanWord]

theorem guard_correct {w n : ℕ} (hw : 0 < w) (size r t : ℕ) (excluded : Option ℕ)
    (hsize : size < 2 ^ w) (hr : r < 2 ^ w) (ht : t < 2 ^ w)
    (he : ∀ e ∈ excluded, e < 2 ^ w) (rank tag flag : Fin n) (values : Fin n → BitVec w)
    (hv : values rank = BitVec.ofNat w r) (htag : values tag = BitVec.ofNat w t) :
    ((guardCode size excluded rank tag flag).eval values guardResult).getLsbD 0 =
      ((decide (r < size) && decide (t = 0)) &&
        (!(excluded.map (fun e => decide (r = e))).getD false && (values flag).getLsbD 0)) := by
  rw [guard_value hw, hv, htag]
  have hzero : 0 < 2 ^ w := by positivity
  have het := PESS.RankRecoveryWordProgram.nat_eq (w := w) t 0 ht hzero
  change (BitVec.ofNat w t == 0) = decide (t = 0) at het
  rw [het]
  have hlt : (BitVec.ofNat w r).ult (BitVec.ofNat w size) = decide (r < size) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hsize]
  rw [hlt]
  cases excluded with
  | none => simp
  | some e =>
      have hef := he e (by simp)
      simp only [Option.isSome_some, Option.getD_some, Option.map_some, Bool.true_and]
      rw [PESS.RankRecoveryWordProgram.nat_eq r e hr hef]

end PESS.CompactBoundaryWord
