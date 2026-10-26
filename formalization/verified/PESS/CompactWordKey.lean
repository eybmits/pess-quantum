module

public import PESS.CompactRightRank
public import PESS.CompactWordArithmetic
public import PESS.ModularBoxSchedule

@[expose] public section

/-! Instantiation of the compact arithmetic key and captured boundary records. -/

namespace PESS.CompactWordKey

open scoped BigOperators
open CarryCore CompactBoxSplit KernelStructure CompactWordArithmetic

variable {m q : ℕ} [NeZero q]

def items (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ) : List Item :=
  List.ofFn (fun j => ⟨place (rightRadix d i h) j, rightRadix d i h j, (rightWeights a i h j).val⟩)

theorem items_length (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ) :
    (items d a i h).length = m := by simp [items]

theorem sumValue_eq (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h r : ℕ) :
    sumValue (items d a i h) r =
      ∑ j, CompactRightRank.digit d i h r j * (rightWeights a i h j).val := by
  simp [sumValue, items, List.map_ofFn, List.sum_ofFn, Item.value, CompactRightRank.digit]

theorem sumValue_cast (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (r : Right d i h) :
    (sumValue (items d a i h) (CompactRightRank.rank d i h r).val : ZMod q) =
      value (rightWeights a i h) r.val := by
  rw [sumValue_eq, Nat.cast_sum]
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val, CompactRightRank.digit_rank,
    value, nsmul_eq_mul]

theorem modular_difference (target : ZMod q) (A : ℕ) :
    (target.val + q - A % q) % q = (target - (A : ZMod q)).val := by
  have hle : A % q ≤ target.val + q := (Nat.mod_lt A (NeZero.pos q)).le.trans (by omega)
  have he : ((target.val + q - A % q : ℕ) : ZMod q) = target - (A : ZMod q) := by
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_self, add_zero, ZMod.natCast_mod]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val he

def lookupKey (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h r : ℕ)
    (target : ZMod q) : ℤ :=
  ((target.val + q - sumValue (items d a i h) r % q) % q : ℕ)

theorem lookupKey_rank (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m)
    (h : ℕ) (hh : 0 < h) (target : ZMod q) (r : Right d i h) :
    lookupKey d a i h (CompactRightRank.rank d i h r).val target =
      ModularBoxSchedule.code (target - (split d a i h hh).rightKey r) := by
  simp only [lookupKey, modular_difference, sumValue_cast, ModularBoxSchedule.code, split]

def keys (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (table : SortedDictionary.Prepared (LowDigits d i h)) : Vector ℤ table.data.size :=
  Vector.ofFn (fun j => ModularBoxSchedule.code (value a table.data[j].val))

def boundaryDigits (d : Fin m → ℕ) (i : Fin m) (h : ℕ)
    (table : SortedDictionary.Prepared (LowDigits d i h)) : Vector ℕ table.data.size :=
  Vector.ofFn (fun j => table.data[j].val i)

theorem keys_eq (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (hh : 0 < h) (table : SortedDictionary.Prepared (LowDigits d i h)) :
    (fun j => (keys d a i h table)[j]) =
      SortedDictionary.tableKey (fun l => ModularBoxSchedule.code ((split d a i h hh).leftKey l)) table := by
  funext j
  simp [keys, SortedDictionary.tableKey, split]

/-- Stored left boundary digits are sufficient to implement the partial decoder. -/
def accepts (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (table : SortedDictionary.Prepared (LowDigits d i h)) (target : ZMod q) (r : ℕ) : Bool :=
  match (FixedLookup.lookup (fun j : Fin table.data.size => (keys d a i h table)[j])
      (lookupKey d a i h r target)).index with
  | none => false
  | some j => decide ((boundaryDigits d i h table)[j] + h * CompactRightRank.digit d i h r i < d i)

theorem accepts_rank (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m)
    (h : ℕ) (hh : 0 < h) (table : SortedDictionary.Prepared (LowDigits d i h))
    (target : ZMod q) (r : Right d i h) :
    accepts d a i h table target (CompactRightRank.rank d i h r).val =
      (QuantumCompactSampler.capturedRecover (split d a i h hh)
        ModularBoxSchedule.code table target r).isSome := by
  simp only [accepts, lookupKey_rank d a i h hh, keys_eq d a i h hh,
    CompactRightRank.digit_rank, QuantumCompactSampler.capturedRecover,
    QuantumCompactAccess.query]
  cases hc : (FixedLookup.lookup
      (SortedDictionary.tableKey (fun l => ModularBoxSchedule.code ((split d a i h hh).leftKey l)) table)
      (ModularBoxSchedule.code (target - (split d a i h hh).rightKey r))).index with
  | none => rfl
  | some j =>
      have hb : (boundaryDigits d i h table)[j] = table.data[j].val i := by
        simp [boundaryDigits]
      simp only [Option.map_some, Option.bind_some, hb, split, decode]
      split_ifs with hb
      · simpa only [Option.isSome_some, decide_eq_true_eq] using hb
      · simpa only [Option.isSome_none, decide_eq_false_iff_not] using hb

theorem keyCode_rank {w n : ℕ} (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (i : Fin m) (h : ℕ) (target : ZMod q) (rank : Fin n)
    (values : Fin n → BitVec w) (r : ℕ) (hr : r < 2 ^ w)
    (hi : ∀ item ∈ items d a i h, item.place < 2 ^ w ∧ item.radix < 2 ^ w)
    (hs : sumValue (items d a i h) r < 2 ^ w) (ht : target.val + q < 2 ^ w)
    (hv : values rank = BitVec.ofNat w r) :
    (keyCode (items d a i h) q target.val rank).code.eval values
      (keyCode (items d a i h) q target.val rank).result =
      PESS.SignedWord.encode w (lookupKey d a i h r target) := by
  simpa only [lookupKey, PESS.SignedWord.encode, BitVec.ofInt_natCast] using
    keyCode_value (items d a i h) q target.val rank values r hr (NeZero.pos q) hi hs ht hv

end PESS.CompactWordKey
