module

public import PESS.CompactDictionary
public import PESS.PartialDigitSplit
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# An actual partial-digit split for bit-additive keys

The cut is a power of two, so low and high pieces occupy disjoint bit
positions. The boundary-tested decoder and the right-zero embedding are
explicit. This instantiates the fixed-dictionary interface, including
arbitrarily large binary-encoded digit bounds.
-/

namespace PESS.CompactBitSplit

open scoped BigOperators

variable {K : Type*} [AddCommGroup K]

def bitValue (ell : ℕ) (c : ℕ → K) (x : ℕ) : K :=
  ∑ j ∈ Finset.range ell, if x.testBit j then c j else 0

theorem bitValue_split (ell k : ℕ) (c : ℕ → K) (hk : k ≤ ell)
    (y z : ℕ) (hy : y < 2 ^ k) :
    bitValue ell c (y + 2 ^ k * z) =
      bitValue k c y + bitValue (ell - k) (fun j => c (k + j)) z := by
  have he : ell = k + (ell - k) := by omega
  unfold bitValue
  conv_lhs => rw [he]
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hlt := Finset.mem_range.mp hj
    rw [Nat.add_comm y, Nat.testBit_two_pow_mul_add z hy, ite_eq_left hlt]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.add_comm y, Nat.testBit_two_pow_mul_add z hy]
    have hn : ¬ k + j < k := by omega
    simp [hn]

def decode (P T d h : ℕ) (u : (Fin P × Fin h) × (Fin (d / h + 1) × Fin T)) :
    Option (Fin P × Fin d × Fin T) :=
  if hv : u.1.2.val + h * u.2.1.val < d then
    some (u.1.1, ⟨u.1.2.val + h * u.2.1.val, hv⟩, u.2.2)
  else none

theorem decode_encode (P T d h : ℕ) (hh : 0 < h) (x : Fin P × Fin d × Fin T) :
    decode P T d h (PartialDigitSplit.fullEncode P T d h hh x) = some x := by
  unfold decode PartialDigitSplit.fullEncode PartialDigitSplit.encode
  simp only
  have hx := x.2.1.isLt
  rw [Nat.mod_add_div]
  simp only [hx, ↓reduceDIte]

theorem encode_decode (P T d h : ℕ) (hh : 0 < h)
    (u : (Fin P × Fin h) × (Fin (d / h + 1) × Fin T)) (x : Fin P × Fin d × Fin T)
    (hd : decode P T d h u = some x) :
    PartialDigitSplit.fullEncode P T d h hh x = u := by
  unfold decode at hd
  split_ifs at hd with hv
  · have hx := Option.some.inj hd
    subst x
    have he := PartialDigitSplit.encode_decode d h hh ⟨(u.1.2, u.2.1), hv⟩
    have helow := congrArg (fun v : PartialDigitSplit.SplitDomain d h => v.val.1) he
    have hehigh := congrArg (fun v : PartialDigitSplit.SplitDomain d h => v.val.2) he
    apply Prod.ext
    · exact Prod.ext rfl helow
    · exact Prod.ext hehigh rfl

/-- Actual input-value and decoder refinement of the compact access interface. -/
def makeSplit (P T d ell k : ℕ) (hk : k ≤ ell)
    (prefixKey : Fin P → K) (tailKey : Fin T → K) (c : ℕ → K) :
    CompactDictionary.Split (Fin P × Fin d × Fin T)
      (Fin P × Fin (2 ^ k)) (Fin (d / 2 ^ k + 1) × Fin T) K where
  encode := PartialDigitSplit.fullEncode P T d (2 ^ k) (by positivity)
  decode := decode P T d (2 ^ k)
  decode_encode := decode_encode P T d (2 ^ k) (by positivity)
  encode_decode := fun l r x h => encode_decode P T d (2 ^ k) (by positivity) (l, r) x h
  value := fun x => prefixKey x.1 + bitValue ell c x.2.1.val + tailKey x.2.2
  leftKey := fun l => prefixKey l.1 + bitValue k c l.2.val
  rightKey := fun r => bitValue (ell - k) (fun j => c (k + j)) r.1.val + tailKey r.2
  additive := by
    intro x
    dsimp only [PartialDigitSplit.fullEncode, PartialDigitSplit.encode]
    have h := bitValue_split ell k c hk (x.2.1.val % 2 ^ k) (x.2.1.val / 2 ^ k)
      (Nat.mod_lt _ (by positivity))
    rw [Nat.mod_add_div] at h
    rw [h]
    abel

def leftEntries (P k : ℕ) : List (Fin P × Fin (2 ^ k)) :=
  List.ofFn (fun i : Fin (P * 2 ^ k) => finProdFinEquiv.symm i)

theorem leftEntries_length (P k : ℕ) : (leftEntries P k).length = P * 2 ^ k := by
  simp [leftEntries]

theorem leftEntries_complete (P k : ℕ) (l : Fin P × Fin (2 ^ k)) : l ∈ leftEntries P k := by
  apply List.mem_ofFn.mpr
  exact ⟨finProdFinEquiv l, finProdFinEquiv.symm_apply_apply l⟩

theorem leftEntries_nodup (P k : ℕ) : (leftEntries P k).Nodup := by
  apply List.nodup_ofFn.mpr
  exact finProdFinEquiv.symm.injective

def embedLeft (P T d k : ℕ) (hT : 0 < T) (hd : 2 ^ k ≤ d)
    (l : Fin P × Fin (2 ^ k)) : Fin P × Fin d × Fin T :=
  (l.1, Fin.castLE hd l.2, ⟨0, hT⟩)

theorem embedLeft_encode (P T d ell k : ℕ) (hk : k ≤ ell)
    (prefixKey : Fin P → K) (tailKey : Fin T → K) (c : ℕ → K)
    (hT : 0 < T) (hd : 2 ^ k ≤ d) (l : Fin P × Fin (2 ^ k)) :
    (makeSplit P T d ell k hk prefixKey tailKey c).encode (embedLeft P T d k hT hd l) =
      (l, ((⟨0, Nat.zero_lt_succ _⟩ : Fin (d / 2 ^ k + 1)), ⟨0, hT⟩)) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply Fin.ext
      exact Nat.mod_eq_of_lt l.2.isLt
  · apply Prod.ext
    · apply Fin.ext
      exact Nat.div_eq_of_lt l.2.isLt
    · rfl

theorem left_right_population (P T d k : ℕ) (hd : 2 ^ k ≤ d) :
    (P * 2 ^ k) * ((d / 2 ^ k + 1) * T) ≤ 2 * (P * d * T) :=
  PartialDigitSplit.full_split_product_bound P T d (2 ^ k) hd

end PESS.CompactBitSplit
