module

public import PESS.CountingBitBridge
public import PESS.DenseAlgorithmFull

@[expose] public section

open scoped BigOperators

namespace PESS.CountingBitSplit

open PESS.CarryCore PESS.KernelDomain PESS.StabilityProfile PESS.MixedRadix
open PESS.CompactBoxSplit PESS.CountingBitAdditive PESS.CountingBitBridge

abbrev Dim (program : Program) := Fin (programBounds program).length

def radix (program : Program) (i : Dim program) : ℕ := (programBounds program)[i] + 1

def digit (program : Program) (i : Dim program) : List (Bool × ℤ) :=
  program[i.val]'(by simpa only [programBounds, List.length_map] using i.isLt)

def digitFunction (program : Program) (i : Dim program) (x : ℕ) : ℤ :=
  placeKey (digit program i) (PESS.CountingEncoding.encodeBits (digit program i).length x)

theorem radix_positive (program : Program) : ∀i, 1 ≤ radix program i := by
  intro i
  exact Nat.le_add_left 1 _

theorem radix_bit_bound (program : Program) (i : Dim program) :
    radix program i ≤ 2 ^ (digit program i).length := by
  have h := PESS.CountingDigits.value_lt ((digit program i).map Prod.fst)
  change (programBounds program)[i] + 1 ≤ _
  have heq : (programBounds program)[i] =
      PESS.CountingDigits.value ((digit program i).map Prod.fst) := by
    change (program.map (fun d => PESS.CountingDigits.value (d.map Prod.fst)))[i.val] = _
    simp [digit]
  rw [heq]
  simpa only [List.length_map] using Nat.succ_le_of_lt h

theorem population_eq_card (program : Program) :
    boxPopulation (radix program) = Fintype.card (InputBox program) := by
  simp only [InputBox, PESS.CountingBox.Box, Fintype.card_pi, Fintype.card_fin, boxPopulation, radix]

theorem key_eq_sum (program : Program) (x : InputBox program) :
    key program x = ∑i : Dim program, digitFunction program i (x i).val := by
  have heq : List.zipWith (fun d x => placeKey d (PESS.CountingEncoding.encodeBits d.length x))
      program (PESS.CountingBox.toList x) =
      List.ofFn (fun i : Dim program => digitFunction program i (x i).val) := by
    apply List.ext_getElem
    · simp [PESS.CountingBox.toList, programBounds, Dim]
    · intro j hj hx
      simp [PESS.CountingBox.toList, digitFunction, digit]
  unfold key listKey
  rw [heq, List.sum_ofFn]

/-- Genuine bounded-digit key decomposition at the chosen power-of-two cut. -/
def fixedSplit (program : Program) (i : Dim program) (h k : ℕ)
    (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length) :
    PESS.CompactDictionary.Split (InputBox program)
      (LowDigits (radix program) i h) (Right (radix program) i h) ℤ := by
  let low := PESS.CompactBitSplit.bitValue k (coefficient (digit program i))
  let high := PESS.CompactBitSplit.bitValue ((digit program i).length - k)
    (fun j => coefficient (digit program i) (k + j))
  have hp : 0 < h := by rw [hh]; positivity
  have hdec : ∀x < radix program i, digitFunction program i x = low (x % h) + high (x / h) := by
    intro x hx
    change placeKey (digit program i) (PESS.CountingEncoding.encodeBits (digit program i).length x) = _
    have hxb : x < 2 ^ (digit program i).length := lt_of_lt_of_le hx (radix_bit_bound program i)
    simpa only [low, high, hh] using placeKey_split (digit program i) k x hk hxb
  let D := generalSplit (radix program) (digitFunction program) i h hp low high hdec
  exact transport D (digitEquiv (radix program)).symm (key program)
    (fun x => key_eq_sum program x)

def choice (program : Program) (S : ℕ) (hS : 1 ≤ S) (hSN : S < Fintype.card (InputBox program)) :=
  choose (radix program) (radix_positive program) S hS (by simpa only [population_eq_card] using hSN)

theorem chosen_bits_valid (program : Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    (choice program S hS hSN).bits ≤ (digit program (choice program S hS hSN).index).length := by
  let c := choice program S hS hSN
  have hp : 2 ^ c.bits ≤ 2 ^ (digit program c.index).length := by
    rw [← c.power]
    exact c.withinDigit.trans (radix_bit_bound program c.index)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp

def chosenSplit (program : Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :=
  let c := choice program S hS hSN
  fixedSplit program c.index c.lowSize c.bits c.power (chosen_bits_valid program S hS hSN)

def embed (program : Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    LowDigits (radix program) (choice program S hS hSN).index (choice program S hS hSN).lowSize → InputBox program :=
  let c := choice program S hS hSN
  fun x => digitEquiv (radix program)
    (includeLow (radix program) c.index c.lowSize (radix_positive program) c.withinDigit x)

theorem embed_encode (program : Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program))
    (x : LowDigits (radix program) (choice program S hS hSN).index (choice program S hS hSN).lowSize) :
    (chosenSplit program S hS hSN).encode (embed program S hS hSN x) =
      (x, zeroRight (radix program) (radix_positive program)
        (choice program S hS hSN).index (choice program S hS hSN).lowSize) := by
  let c := choice program S hS hSN
  change PESS.CompactBoxSplit.encode (radix program) c.index c.lowSize c.positive
    ((digitEquiv (radix program)).symm (digitEquiv (radix program)
      (includeLow (radix program) c.index c.lowSize (radix_positive program) c.withinDigit x))) = _
  rw [Equiv.symm_apply_apply]
  exact PESS.CompactBoxSplit.embed_encode (radix program) (radix_positive program) c.index c.lowSize c.positive c.withinDigit x

/-- Both collision-moment branches, generated primes, fixed bin tables, and
the actual compact bit split are assembled with no access-oracle arguments. -/
noncomputable def denseSolver (program : Program) (S Delta : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    PESS.DenseBin.Law (Option (InputBox program × InputBox program)) :=
  let c := choice program S hS hSN
  letI : Nonempty (Right (radix program) c.index c.lowSize) :=
    ⟨zeroRight (radix program) (radix_positive program) c.index c.lowSize⟩
  PESS.DenseAlgorithmFull.solverLaw (chosenSplit program S hS hSN) id
    (leftInputs (radix program) c.index c.lowSize)
    (primeExponent program S) S Delta (primeRanker program (primeExponent program S))
    (embed program S hS hSN)

theorem denseSolver_support (program : Program) (S Delta : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) (xy : InputBox program × InputBox program)
    (hbad : ¬(xy.1 ≠ xy.2 ∧ key program xy.1 = key program xy.2)) :
    (denseSolver program S Delta hS hSN).weight (some xy) = 0 := by
  let c := choice program S hS hSN
  let : Nonempty (Right (radix program) c.index c.lowSize) :=
    ⟨zeroRight (radix program) (radix_positive program) c.index c.lowSize⟩
  exact PESS.DenseAlgorithmFull.solverLaw_support (chosenSplit program S hS hSN) id Function.injective_id
    (leftInputs (radix program) c.index c.lowSize) (primeExponent program S) S Delta
    (primeRanker program (primeExponent program S))
    (zeroRight (radix program) (radix_positive program) c.index c.lowSize)
    (embed program S hS hSN) (embed_encode program S hS hSN)
    (leftInputs_nodup (radix program) c.index c.lowSize) xy hbad

theorem denseSolver_success (program : Program) (S Delta : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) (hD : 0 < Delta)
    (hdense : Fintype.card (InputBox program) ≤ S * Delta)
    (hF : Delta ≤ Fintype.card (InputBox program) - (Finset.univ.image (key program)).card) :
    (2 : ℝ) / 3 ≤ PESS.DenseAlgorithmLaw.success (denseSolver program S Delta hS hSN) := by
  let c := choice program S hS hSN
  let : Nonempty (Right (radix program) c.index c.lowSize) :=
    ⟨zeroRight (radix program) (radix_positive program) c.index c.lowSize⟩
  apply PESS.DenseAlgorithmFull.solverLaw_success (chosenSplit program S hS hSN) id Function.injective_id
    (leftInputs (radix program) c.index c.lowSize) (leftInputs_complete (radix program) c.index c.lowSize)
    (primeExponent program S) S Delta (primeRanker program (primeExponent program S))
    (embed program S hS hSN) (keyBits program) (by omega) hD hdense hF
  · exact PESS.PrimeHashList.listExponent_lower _
  · intro u v _
    exact occupied_key_bound program u v

end PESS.CountingBitSplit
