module
public import PESS.CountingBitAdditive
public import PESS.CountingCost
public import PESS.PrimeHashCost
public import PESS.CountingResource

@[expose] public section

/-!
# Counted bin rankers with captured prime and suffix tables

The returned decoder captures the table produced by the costed constructor.
Prime selection reads one entry of an already generated vector; there is no
sieve call inside the repeated bin procedure or inside a coherent query.
-/

namespace PESS.CountingRankerCost

open PESS.CountingDigits PESS.CountingEncoding PESS.CountingBox
open PESS.CountingBitAdditive PESS.DenseAlgorithmRanked PESS.DenseAlgorithmFibers
open PESS.DenseAlgorithmMixture PESS.PrimeHashList

section Residue

variable {p : ℕ} [NeZero p]

def prepared (digits : List (List (Place p))) (r : ZMod p) : Ranked (fiber digits r) × ℕ :=
  let c := PESS.CountingCost.prepareWithCost digits r
  let certified : Certified digits r := ⟨c.1, PESS.CountingCost.prepare_output digits r⟩
  (certified.ranked, c.2)

theorem prepared_output (digits : List (List (Place p))) (r : ZMod p) :
    (prepared digits r).1 = preparedRanked digits r := by
  simp only [prepared, PESS.CountingCost.prepare_output, preparedRanked, prepareCertified]

theorem prepared_work (digits : List (List (Place p))) (r : ZMod p) :
    (prepared digits r).2 ≤ 14 * bitLength digits * p + 4 * p + bitLength digits + 1 :=
  PESS.CountingCost.prepare_work digits r

def residue (program : Program) (r : ZMod p) : Ranked (residueFiber p program r) × ℕ :=
  let c := prepared (reduced p program) r
  ((c.1.mapEquiv (boxEquiv p program)).castDomain (mapped_fiber p program r), c.2)

theorem residue_output (program : Program) (r : ZMod p) :
    (residue program r).1 = residueRanked p program r := by
  simp only [residue, prepared_output, residueRanked]

omit [NeZero p] in
theorem reduced_bitLength (program : Program) :
    bitLength (reduced p program) = PESS.CountingResource.programBits program := by
  simp [bitLength, reduced, PESS.CountingResource.programBits, List.map_map, Function.comp_def]

theorem residue_work (program : Program) (r : ZMod p) :
    (residue program r).2 ≤ 14 * PESS.CountingResource.programBits program * p +
      4 * p + PESS.CountingResource.programBits program + 1 := by
  simpa only [residue, reduced_bitLength] using prepared_work (reduced p program) r

end Residue

/-- A concrete selected prime, read from the captured vector by its caller. -/
def selectedPrime (program : Program) (j : ℕ) (z : Choice j) (p : ℕ)
    (hpEq : p = primeAt j z.1) :
    Ranked (binDomain (key program) Finset.univ (primeHash j z.1) z.2) × ℕ :=
  have hp := primeList_spec j p (hpEq ▸ primeAt_mem j z.1)
  letI : NeZero p := ⟨hp.1.ne_zero⟩
  if ht : z.2.val < p then
    let c := residue program (z.2.val : ZMod p)
    (c.1.castDomain (by
      rw [residueFiber_eq_bin p program (primeRange j) hp.1.pos hp.2 z.2 ht]
      subst p
      rfl), c.2 + 1)
  else
    ((Ranked.empty (InputBox program)).castDomain (by
      have he := padded_bin_empty p program (primeRange j) hp.1.pos hp.2 z.2 ht
      subst p
      exact he.symm), 1)

theorem selectedPrime_output (program : Program) (j : ℕ) (z : Choice j) (p : ℕ)
    (hpEq : p = primeAt j z.1) :
    (selectedPrime program j z p hpEq).1 = primeRanker program j z := by
  subst p
  let : NeZero (primeAt j z.1) :=
    ⟨(primeList_spec j (primeAt j z.1) (primeAt_mem j z.1)).1.ne_zero⟩
  dsimp only [selectedPrime, primeRanker]
  split_ifs with ht
  · rw [residue_output]
  · rfl

theorem selectedPrime_work (program : Program) (j : ℕ) (z : Choice j) (p : ℕ)
    (hpEq : p = primeAt j z.1) :
    (selectedPrime program j z p hpEq).2 ≤
      14 * PESS.CountingResource.programBits program * primeRange j +
      4 * primeRange j + PESS.CountingResource.programBits program + 2 := by
  have hp := primeList_spec j p (hpEq ▸ primeAt_mem j z.1)
  let : NeZero p := ⟨hp.1.ne_zero⟩
  dsimp only [selectedPrime]
  split_ifs with ht
  · have h := residue_work program (z.2.val : ZMod p)
    have hm := Nat.mul_le_mul_left (14 * PESS.CountingResource.programBits program) hp.2
    dsimp only
    nlinarith
  · omega

/-- The prime table is an explicit captured input, with its correctness proof erased. -/
def selected (program : Program) (j : ℕ) (primes : Vector ℕ (2 ^ j))
    (hprimes : primes = primeTable j) (z : Choice j) :
    Ranked (binDomain (key program) Finset.univ (primeHash j z.1) z.2) × ℕ :=
  selectedPrime program j z primes[z.1] (by rw [hprimes]; exact primeTable_read j z.1)

theorem selected_output (program : Program) (j : ℕ) (primes : Vector ℕ (2 ^ j))
    (hprimes : primes = primeTable j) (z : Choice j) :
    (selected program j primes hprimes z).1 = primeRanker program j z :=
  selectedPrime_output _ _ _ _ _

theorem selected_work (program : Program) (j : ℕ) (primes : Vector ℕ (2 ^ j))
    (hprimes : primes = primeTable j) (z : Choice j) :
    (selected program j primes hprimes z).2 ≤
      14 * PESS.CountingResource.programBits program * primeRange j +
      4 * primeRange j + PESS.CountingResource.programBits program + 2 :=
  selectedPrime_work _ _ _ _ _

end PESS.CountingRankerCost
