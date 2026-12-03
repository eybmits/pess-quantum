module
public import PESS.PrimeHashList

@[expose] public section

/-!
# Literal sieve execution counters

The trace counts visits to generated candidate pairs, composite marking
writes, flag initialization, and the final bounded scan. Candidate generation
is the explicit dyadic pair iterator of `PrimeHashSieve`; its exact output
length bounds the number of pair-body visits. Integer multiplication and
comparison have their actual bounded range, and are word-level macros here.
-/

namespace PESS.PrimeHashCost

open PESS.PrimeHashSieve PESS.PrimeHashList

/-- Filter candidate pairs while recording every tested pair. -/
def markWithCost (K : ℕ) : List (ℕ × ℕ) → List ℕ × ℕ
  | [] => ([], 0)
  | ij :: rest =>
      let tail := markWithCost K rest
      if 2 ≤ ij.1 ∧ 2 ≤ ij.2 ∧ ij.1 * ij.2 ≤ 2 ^ K then
        (ij.1 * ij.2 :: tail.1, tail.2 + 6)
      else (tail.1, tail.2 + 6)

theorem mark_output (K : ℕ) (pairs : List (ℕ × ℕ)) :
    (markWithCost K pairs).1 =
      (pairs.filter (fun ij => decide (2 ≤ ij.1 ∧ 2 ≤ ij.2 ∧ ij.1 * ij.2 ≤ 2 ^ K))).map
        (fun ij => ij.1 * ij.2) := by
  induction pairs with
  | nil => rfl
  | cons ij rest ih =>
      by_cases h : 2 ≤ ij.1 ∧ 2 ≤ ij.2 ∧ ij.1 * ij.2 ≤ 2 ^ K <;>
        simp [markWithCost, h, ih]

theorem mark_work (K : ℕ) (pairs : List (ℕ × ℕ)) :
    (markWithCost K pairs).2 = 6 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons ij rest ih =>
      simp only [markWithCost, List.length_cons]
      split_ifs <;> dsimp only <;> omega

/-- One actual array update per generated composite mark. -/
def clearWithCost {N : ℕ} : List ℕ → Vector Bool N → Vector Bool N × ℕ
  | [], flags => (flags, 0)
  | n :: ns, flags =>
      let tail := clearWithCost ns (flags.setIfInBounds n false)
      (tail.1, tail.2 + 1)

theorem clear_output {N : ℕ} (ns : List ℕ) (flags : Vector Bool N) :
    (clearWithCost ns flags).1 = clearFlags ns flags := by
  induction ns generalizing flags with
  | nil => rfl
  | cons n ns ih => simpa [clearWithCost, clearFlags] using ih _

theorem clear_work {N : ℕ} (ns : List ℕ) (flags : Vector Bool N) :
    (clearWithCost ns flags).2 = ns.length := by
  induction ns generalizing flags with
  | nil => rfl
  | cons n ns ih => simp [clearWithCost, ih]

/-- A single pass reads each eligible array address exactly once. -/
def scanWithCost {N : ℕ} (flags : Vector Bool N) : List (Fin N) → List ℕ × ℕ
  | [] => ([], 0)
  | n :: ns =>
      let tail := scanWithCost flags ns
      if flags[n] then (n.val :: tail.1, tail.2 + 2) else (tail.1, tail.2 + 1)

theorem scan_output {N : ℕ} (flags : Vector Bool N) (ns : List (Fin N)) :
    (scanWithCost flags ns).1 = (ns.filter (fun n => flags[n])).map Fin.val := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
      simp only [scanWithCost, List.filter_cons]
      cases h : flags[n] <;> simp [ih]

theorem scan_work {N : ℕ} (flags : Vector Bool N) (ns : List (Fin N)) :
    (scanWithCost flags ns).2 ≤ 2 * ns.length := by
  induction ns with
  | nil => simp [scanWithCost]
  | cons n ns ih =>
      simp only [scanWithCost, List.length_cons]
      split_ifs <;> dsimp only <;> omega

/-- Cached sieve flags are constructed once and retained during the final scan. -/
def sieveWithCost (K : ℕ) : List ℕ × ℕ :=
  let pairs := candidates K
  let marks := markWithCost K pairs
  let cleared := clearWithCost marks.1 (Vector.ofFn fun n : Fin (2 ^ K + 1) => decide (2 ≤ n.val))
  let scanned := scanWithCost cleared.1 (List.finRange (2 ^ K + 1))
  (scanned.1, 3 * pairs.length + marks.2 + cleared.2 + scanned.2 + 3 * (2 ^ K + 1))

theorem sieve_output (K : ℕ) : (sieveWithCost K).1 = sievedPrimes K := by
  simp only [sieveWithCost, scan_output, clear_output, mark_output]
  rfl

/-- Uniform polynomial overhead for the explicitly generated pair iterator and sieve. -/
theorem sieve_work (K : ℕ) :
    (sieveWithCost K).2 ≤ 20 * K * 2 ^ K + 5 * (2 ^ K + 1) := by
  have hc := candidates_length_le K
  have hm : (markWithCost K (candidates K)).1.length ≤ (candidates K).length := by
    rw [mark_output, List.length_map]
    exact List.length_filter_le _ _
  have hs := scan_work
    (clearWithCost (markWithCost K (candidates K)).1
      (Vector.ofFn fun n : Fin (2 ^ K + 1) => decide (2 ≤ n.val))).1
    (List.finRange (2 ^ K + 1))
  simp only [List.length_finRange] at hs
  dsimp only [sieveWithCost]
  rw [mark_work, clear_work]
  nlinarith

/-- The generated prefix, with one pass to retain and materialize its vector. -/
def tableWithCost (j : ℕ) : Vector ℕ (2 ^ j) × ℕ :=
  let s := sieveWithCost (rangeExponent j)
  let xs := s.1.take (2 ^ j)
  (⟨xs.toArray, by simp only [List.size_toArray, xs, s, sieve_output]; exact primeList_length j⟩,
    s.2 + 2 * 2 ^ j)

theorem table_output (j : ℕ) : (tableWithCost j).1 = primeTable j := by
  apply Vector.ext
  intro i hi
  simp [tableWithCost, sieve_output, primeTable, primeList]

theorem table_work (j : ℕ) :
    (tableWithCost j).2 ≤ (40 * j + 105) * primeRange j + 5 + 2 * 2 ^ j := by
  have hs := sieve_work (rangeExponent j)
  have he : rangeExponent j ≤ 2 * j + 5 := by
    have hz := PESS.PrimeHashList.size_le_self (j + 1)
    unfold rangeExponent
    omega
  have hp := Nat.mul_le_mul_right (primeRange j) he
  change (sieveWithCost (rangeExponent j)).2 + 2 * 2 ^ j ≤ _
  change (sieveWithCost (rangeExponent j)).2 ≤
    20 * rangeExponent j * primeRange j + 5 * (primeRange j + 1) at hs
  nlinarith

end PESS.PrimeHashCost
