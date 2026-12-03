module
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic

@[expose] public section

/-!
# An executable all-factor sieve with a dyadic work bound

The range is `P=2^K`. Candidate factors are generated in dyadic buckets.
Every composite is marked; prime testing is not called by the algorithm.
The explicit candidate list has at most `2*K*P` entries. The Boolean table
has `P+1` entries. This gives an auditable operation count in an array model;
bit-cost refinement and allocation/loop compilation are separate obligations.
-/

namespace PESS.PrimeHashSieve

def factorBucket (K h : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 ^ h)).flatMap fun t =>
    (List.range (2 ^ (K - h) + 1)).map fun j => (2 ^ h + t, j)

def candidates (K : ℕ) : List (ℕ × ℕ) :=
  (List.range K).flatMap (factorBucket K)

def compositeMarks (K : ℕ) : List ℕ :=
  ((candidates K).filter fun ij => decide (2 ≤ ij.1 ∧ 2 ≤ ij.2 ∧ ij.1 * ij.2 ≤ 2 ^ K)).map
    fun ij => ij.1 * ij.2

def clearFlags {N : ℕ} : List ℕ → Vector Bool N → Vector Bool N
  | [], flags => flags
  | n :: ns, flags => clearFlags ns (flags.setIfInBounds n false)

def sieveFlags (K : ℕ) : Vector Bool (2 ^ K + 1) :=
  clearFlags (compositeMarks K) (Vector.ofFn fun n => decide (2 ≤ n.val))

def sievedPrimes (K : ℕ) : List ℕ :=
  let flags := sieveFlags K
  ((List.finRange (2 ^ K + 1)).filter fun n => flags[n]).map Fin.val

theorem factorBucket_length (K h : ℕ) :
    (factorBucket K h).length = 2 ^ h * (2 ^ (K - h) + 1) := by
  simp [factorBucket, List.length_flatMap]

theorem factorBucket_length_le (K h : ℕ) (hh : h ≤ K) :
    (factorBucket K h).length ≤ 2 * 2 ^ K := by
  rw [factorBucket_length]
  have heq : 2 ^ h * 2 ^ (K - h) = 2 ^ K := by
    rw [← pow_add, Nat.add_sub_of_le hh]
  have hle : 2 ^ h ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hh
  nlinarith

theorem candidates_length_le (K : ℕ) : (candidates K).length ≤ 2 * K * 2 ^ K := by
  unfold candidates
  rw [List.length_flatMap]
  have hsum : ∀ hs : List ℕ, (∀ h ∈ hs, h ≤ K) →
      (hs.map fun h => (factorBucket K h).length).sum ≤ hs.length * (2 * 2 ^ K) := by
    intro hs
    induction hs with
    | nil => simp
    | cons h hs ih =>
      intro hall
      have hfirst := factorBucket_length_le K h (hall h (by simp))
      have htail := ih (fun x hx => hall x (by simp [hx]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith
  have h := hsum (List.range K) (fun h hh => (List.mem_range.mp hh).le)
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

theorem marks_length_le (K : ℕ) : (compositeMarks K).length ≤ 2 * K * 2 ^ K := by
  unfold compositeMarks
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (candidates_length_le K)

theorem factor_in_candidates {K i j : ℕ} (hi : 2 ≤ i) (hiP : i < 2 ^ K)
    (hij : i * j ≤ 2 ^ K) : (i, j) ∈ candidates K := by
  let h := i.size - 1
  have hs : 0 < i.size := Nat.size_pos.mpr (by omega)
  have hhK : h < K := by
    have hsize := Nat.size_le.mpr hiP
    dsimp [h]
    omega
  have hiLow : 2 ^ h ≤ i := Nat.lt_size.mp (by dsimp [h]; omega)
  have hisize : i.size = h + 1 := by dsimp [h]; omega
  have hiHigh : i < 2 ^ h * 2 := by
    have ht := Nat.lt_size_self i
    rw [hisize, pow_succ] at ht
    exact ht
  have ht : i - 2 ^ h < 2 ^ h := by omega
  have hpow : 2 ^ h * 2 ^ (K - h) = 2 ^ K := by
    rw [← pow_add, Nat.add_sub_of_le hhK.le]
  have hj : j < 2 ^ (K - h) + 1 := by
    have hmult := (Nat.mul_le_mul_right j hiLow).trans hij
    have hpos : 0 < 2 ^ h := by positivity
    nlinarith
  apply List.mem_flatMap.mpr
  refine ⟨h, List.mem_range.mpr hhK, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨i - 2 ^ h, List.mem_range.mpr ht, ?_⟩
  apply List.mem_map.mpr
  refine ⟨j, List.mem_range.mpr hj, ?_⟩
  simp [Nat.add_sub_of_le hiLow]

theorem compositeMarks_iff {K n : ℕ} (hn2 : 2 ≤ n) (hnP : n ≤ 2 ^ K) :
    n ∈ compositeMarks K ↔ ¬n.Prime := by
  constructor
  · intro hn
    obtain ⟨⟨i,j⟩, hmem, hprod⟩ := List.mem_map.mp hn
    have hfilter := List.mem_filter.mp hmem |>.2
    simp only [decide_eq_true_eq] at hfilter
    rcases hfilter with ⟨hi, hj, _⟩
    rw [← hprod]
    exact Nat.not_prime_mul (by omega) (by omega)
  · intro hnp
    obtain ⟨i, hidvd, hi2, hin⟩ := (Nat.not_prime_iff_exists_dvd_lt hn2).mp hnp
    obtain ⟨j, hij⟩ := hidvd
    have hj2 : 2 ≤ j := by nlinarith
    apply List.mem_map.mpr
    refine ⟨(i, j), ?_, hij.symm⟩
    apply List.mem_filter.mpr
    refine ⟨factor_in_candidates hi2 (hin.trans_le hnP) (by omega), ?_⟩
    simp only [decide_eq_true_eq]
    exact ⟨hi2, hj2, by omega⟩

theorem clearFlags_read {N : ℕ} (ns : List ℕ) (flags : Vector Bool N) (i : Fin N) :
    (clearFlags ns flags)[i] = if i.val ∈ ns then false else flags[i] := by
  induction ns generalizing flags with
  | nil => simp [clearFlags]
  | cons n ns ih =>
    simp only [clearFlags, ih, List.mem_cons]
    by_cases hn : n = i.val <;> by_cases hmem : i.val ∈ ns <;>
      simp [hn, hmem, eq_comm]

theorem sieveFlags_correct (K : ℕ) (i : Fin (2 ^ K + 1)) :
    (sieveFlags K)[i] = true ↔ i.val.Prime := by
  have hiP : i.val ≤ 2 ^ K := by omega
  unfold sieveFlags
  rw [clearFlags_read]
  by_cases hi2 : 2 ≤ i.val
  · have hm := compositeMarks_iff hi2 hiP
    simp [hi2, hm]
  · have hnp : ¬i.val.Prime := fun h => hi2 h.two_le
    simp [hi2, hnp]

theorem mem_sievedPrimes (K n : ℕ) : n ∈ sievedPrimes K ↔ n ≤ 2 ^ K ∧ n.Prime := by
  constructor
  · intro hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
    refine ⟨by omega, ?_⟩
    exact (sieveFlags_correct K i).mp (List.mem_filter.mp hi).2
  · rintro ⟨hle, hp⟩
    let i : Fin (2 ^ K + 1) := ⟨n, by omega⟩
    apply List.mem_map.mpr
    refine ⟨i, ?_, rfl⟩
    apply List.mem_filter.mpr
    exact ⟨by simp, (sieveFlags_correct K i).mpr hp⟩

theorem sievedPrimes_nodup (K : ℕ) : (sievedPrimes K).Nodup := by
  apply List.Nodup.map Fin.val_injective
  exact (List.nodup_finRange _).filter _

theorem sievedPrimes_length (K : ℕ) : (sievedPrimes K).length = Nat.primeCounting (2 ^ K) := by
  have heq : (sievedPrimes K).toFinset = Nat.primesLE (2 ^ K) := by
    ext n
    simp [mem_sievedPrimes, Nat.mem_primesLE, and_comm]
  rw [← List.toFinset_card_of_nodup (sievedPrimes_nodup K), heq, Nat.primesLE_card_eq_primeCounting]

end PESS.PrimeHashSieve
