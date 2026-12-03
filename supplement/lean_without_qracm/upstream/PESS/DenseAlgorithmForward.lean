module
public import PESS.DenseAlgorithmDistinct
public import PESS.DenseAlgorithmLaw

@[expose] public section

/-!
# Forward operational law of capped distinct sampling

The sampler starts from the empty chosen set, makes a capped fresh-rank
selection, inserts the accepted rank, and repeats. Its forward execution
law equals the previously analyzed backward path-weight law. This equality
permits the chosen-set representation to be replaced by the checked sparse
trie without re-assuming a uniform subset sampler.
-/

namespace PESS.DenseAlgorithmForward

open scoped BigOperators
open PESS.DenseBin PESS.DenseAlgorithmLaw PESS.DenseAlgorithmDistinct
open PESS.DenseAlgorithmRejection

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- One actual capped selection followed by insertion; failure remains absorbing. -/
def grow (domain : Finset α) (cap : ℕ) : Option (Finset α) → Law (Option (Finset α))
  | none => pureLaw none
  | some chosen => mapLaw
      (cappedReject (PESS.PrimeHash.uniformLaw α) (fresh domain chosen) cap)
      (Option.map (fun x => insert x chosen))

/-- The operational sampler makes exactly `k` fresh selections unless one aborts. -/
def forward (domain : Finset α) (cap : ℕ) : ℕ → Law (Option (Finset α))
  | 0 => pureLaw (some ∅)
  | k + 1 => bindLaw (forward domain cap k) (grow domain cap)

theorem grow_none_some (domain : Finset α) (cap : ℕ) (out : Finset α) :
    (grow domain cap none).weight (some out) = 0 := by simp [grow, pureLaw]

theorem grow_some_weight (domain chosen out : Finset α) (cap : ℕ) :
    (grow domain cap (some chosen)).weight (some out) =
      ∑ x, if insert x chosen = out then
        (cappedReject (PESS.PrimeHash.uniformLaw α) (fresh domain chosen) cap).weight (some x) else 0 := by
  simp [grow, mapLaw, bindLaw, pureLaw, Fintype.sum_option]

theorem insert_preimage_sum (domain out : Finset α) (cap k : ℕ) (x : α) :
    (∑ chosen : Finset α, sampleWeight domain cap k chosen *
      (if insert x chosen = out then
        (cappedReject (PESS.PrimeHash.uniformLaw α) (fresh domain chosen) cap).weight (some x) else 0)) =
      if x ∈ out then sampleWeight domain cap k (out.erase x) *
        (cappedReject (PESS.PrimeHash.uniformLaw α) (fresh domain (out.erase x)) cap).weight (some x) else 0 := by
  rw [Finset.sum_eq_single (out.erase x)]
  · by_cases hx : x ∈ out
    · simp [hx, Finset.insert_erase hx]
    · have hi : insert x (out.erase x) ≠ out := by
        intro h
        exact hx (h ▸ Finset.mem_insert_self x (out.erase x))
      simp [hx]
  · intro chosen _ hchosen
    by_cases hi : insert x chosen = out
    · by_cases hx : x ∈ chosen
      · have hz := capped_support (PESS.PrimeHash.uniformLaw α)
          (fresh domain chosen) cap x (by simp [fresh, hx])
        simp [hi, hz]
      · exfalso
        apply hchosen
        have hh := congrArg (fun s : Finset α => s.erase x) hi
        simpa only [Finset.erase_insert hx] using hh
    · simp [hi]
  · simp

/-- Exact equality of the forward executed successful weights and the path expansion. -/
theorem forward_some (domain : Finset α) (cap k : ℕ) (out : Finset α) :
    (forward domain cap k).weight (some out) = sampleWeight domain cap k out := by
  induction k generalizing out with
  | zero => simp [forward, pureLaw, sampleWeight, eq_comm]
  | succ k ih =>
      change (∑ o, (forward domain cap k).weight o * (grow domain cap o).weight (some out)) = _
      rw [Fintype.sum_option, grow_none_some, mul_zero, zero_add]
      simp_rw [ih, grow_some_weight, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [insert_preimage_sum]
      rw [Finset.sum_ite_mem]
      simp only [Finset.univ_inter]
      rfl

/-- The actual execution refines the exact analyzed distinct-set law, including failure. -/
theorem forward_eq_distinct (domain : Finset α) (cap k : ℕ) (hk : k ≤ domain.card) :
    forward domain cap k = distinctLaw domain cap k hk := by
  have hs : ∀ out, (forward domain cap k).weight (some out) =
      (distinctLaw domain cap k hk).weight (some out) := forward_some domain cap k
  have hn : (forward domain cap k).weight none = (distinctLaw domain cap k hk).weight none := by
    have ha := (forward domain cap k).weight_sum
    have hb := (distinctLaw domain cap k hk).weight_sum
    rw [Fintype.sum_option] at ha hb
    simp_rw [hs] at ha
    linarith
  have hw : (forward domain cap k).weight = (distinctLaw domain cap k hk).weight := by
    funext o
    cases o with
    | none => exact hn
    | some out => exact hs out
  cases h₁ : forward domain cap k
  cases h₂ : distinctLaw domain cap k hk
  simp only [h₁, h₂] at hw
  cases hw
  rfl

end
end PESS.DenseAlgorithmForward
