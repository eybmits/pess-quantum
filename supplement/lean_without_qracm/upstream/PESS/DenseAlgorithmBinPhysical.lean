module
public import PESS.DenseAlgorithmBinTrace

@[expose] public section

/-!
# Complete bin control from raw rank bits and exact iteration tickets

Both randomness sources are finite products of uniform power-of-two ranks.
Every classical stage uses the instrumented algorithms from `BinTrace`.
The query stage is the actual fixed-iteration Born law of `SearchTrace`.
-/

namespace PESS.DenseAlgorithmBinPhysical

open PESS.DenseBin PESS.DenseAlgorithmLaw PESS.DenseAlgorithmBin PESS.DenseAlgorithmBinTrace
open PESS.DenseAlgorithmSampleExecution PESS.DenseAlgorithmTape PESS.SearchTrace

variable {w : ℕ}

/-- The actual Born law for one fixed quantum iteration ticket. -/
noncomputable def afterListAt (key : Rank w → ℤ) (b : ℕ) (xs : List (Rank w)) (j : ℕ) :
    Law (Option (Rank w × Rank w)) :=
  let table := (prepareRanks key xs).1
  match table.collision with
  | some pair => pureLaw (some pair)
  | none => mapLaw (searchLawAt (fun r => (recoverBound key b table r).isSome) j)
      (fun o => o.bind (recoverBound key b table))

/-- The iteration ticket in the operation trace is the same draw used by the actual search. -/
theorem afterList_average (key : Rank w → ℤ) (b : ℕ) (xs : List (Rank w)) (Q : ℕ) [NeZero Q] :
    bindLaw (PESS.PrimeHash.uniformLaw (Fin Q)) (fun j => afterListAt key b xs j.val) =
      afterListLaw key b xs Q := by
  apply law_eq_of_expect
  intro f
  rw [bind_expect]
  dsimp only [afterListAt, afterListLaw]
  cases hc : (prepareRanks key xs).1.collision with
  | some pair => simp only [pure_expect, Law.expect_const]
  | none =>
      simp only [PESS.DenseAlgorithmLaw.map_expect]
      rw [← bind_expect, searchLawAt_average]

noncomputable def sampledLaw (key : Rank w → ℤ) (b cap k Q : ℕ) :
    Law (Option (Rank w × Rank w)) :=
  bindLaw (tapeLaw (tapeLaw (PESS.PrimeHash.uniformLaw (Rank w)) cap) k)
    (fun tape => match (runWithCost b cap tape).1 with
      | none => pureLaw none
      | some s => afterListLaw key b s.chosen Q)

private theorem bind_map {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq B]
    (p : Law A) (f : A → B) (g : B → Law C) :
    bindLaw (mapLaw p f) g = bindLaw p (fun a => g (f a)) := by
  classical
  apply law_eq_of_expect
  intro h
  rw [bind_expect, PESS.DenseAlgorithmLaw.map_expect, bind_expect]

/-- Raw finite tapes, cached trie state, and costed preprocessing refine the checked bin law. -/
theorem sampledLaw_refines (key : Rank w → ℤ) (b k B num den : ℕ)
    (hk : k ≤ (domain w b).card) :
    sampledLaw key b (PESS.DenseAlgorithmRejection.rejectionCap k) k
      (PESS.SearchBudget.rationalCap B num den) =
        sampleAttempt key (domain w b) k hk B num den := by
  let cap := PESS.DenseAlgorithmRejection.rejectionCap k
  let source := tapeLaw (tapeLaw (PESS.PrimeHash.uniformLaw (Rank w)) cap) k
  let continuation : Option (Finset (Rank w)) → Law (Option (Rank w × Rank w)) := fun o =>
    match o with
    | none => pureLaw none
    | some s => afterSample key (domain w b) s B num den
  change bindLaw source _ = _
  trans bindLaw source (fun tape => continuation (setOutput (runWithCost b cap tape).1))
  · congr 1
    funext tape
    cases hs : (runWithCost b cap tape).1 with
    | none => rfl
    | some s =>
        exact afterListLaw_refines key b s.chosen (run_state_spec b cap tape s hs).2.1 B num den
  rw [← bind_map]
  change bindLaw (runLaw w b cap k) continuation = _
  rw [runLaw_eq_distinct w b cap k hk]
  apply law_eq_of_expect
  intro f
  simp only [sampleAttempt, bind_expect]
  congr 1
  funext o
  cases o <;> simp only [continuation, pure_expect]

/-- The joint physical branch: rank tape first, then its independently generated iteration ticket. -/
noncomputable def sampledPhysical (key : Rank w → ℤ) (b cap k Q : ℕ) [NeZero Q] :
    Law (Option (Rank w × Rank w)) :=
  bindLaw (tapeLaw (tapeLaw (PESS.PrimeHash.uniformLaw (Rank w)) cap) k)
    (fun tape => match (runWithCost b cap tape).1 with
      | none => pureLaw none
      | some s => bindLaw (PESS.PrimeHash.uniformLaw (Fin Q))
          (fun j => afterListAt key b s.chosen j.val))

theorem sampledPhysical_eq (key : Rank w → ℤ) (b cap k Q : ℕ) [NeZero Q] :
    sampledPhysical key b cap k Q = sampledLaw key b cap k Q := by
  unfold sampledPhysical sampledLaw
  congr 1
  funext tape
  cases hs : (runWithCost b cap tape).1 with
  | none => rfl
  | some s => exact afterList_average key b s.chosen Q

/-- A small bin is enumerated by its actual numerical rank range, never by the padded universe. -/
def enumerate (w b : ℕ) (h : b ≤ 2 ^ w) : List (Rank w) :=
  (List.finRange b).map (fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩)

theorem enumerate_length (w b : ℕ) (h : b ≤ 2 ^ w) : (enumerate w b h).length = b := by
  simp [enumerate]

theorem enumerate_nodup (w b : ℕ) (h : b ≤ 2 ^ w) : (enumerate w b h).Nodup := by
  apply List.Nodup.map _ (List.nodup_finRange b)
  intro a c hac
  exact Fin.ext (congrArg (fun r : Rank w => r.val) hac)

theorem enumerate_set (w b : ℕ) (h : b ≤ 2 ^ w) : (enumerate w b h).toFinset = domain w b := by
  ext r
  simp only [List.mem_toFinset, enumerate, List.mem_map, List.mem_finRange, true_and,
    domain, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    exact hv ▸ i.isLt
  · intro hr
    exact ⟨⟨r.val, hr⟩, rfl⟩

noncomputable def enumerationLaw (key : Rank w → ℤ) (b : ℕ) (hb : b ≤ 2 ^ w) :
    Law (Option (Rank w × Rank w)) :=
  pureLaw ((prepareRanks key (enumerate w b hb)).1.collision)

theorem enumerationLaw_refines (key : Rank w → ℤ) (b : ℕ) (hb : b ≤ 2 ^ w) :
    enumerationLaw key b hb = pureLaw ((prepareSample key (domain w b)).collision) := by
  simp only [enumerationLaw, prepareRanks_output key _ (enumerate_nodup w b hb), enumerate_set]

def enumerationTrace (key : Rank w → ℤ) (b : ℕ) (hb : b ≤ 2 ^ w) : List Event :=
  [.classical ((prepareRanks key (enumerate w b hb)).2 + b)]

theorem enumerationTrace_bound (key : Rank w → ℤ) (b : ℕ) (hb : b ≤ 2 ^ w) :
    traceCount (enumerationTrace key b hb) ≤ 13 * (b.log2 + 1) * b := by
  have hp := prepareRanks_work key (enumerate w b hb)
  rw [enumerate_length] at hp
  simp only [traceCount, enumerationTrace, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Event.count, add_zero]
  nlinarith


/-- The numerical rank domain has its counted size even when the padded register is larger. -/
theorem domain_card (w b : ℕ) (hb : b ≤ 2 ^ w) : (domain w b).card = b := by
  rw [domain, Fin.card_filter_val_lt]
  exact Nat.min_eq_right hb

noncomputable def binLaw (key : Rank w → ℤ) (b : ℕ) (hb : b ≤ 2 ^ w)
    (k B num den : ℕ) : Law (Option (Rank w × Rank w)) :=
  if 2 * k < b then
    let Q := PESS.SearchBudget.rationalCap B num den
    letI : NeZero Q := ⟨(PESS.SearchBudget.rationalCap_pos B num den).ne'⟩
    sampledPhysical key b (PESS.DenseAlgorithmRejection.rejectionCap k) k Q
  else enumerationLaw key b hb

/-- Complete physical bin implementation, including small-bin enumeration. -/
theorem binLaw_refines (key : Rank w → ℤ) (b : ℕ) (hb : b ≤ 2 ^ w)
    (k B num den : ℕ) :
    binLaw key b hb k B num den = binAttempt key (domain w b) k B num den := by
  have hc := domain_card w b hb
  by_cases hsmall : 2 * k < b
  · have hk : k ≤ (domain w b).card := by omega
    let : NeZero (PESS.SearchBudget.rationalCap B num den) :=
      ⟨(PESS.SearchBudget.rationalCap_pos B num den).ne'⟩
    rw [binLaw, ite_eq_left hsmall, sampledPhysical_eq, sampledLaw_refines key b k B num den hk]
    simp only [binAttempt, hc, hsmall, dite_true]
  · rw [binLaw, ite_eq_right hsmall, enumerationLaw_refines]
    simp only [binAttempt, hc, hsmall, dite_false]

def binTrace (key : Rank w → ℤ) (b : ℕ) (hb : b ≤ 2 ^ w) (k Q : ℕ)
    (tape : Tape (Tape (Rank w) (PESS.DenseAlgorithmRejection.rejectionCap k)) k)
    (ticket : Fin Q) : List Event :=
  if 2 * k < b then
    sampledTrace key b (PESS.DenseAlgorithmRejection.rejectionCap k) k Q tape ticket
  else enumerationTrace key b hb

def binBudget (w k Q : ℕ) : ℕ :=
  k * stepBudget w (PESS.DenseAlgorithmRejection.rejectionCap k) + 1 +
    26 * ((2 * k).log2 + 1) * k + (2 * Q + 1) * ((2 * k).log2 + 2)

private theorem log2_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr ((Nat.log2_self_le ha).trans h)

/-- Uniform complete-bin event count, including arbitrary bad prime/label choices. -/
theorem binTrace_bound (key : Rank w → ℤ) (b : ℕ) (hb : b ≤ 2 ^ w) (k Q : ℕ)
    (tape : Tape (Tape (Rank w) (PESS.DenseAlgorithmRejection.rejectionCap k)) k)
    (ticket : Fin Q) :
    traceCount (binTrace key b hb k Q tape ticket) ≤ binBudget w k Q := by
  unfold binTrace
  split_ifs with hlarge
  · have hs := sampledTrace_bound key b (PESS.DenseAlgorithmRejection.rejectionCap k) k Q tape ticket
    have hl : k.log2 ≤ (2 * k).log2 := log2_mono (by omega)
    have hc : 12 * (k.log2 + 1) * k ≤ 26 * ((2 * k).log2 + 1) * k := by gcongr; omega
    have hq : (2 * Q + 1) * (k.log2 + 2) ≤ (2 * Q + 1) * ((2 * k).log2 + 2) := by gcongr
    unfold binBudget
    omega
  · have hs := enumerationTrace_bound key b hb
    have hbsmall : b ≤ 2 * k := by omega
    have hl : b.log2 ≤ (2 * k).log2 := log2_mono hbsmall
    have hc : 13 * (b.log2 + 1) * b ≤ 13 * ((2 * k).log2 + 1) * (2 * k) := by gcongr
    have hh : 13 * ((2 * k).log2 + 1) * (2 * k) = 26 * ((2 * k).log2 + 1) * k := by ring
    rw [hh] at hc
    unfold binBudget
    omega

end PESS.DenseAlgorithmBinPhysical
