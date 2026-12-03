module
public import PESS.DenseAlgorithmExecution
public import PESS.DenseAlgorithmCost
public import PESS.SearchReindex

@[expose] public section

/-!
# The actual bin output and operation trace on a single finite history

This connects the exact success law with the resource analysis: the table
constructor, sampled rank tape, quantum iteration ticket, Born outcome, and
stopping branch belong to one execution object. No running-time premise is
conditioned on a bin being useful.
-/

namespace PESS.DenseAlgorithmBinExecution

open PESS.DenseBin PESS.DenseAlgorithmLaw PESS.DenseAlgorithmTape
open PESS.DenseAlgorithmSampleExecution PESS.DenseAlgorithmBinTrace
open PESS.DenseAlgorithmBinPhysical PESS.DenseAlgorithmExecution

variable {w : ℕ}

/-- Natural rank order is the identity on the actual padded binary register. -/
def identityRank (w : ℕ) : Rank w ≃ Fin (Fintype.card (Rank w)) where
  toFun r := ⟨r.val, by simp⟩
  invFun r := ⟨r.val, by simpa using r.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Fixed-iteration search using the literal natural decoder, never a chosen enumeration. -/
noncomputable def afterListNatural (key : Rank w → ℤ) (b : ℕ) (xs : List (Rank w)) (j : ℕ) :
    Law (Option (Rank w × Rank w)) :=
  let table := (prepareRanks key xs).1
  match table.collision with
  | some pair => pureLaw (some pair)
  | none => mapLaw (PESS.SearchReindex.searchLawWith (identityRank w)
      (fun r => (recoverBound key b table r).isSome) j)
      (fun o => o.bind (recoverBound key b table))

theorem afterListNatural_refines (key : Rank w → ℤ) (b : ℕ) (xs : List (Rank w)) (j : ℕ) :
    afterListNatural key b xs j = afterListAt key b xs j := by
  dsimp only [afterListNatural, afterListAt]
  cases hc : (prepareRanks key xs).1.collision with
  | some pair => rfl
  | none => rw [PESS.SearchReindex.searchLawWith_refines]

noncomputable def sampled (key : Rank w → ℤ) (b cap k Q : ℕ) [NeZero Q] :
    Execution (Option (Rank w × Rank w)) :=
  Execution.mixed (tapeLaw (tapeLaw (PESS.PrimeHash.uniformLaw (Rank w)) cap) k)
    (fun tape =>
      let sample := runWithCost b cap tape
      match sample.1 with
      | none => Execution.atom (pureLaw none) [.classical sample.2]
      | some s => Execution.mixed (PESS.PrimeHash.uniformLaw (Fin Q))
          (fun ticket => Execution.atom (afterListNatural key b s.chosen ticket.val)
            (.classical sample.2 :: afterListTrace key s.chosen Q ticket)))

theorem sampled_output (key : Rank w → ℤ) (b cap k Q : ℕ) [NeZero Q] :
    (sampled key b cap k Q).output = sampledPhysical key b cap k Q := by
  dsimp only [sampled, sampledPhysical]
  rw [Execution.mixed_output]
  congr 1
  funext tape
  cases hs : (runWithCost b cap tape).1 with
  | none => exact Execution.atom_output _ _
  | some s =>
      rw [Execution.mixed_output]
      congr 1
      funext ticket
      rw [Execution.atom_output, afterListNatural_refines]

theorem sampled_bounded (key : Rank w → ℤ) (b cap k Q : ℕ) [NeZero Q] (C : ℝ)
    (hC : ∀ (tape : Tape (Tape (Rank w) cap) k) (ticket : Fin Q),
      (traceCount (sampledTrace key b cap k Q tape ticket) : ℝ) ≤ C) :
    (sampled key b cap k Q).Bounded C := by
  apply Execution.mixed_bounded
  intro tape
  dsimp only
  cases hs : (runWithCost b cap tape).1 with
  | none =>
      simp only
      intro h
      simpa only [sampledTrace, hs, Execution.atom] using hC tape ⟨0, NeZero.pos Q⟩
  | some s =>
      simp only
      apply Execution.mixed_bounded
      intro ticket h
      simpa only [sampledTrace, hs, Execution.atom] using hC tape ticket

/-- Complete finite history for the actual sampled or small-bin enumeration branch. -/
noncomputable def run (key : Rank w → ℤ) (b : ℕ) (hb : b ≤ 2 ^ w)
    (k B num den : ℕ) : Execution (Option (Rank w × Rank w)) :=
  if 2 * k < b then
    let Q := PESS.SearchBudget.rationalCap B num den
    letI : NeZero Q := ⟨(PESS.SearchBudget.rationalCap_pos B num den).ne'⟩
    sampled key b (PESS.DenseAlgorithmRejection.rejectionCap k) k Q
  else Execution.atom (enumerationLaw key b hb) (enumerationTrace key b hb)

theorem run_output (key : Rank w → ℤ) (b : ℕ) (hb : b ≤ 2 ^ w) (k B num den : ℕ) :
    (run key b hb k B num den).output =
      PESS.DenseAlgorithmBin.binAttempt key (domain w b) k B num den := by
  let : NeZero (PESS.SearchBudget.rationalCap B num den) :=
    ⟨(PESS.SearchBudget.rationalCap_pos B num den).ne'⟩
  trans binLaw key b hb k B num den
  · dsimp only [run, binLaw]
    split_ifs with h
    · exact sampled_output key b _ k _
    · exact Execution.atom_output _ _
  · exact binLaw_refines key b hb k B num den

private def filled {A : Type} (a : A) : (n : ℕ) → Tape A n
  | 0 => ()
  | n + 1 => (a, filled a n)

theorem run_bounded (key : Rank w → ℤ) (b : ℕ) (hb : b ≤ 2 ^ w) (k B num den : ℕ) :
    (run key b hb k B num den).Bounded
      (binBudget w k (PESS.SearchBudget.rationalCap B num den)) := by
  let Q := PESS.SearchBudget.rationalCap B num den
  let : NeZero Q := ⟨(PESS.SearchBudget.rationalCap_pos B num den).ne'⟩
  dsimp only [run]
  split_ifs with hlarge
  · apply sampled_bounded
    intro tape ticket
    have h := binTrace_bound key b hb k Q tape ticket
    rw [binTrace, ite_eq_left hlarge] at h
    exact_mod_cast h
  · intro h
    have bound := binTrace_bound key b hb k Q
      (filled (filled (⟨0, Nat.two_pow_pos w⟩ : Rank w)
        (PESS.DenseAlgorithmRejection.rejectionCap k)) k)
      ⟨0, NeZero.pos Q⟩
    rw [binTrace, ite_eq_right hlarge] at bound
    exact_mod_cast bound

end PESS.DenseAlgorithmBinExecution
