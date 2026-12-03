module

public import PESS.HybridExecution
public import PESS.DenseAlgorithmBinExecution
public import PESS.CountedDictionaryCost
public import PESS.DenseSamplerCoins

@[expose] public section

/-!
# Contextual native bin histories

Every sampled list is sorted into its actual dictionary before its quantum
backend is instantiated. The selected dictionary is retained in the leaf
law and resource counters. Mixing, rejection, and stopping preserve the
same finite histories and exact original macro trace. A concrete decoder
backend is supplied in `BinHybridBackend`; this generic wiring does not
assume a complexity bound for an arbitrary predicate.
-/

namespace PESS.HybridBinExecution

open DenseBin DenseAlgorithmLaw DenseAlgorithmTape SortedDictionary
open DenseAlgorithmSampleExecution DenseAlgorithmBinTrace DenseAlgorithmBinPhysical
open HybridExecution

set_option maxHeartbeats 2000000

def recover {n : ℕ} (key : Fin n → ℤ) (size : ℕ) (table : Prepared (Fin n)) (z : Fin n) :=
  if z.val < size then (lookup key table (key z)).bind
    (fun t => if z = t then none else some (z, t)) else none

/-- A concrete backend includes its actual finite-j quantum law and decoded
classical recovery. Correctness is data, while resource claims are proved
only after construction from a concrete compiler. -/
structure Backend (n : ℕ) [NeZero n] where
  key : Fin n → ℤ
  keyWithCost : Fin n → ℤ × ℕ
  key_output : ∀z, (keyWithCost z).1 = key z
  decodeBudget : ℕ
  size : ℕ
  size_le : size ≤ n
  recover : Prepared (Fin n) → Fin n → Option (Fin n × Fin n)
  recover_eq : ∀table z, recover table z = HybridBinExecution.recover key size table z
  search : Prepared (Fin n) → ℕ → Law (Option (Fin n))
  search_eq : ∀table j, search table j =
    SearchTrace.searchLawAt (fun z => (HybridBinExecution.recover key size table z).isSome) j
  setupUse : Prepared (Fin n) → Usage
  queryUse : Prepared (Fin n) → ℕ → Usage

def classicalUse (n : ℕ) : Usage := { classicalOps := n }

theorem classicalUse_work (n : ℕ) : (classicalUse n).work = n := by simp [classicalUse, Usage.work]

section Preparation

variable {n : ℕ} [NeZero n] (backend : Backend n)

def macroPrepare (xs : List (Fin n)) : Prepared (Fin n) × ℕ :=
  let ranks := SortCost.sortWithCost (fun a b => decide (a ≤ b)) xs
  let table := DenseAlgorithmDictionaryCost.prepareWithCost backend.key ranks.1
  (table.1, ranks.2 + table.2)

/-- Both the preliminary rank sort and every executed key comparison are
instrumented. The returned table is the same canonical prepared table. -/
def prepareWithCost (xs : List (Fin n)) : Prepared (Fin n) × ℕ :=
  let ranks := SortCost.sortWithCost (fun a b => decide (a ≤ b)) xs
  let table := CountedDictionaryCost.prepareWithCost backend.keyWithCost ranks.1
  (table.1, ranks.2 + table.2)

theorem prepare_output (xs : List (Fin n)) :
    (prepareWithCost backend xs).1 = (macroPrepare backend xs).1 := by
  simp only [prepareWithCost, macroPrepare, CountedDictionaryCost.prepare_output, backend.key_output]

theorem prepare_overhead (K : ℕ) (hkey : ∀z, (backend.keyWithCost z).2 ≤ K) (xs : List (Fin n)) :
    (prepareWithCost backend xs).2 ≤ (2 * K + 1) * (macroPrepare backend xs).2 := by
  have h := CountedDictionaryCost.prepare_overhead backend.keyWithCost K hkey
    (SortCost.sortWithCost (fun a b => decide (a ≤ b)) xs).1
  simp only [backend.key_output] at h
  dsimp only [prepareWithCost, macroPrepare]
  nlinarith

/-- The final rank-pair decode is covered even when preparation finds an
early collision. A nonempty output uses at least one retained record. -/
def preparationUse (xs : List (Fin n)) : Usage where
  classicalOps := (prepareWithCost backend xs).2 + backend.decodeBudget * xs.length
  retainedRecords := (prepareWithCost backend xs).2 + 2 * xs.length

theorem preparationUse_work (xs : List (Fin n)) :
    (preparationUse backend xs).work = (prepareWithCost backend xs).2 + backend.decodeBudget * xs.length := rfl

end Preparation

variable {w : ℕ} (backend : Backend (2 ^ w))

/-- The native backend is instantiated after sorting this history's actual
sample. Early dictionary collisions execute no quantum query. -/
noncomputable def afterList (xs : List (Rank w)) (Q : ℕ) (ticket : Fin Q) :
    HybridExecution.Execution (Option (Rank w × Rank w)) :=
  let prepared := prepareRanks backend.key xs
  let table := prepared.1
  match table.collision with
  | some pair => HybridExecution.Execution.atom (pureLaw (some pair))
      [.classical prepared.2] (preparationUse backend xs)
  | none => HybridExecution.Execution.atom
      (mapLaw (backend.search table ticket.val) (fun o => o.bind (backend.recover table)))
      [.classical prepared.2, .quantumSearch ticket.val (table.data.size.log2 + 1)]
      ((preparationUse backend xs).thenUse
        ((backend.setupUse table).thenUse (backend.queryUse table ticket.val)))

theorem afterList_flow (xs : List (Rank w)) (Q : ℕ) (ticket : Fin Q) :
    (afterList backend xs Q ticket).flow = DenseAlgorithmExecution.Execution.atom
      (DenseAlgorithmBinExecution.afterListNatural backend.key backend.size xs ticket.val)
      (afterListTrace backend.key xs Q ticket) := by
  dsimp only [afterList, DenseAlgorithmBinExecution.afterListNatural, afterListTrace]
  cases hc : (prepareRanks backend.key xs).1.collision with
  | some pair => rfl
  | none =>
    change DenseAlgorithmExecution.Execution.atom _ _ = DenseAlgorithmExecution.Execution.atom _ _
    rw [backend.search_eq, SearchReindex.searchLawWith_refines]
    congr 2
    funext o
    cases o with
    | none => rfl
    | some z => exact backend.recover_eq _ z

theorem prepareRanks_work_lower (xs : List (Rank w)) :
    (prepareRanks backend.key xs).1.data.size ≤ (prepareRanks backend.key xs).2 := by
  rw [prepareRanks_size]
  simp only [prepareRanks, DenseAlgorithmDictionaryCost.prepareWithCost, SortCost.sort_length]
  omega

theorem afterList_overhead (factor : ℝ) (hf : 0 ≤ factor)
    (xs : List (Rank w)) (Q : ℕ) (ticket : Fin Q)
    (hsetup : (((preparationUse backend xs).work + (backend.setupUse (prepareRanks backend.key xs).1).work : ℕ) : ℝ) ≤
      factor * (prepareRanks backend.key xs).2)
    (hquery : ((backend.queryUse (prepareRanks backend.key xs).1 ticket.val).work : ℝ) ≤
      factor * ((2 * ticket.val + 1) * ((prepareRanks backend.key xs).1.data.size.log2 + 2) : ℕ)) :
    (afterList backend xs Q ticket).Overhead (factor + 2) := by
  have hs := hsetup
  have hq := hquery
  push_cast at hs
  dsimp only [afterList]
  cases hc : (prepareRanks backend.key xs).1.collision with
  | some pair =>
    intro h
    simp only [HybridExecution.Execution.atom, DenseAlgorithmExecution.Execution.atom, traceCount,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Event.count, add_zero]
    have hn : (0 : ℝ) ≤ (prepareRanks backend.key xs).2 := Nat.cast_nonneg _
    have hu : (0 : ℝ) ≤ (backend.setupUse (prepareRanks backend.key xs).1).work := Nat.cast_nonneg _
    nlinarith
  | none =>
    intro h
    simp only [HybridExecution.Execution.atom, DenseAlgorithmExecution.Execution.atom, Usage.work_thenUse,
      Nat.cast_add, traceCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Event.count, add_zero]
    have hcount : (0 : ℝ) ≤ ((2 * ticket.val + 1) * ((prepareRanks backend.key xs).1.data.size.log2 + 2) : ℕ) :=
      Nat.cast_nonneg _
    change _ ≤ (factor + 2) * ((prepareRanks backend.key xs).2 +
      ((2 * ticket.val + 1) * ((prepareRanks backend.key xs).1.data.size.log2 + 2) : ℕ) : ℝ)
    nlinarith

noncomputable def sampled (cap k Q : ℕ) [NeZero Q] :
    HybridExecution.Execution (Option (Rank w × Rank w)) :=
  (HybridExecution.Execution.mixed (tapeLaw (tapeLaw (PrimeHash.uniformLaw (Rank w)) cap) k)
    (fun tape =>
      let sample := runWithCost backend.size cap tape
      match sample.1 with
      | none => HybridExecution.Execution.atom (pureLaw none)
          [.classical sample.2] (classicalUse (sample.2 + DenseSamplerCoins.runCoins backend.size cap tape))
      | some s => HybridExecution.Execution.mixed (PrimeHash.uniformLaw (Fin Q))
          (fun ticket => (afterList backend s.chosen Q ticket).prepend
            [.classical sample.2] (classicalUse (sample.2 + DenseSamplerCoins.runCoins backend.size cap tape))))).retain (k * (w + 4))

theorem sampled_flow (cap k Q : ℕ) [NeZero Q] :
    (sampled backend cap k Q).flow = DenseAlgorithmBinExecution.sampled backend.key backend.size cap k Q := by
  dsimp only [sampled, HybridExecution.Execution.mixed, HybridExecution.Execution.retain,
    DenseAlgorithmBinExecution.sampled]
  congr 1
  funext tape
  cases hs : (runWithCost backend.size cap tape).1 with
  | none => rfl
  | some s =>
    dsimp only [HybridExecution.Execution.mixed]
    congr 1
    funext ticket
    dsimp only [HybridExecution.Execution.prepend]
    rw [afterList_flow]
    rfl

theorem sampled_overhead (factor : ℝ) (hf : 0 ≤ factor) (cap k Q : ℕ) [NeZero Q]
    (hsetup : ∀xs, xs.length ≤ k →
      (((preparationUse backend xs).work + (backend.setupUse (prepareRanks backend.key xs).1).work : ℕ) : ℝ) ≤
        factor * (prepareRanks backend.key xs).2)
    (hquery : ∀table, table.data.size ≤ k → ∀j, ((backend.queryUse table j).work : ℝ) ≤
      factor * ((2 * j + 1) * (table.data.size.log2 + 2) : ℕ))
    : (sampled backend cap k Q).Overhead (factor + 2) := by
  apply HybridExecution.Execution.retain_overhead
  apply HybridExecution.Execution.mixed_overhead
  intro tape
  have hcoins : (DenseSamplerCoins.runCoins backend.size cap tape : ℝ) ≤ (runWithCost backend.size cap tape).2 := by
    exact_mod_cast DenseSamplerCoins.runCoins_le backend.size cap tape
  dsimp only
  cases hs : (runWithCost backend.size cap tape).1 with
  | none =>
    apply HybridExecution.Execution.atom_overhead
    simp only [classicalUse_work, Nat.cast_add, traceCount, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Event.count, add_zero]
    have hn : (0 : ℝ) ≤ (runWithCost backend.size cap tape).2 := Nat.cast_nonneg _
    nlinarith
  | some s =>
    apply HybridExecution.Execution.mixed_overhead
    intro ticket
    apply HybridExecution.Execution.prepend_overhead
    · simp only [classicalUse_work, Nat.cast_add, traceCount, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Event.count, add_zero]
      have hn : (0 : ℝ) ≤ (runWithCost backend.size cap tape).2 := Nat.cast_nonneg _
      nlinarith
    · have hsize : (prepareRanks backend.key s.chosen).1.data.size ≤ k := by
        rw [prepareRanks_size, (run_state_spec backend.size cap tape s hs).1]
      exact afterList_overhead backend factor hf s.chosen Q ticket
        (hsetup _ (by rw [(run_state_spec backend.size cap tape s hs).1])) (hquery _ hsize _)

noncomputable def run (k B num den : ℕ) :
    HybridExecution.Execution (Option (Rank w × Rank w)) :=
  if 2 * k < backend.size then
    let Q := SearchBudget.rationalCap B num den
    letI : NeZero Q := ⟨(SearchBudget.rationalCap_pos B num den).ne'⟩
    sampled backend (DenseAlgorithmRejection.rejectionCap k) k Q
  else HybridExecution.Execution.atom (enumerationLaw backend.key backend.size backend.size_le)
    (enumerationTrace backend.key backend.size backend.size_le)
    ((preparationUse backend (enumerate w backend.size backend.size_le)).thenUse (classicalUse backend.size))

theorem run_flow (k B num den : ℕ) : (run backend k B num den).flow =
    DenseAlgorithmBinExecution.run backend.key backend.size backend.size_le k B num den := by
  letI : NeZero (SearchBudget.rationalCap B num den) := ⟨(SearchBudget.rationalCap_pos B num den).ne'⟩
  dsimp only [run, DenseAlgorithmBinExecution.run]
  split_ifs
  · exact sampled_flow backend _ _ _
  · rfl

theorem run_output (k B num den : ℕ) : (run backend k B num den).output =
    DenseAlgorithmBin.binAttempt backend.key (domain w backend.size) k B num den := by
  rw [HybridExecution.Execution.output, run_flow, DenseAlgorithmBinExecution.run_output]

theorem run_overhead (factor : ℝ) (hf : 0 ≤ factor) (k B num den : ℕ)
    (hsetup : ∀xs, xs.length ≤ k →
      (((preparationUse backend xs).work + (backend.setupUse (prepareRanks backend.key xs).1).work : ℕ) : ℝ) ≤
        factor * (prepareRanks backend.key xs).2)
    (henumerate : ∀xs, xs.length ≤ 2 * k → ((preparationUse backend xs).work : ℝ) ≤
      factor * (prepareRanks backend.key xs).2)
    (hquery : ∀table, table.data.size ≤ k → ∀j, ((backend.queryUse table j).work : ℝ) ≤
      factor * ((2 * j + 1) * (table.data.size.log2 + 2) : ℕ))
    : (run backend k B num den).Overhead (factor + 2) := by
  letI : NeZero (SearchBudget.rationalCap B num den) := ⟨(SearchBudget.rationalCap_pos B num den).ne'⟩
  dsimp only [run]
  split_ifs with hlarge
  · exact sampled_overhead backend factor hf _ _ _ hsetup hquery
  · apply HybridExecution.Execution.atom_overhead
    rw [Usage.work_thenUse, classicalUse_work, Nat.cast_add]
    have hp := henumerate (enumerate w backend.size backend.size_le) (by rw [enumerate_length]; omega)
    simp only [enumerationTrace, traceCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Event.count, add_zero, Nat.cast_add]
    have hn : (0 : ℝ) ≤ (prepareRanks backend.key (enumerate w backend.size backend.size_le)).2 := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ backend.size := Nat.cast_nonneg _
    nlinarith

end PESS.HybridBinExecution
