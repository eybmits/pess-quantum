module

public import PESS.BinHybridBackendResources
public import PESS.HybridClassicalExecution

@[expose] public section

/-! Sequential live-space bounds for the actual contextual bin histories. -/

namespace PESS.HybridExecution.Execution

variable {A : Type} [Fintype A]

theorem atom_space (p : DenseBin.Law A) (events : List DenseAlgorithmBinTrace.Event) (u : Usage)
    (bits records : ℕ) (hu : u.SpaceBound bits records) :
    (atom p events u).SpaceBound bits records := fun _ => hu

theorem prepend_space_first (e : Execution A) (events : List DenseAlgorithmBinTrace.Event) (u : Usage)
    (bits records : ℕ) (hu : u.SpaceBound bits records) (he : e.SpaceBound bits records) :
    (e.prepend events u).SpaceBound bits records :=
  fun h => Usage.thenUse_space _ _ _ _ hu (he h)

end PESS.HybridExecution.Execution

namespace PESS.HybridBinExecution

open HybridExecution DenseAlgorithmSampleExecution DenseAlgorithmBinTrace DenseAlgorithmBinPhysical

set_option maxHeartbeats 2500000

variable {w : ℕ} (backend : Backend (2 ^ w))

theorem classicalUse_space (n bits records : ℕ) : (classicalUse n).SpaceBound bits records :=
  ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem afterList_space (xs : List (Rank w)) (Q : ℕ) (ticket : Fin Q) (bits records : ℕ)
    (hp : (preparationUse backend xs).SpaceBound bits records)
    (hs : (backend.setupUse (prepareRanks backend.key xs).1).SpaceBound bits records)
    (hq : (backend.queryUse (prepareRanks backend.key xs).1 ticket.val).SpaceBound bits records) :
    (afterList backend xs Q ticket).SpaceBound bits records := by
  dsimp only [afterList]
  split
  · exact HybridExecution.Execution.atom_space _ _ _ _ _ hp
  · exact HybridExecution.Execution.atom_space _ _ _ _ _
      (Usage.thenUse_space _ _ _ _ hp (Usage.thenUse_space _ _ _ _ hs hq))

theorem sampled_space (cap k Q : ℕ) [NeZero Q] (bits records : ℕ)
    (hp : ∀xs, xs.length ≤ k → (preparationUse backend xs).SpaceBound bits records)
    (hs : ∀table, table.data.size ≤ k → (backend.setupUse table).SpaceBound bits records)
    (hq : ∀table, table.data.size ≤ k → ∀j, (backend.queryUse table j).SpaceBound bits records) :
    (sampled backend cap k Q).SpaceBound bits (k * (w + 4) + records) := by
  apply HybridExecution.Execution.retain_space
  apply HybridExecution.Execution.mixed_space
  intro tape
  dsimp only
  cases he : (runWithCost backend.size cap tape).1 with
  | none => exact HybridExecution.Execution.atom_space _ _ _ _ _ (classicalUse_space _ _ _)
  | some s =>
    apply HybridExecution.Execution.mixed_space
    intro ticket
    apply HybridExecution.Execution.prepend_space_first
    · exact classicalUse_space _ _ _
    · have hn : s.chosen.length ≤ k := by rw [(run_state_spec backend.size cap tape s he).1]
      have ht : (prepareRanks backend.key s.chosen).1.data.size ≤ k := by rw [prepareRanks_size]; exact hn
      exact afterList_space backend _ _ _ _ _ (hp _ hn) (hs _ ht) (hq _ ht _)

theorem run_space (k B num den bits records : ℕ)
    (hp : ∀xs, xs.length ≤ 2 * k → (preparationUse backend xs).SpaceBound bits records)
    (hs : ∀table, table.data.size ≤ k → (backend.setupUse table).SpaceBound bits records)
    (hq : ∀table, table.data.size ≤ k → ∀j, (backend.queryUse table j).SpaceBound bits records) :
    (run backend k B num den).SpaceBound bits (k * (w + 4) + records) := by
  letI : NeZero (SearchBudget.rationalCap B num den) := ⟨(SearchBudget.rationalCap_pos B num den).ne'⟩
  dsimp only [run]
  split_ifs with hlarge
  · exact sampled_space backend _ k _ bits records (fun xs hx => hp xs (by omega)) hs hq
  · apply HybridExecution.Execution.space_mono _ ?_ (le_refl bits) (Nat.le_add_left records (k * (w + 4)))
    apply HybridExecution.Execution.atom_space
    apply Usage.thenUse_space
    · exact hp _ (by rw [enumerate_length]; omega)
    · exact classicalUse_space _ _ _

theorem castRun_space {n : ℕ} [NeZero n] (w : ℕ) (hn : n = 2 ^ w) (backend : Backend n)
    (k B num den bits records : ℕ)
    (hp : ∀xs, xs.length ≤ 2 * k → (preparationUse backend xs).SpaceBound bits records)
    (hs : ∀table, table.data.size ≤ k → (backend.setupUse table).SpaceBound bits records)
    (hq : ∀table, table.data.size ≤ k → ∀j, (backend.queryUse table j).SpaceBound bits records) :
    (castRun w hn backend k B num den).SpaceBound bits (k * (w + 4) + records) := by
  subst n
  exact run_space backend k B num den bits records hp hs hq

end PESS.HybridBinExecution

namespace PESS.BinHybridSpace

open CountingBitAdditive CountingBox SortedDictionary HybridExecution BinHybridBackend BinHybridBackendResources

set_option maxHeartbeats 3000000

variable {p : ℕ} [NeZero p] (program : CountingBitAdditive.Program) {r : ZMod p}
variable (C : Certified (reduced p program) r)

def bits (k : ℕ) : ℕ := 32768 * BinHybridBackendResources.width program C k ^ 3

def records (k : ℕ) : ℕ :=
  (80 * FixedPredicateExecution.descriptionSize program ^ 2 + 1) *
      (12 * ((2 * k).log2 + 1) * (2 * k)) + 4 * k +
    2 * ((3 * CountingResource.programBits program + 1) * (2 * p + 1) + k * (k.log2 + 2) + 1)

theorem code_records_le (k : ℕ) (table : Prepared C.ranked.Rank) (ht : table.data.size ≤ k) :
    2 * (BinWordPredicate.code program C table (FixedPredicateExecution.capture program C table)).code.capturedRecords ≤
      records (p := p) program k := by
  rw [BinWordPredicateResources.code_records]
  have hlog := log2_mono ht
  have hm := Nat.mul_le_mul ht (Nat.add_le_add_right hlog 2)
  unfold records
  omega

theorem setup_space (k : ℕ) (table : Prepared C.ranked.Rank) (ht : table.data.size ≤ k) :
    (setupUse program C table).SpaceBound (bits program C k) (records (p := p) program k) :=
  ⟨Nat.zero_le _, code_records_le program C k table ht⟩

theorem query_space (k : ℕ) (table : Prepared C.ranked.Rank) (ht : table.data.size ≤ k) (j : ℕ) :
    (queryUse program C table j).SpaceBound (bits program C k) (records (p := p) program k) := by
  constructor
  · apply max_le
    · have h := NativeSearchReflection.activeBits_bound C.ranked.Rank
      have hb := searchBits_le program C k
      have hB := width_pos program C k
      have hlin : BinHybridBackendResources.width program C k ≤ BinHybridBackendResources.width program C k ^ 3 :=
        Nat.le_self_pow (by decide) _
      have h3 := Nat.one_le_pow 3 _ hB
      change NativeSearchReflection.activeBits C.ranked.Rank ≤ bits program C k
      unfold bits
      omega
    · have h := BinHybridResources.activeBits_bound program C table (FixedPredicateExecution.capture program C table)
      have hp := Nat.pow_le_pow_left (querySize_le program C k table ht) 3
      exact h.trans (Nat.mul_le_mul_left 32768 hp)
  · exact code_records_le program C k table ht

theorem preparation_space (k : ℕ) (xs : List C.ranked.Rank) (hx : xs.length ≤ 2 * k) :
    (HybridBinExecution.preparationUse (backend program C) xs).SpaceBound (bits program C k) (records (p := p) program k) := by
  constructor
  · exact Nat.zero_le _
  · have hp := HybridBinExecution.prepare_overhead (backend program C)
      (40 * FixedPredicateExecution.descriptionSize program ^ 2) (FixedPredicateExecution.rankKey_work program C) xs
    have hs := SortCost.sort_work_bound (fun a b : C.ranked.Rank => decide (a ≤ b)) xs
    have ht := DenseAlgorithmDictionaryCost.prepare_work (backend program C).key
      (SortCost.sortWithCost (fun a b => decide (a ≤ b)) xs).1
    rw [SortCost.sort_length] at ht
    have hold : (HybridBinExecution.macroPrepare (backend program C) xs).2 ≤ 12 * (xs.length.log2 + 1) * xs.length := by
      dsimp only [HybridBinExecution.macroPrepare]
      nlinarith only [hs, ht]
    have hlog := log2_mono hx
    have hmacro : 12 * (xs.length.log2 + 1) * xs.length ≤ 12 * ((2 * k).log2 + 1) * (2 * k) := by
      gcongr
    have hm := Nat.mul_le_mul_left (80 * FixedPredicateExecution.descriptionSize program ^ 2 + 1) (hold.trans hmacro)
    change (HybridBinExecution.prepareWithCost (backend program C) xs).2 + 2 * xs.length ≤ _
    unfold records
    nlinarith only [hp, hm, hx]

theorem rankRun_space (k B num den : ℕ) :
    (rankRun program C k B num den).SpaceBound (bits program C k)
      (k * (DenseAlgorithmRankExecution.dimensionBits C.ranked.size + 4) + records (p := p) program k) := by
  apply HybridBinExecution.castRun_space
  · exact preparation_space program C k
  · exact setup_space program C k
  · exact query_space program C k

theorem run_space (k B num den : ℕ) :
    (BinHybridBackend.run program C k B num den).SpaceBound (bits program C k)
      (k * (DenseAlgorithmRankExecution.dimensionBits C.ranked.size + 4) + records (p := p) program k) :=
  rankRun_space program C k B num den

end PESS.BinHybridSpace
