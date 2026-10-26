module
public import PESS.DenseAlgorithmTape

@[expose] public section

/-!
# Executed distinct-rank sampling with bounded work and storage

The actual program stores a chosen-rank list and a sparse trie. Its source
is a finite independent tape of padded power-of-two ranks. The set-valued
probability semantics is only a proof view of the cached state: no rank
universe or powerset is materialized by the executable program.
-/

namespace PESS.DenseAlgorithmSampleExecution

open PESS.DenseAlgorithmTape PESS.DenseAlgorithmTrie
open PESS.DenseAlgorithmRejection PESS.DenseAlgorithmLaw

abbrev Rank (w : ℕ) := Fin (2 ^ w)

local instance {A : Type} [DecidableEq A] (d c : Finset A) (x : A) :
    Decidable (fresh d c x) := inferInstanceAs (Decidable (x ∈ d ∧ x ∉ c))

structure State (w : ℕ) where
  chosen : List (Rank w)
  tree : Trie
  correct : tree = ofRanks w chosen

def initial (w : ℕ) : State w := ⟨[], .empty, rfl⟩

def addWithCost {w : ℕ} (s : State w) (r : Rank w) : State w × ℕ :=
  let v := insertWithCost s.tree (rankBits w r)
  (⟨r :: s.chosen, v.1, by rw [insert_output, s.correct]; rfl⟩, v.2 + 1)

theorem add_chosen {w : ℕ} (s : State w) (r : Rank w) :
    (addWithCost s r).1.chosen = r :: s.chosen := rfl

theorem add_work {w : ℕ} (s : State w) (r : Rank w) :
    (addWithCost s r).2 = 4 * w + 2 := by
  simp [addWithCost, insert_work, rankBits_length]

/-- Every draw uses one numerical range test and one fixed-width trie path. -/
def rejectWithCost {w : ℕ} (b : ℕ) (s : State w) : {cap : ℕ} → Tape (Rank w) cap → Option (Rank w) × ℕ
  | 0, _ => (none, 1)
  | _ + 1, (r, rest) =>
      let v := lookupWithCost s.tree (rankBits w r)
      if decide (r.val < b) && !v.1 then (some r, v.2 + 4)
      else
        let tail := rejectWithCost b s rest
        (tail.1, tail.2 + v.2 + 4)

def domain (w b : ℕ) : Finset (Rank w) := Finset.univ.filter (fun r => r.val < b)

theorem test_exact {w : ℕ} (b : ℕ) (s : State w) (r : Rank w) :
    (decide (r.val < b) && !(lookupWithCost s.tree (rankBits w r)).1) =
      decide (fresh (domain w b) s.chosen.toFinset r) := by
  rw [lookup_output, s.correct, contains_ofRanks]
  simp [fresh, domain]

theorem reject_output {w : ℕ} (b : ℕ) (s : State w) {cap : ℕ} (tape : Tape (Rank w) cap)
    (dec : DecidablePred (fresh (domain w b) s.chosen.toFinset)) :
    (rejectWithCost b s tape).1 =
      @reject (Rank w) (fresh (domain w b) s.chosen.toFinset) dec cap tape := by
  induction cap with
  | zero => rfl
  | succ cap ih =>
      rcases tape with ⟨r, rest⟩
      simp only [rejectWithCost, test_exact, reject]
      split_ifs <;> simp_all

/-- The cap is an actual worst-case bound, independent of eligibility promises. -/
theorem reject_work {w : ℕ} (b : ℕ) (s : State w) {cap : ℕ} (tape : Tape (Rank w) cap) :
    (rejectWithCost b s tape).2 ≤ cap * (2 * w + 5) + 1 := by
  induction cap with
  | zero => simp [rejectWithCost]
  | succ cap ih =>
      rcases tape with ⟨r, rest⟩
      have hw := lookup_work s.tree (rankBits w r)
      rw [rankBits_length] at hw
      have ht := ih rest
      simp only [rejectWithCost]
      split_ifs <;> dsimp only <;> nlinarith

/-- Concrete execution over the random blocks, preserving a cached rank trie. -/
def runWithCost {w : ℕ} (b cap : ℕ) : {k : ℕ} → Tape (Tape (Rank w) cap) k → Option (State w) × ℕ
  | 0, _ => (some (initial w), 1)
  | _ + 1, (block, rest) =>
      let prev := runWithCost b cap rest
      match prev.1 with
      | none => (none, prev.2 + 1)
      | some s =>
          let pick := rejectWithCost b s block
          match pick.1 with
          | none => (none, prev.2 + pick.2 + 1)
          | some r =>
              let next := addWithCost s r
              (some next.1, prev.2 + pick.2 + next.2 + 1)

def stepBudget (w cap : ℕ) : ℕ := cap * (2 * w + 5) + 4 * w + 5

/-- The sampler has linear work in the number of capped rank draws, up to encoded width. -/
theorem run_work {w : ℕ} (b cap : ℕ) {k : ℕ} (tape : Tape (Tape (Rank w) cap) k) :
    (runWithCost b cap tape).2 ≤ k * stepBudget w cap + 1 := by
  induction k with
  | zero => simp [runWithCost]
  | succ k ih =>
      rcases tape with ⟨block, rest⟩
      have hp := ih rest
      simp only [runWithCost]
      cases he : (runWithCost b cap rest).1 with
      | none => dsimp only; unfold stepBudget at *; nlinarith
      | some s =>
          have hr := reject_work b s block
          cases h : (rejectWithCost b s block).1 with
          | none => simp only [h]; unfold stepBudget at *; nlinarith
          | some r =>
              have ha := add_work s r
              simp only [h]
              unfold stepBudget at *
              nlinarith

/-- Every successful execution stores exactly the selected distinct valid ranks. -/
theorem run_state_spec {w : ℕ} (b cap : ℕ) {k : ℕ}
    (tape : Tape (Tape (Rank w) cap) k) (s : State w)
    (h : (runWithCost b cap tape).1 = some s) :
    s.chosen.length = k ∧ s.chosen.Nodup ∧ ∀ r ∈ s.chosen, r.val < b := by
  induction k generalizing s with
  | zero =>
      have heq : initial w = s := Option.some.inj h
      subst s
      simp [initial]
  | succ k ih =>
      rcases tape with ⟨block, rest⟩
      simp only [runWithCost] at h
      cases hp : (runWithCost b cap rest).1 with
      | none => simp [hp] at h
      | some old =>
          simp only [hp] at h
          cases hr : (rejectWithCost b old block).1 with
          | none => simp [hr] at h
          | some r =>
              simp only [hr] at h
              have heq : (addWithCost old r).1 = s := Option.some.inj h
              have ho := ih rest old hp
              have hf : r ∈ domain w b ∧ r ∉ old.chosen.toFinset :=
                reject_sound (fresh (domain w b) old.chosen.toFinset) block r
                  ((reject_output b old block inferInstance).symm.trans hr)
              have hn : r ∉ old.chosen := by simpa using hf.2
              have hv : r.val < b := (Finset.mem_filter.mp hf.1).2
              rw [← heq, add_chosen]
              refine ⟨by simp [ho.1], List.nodup_cons.mpr ⟨hn, ho.2.1⟩, ?_⟩
              intro t ht
              rcases List.mem_cons.mp ht with htr | htail
              · exact htr ▸ hv
              · exact ho.2.2 t htail

/-- The retained trie has no dependence on the padded universe cardinality. -/
theorem run_nodes {w : ℕ} (b cap : ℕ) {k : ℕ}
    (tape : Tape (Tape (Rank w) cap) k) (s : State w)
    (h : (runWithCost b cap tape).1 = some s) : nodes s.tree ≤ k * (w + 1) := by
  rw [s.correct]
  have hn := ofRanks_nodes w s.chosen
  rwa [(run_state_spec b cap tape s h).1] at hn

/-- Deterministic view of the real implementation; sets are used only in the proof. -/
noncomputable def setOutput {w : ℕ} (o : Option (State w)) : Option (Finset (Rank w)) :=
  o.map (fun s => s.chosen.toFinset)

/-- Pointwise refinement on every tape, before any probability calculation. -/
theorem run_output {w : ℕ} (b cap : ℕ) {k : ℕ} (tape : Tape (Tape (Rank w) cap) k) :
    setOutput (runWithCost b cap tape).1 = sampleSet (domain w b) cap tape := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rcases tape with ⟨block, rest⟩
      have hp := ih rest
      simp only [runWithCost, sampleSet]
      cases he : (runWithCost b cap rest).1 with
      | none =>
          have hn : sampleSet (domain w b) cap rest = none := by simpa [setOutput, he] using hp.symm
          simp [hn, setOutput]
      | some s =>
          have hs : sampleSet (domain w b) cap rest = some s.chosen.toFinset := by
            simpa [setOutput, he] using hp.symm
          rw [hs, Option.bind_some, ← reject_output b s block (fun _ => Classical.propDecidable _)]
          cases hr : (rejectWithCost b s block).1 with
          | none => simp [hr, setOutput]
          | some r => simp [hr, setOutput, add_chosen]

/-- Exact finite-tape law of the efficient cached implementation. -/
noncomputable def runLaw (w b cap k : ℕ) : PESS.DenseBin.Law (Option (Finset (Rank w))) :=
  mapLaw (tapeLaw (tapeLaw (PESS.PrimeHash.uniformLaw (Rank w)) cap) k)
    (fun tape => setOutput (runWithCost b cap tape).1)

theorem runLaw_eq_distinct (w b cap k : ℕ) (hk : k ≤ (domain w b).card) :
    runLaw w b cap k = PESS.DenseAlgorithmDistinct.distinctLaw (domain w b) cap k hk := by
  unfold runLaw
  simp_rw [run_output]
  exact sampleSet_eq_distinct (domain w b) cap k hk

end PESS.DenseAlgorithmSampleExecution
