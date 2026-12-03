module

public import PESS.DirectHybridBackend

@[expose] public section

/-! The costed one-time materialization produces the literal fields captured by the direct circuit. -/

namespace PESS.DirectCapturedSetup

open CarryCore CompactBoxSplit CountingBitAdditive CountingBitSplit DirectBitRank

variable (program : CountingBitAdditive.Program) (i : Dim program) (h k : ℕ)
variable (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length)
variable (table : SortedDictionary.Prepared (LowDigits (radix program) i h))

def capturedData : DirectWordProgram.Data table.data.size :=
  let records := (DirectClassicalCost.materialize program i h k table).1
  { DirectWordSemantics.data program i h k hh hk table with
    keys := records.map Prod.fst
    boundary := records.map (fun r => r.2.1)
    leftRanks := records.map (fun r => r.2.2) }

theorem records_eq : (DirectClassicalCost.materialize program i h k table).1 =
    Vector.ofFn (fun j : Fin table.data.size =>
      ((fixedSplit program i h k hh hk).leftKey table.data[j], table.data[j].val i,
        naturalRank (radix program) table.data[j].val)) := by
  apply Vector.ext
  intro j hj
  have he := DirectClassicalCost.materialize_entry program i h k hh hk table ⟨j, hj⟩
  simpa only [Fin.getElem_fin, Vector.getElem_ofFn] using he

theorem capturedData_eq : capturedData program i h k hh hk table =
    DirectWordSemantics.data program i h k hh hk table := by
  simp only [capturedData, records_eq program i h k hh hk table, Vector.map_ofFn]
  rfl

/-- Equality of the complete typed source program, not only of its extensional key function. -/
theorem code_from_materialize [Nonempty (Right (radix program) i h)] :
    DirectHybridSearch.code program i h k hh hk table =
      DirectWordProgram.code (DirectWordWidth.width program table.data.size)
        (capturedData program i h k hh hk table) := by
  rw [capturedData_eq]
  rfl

end PESS.DirectCapturedSetup
