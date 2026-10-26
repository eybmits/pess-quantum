module

public import PESS.BinHybridBackendResources

@[expose] public section

/-! Exact history transport through proof-only domain casts and input bijections. -/

namespace PESS.RankedHybridTransport

open DenseAlgorithmRanked DenseAlgorithmExecution

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {domain : Finset X} (D : Ranked domain)

theorem run_castDomain {target : Finset X} (h : domain = target) (key : X → ℤ)
    (k B num den : ℕ) :
    DenseAlgorithmRankExecution.run (D.castDomain h) key k B num den =
      DenseAlgorithmRankExecution.run D key k B num den := by
  cases h
  rfl

theorem decodePadded_map (e : X ≃ Y) (z : D.Rank) :
    (D.mapEquiv e).decodePadded z = (D.decodePadded z).map e := by
  unfold Ranked.decodePadded Ranked.mapEquiv
  split_ifs <;> rfl

theorem decodePair_map (e : X ≃ Y) (z : D.Rank × D.Rank) :
    (D.mapEquiv e).decodePair z = (D.decodePair z).map (Prod.map e e) := by
  unfold Ranked.decodePair
  rw [decodePadded_map, decodePadded_map]
  cases D.decodePadded z.1 <;> cases D.decodePadded z.2 <;> rfl

theorem run_map (e : X ≃ Y) (key : Y → ℤ) (k B num den : ℕ) :
    (DenseAlgorithmRankExecution.run D (fun x => key (e x)) k B num den).mapped
      (fun o => o.map (Prod.map e e)) =
    DenseAlgorithmRankExecution.run (D.mapEquiv e) key k B num den := by
  have hkey : (D.mapEquiv e).rankKey key = D.rankKey (fun x => key (e x)) := rfl
  let base := DenseAlgorithmRankExecution.castRun
    (QuantumPaddedExecution.sourceDimension D.size) (DenseAlgorithmRankExecution.dimensionBits D.size)
    (DenseAlgorithmRankExecution.dimension_eq D.size) (D.rankKey (fun x => key (e x))) D.size D.size_le_dimension k B num den
  change ((base.mapped (fun o => o.bind D.decodePair)).mapped (fun o => o.map (Prod.map e e))) =
    base.mapped (fun o => o.bind (D.mapEquiv e).decodePair)
  change base.mapped (fun o => (o.bind D.decodePair).map (Prod.map e e)) = _
  apply congrArg (fun f => base.mapped f)
  funext o
  cases o with
  | none => rfl
  | some z => exact (decodePair_map D e z).symm

end PESS.RankedHybridTransport
