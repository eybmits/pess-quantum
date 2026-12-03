import Analysis.IntegerVisibleFamily
import PESS.ClassicalCoreData
import PESS.ClassicalFamilyRecovery
import Mathlib.Data.List.Sort

/-! Compact binary-coordinate layouts. A scan of the radix fields lists every
live coordinate in increasing original order. The signed fields are read once;
their absolute values are the exact weights passed to the dense solver. -/
namespace PESS.IntegerCandidateWork
open IntegerHeadlineStructure IntegerHeadlineCore IntegerVisibleFamily IntegerKey IntegerPermutation
open CoreFamilyUniform CoreProductEncoding ClassicalCoreData ClassicalDescriptionTransport

abbrev Live {m : ℕ} (d : Fin m → ℕ) := {i : Fin m // d i=2}
abbrev order {m : ℕ} (d : Fin m → ℕ) := monoEquivOfFin (Live d) rfl

def indices {m : ℕ} (d : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).filter (fun i => d i = 2)

theorem indices_eq {m : ℕ} (d : Fin m → ℕ) :
    indices d = List.ofFn (fun i => (order d i).val) := by
  let f (i : Fin (Fintype.card (Live d))) := (order d i).val
  have strict : StrictMono f := fun _ _ h => (order d).strictMono h
  have hl : (indices d).SortedLT := ((List.sortedLT_finRange m).pairwise.sublist (List.filter_sublist ..)).sortedLT
  have hr : (List.ofFn f).SortedLT := strict.sortedLT_ofFn
  apply List.Perm.eq_of_pairwise' (r := (·≤·)) hl.sortedLE.pairwise hr.sortedLE.pairwise
  apply (List.perm_ext_iff_of_nodup hl.nodup hr.nodup).2
  intro j
  simp only [indices,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_ofFn]
  constructor
  · intro hj
    exact ⟨(order d).symm ⟨j,hj⟩,by simp [f]⟩
  · rintro ⟨i,rfl⟩
    exact (order d i).property

abbrev descriptor {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p) :=
  familyDescription (two n) b (fun _ => Nat.le_succ 1) p t

structure Layout (m : ℕ) where
  live : Array (Fin m)
  weight : Fin m → ℤ
  natural : List ℕ
  work : ℕ

def prepare {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p) :
    Layout (descriptor b p t).dimension :=
  let fields := ClassicalCoreData.fields (two n) b (fun _ => Nat.le_succ 1) p t
  let live := indices fields.value.1
  ⟨live.toArray,fields.value.2,live.map (fun j => (fields.value.2 j).natAbs),
    fields.cost+5*(descriptor b p t).dimension+4*live.length+4⟩

theorem layout_live {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p) :
    (prepare b p t).live.toList = List.ofFn (fun i => (order (descriptor b p t).radix i).val) := by
  simp [prepare,ClassicalCoreData.fields_value,indices_eq]

theorem layout_weight {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p) :
    (prepare b p t).weight=(descriptor b p t).weight := by
  simp [prepare,ClassicalCoreData.fields_value]

theorem prepare_values {n : ℕ} (a : Fin n → ℕ) (p : Plan (two n)) (t : Tag p) (ht : t∈tags p) :
    (prepare (weights (sorted a) n) p t).natural = List.ofFn (candidate a p t ht).weight := by
  simp only [prepare,ClassicalCoreData.fields_value,indices_eq,List.map_ofFn]
  rfl

theorem prepare_cost {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p) :
    (prepare b p t).work ≤ 41*(n+1)+4 := by
  have dim := family_dimension (two n) b (fun _ => Nat.le_succ 1) p t
  have bound := fields_cost (two n) b (fun _ => Nat.le_succ 1) p t
  have K := List.length_filter_le (fun i => decide ((descriptor b p t).radix i=2))
    (List.finRange (descriptor b p t).dimension)
  simp only [List.length_finRange] at K
  simp only [prepare,ClassicalCoreData.fields_value,indices]
  dsimp only [descriptor] at *
  omega

end PESS.IntegerCandidateWork
