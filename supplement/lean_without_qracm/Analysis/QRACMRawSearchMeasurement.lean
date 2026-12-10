import PESS.TableWordSearch
import PESS.SequentialPairLaw

/-! Measure the address bits and the two tag bits before classically reading
the candidate. The filtered Born law used in the search analysis follows by
summing over exactly the corresponding basis outcomes. -/
namespace PESS.QRACMRawSearchMeasurement
open scoped BigOperators
open QuantumAmplification SearchExecution SearchReindex DenseBin DenseAlgorithmLaw DenseAlgorithmTape
noncomputable section
open Classical
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
variable (phase : State (SearchBasis X) → State (SearchBasis X)) (rank : X ≃ Fin (Fintype.card X))
variable (p : X → Bool) (refines : ∀v,phase v=phaseFlip (markWith rank p) v)

def born (j : ℕ) : Law (SearchBasis X) where
  weight x := Complex.normSq (TableWordSearch.runWith phase j x)
  weight_nonneg x := Complex.normSq_nonneg _
  weight_sum := by
    change mass (TableWordSearch.runWith phase j)=1
    rw [TableWordSearch.runWith_eq _ _ refines]
    exact run_mass_normalized _ _ uniformSource_mass _

def address (x : SearchBasis X) : Option X :=
  if x.2=0 then if h : x.1.val<Fintype.card X then some (rank.symm ⟨x.1.val,h⟩) else none else none

theorem address_some (x : SearchBasis X) (a : X) :
    address rank x=some a ↔ x=(indexWith rank a,0) := by
  obtain ⟨i,t⟩ := x
  by_cases tag : t=0
  · subst t
    by_cases valid : i.val<Fintype.card X
    · simp only [address,ite_true,valid,dite_true,Option.some.injEq,Prod.mk.injEq,and_true]
      constructor
      · intro H
        apply Fin.ext
        change i.val=(rank a).val
        exact congrArg (fun t : Fin (Fintype.card X)=>t.val) (rank.symm_apply_eq.mp H)
      · rintro rfl
        exact rank.symm_apply_apply _
    · have h : i≠indexWith rank a := fun e => valid (e ▸ indexWith_valid rank a)
      simp [address,valid,h]
  · simp [address,tag]

theorem checked (j : ℕ) : mapLaw (born phase rank p refines j) (fun x=>(address rank x).filter p)=
    TableWordSearch.searchLaw phase rank p refines j := by
  apply SequentialPairLaw.law_eq_of_some
  intro a
  change (∑ x : SearchBasis X, (born phase rank p refines j).weight x *
    (if (address rank x).filter p=some a then 1 else 0))=_
  have valid (x : SearchBasis X) : (address rank x).filter p=some a ↔ x=(indexWith rank a,0) ∧ p a=true := by
    rw [Option.filter_eq_some_iff,address_some]
  simp only [valid]
  by_cases ha : p a=true
  · simp [ha,born,TableWordSearch.searchLaw,TableWordSearch.outputWeight]
  · simp [ha,TableWordSearch.searchLaw,TableWordSearch.outputWeight]

end
end PESS.QRACMRawSearchMeasurement
