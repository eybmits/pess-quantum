import Analysis.QRACMNativeRanks
import Analysis.QRACMConcreteTableWork
import Historical.IntegerDenseFair
import PESS.NumericSamplerResources

/-! Native table tickets for the concrete QRACM trial. Prime indices,
conditional primary labels, and the independent padded target are prepared
and measured with the exact finite-rank circuit. -/
namespace PESS.QRACMConcreteSeed

open IntegerFairProgram DenseBin DenseAlgorithmLaw DenseAlgorithmTape ResidueFamily
open QRACMConcreteTable PrimeHash PaperBirthday

noncomputable section

variable {ws os : List ℕ} (C : Parameters ws os)

def program : Program (C.Settings × Fin C.cap) (IntegerDenseFair.slots C 0) :=
  IntegerDenseFair.arm C 0 (fun h => .ret h.1)

def run : Law (C.Settings × Fin C.cap) := QRACMNativeRanks.run (program C)

private theorem withUniformLabel_ignore {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (p : Law A) (f : A → ℝ) :
    (HashMoments.withUniformLabel (T:=B) p).expect (fun x => f x.1)=p.expect f := by
  simp only [Law.expect,HashMoments.withUniformLabel,Fintype.sum_prod_type,div_mul_eq_mul_div,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have pos : (0:ℝ)<Fintype.card B := by exact_mod_cast Fintype.card_pos
  apply Finset.sum_congr rfl
  intro _ _
  field_simp

/-- The measured rank circuit produces the same prime, label tape, and
padded target law used by the birthday proof, without a timeout. -/
theorem run_eq : run C = HashMoments.withUniformLabel (T:=Fin C.cap) (tables C) := by
  apply law_eq_of_expect
  intro f
  rw [run,QRACMNativeRanks.run_eq,program,IntegerDenseFair.arm_expect]
  simp only [idealLaw,pure_expect,IntegerDenseFair.historyLaw]
  exact withUniformLabel_ignore _ _

/-- Direct and early attempts can discard the independent target. -/
theorem settings_eq : mapLaw (run C) Prod.fst=tables C := by
  apply law_eq_of_expect
  intro f
  rw [DenseAlgorithmLaw.map_expect,run_eq]
  exact withUniformLabel_ignore _ _

private theorem pool_size {P : Finset ℕ} (hp : ∀ p∈P,p≤C.cap) : P.card≤C.cap+1 :=
  (Finset.card_le_card (show P⊆Finset.range (C.cap+1) from
    fun p h => Finset.mem_range.mpr (Nat.lt_succ_of_le (hp p h)))).trans_eq (Finset.card_range _)

private theorem primary_bound (p : C.P) : p.val≤C.cap := by
  let r : C.R := Classical.choice inferInstance
  have pos := (C.primeR _ r.property).pos
  exact (Nat.le_mul_of_pos_right _ pos).trans (C.upper p.val p.property r.val r.property)

private theorem secondary_bound (r : C.R) : r.val≤C.cap := by
  let p : C.P := Classical.choice inferInstance
  have pos := (C.primeP _ p.property).pos
  exact (Nat.le_mul_of_pos_left _ pos).trans (C.upper p.val p.property r.val r.property)

def width := (C.cap+1).size

private theorem fits {k : ℕ} (positive : 0<k) (bounded : k≤C.cap+1) :
    QuantumSourceCircuit.indexBits k≤width C :=
  NumericSamplerResources.indexBits_le k (width C) positive
    (bounded.trans (Nat.lt_size_self _).le)

private theorem vector_width {A : Type} {s d m : ℕ} (pos : 0<m)
    (bound : QuantumSourceCircuit.indexBits m≤width C)
    (next : (Fin s → Fin m) → Program A d)
    (all : ∀ tape, QRACMNativeRanks.widthFits (width C) (next tape)) :
    QRACMNativeRanks.widthFits (width C) (vector m pos s next) := by
  induction s with
  | zero => exact all _
  | succ s ih => exact ⟨bound,fun r => ih (fun tape => next (Fin.cons r tape)) (fun tape => all _)⟩

/-- Every rank used by the concrete adaptive table program fits the
bit-length of the padded target count. -/
theorem width_fits : QRACMNativeRanks.widthFits (width C) (program C) := by
  unfold program IntegerDenseFair.arm prime
  refine ⟨fits C (Finset.card_pos.mpr C.nonemptyP)
    (pool_size C (fun p h => primary_bound C ⟨p,h⟩)),?_⟩
  intro i
  let p := C.P.orderIsoOfFin rfl i
  apply vector_width C _ (fits C (C.primeP _ p.property).pos (by have := primary_bound C p; omega))
  intro tape
  refine ⟨fits C (Finset.card_pos.mpr C.nonemptyR)
    (pool_size C (fun r h => secondary_bound C ⟨r,h⟩)),?_⟩
  intro j
  exact ⟨fits C C.capPos (Nat.le_add_right ..),by intro v; trivial⟩

/-- Count actual preparation/measurement events, maximum work-register
qubits, and measured tape bits for every adaptive transcript. -/
theorem path_cost (h : QRACMNativeRanks.Path (program C)) :
    let U := QRACMNativeRanks.usage (program C) h
    let d := C.labels+3
    U.1≤d*QRACMNativeRanks.eventBound (width C) ∧
      U.2.1≤FiniteAbelianUniformExecution.bitBound (width C) ∧ U.2.2≤d*width C := by
  have depth : IntegerDenseFair.slots C 0=C.labels+3 := by unfold IntegerDenseFair.slots; omega
  simpa only [depth] using QRACMNativeRanks.path_bounds (program C) (width_fits C) h

/-- Concrete sieve arrays are the actual ordinal-to-prime lookup for both
rank types used by the table seed generator. -/
theorem concrete_ranks (ws os : List ℕ) (d : ℕ) (hd : d≤ws.length)
    (ok : PESSProof.Dictionary.balancedTest ws d=none) :
    let E := QRACMConcreteDraw.concrete ws os d hd ok
    let R := ws.length.choose d
    let U := ConcreteDictionary.otherScale ws.length d
    (∀ i : Fin E.P.card, (IntegerPrimeRanks.prepare R).1[i.val]? =
      some ((E.P.orderIsoOfFin rfl i).val)) ∧
    (∀ j : Fin E.R.card, (IntegerPrimeRanks.prepare U).1[j.val]? =
      some ((E.R.orderIsoOfFin rfl j).val)) := by
  exact ⟨IntegerPrimeRanks.read _,IntegerPrimeRanks.read _⟩

end
end PESS.QRACMConcreteSeed
