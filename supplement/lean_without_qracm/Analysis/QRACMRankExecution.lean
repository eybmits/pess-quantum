import Analysis.QRACMNativeTableSeed
import PESS.HybridExecution

/-! A measured rank register is released between draws. Measured rank bits
stay on the classical tape throughout the remaining adaptive choices. -/
namespace PESS.QRACMRankExecution
open Classical QRACMNativeRanks IntegerFairProgram DenseBin DenseAlgorithmLaw HybridExecution
open QuantumPreparation FiniteAbelianUniformExecution
noncomputable section

variable {A : Type} [Fintype A]

def execute : {d : ℕ} → Program A d → Execution A
  | _, .ret x => Execution.atom (pureLaw x) [] {}
  | _, .rank m pos next =>
    letI : NeZero m := ⟨pos.ne'⟩
    Execution.mixed (law m) (fun i =>
      ((execute (next i)).retain (QuantumSourceCircuit.indexBits m)).prepend []
        {nativeEvents:=events m,activeBits:=bits m})

theorem output {d : ℕ} (p : Program A d) : (execute p).output=QRACMNativeRanks.run p := by
  induction p with
  | ret x => exact Execution.atom_output ..
  | rank m pos next ih =>
    let _ : NeZero m := ⟨pos.ne'⟩
    simp only [execute,QRACMNativeRanks.run,Execution.mixed_output,Execution.prepend_output,Execution.retain_output,ih]

theorem output_with (dec : DecidableEq A) {d : ℕ} (p : Program A d) :
    @Execution.output A _ dec (execute p)=QRACMNativeRanks.run p := by
  have E : dec=Classical.typeDecidableEq A := Subsingleton.elim _ _
  rw [E]
  exact output p

def path : {d : ℕ} → (p : Program A d) → (execute p).History → Path p
  | _, .ret _, _ => ()
  | _, .rank _ _ next, h => ⟨h.1,path (next h.1) h.2⟩

theorem usage_eq {d : ℕ} (p : Program A d) (h : (execute p).History) :
    let u := (execute p).usage h
    (u.nativeEvents,u.activeBits,u.retainedRecords)=usage p (path p h) ∧ u.work=u.nativeEvents := by
  induction p with
  | ret x => exact ⟨rfl,rfl⟩
  | rank m pos next ih =>
    let i := h.1
    let u := (execute (next i)).usage h.2
    have H := ih i h.2
    change (u.nativeEvents,u.activeBits,u.retainedRecords)=usage (next i) _ ∧ u.work=u.nativeEvents at H
    change (events m+u.nativeEvents,max (bits m) u.activeBits,max 0 (QuantumSourceCircuit.indexBits m+u.retainedRecords))=_ ∧ _
    simp only [path,usage,Nat.zero_max]
    refine ⟨?_,?_⟩
    · exact congrArg (fun z : ℕ×ℕ×ℕ => (events m+z.1,max (bits m) z.2.1,QuantumSourceCircuit.indexBits m+z.2.2)) H.1
    · change (({nativeEvents:=events m,activeBits:=bits m}:Usage).thenUse (u.retain _)).work=events m+u.nativeEvents
      rw [Usage.work_thenUse,Usage.work_retain,H.2]; simp [Usage.work]

theorem seed_bounds (ws : List ℕ) (d : ℕ) (hd : d≤ws.length)
    (h : (execute (QRACMNativeTableSeed.program ws d hd)).History) :
    let W := ws.length+3
    let u := (execute (QRACMNativeTableSeed.program ws d hd)).usage h
    u.work≤IntegerMeasuredFair.depth ws d*eventBound W ∧ u.activeBits≤bitBound W ∧
      u.retainedRecords≤IntegerMeasuredFair.depth ws d*W := by
  let p := QRACMNativeTableSeed.program ws d hd
  have E := usage_eq p h
  have H := QRACMNativeTableSeed.path_bounds ws d hd (path p h)
  change (usage p (path p h)).1≤_ ∧ (usage p (path p h)).2.1≤_ ∧ (usage p (path p h)).2.2≤_ at H
  rw [←E.1] at H
  exact ⟨E.2.le.trans H.1,H.2⟩

end
end PESS.QRACMRankExecution
