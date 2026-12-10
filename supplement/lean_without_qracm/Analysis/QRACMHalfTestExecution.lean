import Analysis.QRACMHalfTests

/-! Counted half-collision tests used by the modular QRACM run. A successful
half output is copied into two full masks, filling the other half with zeros.
The second test is reached only when the first test fails. -/
namespace PESS.QRACMHalfTestExecution
open HybridExecution ClassicalCoordinates ModularBranchLaw
open WindowCappedHalfTest WindowCappedTestBudget WindowCappedRelation
noncomputable section
open Classical
set_option maxHeartbeats 850000

def copyMask : List Bool → Run (List Bool)
  | [] => ⟨[],[]⟩
  | b::bs => let tail := copyMask bs; ⟨b::tail.value,.read::.write::tail.trace⟩

theorem copyMask_spec (xs : List Bool) : (copyMask xs).value=xs ∧ (copyMask xs).cost=2*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih => constructor
                    · simp [copyMask,ih.1]
                    · change (copyMask bs).cost+2=_
                      rw [ih.2,List.length_cons]; omega

def copyWord {ws : List ℕ} (x : Word ws) : Run (Word ws) :=
  ⟨⟨(copyMask x.val).value,(copyMask_spec _).1 ▸ x.property⟩,(copyMask x.val).trace⟩

def materialize {ws : List ℕ} : Option (Witness ws) → Run (Option (Witness ws))
  | none => ⟨none,[.compare]⟩
  | some (x,y) => let l := copyWord x; let r := copyWord y
                  ⟨some (l.value,r.value),.compare :: (l.trace++r.trace)⟩

theorem materialize_spec {ws : List ℕ} (o : Option (Witness ws)) :
    (materialize o).value=o ∧ (materialize o).cost≤4*ws.length+1 := by
  cases o with
  | none => exact ⟨rfl,by change 1≤_; omega⟩
  | some p => obtain ⟨x,y⟩ := p
              have value (w : Word ws) : (copyWord w).value=w := Subtype.ext (copyMask_spec w.val).1
              constructor
              · simp only [materialize,value]
              · simp only [materialize,copyWord,Run.cost,List.length_cons,List.length_append]
                have hx := (copyMask_spec x.val).2; have hy := (copyMask_spec y.val).2
                rw [x.property] at hx; rw [y.property] at hy
                unfold Run.cost at hx hy; omega

variable (l r : List ℕ) (q : ℕ) [NeZero q]

private def left (p : Witness l) : Witness (l++r) :=
  let empty : Word r := ⟨List.replicate r.length false,by simp⟩
  (QRACMHalfTests.joinWord l r p.1 empty,QRACMHalfTests.joinWord l r p.2 empty)
private def right (p : Witness r) : Witness (l++r) :=
  let empty : Word l := ⟨List.replicate l.length false,by simp⟩
  (QRACMHalfTests.joinWord l r empty p.1,QRACMHalfTests.joinWord l r empty p.2)

/-- The mask copy includes the padded positions of both full outputs. -/
def liftRun {ws : List ℕ} (f : Witness ws → Witness (l++r)) (o : Option (Witness ws)) := materialize (o.map f)
def scratch := 4*(l.length+r.length)+1

def half {ws : List ℕ} (f : Witness ws → Witness (l++r)) :=
  (WindowCappedHalfTest.test ws q).processed (liftRun l r f) (scratch l r)

def run := (half l r q (left l r)).followed (half l r q (right l r))

private theorem half_output {ws : List ℕ} (f : Witness ws → Witness (l++r)) :
    (half l r q f).output = AlgorithmComposition.push (WindowCappedHalfTest.test ws q).output f := by
  rw [half,Execution.processed_output]
  unfold AlgorithmComposition.push
  congr 1; funext o; exact (materialize_spec _).1

theorem output : (run l r q).output = QRACMHalfTests.tests l r q := by
  rw [run,Execution.followed_output,half_output,half_output]; rfl

/-- The measured output used by the outer attempt. -/
def countedOutput := (run l r q).output

theorem countedOutput_eq : countedOutput l r q=QRACMHalfTests.tests l r q := output l r q

private theorem half_work {ws : List ℕ} (f : Witness ws → Witness (l++r)) :
    (half l r q f).WorkBound ((time ws q:ℝ)+scratch l r) := by
  apply Execution.processed_workBound _ _ _ _ _ (time_bound ws q)
  intro o; simpa only [liftRun,scratch,List.length_append] using (materialize_spec (o.map f)).2

def cells (ws : List ℕ) := max (memoryFactor ws.length*WindowCappedThirds.scale ws.length) (3*ws.length+4)

theorem work : (run l r q).WorkBound ((time l q:ℝ)+scratch l r+((time r q:ℝ)+scratch l r)) :=
  Execution.followed_workBound _ _ _ _ (by positivity) (half_work l r q (left l r)) (half_work l r q (right l r))

theorem space : (run l r q).SpaceBound (max (bitFactor l.length q.size) (bitFactor r.length q.size))
    (max (max (cells l) (cells r)) (scratch l r)) := by
  have sub {ws : List ℕ} (f : Witness ws → Witness (l++r)) :=
    Execution.processed_space (test ws q) (liftRun l r f) _ _ (scratch l r) (memory_bound ws q)
  apply Execution.followed_space
  · exact Execution.space_mono _ (sub (left l r)) (le_max_left ..) (max_le_max_right _ (le_max_left ..))
  · exact Execution.space_mono _ (sub (right l r)) (le_max_right ..) (max_le_max_right _ (le_max_right ..))

end
end PESS.QRACMHalfTestExecution
