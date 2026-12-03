import Historical.WindowCappedTestBudget
import PESS.AlgorithmComposition

/-! A bounded-error search for a nonzero modular signed relation. The
distinguished positive coordinate ranges over all original positions.
Every successful output is a pair of explicit boolean mask words. -/
namespace PESS.WindowCappedRelation
open WindowCappedSigns WindowCappedThirds WindowCappedTarget WindowCappedTestBudget
open CarryCore CompactBoxSplit HybridExecution ClassicalCoordinates DenseBin DenseAlgorithmLaw
open AlgorithmComposition QuantumUniformSolver
open scoped BigOperators

noncomputable section
variable {m q : ℕ} [NeZero q] (a : Fin m → ZMod q)
abbrev Masks (m : ℕ) := Fin m → Bool × Bool

def valid (out : Masks m) : Prop :=
  let A := Finset.univ.filter (fun j => (out j).1)
  let B := Finset.univ.filter (fun j => (out j).2)
  A≠B ∧ total a A=total a B

def fields (k : Fin m) (x : DigitBox (radix k)) : Run (Masks m) :=
  collect (fun j => ⟨(decide (j=k ∨ x.val j=2),decide (j≠k ∧ x.val j=0)),
    [.read,.read,.compare,.compare,.compare,.write,.write,.write]⟩)

omit [NeZero q] in
private theorem fields_valid (k : Fin m) (x : DigitBox (radix k))
    (hit : value a x.val=target a k) : valid a (fields k x).value := by
  simpa [valid,fields,collect,pos,neg] using WindowCappedSigns.decode a k x hit

def decoded (k : Fin m) : Option (DigitBox (radix k)) → Run (Option (Masks m))
  | none => ⟨none,[.write]⟩
  | some x => ⟨some (fields k x).value,(fields k x).trace⟩

private theorem decoded_value (k : Fin m) (o : Option (DigitBox (radix k))) :
    (decoded k o).value=o.map (fun x => (fields k x).value) := by cases o <;> rfl

private theorem decoded_cost (k : Fin m) (o : Option (DigitBox (radix k))) : (decoded k o).cost≤8*m+1 := by
  cases o with
  | none => change 1≤_; omega
  | some x =>
    have h := collect_cost_le (fun j : Fin m => (⟨(decide (j=k ∨ x.val j=2),decide (j≠k ∧ x.val j=0)),
      [.read,.read,.compare,.compare,.compare,.write,.write,.write]⟩ : Run (Bool × Bool))) 8 (fun j => by change 8≤8; decide)
    change (fields k x).cost≤_
    change (fields k x).cost≤m*8 at h
    omega

/-- Prepare the constant target from the input residues and reserve a linear
scan to form the forced-position radices and the one-third split. -/
def setup (k : Fin m) :=
  let terms := List.ofFn (fun j => if j=k then 0 else a j)
  (terms.sum-a k,10*m+9)

omit [NeZero q] in
theorem setup_target (k : Fin m) : (setup a k).1=target a k := by simp [setup,target,List.sum_ofFn]

local instance rightNonempty (k : Fin m) : Nonempty (Right (radix k) (index k) 1) :=
  ⟨zeroRight _ (positive k) _ _⟩

def arm (k : Fin m) : Execution (Option (Masks m)) :=
  let t := setup a k
  let e := search (radix k) a (positive k) (index k) t.1
  (e.processed (decoded k) (8*m+1)).prepend [] {classicalOps := t.2,retainedRecords := 8*m+1}

private theorem arm_output (k : Fin m) :
    (arm a k).output=push (search (radix k) a (positive k) (index k) (target a k)).output
      (fun x => (fields k x).value) := by
  simp only [arm,Execution.prepend_output,Execution.processed_output,setup_target,decoded_value,push]

theorem succeeds (k : Fin m) (x : DigitBox (radix k)) (hit : value a x.val=target a k) :
    (1:ℝ)/4≤DenseAlgorithmLaw.success (arm a k).output := by
  rw [arm_output,push_success]
  exact WindowCappedTarget.success _ _ _ _ _ x hit

theorem sound (k : Fin m) (u : Masks m) (bad : ¬valid a u) :
    (arm a k).output.weight (some u)=0 := by
  rw [arm_output]
  apply push_support _ _ (fun x => value a x.val=target a k) (valid a) ?_ (fields_valid a k) u bad
  intro x invalid
  rw [output]
  apply map_weight_zero
  intro o h
  cases o with
  | none => contradiction
  | some r =>
    have good := retrieve_sound (radix k) a (index k) (target a k) r x h
    exact invalid good

def armFactor {R : Type*} [CommSemiring R] (m b : R) := timeFactor m b+18*m+10

theorem arm_time (k : Fin m) : (arm a k).WorkBound ((armFactor m q.size*scale m:ℕ):ℝ) := by
  let e := search (radix k) a (positive k) (index k) (target a k)
  have ht := Execution.processed_workBound e (decoded k) (8*m+1) (8*m+1) _
    (WindowCappedTestBudget.time a k (target a k)) (decoded_cost k)
  let ops : Usage := {classicalOps := (setup a k).2, retainedRecords := 8*m+1}
  have h := Execution.prepend_workBound (e.processed (decoded k) (8*m+1)) [] ops _ ht
  have one : 1≤scale m := Nat.one_le_pow _ _ (by decide)
  have add := Nat.mul_le_mul_left (18*m+10) one
  rw [Nat.mul_one] at add
  unfold arm
  simp only [setup_target]
  apply Execution.workBound_mono _ h
  change ((10*m+9:ℕ):ℝ)+(((timeFactor m q.size*scale m:ℕ):ℝ)+(8*m+1:ℕ))≤_
  exact_mod_cast (show 10*m+9+(timeFactor m q.size*scale m+(8*m+1))≤armFactor m q.size*scale m by
    dsimp only [armFactor]; nlinarith only [add])

def sweep : List (Fin m) → Execution (Option (Masks m))
  | [] => Execution.atom (failLaw (α:=Masks m)) [] Usage.empty
  | k::ks => (arm a k).followed (sweep ks)

theorem sweep_success (ks : List (Fin m)) (k : Fin m) (mem : k∈ks)
    (x : DigitBox (radix k)) (hit : value a x.val=target a k) :
    (1:ℝ)/4≤DenseAlgorithmLaw.success (sweep a ks).output := by
  induction ks with
  | nil => contradiction
  | cons j js ih =>
    rw [sweep,Execution.followed_output]
    rcases List.mem_cons.mp mem with rfl|inside
    · exact (succeeds a k x hit).trans (success_then_first ..)
    · exact (ih inside).trans (success_then_second ..)

theorem sweep_sound (ks : List (Fin m)) : ∀u, ¬valid a u → (sweep a ks).output.weight (some u)=0 := by
  induction ks with
  | nil => intro u _; rw [sweep,Execution.atom_output]; rfl
  | cons k ks ih =>
    rw [sweep,Execution.followed_output]
    exact thenLaw_support _ _ _ (sound a k) ih

theorem sweep_time (ks : List (Fin m)) :
    (sweep a ks).WorkBound ((ks.length*(armFactor m q.size*scale m):ℕ):ℝ) := by
  induction ks with
  | nil => intro h; change ((0:ℕ):ℝ)≤((0*_:ℕ):ℝ); simp
  | cons k ks ih =>
    have h := Execution.followed_workBound _ _ _ _ (by positivity) (arm_time a k) ih
    simpa only [sweep,List.length_cons,Nat.succ_mul,Nat.cast_add,add_comm] using h

/-- One whole scan on arbitrary weights. Every path includes the cost of
building the list of forced coordinates. -/
def run : Execution (Option (Masks m)) :=
  (sweep a (List.finRange m)).prepend [] {classicalOps := 3*m+2,retainedRecords := m}

theorem valid_output (u : Masks m) (bad : ¬valid a u) :
    (run a).output.weight (some u)=0 := sweep_sound a (List.finRange m) u bad

theorem find (noninjective : ∃A B : Finset (Fin m), A≠B ∧ total a A=total a B) :
    (1:ℝ)/4 ≤ DenseAlgorithmLaw.success (run a).output := by
  obtain ⟨k,x,hit⟩ := (forced_iff a).mp noninjective
  exact sweep_success a (List.finRange m) k (List.mem_finRange k) x hit

theorem runtime : (run a).WorkBound (((3*m+2)+m*(armFactor m q.size*scale m):ℕ):ℝ) := by
  let ops : Usage := {classicalOps := 3*m+2,retainedRecords := m}
  have h := Execution.prepend_workBound (sweep a (List.finRange m)) [] ops _ (sweep_time a _)
  simpa only [run,ops,Usage.work,Nat.add_zero,List.length_finRange,Nat.cast_add] using h

def memoryFactor {R : Type*} [CommSemiring R] (m : R) := cellFactor m + 8*m+1

private theorem room : 8*m+1 ≤ memoryFactor m*scale m := by
  have scaleOne : 1≤scale m := Nat.one_le_pow _ _ (by decide)
  have self := Nat.mul_le_mul_left (8*m+1) scaleOne
  rw [Nat.mul_one] at self
  apply self.trans
  exact Nat.mul_le_mul_right _ (by unfold memoryFactor; omega)

theorem arm_space (k : Fin m) : (arm a k).SpaceBound
    (bitFactor m q.size) (memoryFactor m*scale m) := by
  let e := search (radix k) a (positive k) (index k) (target a k)
  have base := WindowCappedTestBudget.space a k (target a k)
  have h := Execution.processed_space e (decoded k) _ _ (8*m+1) base
  unfold arm
  simp only [setup_target]
  apply Execution.prepend_space
  · apply Execution.space_mono _ h le_rfl
    apply max_le _ (room (m:=m))
    exact Nat.mul_le_mul_right _ (by unfold memoryFactor; omega)
  · exact ⟨Nat.zero_le _,room⟩

theorem sweep_space (ks : List (Fin m)) : (sweep a ks).SpaceBound
    (bitFactor m q.size) (memoryFactor m*scale m) := by
  induction ks with
  | nil => intro h; exact Usage.empty_space _ _
  | cons k ks ih => exact Execution.followed_space _ _ _ _ (arm_space a k) ih

theorem memory : (run a).SpaceBound (bitFactor m q.size) (memoryFactor m*scale m) := by
  apply Execution.prepend_space _ _ _ _ _ (sweep_space a (List.finRange m))
  exact ⟨Nat.zero_le _,(show m≤8*m+1 by omega).trans room⟩

/-- In particular the noninjective branch lies within the per-half setup
allowance 2^(11h/20), allowing a fixed rounding constant for short halves. -/
theorem dyadic_scale (h : ℕ) : scale h ≤ 3^20*2^(11*h/20) := by
  let t := h/60
  have first : (h+2)/3 ≤ 20*t+20 := by dsimp only [t]; omega
  have second : 33*t ≤ 11*h/20 := by dsimp only [t]; omega
  calc
    _ ≤ 3^(20*t+20) := Nat.pow_le_pow_right (by decide) first
    _ = 3^20*(3^20)^t := by rw [pow_add,pow_mul,Nat.mul_comm]
    _ ≤ 3^20*(2^33)^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ ≤ _ := by rw [←pow_mul]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) second)

end
end PESS.WindowCappedRelation
