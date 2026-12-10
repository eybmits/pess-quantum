import Analysis.QRACMNearCheckedLift

/-! The near integer branch from its original weights, including setup and mask lifting. -/
namespace PESS.QRACMNearOriginalWork
open HybridExecution DenseBin DenseAlgorithmLaw AlgorithmComposition IntegerStructure IntegerPermutation
open IntegerKey QRACMExecutionBudget
noncomputable section
set_option maxHeartbeats 1000000
attribute [local irreducible] QRACMNear.plan QRACMNear.setup

private def halves {m n : ℕ} {a : Fin n → ℕ} {b : Fin m → ℕ} (K : IntegerSmallPlan.Kernel b a) :=
  QRACMModularPrefix.prepare K.q (List.get (QRACMNearExecution.signed b))

def guesses {m n : ℕ} {a : Fin n → ℕ} {b : Fin m → ℕ} (K : IntegerSmallPlan.Kernel b a) :=
  let (l,r) := (halves K).1
  (QRACMModularScaleLoop.make (l.length+r.length+2) 1).1

def sampler {m n : ℕ} {a : Fin n → ℕ} {b : Fin m → ℕ} (K : IntegerSmallPlan.Kernel b a) (G : ℕ) :=
  letI : NeZero K.q := ⟨K.positive.ne'⟩
  let (l,r) := (halves K).1
  QRACMTotalAttempt.sampler l r K.q G

variable {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (hn : 15≤n)
variable (near : distance (weights (sorted a) n)^5≤(2:ℤ)^(4*n))
local instance nonzero : NeZero ((QRACMNear.plan a hp hn near).key.q) := ⟨(QRACMNear.plan a hp hn near).key.positive.ne'⟩
variable (draw : ℕ → Execution (Option (ZMod ((QRACMNear.plan a hp hn near).key.q))))

def run : Execution (Option (Finset (Fin n) × Finset (Fin n))) := ((QRACMNearCheckedLift.run (m:=(QRACMNear.plan a hp hn near).m) (a:=a) (b:=(QRACMNear.plan a hp hn near).weights) (QRACMNear.plan a hp hn near).key draw).retain (QRACMNear.setup a hp hn near)).prepend []
  {classicalOps:=(QRACMNear.setup a hp hn near),retainedRecords:=(QRACMNear.setup a hp hn near)}

theorem run_output (law : ∀ G∈guesses (QRACMNear.plan a hp hn near).key,
    (draw G).output=sampler (QRACMNear.plan a hp hn near).key G) :
    (run a hp hn near draw).output=QRACMNearExecution.run a hp hn near := by
  rw [run,Execution.prepend_output,Execution.retain_output,QRACMNearCheckedLift.run_output (m:=(QRACMNear.plan a hp hn near).m) (a:=a) (b:=(QRACMNear.plan a hp hn near).weights) (QRACMNear.plan a hp hn near).key draw (QRACMNear.plan a hp hn near).len law]
  rfl

theorem correct (law : ∀ G∈guesses (QRACMNear.plan a hp hn near).key,
    (draw G).output=sampler (QRACMNear.plan a hp hn near).key G) :
    (2:ℝ)/3≤success (run a hp hn near draw).output ∧
      ∀ xy, ¬(xy.1≠xy.2 ∧ IntegerStructure.value a xy.1=IntegerStructure.value a xy.2) →
      (run a hp hn near draw).output.weight (some xy)=0 := by
  rw [run_output _ _ _ _ _ law]; exact QRACMNearExecution.correct ..

def overhead (n : ℕ) := 2*(19*n+27)+(3*n+1)+(n+1)+(4*n+3)+QRACMNearMaskLift.fee n

theorem all_paths (t bits : ℕ → ℕ)
    (H : ∀ G∈guesses (QRACMNear.plan a hp hn near).key,
    Fits (draw G) ((t (PaperModular.prefixLength (QRACMNear.plan a hp hn near).key.q):ℝ)*(((QRACMNear.plan a hp hn near).key.q):ℝ)^((11:ℝ)/40)) (bits (PaperModular.prefixLength (QRACMNear.plan a hp hn near).key.q))) :
    Fits (run a hp hn near draw)
      ((3*(QRACMSignedPrefixWork.runtime t (PaperModular.prefixLength (QRACMNear.plan a hp hn near).key.q):ℝ)+overhead n)*(2:ℝ)^((11:ℝ)*n/50))
      (QRACMSignedPrefixWork.qubits bits (PaperModular.prefixLength (QRACMNear.plan a hp hn near).key.q)) := by
  have E := QRACMNearCheckedLift.run_fits (m:=(QRACMNear.plan a hp hn near).m) (a:=a) (b:=(QRACMNear.plan a hp hn near).weights) (QRACMNear.plan a hp hn near).key draw (QRACMNear.plan a hp hn near).len t bits H
  dsimp only at E
  have B := QRACMNear.setup_bound a hp hn near
  have R := QRACMExecutionBudget.retain E (by positivity) (QRACMNear.setup a hp hn near) (by exact_mod_cast B : ((QRACMNear.setup a hp hn near):ℝ)≤((19*n+27:ℕ):ℝ))
  let u : Usage := {classicalOps:=(QRACMNear.setup a hp hn near),retainedRecords:=(QRACMNear.setup a hp hn near)}
  have T := QRACMExecutionBudget.prepend R (by positivity) u (by exact_mod_cast B : (u.work:ℝ)≤((19*n+27:ℕ):ℝ))
     (Nat.zero_le _) (by exact_mod_cast B : (u.retainedRecords:ℝ)≤((19*n+27:ℕ):ℝ))
  apply mono T _ le_rfl
  have qbound := (QRACMNear.plan_resources a hp hn near).1
  have cost := mul_le_mul_of_nonneg_left qbound (Nat.cast_nonneg (QRACMSignedPrefixWork.runtime t (PaperModular.prefixLength (QRACMNear.plan a hp hn near).key.q)))
  have one : (1:ℝ)≤(2:ℝ)^((11:ℝ)*n/50) := Real.one_le_rpow (by norm_num) (by positivity)
  have pay := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (overhead n))
  have mn := (QRACMNear.plan a hp hn near).len
  have summ : (19*n+27)+((19*n+27)+((3*(QRACMNear.plan a hp hn near).m+1)+((QRACMNear.plan a hp hn near).m+1)+(4*(QRACMNear.plan a hp hn near).m+3)+QRACMNearMaskLift.fee n))≤overhead n := by unfold overhead; omega
  push_cast at cost ⊢
  have sumR := (by exact_mod_cast summ : ((19*n+27:ℕ):ℝ)+((19*n+27:ℕ)+(((3*(QRACMNear.plan a hp hn near).m+1)+((QRACMNear.plan a hp hn near).m+1)+(4*(QRACMNear.plan a hp hn near).m+3)+QRACMNearMaskLift.fee n:ℕ):ℝ))≤overhead n)
  push_cast at sumR
  linarith only [cost,pay,sumR]

theorem prefix_le : PaperModular.prefixLength (QRACMNear.plan a hp hn near).key.q≤n :=
  (PaperModular.prefix_bounds (QRACMNear.plan a hp hn near).key.positive (QRACMNear.plan a hp hn near).key.fits).1.trans (QRACMNear.plan a hp hn near).len

open FiniteAbelianPolynomial

theorem envelopes {t bits : ℕ → ℕ} (ht : Bounded t) (hb : Bounded bits) :
    ∃ T Q : ℕ → ℕ, Bounded T ∧ Bounded Q ∧ ∀ n k, k≤n →
      3*QRACMSignedPrefixWork.runtime t k + overhead n ≤ T n ∧
        QRACMSignedPrefixWork.qubits bits k ≤ Q n := by
  obtain ⟨⟨c,d,C⟩,⟨e,f,F⟩⟩ := QRACMSignedPrefixWork.polynomials ht hb
  have P : Bounded (fun n => c*(n+1)^d) := ⟨c,d,fun _=>le_rfl⟩
  have R : Bounded (fun n => e*(n+1)^f) := ⟨e,f,fun _=>le_rfl⟩
  have V := variable_bound
  have L : Bounded QRACMNearMaskLift.fee := bound_of% 2*((V+3)*V+V+1)+20*V+14
  have O : Bounded overhead := bound_of% 2*(19*V+27)+(3*V+1)+(V+1)+(4*V+3)+L
  refine ⟨fun n=>3*(c*(n+1)^d)+overhead n,fun n=>e*(n+1)^f,bound_of% 3*P+O,R,?_⟩
  intro n k hk
  have h : k+1≤n+1 := by omega
  exact ⟨Nat.add_le_add_right (Nat.mul_le_mul_left _ ((C k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h d)))) _,
    (F k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h f))⟩

end
end PESS.QRACMNearOriginalWork
