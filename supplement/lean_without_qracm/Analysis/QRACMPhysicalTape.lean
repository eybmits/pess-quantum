import Analysis.QRACMPhysicalMarkerBudget
import Analysis.QRACMModularRecoveryEnvelope
import Analysis.QRACMExecutionBudget

/-! Native rank histories for the entire measured table tape. The first
draw remains live while drawing the second, and preceding pairs remain
allocated until their continuations have finished. -/
namespace PESS.QRACMPhysicalBudget
open HybridExecution DenseBin DenseAlgorithmLaw DenseAlgorithmTape QRACMExecutionBudget
open WindowCappedPivot WindowCappedTables FiniteAbelianPolynomial QRACMRankExecution
open Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {A B : Type} [Fintype A] [Fintype B]

def pairRun (a : Execution A) (b : Execution B) (slots : ℕ) :=
  a.bind (fun x => (b.mapped (Prod.mk x)).retain slots)

theorem pairRun_output [DecidableEq A] [DecidableEq B] (a : Execution A) (b : Execution B) (slots : ℕ) :
    (pairRun a b slots).output = bindLaw a.output (fun x => mapLaw b.output (Prod.mk x)) := by
  rw [pairRun,Execution.bind_output]
  simp only [Execution.retain_output,Execution.mapped_output]

theorem pairRun_fit {a : Execution A} {b : Execution B} {x y k : ℕ} (slots : ℕ)
    (ha : Fits a x k) (hb : Fits b y k) : Fits (pairRun a b slots) ((x+(slots+y):ℕ):ℝ) k := by
  push_cast
  apply QRACMExecutionBudget.bind _ ha _ (by positivity) (by positivity)
  intro z
  exact QRACMExecutionBudget.retain (e:=b.mapped (Prod.mk z)) hb (Nat.cast_nonneg y) _ le_rfl

def tapeRun (a : Execution A) (slots : ℕ) : (n : ℕ) → Execution (Tape A n)
  | 0 => Execution.atom (pureLaw ()) [] {}
  | n+1 => pairRun a (tapeRun a slots n) slots

theorem tapeRun_output [DecidableEq A] (a : Execution A) (slots n : ℕ) :
    (tapeRun a slots n).output = tapeLaw a.output n := by
  induction n with
  | zero => exact Execution.atom_output ..
  | succ n ih =>
    rw [tapeRun,tapeLaw]
    have H := pairRun_output a (tapeRun a slots n) slots
    rw [ih] at H
    exact H

theorem tapeRun_fit {a : Execution A} {x k : ℕ} (slots n : ℕ) (ha : Fits a x k) :
    Fits (tapeRun a slots n) ((n*(x+slots):ℕ):ℝ) k := by
  induction n with
  | zero =>
    apply of_path
    intro i
    change ((0:ℕ):ℝ)≤_ ∧ 0≤k ∧ ((0:ℕ):ℝ)≤_
    simp
  | succ n ih =>
    rw [tapeRun,show (n+1)*(x+slots) = x+(slots+n*(x+slots)) by ring]
    exact pairRun_fit slots ha ih

def seedCost (n : ℕ) := QRACMModularRecoveryEnvelope.tickets n
def seedBits (n : ℕ) := FiniteAbelianUniformExecution.bitBound (n+3)
def pairCost (n : ℕ) := seedCost n+(seedCost n+seedCost n)
def tapeCost (n : ℕ) := (n+1)*(pairCost n+pairCost n)

theorem tape_polynomials : Bounded tapeCost ∧ Bounded seedBits := by
  let V := variable_bound
  let K := W_poly
  have W : Bounded (fun n => n+3) := bound_of% V+3
  have G : Bounded (fun n=>FiniteAbelianUniformExecution.gateBound (n+3)) :=
    bound_of% 3*(W+2*(12*((W+1)+1+86*((W+1)+1)^2)+2)+8)+120*(W+1)+30
  have T : Bounded seedCost := bound_of% (4000*K+1)*((G+W+1)+W)
  have P : Bounded pairCost := bound_of% T+(T+T)
  exact ⟨bound_of% (V+1)*(P+P),bound_of% (W+1)+3*((W+1)+1+86*((W+1)+1)^2)+2+(W+1)+16*(W+1)+4⟩

def seedDraw (ws : List ℕ) :=
  execute (QRACMNativeTableSeed.program ws (ws.length/10) (Nat.div_le_self _ _))

theorem seed_fit (ws : List ℕ) (n : ℕ) (len : ws.length≤n) (sm : ws.sum.size≤2*n) :
    Fits (seedDraw ws) (seedCost n) (seedBits n) := by
  apply of_path
  intro i
  have H := seed_bounds ws (ws.length/10) (Nat.div_le_self ..) i
  have K := schedule_le ws (ws.length/10) n len sm
  have D : IntegerMeasuredFair.depth ws (ws.length/10) ≤ QRACMModularRecoveryEnvelope.draws n := by
    change 0+4000*SmallSchedule.w ws (ws.length/10)+1≤4000*QRACMModularSearchRate.W n+1
    omega
  have W : ws.length+3≤n+3 := by omega
  have G : QRACMNativeRanks.eventBound (ws.length+3)≤QRACMNativeRanks.eventBound (n+3) := by
    unfold QRACMNativeRanks.eventBound FiniteAbelianUniformExecution.gateBound
    gcongr
  have B : FiniteAbelianUniformExecution.bitBound (ws.length+3)≤seedBits n := by
    unfold seedBits FiniteAbelianUniformExecution.bitBound
    gcongr
  exact ⟨Nat.cast_le.mpr (H.1.trans (Nat.mul_le_mul D (G.trans (Nat.le_add_right ..)))),
    H.2.1.trans B,Nat.cast_le.mpr (H.2.2.trans (Nat.mul_le_mul D (W.trans (Nat.le_add_left ..))))⟩

variable (l r : List ℕ)
local notation "n₀" => (l.length+r.length)

def rankTape := tapeRun (pairRun (seedDraw l) (seedDraw r) (seedCost n₀)) (pairCost n₀) (n₀+1)

theorem rankTape_output : (rankTape l r).output =
    QRACMNativeTableSeed.tape l r (l.length/10) (r.length/10) (Nat.div_le_self ..) (Nat.div_le_self ..) (n₀+1) := by
  let a := pairRun (seedDraw l) (seedDraw r) (seedCost n₀)
  have he := tapeRun_output a (pairCost n₀) (n₀+1)
  have same {X : Type} [Fintype X] (e : Execution X) (d d' : DecidableEq X) :
      @Execution.output X _ d e = @Execution.output X _ d' e := by rw [Subsingleton.elim d d']
  refine (same _ _ _).trans (he.trans ?_)
  unfold QRACMNativeTableSeed.tape
  apply congrArg (fun law => tapeLaw law (n₀+1))
  have hp := pairRun_output (seedDraw l) (seedDraw r) (seedCost n₀)
  refine hp.trans ?_
  have seed (ws : List ℕ) : (seedDraw ws).output =
      QRACMNativeRanks.run (QRACMNativeTableSeed.program ws (ws.length/10) (Nat.div_le_self ..)) :=
    (same _ _ _).trans (QRACMRankExecution.output _)
  simp only [seed,QRACMNativeTableSeed.pair]

theorem rankTape_fit (q : ℕ) (red : ∀ a∈l++r,a<q) (small : q<2^n₀) :
    Fits (rankTape l r) (tapeCost n₀) (seedBits n₀) := by
  have sm := QRACMSectorBudget.span red small
  have L := seed_fit l n₀ (Nat.le_add_right ..) ((Nat.size_le_size (Nat.le_add_right ..)).trans sm)
  have R := seed_fit r n₀ (Nat.le_add_left ..) ((Nat.size_le_size (Nat.le_add_left ..)).trans sm)
  exact tapeRun_fit (pairCost n₀) (n₀+1) (pairRun_fit (seedCost n₀) L R)

end
end PESS.QRACMPhysicalBudget
