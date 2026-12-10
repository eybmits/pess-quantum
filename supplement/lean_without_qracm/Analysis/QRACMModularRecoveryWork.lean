import Analysis.QRACMModularRunRecovery
import Analysis.QRACMModularRecoveryEnvelope
import Analysis.QRACMExecutionBudget

/-! On every branch starting at a measured residue, the initialized
witness-recovery execution pays for the actual seed, table, both searches,
validation and mask copies. The same branch supplies its measured output. -/
namespace PESS.QRACMModularRecoveryWork
open QRACMModularRunRecovery QRACMModularRecoveryEnvelope QRACMModularReaderLayout
open QRACMExecutionBudget HybridExecution PESSProof.Dictionary DenseBin
noncomputable section
open Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable (ws os : List ℕ) (q : ℕ) [NeZero q] (red : ∀ a∈ws++os,a<q)
variable (small : q<QRACMConcreteTable.Population ws os) (r : ZMod q)
variable (shortest : 2^(ws.length+os.length)≤2*q) (left : ws.length≤os.length+1) (right : os.length≤ws.length+1)
local notation "ell" => ws.length+os.length
local notation "U" => rate (ell) q
local notation "B" => bits (ell)
local notation "d₀" => (ws.length/10)
local notation "hd₀" => (Nat.div_le_self ws.length 10)

theorem found_fit (ab : PivotAccess.MaskPair) : Fits (found ws os ab) U B := by
  apply of_path; intro i
  have P : 8*(ell)+8≤coeff (ell) := by unfold coeff; omega
  exact ⟨price P,Nat.zero_le _,price P⟩

variable (ok : balancedTest ws (ws.length/10)=none) (z : WindowCappedPivot.Settings ws (ws.length/10))
local notation "c₀" => C ws os d₀ hd₀ ok
local notation "rz₀" => complete ws os d₀ hd₀ ok z

include shortest left right in
theorem body_fit : Fits (body ws os q red small r ok z) U B := by
  dsimp only [body]
  cases (QRACMModularEarly.run c₀ z).1 with
  | some ab => exact found_fit ws os q ab
  | none =>
    apply of_path; intro i
    have H := QRACMModularPairExecution.balanced ws os d₀ hd₀ ok z q red small r rfl shortest left right i
    have X : QRACMModularPairExecution.timeFactor (ell)≤coeff (ell) := by unfold coeff; omega
    have Y : QRACMModularPairExecution.cells (ell)≤coeff (ell) := by unfold coeff; omega
    have p : 0≤(q:ℝ)^((11:ℝ)/40) := by positivity
    exact ⟨H.1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast X) p),
      H.2.1.trans (Nat.le_add_left ..),H.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Y) p)⟩

include shortest left right in
theorem seeded_fit : Fits (seeded ws os q red small r ok z) (4*U) B := by
  let k := QRACMModularPhysicalSetup.ops c₀ rz₀
  let n := (QRACMModularEarly.run c₀ z).2
  have K : (k:ℝ)≤U := setup ws os q red small shortest left ok z
  have N : (n:ℝ)≤U := inspect ws os q red small ok z
  have p := currency (ell) q
  have C : ((k+n:ℕ):ℝ)≤U+U := by rw [Nat.cast_add]; exact add_le_add K N
  have h := QRACMExecutionBudget.retain (body_fit ws os q red small r shortest left right ok z) p k K
  let u : Usage := {classicalOps:=k+n,retainedRecords:=k+n}
  have T := QRACMExecutionBudget.prepend h (add_nonneg p p) u C (Nat.zero_le B) C
  apply mono T _ le_rfl
  linarith

include red small shortest left ok z in
theorem seeds_fit : Fits (seeds ws) (3*U) B := by
  let S := (IntegerPrimeRanks.prepare (ws.length.choose d₀)).2
  let k := QRACMModularPhysicalSetup.ops c₀ rz₀
  have C : S≤k := by
    dsimp only [S,k,QRACMModularPhysicalSetup.ops]
    change _≤(IntegerPrimeRanks.prepare (ws.length.choose d₀)).2+_+_+_
    omega
  have R : (S:ℝ)≤U := (by exact_mod_cast C : (S:ℝ)≤k).trans (setup ws os q red small shortest left ok z)
  have p := currency (ell) q
  have H := of_path (QRACMModularRecoveryEnvelope.seed ws os q red small ok z)
  have T := QRACMExecutionBudget.retain H p S R
  let u : Usage := {classicalOps:=S,retainedRecords:=S}
  have K := QRACMExecutionBudget.prepend T (add_nonneg p p) u R (Nat.zero_le B) R
  exact mono K (by linarith) le_rfl

include shortest left right in
theorem recovery_fit : Fits (recovery ws os q red small r) (8*U) B := by
  let t := IntegerShortWork.test ws d₀
  have p := currency (ell) q
  have T := QRACMModularRecoveryEnvelope.test ws os q red small shortest left
  let u : Usage := {classicalOps:=t.2,retainedRecords:=t.2}
  dsimp only [recovery]
  split
  · rename_i h
    let ok := (IntegerShortWork.test_value ws d₀).symm.trans h
    let prime := Classical.choice (ConcretePrimes.nonempty (Nat.choose_pos hd₀))
    let z : WindowCappedPivot.Settings ws d₀ := ⟨prime,fun _=>⟨0,(SmallSchedule.pr ws d₀ _ prime.property).pos⟩⟩
    have S := seeds_fit ws os q red small shortest left ok z
    have H := QRACMExecutionBudget.bind _ S (seeded_fit ws os q red small r shortest left right ok)
      (by positivity) (by positivity)
    have K := QRACMExecutionBudget.prepend H (by positivity) u T (Nat.zero_le B) T
    exact mono K (by linarith) le_rfl
  · have H := found_fit ws os q (pos (t.1.getD []),neg (t.1.getD []))
    have K := QRACMExecutionBudget.prepend H p u T (Nat.zero_le B) T
    exact mono K (by linarith) le_rfl

include shortest left right in
theorem original_fit : Fits (original ws os q red small r) (9*U) B := by
  have p := currency (ell) q
  have n : 16*(ell)+10≤coeff (ell) := by unfold coeff; omega
  have valid (x) : ((QRACMModularValidation.check ws os q x).cost:ℝ)≤U := by
    apply price
    exact (QRACMModularValidation.spec ws os q x).2.trans ((by omega : 15*(ell)+8≤16*(ell)+10).trans n)
  have K := QRACMExecutionBudget.processed _ _ (recovery_fit ws os q red small r shortest left right) valid (price n) (by positivity)
  exact mono K (by linarith) le_rfl

include shortest left right in
theorem dispatch_fit (x : Option (ZMod q)) : Fits (dispatch ws os q red small x) (9*U) B := by
  cases x with
  | some r => exact original_fit ws os q red small r shortest left right
  | none =>
    have p := currency (ell) q
    have one : 1≤coeff (ell) := by unfold coeff; omega
    apply of_path; intro i
    have w : (1:ℝ)≤9*U := (by exact_mod_cast price (q:=q) one : (1:ℝ)≤U).trans (by linarith)
    exact ⟨by simpa only [dispatch,Execution.atom,Usage.work,Nat.add_zero,Nat.cast_one] using w,
      Nat.zero_le _,by change ((0:ℕ):ℝ)≤9*U; rw [Nat.cast_zero]; exact (mul_nonneg (by norm_num : (0:ℝ)≤9) p)⟩

end
end PESS.QRACMModularRecoveryWork
