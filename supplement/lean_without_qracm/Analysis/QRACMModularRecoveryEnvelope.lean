import Analysis.QRACMModularPhysicalSetup
import Analysis.QRACMModularPairExecution
import Analysis.QRACMRankExecution
import Analysis.QRACMModularEarly

/-! A common polynomial factor for all phases of measured modular witness
recovery. Bounds hold independently of the measured residue and table seed. -/
namespace PESS.QRACMModularRecoveryEnvelope
open FiniteAbelianPolynomial QRACMModularReaderLayout PESSProof.Dictionary
noncomputable section
set_option maxHeartbeats 1500000

def draws (n : ℕ) := 4000*QRACMModularSearchRate.W n+1
def tickets (n : ℕ) := draws n*(QRACMNativeRanks.eventBound (n+3)+(n+3))
def bits (n : ℕ) := FiniteAbelianUniformExecution.bitBound (n+3)+QRACMModularSearchWork.storage n
def coeff (n : ℕ) := QRACMModularPhysicalSetup.allowance n+16*QRACMModularSetupWork.short n+
  (4*draws n+1)+tickets n+QRACMModularPairExecution.timeFactor n+QRACMModularPairExecution.cells n+16*n+12
def rate (n q : ℕ) := (coeff n:ℝ)*(q:ℝ)^((11:ℝ)/40)

theorem polynomials : Bounded coeff ∧ Bounded bits := by
  let V := variable_bound
  have K : Bounded QRACMModularSearchRate.W := bound_of% 1000*(1+3*(V+1)*(2*V))
  have D : Bounded draws := bound_of% 4000*K+1
  have W : Bounded (fun n=>n+3) := bound_of% V+3
  have G : Bounded (fun n=>FiniteAbelianUniformExecution.gateBound (n+3)) :=
    bound_of% 3*(W+2*(12*((W+1)+1+86*((W+1)+1)^2)+2)+8)+120*(W+1)+30
  have S : Bounded (fun n=>FiniteAbelianUniformExecution.bitBound (n+3)) :=
    bound_of% (W+1)+3*((W+1)+1+86*((W+1)+1)^2)+2+(W+1)+16*(W+1)+4
  have T : Bounded tickets := bound_of% D*((G+W+1)+W)
  have R : Bounded QRACMModularSetupWork.short := bound_of% (V+1)*(4*(7*V+2*V+18)+8*V+17)+V+3
  let A := QRACMModularPhysicalSetup.polynomial
  let P := QRACMModularPairExecution.polynomials.1
  let C := QRACMModularPairExecution.polynomials.2
  let N := QRACMModularSearchWork.polynomials.2
  exact ⟨bound_of% A+16*R+(4*D+1)+T+P+C+16*V+12,bound_of% S+N⟩

theorem price {n q x : ℕ} [NeZero q] (hx : x≤coeff n) : (x:ℝ)≤rate n q := by
  have one : (1:ℝ)≤(q:ℝ)^((11:ℝ)/40) := Real.one_le_rpow (by exact_mod_cast NeZero.pos q) (by norm_num)
  exact (by exact_mod_cast hx : (x:ℝ)≤(coeff n:ℝ)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) one)

theorem currency (n q : ℕ) : 0≤rate n q := by unfold rate; positivity

variable (ws os : List ℕ) (q : ℕ) [NeZero q]
variable (red : ∀ a∈ws++os,a<q) (small : q<QRACMConcreteTable.Population ws os)
variable (shortest : 2^(ws.length+os.length)≤2*q) (balance : ws.length≤os.length+1)
local notation "ell" => ws.length+os.length
local notation "d₀" => (ws.length/10)
local notation "hd₀" => (Nat.div_le_self ws.length 10)
local notation "U" => rate (ell) q

include red small shortest balance in
omit [NeZero q] in
theorem test : ((IntegerShortWork.test ws d₀).2:ℝ)≤U := by
  have F := QRACMModularSetupWork.rate ws os q shortest balance
  have H := QRACMFarShortWork.short_exponent ws ((5*ws.length+1)/2) F.1
  have s := (Nat.size_le_size (Nat.le_add_right ws.sum os.sum)).trans (QRACMSectorBudget.span red small)
  have h : ws.length≤ell := Nat.le_add_right ..
  have K : QRACMFarShortWork.shortCoeff ws.length ws.sum.size≤QRACMModularSetupWork.short (ell) := by
    unfold QRACMFarShortWork.shortCoeff QRACMModularSetupWork.short; gcongr
  have R := mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast K :
    (QRACMFarShortWork.shortCoeff ws.length ws.sum.size:ℝ)≤QRACMModularSetupWork.short (ell)) (by norm_num : (0:ℝ)≤2)) F.2 (by positivity) (by positivity)
  have paid : 16*QRACMModularSetupWork.short (ell)≤coeff (ell) := by unfold coeff; omega
  apply (H.trans R).trans
  unfold rate
  calc
    _ = ((16*QRACMModularSetupWork.short (ell):ℕ):ℝ)*(q:ℝ)^((11:ℝ)/40) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast paid) (by positivity)

variable (ok : balancedTest ws (ws.length/10)=none) (z : WindowCappedPivot.Settings ws (ws.length/10))
local notation "c₁" => C ws os d₀ hd₀ ok
local notation "rz₁" => complete ws os d₀ hd₀ ok z

include red small shortest balance ok z in
omit [NeZero q] in
theorem setup : (QRACMModularPhysicalSetup.ops c₁ rz₁:ℝ)≤U := by
  have H := QRACMModularPhysicalSetup.balanced ws os q ok z red small shortest balance
  have le : QRACMModularPhysicalSetup.ops c₁ rz₁≤(IntegerShortWork.test ws d₀).2+QRACMModularPhysicalSetup.ops c₁ rz₁ := Nat.le_add_left ..
  have k : QRACMModularPhysicalSetup.allowance (ell)≤coeff (ell) := by unfold coeff; omega
  exact (by exact_mod_cast le : (QRACMModularPhysicalSetup.ops c₁ rz₁:ℝ)≤_).trans
    (H.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast k) (by positivity)))

include red small ok z in
theorem inspect : ((QRACMModularEarly.run c₁ z).2:ℝ)≤U := by
  have H := (QRACMModularEarly.spec c₁ z).2
  have K := (QRACMModularPhaseWork.limits ws os d₀ hd₀ ok z q red small).1
  apply price
  change _≤4*(4000*(c₁).w)+1 at H
  unfold coeff draws; omega

include red small ok z in
theorem seed (i : (QRACMRankExecution.execute (QRACMNativeTableSeed.program ws d₀ hd₀)).History) :
    let u := (QRACMRankExecution.execute (QRACMNativeTableSeed.program ws d₀ hd₀)).usage i
    (u.work:ℝ)≤U ∧ u.activeBits≤bits (ell) ∧ (u.retainedRecords:ℝ)≤U := by
  intro u
  have H := QRACMRankExecution.seed_bounds ws d₀ hd₀ i
  have K := (QRACMModularPhaseWork.limits ws os d₀ hd₀ ok z q red small).1
  have hl : ws.length≤ell := Nat.le_add_right ..
  have D : IntegerMeasuredFair.depth ws d₀≤draws (ell) := by
    change 0+4000*(c₁).w+1≤4000*QRACMModularSearchRate.W (ell)+1; omega
  have W : ws.length+3≤(ell)+3 := by omega
  have G : QRACMNativeRanks.eventBound (ws.length+3)≤QRACMNativeRanks.eventBound ((ell)+3) := by
    unfold QRACMNativeRanks.eventBound FiniteAbelianUniformExecution.gateBound; gcongr
  have B : FiniteAbelianUniformExecution.bitBound (ws.length+3)≤FiniteAbelianUniformExecution.bitBound ((ell)+3) := by
    unfold FiniteAbelianUniformExecution.bitBound; gcongr
  have t := H.1.trans (Nat.mul_le_mul D G)
  have c := H.2.2.trans (Nat.mul_le_mul D W)
  have cap : tickets (ell)≤coeff (ell) := by unfold coeff; omega
  refine ⟨price (le_trans t (le_trans ?_ cap)),H.2.1.trans (B.trans (Nat.le_add_right ..)),price (le_trans c (le_trans ?_ cap))⟩
  · exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  · exact Nat.mul_le_mul_left _ (Nat.le_add_left ..)

end
end PESS.QRACMModularRecoveryEnvelope
