import Analysis.QRACMModularSetupWork

/-! The exact reader is initialized directly from bounded enumerated mask
rows. This includes the extra sorting and allocation of its binary-search
array, as well as both prime tables, automata and ordinary row indices. -/
namespace PESS.QRACMModularPhysicalSetup
open QRACMConcretePayload QRACMConcreteCaptureBudget QRACMModularReaderLayout
open QRACMModularSetupWork FiniteAbelianPolynomial ConcreteDictionary PESSProof.Dictionary
noncomputable section
set_option maxHeartbeats 1500000

def row (n : ℕ) := 8*n+2*(2*n)+10*((5+QRACMModularSearchRate.W n+n)+1)+2*(n+3)+2*QRACMModularPhaseWork.bucket n+39
def banks (n : ℕ) :=
  let w := QRACMModularSearchRate.W n
  row n*(4000*w)*(16*w)*2^9*(n+1)+(4000*w)*(n+2*n+7)+2
def allowance (n : ℕ) := factor n+8*banks n

theorem polynomial : Bounded allowance := by
  let V := variable_bound
  have K : Bounded QRACMModularSearchRate.W := bound_of% 1000*(1+3*(V+1)*(2*V))
  have B : Bounded QRACMModularPhaseWork.bucket := bound_of% 1+1000*(16*K)*(3*(V+1))*(2*V)
  have R : Bounded row := bound_of% 8*V+2*(2*V)+10*((5+K+V)+1)+2*(V+3)+2*B+39
  have F : Bounded banks := bound_of% R*(4000*K)*(16*K)*512*(V+1)+(4000*K)*(V+2*V+7)+2
  let A := QRACMModularSetupWork.polynomial
  exact bound_of% A+8*F

def ops {ws os : List ℕ} (c : ResidueFamily.Parameters ws os) (z : c.Settings) :=
  (IntegerPrimeRanks.prepare (ws.length.choose c.d)).2+(IntegerPrimeRanks.prepare (otherScale ws.length c.d)).2+
    QRACMConcreteTableWork.preparation c z+physicalSetupWork c z .exact

variable (ws os : List ℕ) (q : ℕ)
local notation "ell" => ws.length+os.length
local notation "d₀" => (ws.length/10)

theorem balanced (ok : balancedTest ws (ws.length/10)=none) (z : WindowCappedPivot.Settings ws (ws.length/10))
    (red : ∀ a∈ws++os,a<q) (small : q<2^(ws.length+os.length))
    (shortest : 2^(ws.length+os.length)≤2*q) (balance : ws.length≤os.length+1) :
    let c := C ws os (ws.length/10) (Nat.div_le_self _ _) ok
    let rz := complete ws os (ws.length/10) (Nat.div_le_self _ _) ok z
    ((IntegerShortWork.test ws (ws.length/10)).2+ops c rz:ℕ)≤(allowance (ell):ℝ)*(q:ℝ)^((11:ℝ)/40) := by
  intro c rz
  let n := (5*ws.length+1)/2
  let Q := (q:ℝ)^((11:ℝ)/40)
  have H := QRACMModularSetupWork.balanced ws os q ok z red small shortest balance
  have F := rate ws os q shortest balance
  have P := physical_exponent c n F.1 rfl rz .exact
  have L := QRACMModularPhaseWork.limits ws os (d₀) (Nat.div_le_self _ _) ok z q red small
  have k : c.w≤QRACMModularSearchRate.W (ell) := L.1
  have kw := (Nat.size_le.mpr Nat.lt_two_pow_self : c.w.size≤c.w).trans k
  have hl : ws.length≤ell := Nat.le_add_right ..
  have ss := (Nat.size_le_size (Nat.le_add_right ws.sum os.sum)).trans (QRACMSectorBudget.span red small)
  have cp : c.cap.size=ws.length+3 := by
    change (4*2^ws.length).size=_
    rw [show 4*(2:ℕ)^ws.length=2^(ws.length+2) by rw [pow_add]; ring,Nat.size_pow]
  have pc := QRACMConcreteWidthWork.size_mul_le (8*c.w) (2^ws.length)
  have wc := QRACMConcreteWidthWork.size_mul_le 8 c.w
  change (8*c.w).size≤4+c.w.size at wc
  rw [Nat.size_pow] at pc
  have d := Nat.size_le_size (Nat.div_le_self (8*c.w*2^ws.length) (ws.length.choose c.d))
  have lg := QRACMConcreteWidthWork.log2_le_size (PivotAccess.pivotCap ws.length c.d c.w)
  have bound : (PivotAccess.pivotCap ws.length c.d c.w).log2≤5+QRACMModularSearchRate.W (ell)+(ell) := by
    unfold PivotAccess.pivotCap at lg ⊢; omega
  have rt : c.T≤QRACMModularPhaseWork.bucket (ell) := L.2.1
  have cap : c.cap.size≤(ell)+3 := by omega
  have cost : physicalRowFactor c≤row (ell) := by unfold physicalRowFactor row; gcongr
  have cf : physicalCoeff c≤banks (ell) := by unfold physicalCoeff banks ResidueFamily.Parameters.labels; dsimp only; gcongr
  have b : (physicalSetupWork c rz .exact:ℝ)≤(banks (ell):ℝ)*(8*Q) := by
    apply P.trans
    exact mul_le_mul (by exact_mod_cast cf) F.2 (by positivity) (by positivity)
  have natBound : (IntegerShortWork.test ws (d₀)).2+ops c rz≤
      ((IntegerShortWork.test ws (d₀)).2+tableOps c rz)+physicalSetupWork c rz .exact := by
    unfold ops tableOps; omega
  calc
    _ ≤ (((IntegerShortWork.test ws (d₀)).2+tableOps c rz:ℕ):ℝ)+physicalSetupWork c rz .exact := by exact_mod_cast natBound
    _ ≤ (factor (ell):ℝ)*Q+(banks (ell):ℝ)*(8*Q) := add_le_add H b
    _ = _ := by unfold allowance Q; push_cast; ring

end
end PESS.QRACMModularPhysicalSetup
