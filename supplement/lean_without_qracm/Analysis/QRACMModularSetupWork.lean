import Analysis.QRACMConcreteTableWork
import Analysis.QRACMConcreteCaptureBudget
import Analysis.QRACMModularPhaseWork
import Analysis.QRACMFarShortWork

/-! Classical preparation of the concrete modular witness table at the
balanced shortest prefix. Both sieve arrays, all enumerated indexed rows
and the additional flattened array used by the quantum phase are charged. -/
namespace PESS.QRACMModularSetupWork
open QRACMModularReaderLayout QRACMConcreteTableWork QRACMConcretePayload
open FiniteAbelianPolynomial ConcreteDictionary PESSProof.Dictionary
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

def prime (n : ℕ) := 40*(n+1)+19
def radius (n : ℕ) := 28*n+8+n+28*(3*n)*(n+1)+8*(n+1)+3*n
def rowCost (n : ℕ) :=
  let w := QRACMModularSearchRate.W n
  let f := 4*n+2*(2*n)+(n+2)+5*(3+w+n+1)+18
  (4000*w)*(15*n+10+f)*(16*w)
def rowsCost (n : ℕ) :=
  (prime n+radius n)*2^30+(prime n+rowCost n)*2^9*(n+1)+(4000*QRACMModularSearchRate.W n)*(n+2*n+5)
def capture (n : ℕ) :=
  let w := QRACMModularSearchRate.W n
  (3*n+10)*(4000*w)*(16*w)*2^9*(n+1)+2*(4000*w)+2
def short (n : ℕ) := (n+1)*(4*(7*n+2*n+18)+8*n+17)+n+3
def factor (n : ℕ) := 8*(rowsCost n+capture n+2*short n)

theorem polynomial : Bounded factor := by
  let V := variable_bound
  have K : Bounded QRACMModularSearchRate.W := bound_of% 1000*(1+3*(V+1)*(2*V))
  have P : Bounded prime := bound_of% 40*(V+1)+19
  have R : Bounded radius := bound_of% 28*V+8+V+28*(3*V)*(V+1)+8*(V+1)+3*V
  have L : Bounded rowCost := bound_of% (4000*K)*(15*V+10+(4*V+2*(2*V)+(V+2)+5*(3+K+V+1)+18))*(16*K)
  have S : Bounded rowsCost := bound_of% (P+R)*1073741824+(P+L)*512*(V+1)+(4000*K)*(V+2*V+5)
  have C : Bounded capture := bound_of% (3*V+10)*(4000*K)*(16*K)*512*(V+1)+2*(4000*K)+2
  have A : Bounded short := bound_of% (V+1)*(4*(7*V+2*V+18)+8*V+17)+V+3
  exact bound_of% 8*(S+C+2*A)

variable (ws os : List ℕ)
local notation "ell" => ws.length+os.length
local notation "d₀" => ws.length/10
variable (q : ℕ)

def tableOps {xs ys : List ℕ} (c : ResidueFamily.Parameters xs ys) (rz : c.Settings) : ℕ :=
  (IntegerPrimeRanks.prepare (xs.length.choose c.d)).2+
    (IntegerPrimeRanks.prepare (otherScale xs.length c.d)).2+preparation c rz+captureWork c rz .exact

theorem rate (shortest : 2^(ws.length+os.length)≤2*q) (balance : ws.length≤os.length+1) :
    let n := (5*ws.length+1)/2
    ws.length≤QRACMFarBudget.block n ∧
      (2:ℝ)^(11*(n:ℝ)/50)≤8*(q:ℝ)^((11:ℝ)/40) := by
  intro n
  constructor
  · dsimp [n,QRACMFarBudget.block]; omega
  · have a : 2*n≤5*ws.length+1 := by dsimp only [n]; omega
    have b : 2*ws.length≤(ell)+1 := by omega
    have ar : 2*(n:ℝ)≤5*(ws.length:ℝ)+1 := by exact_mod_cast a
    have br : 2*(ws.length:ℝ)≤((ell:ℕ):ℝ)+1 := by exact_mod_cast b
    calc
      _ ≤ (2:ℝ)^(1+11*(((ell:ℕ):ℝ)+1)/40) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2*(2:ℝ)^(11*(((ell:ℕ):ℝ)+1)/40) := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
      _ ≤ 2*(4*(q:ℝ)^((11:ℝ)/40)) := mul_le_mul_of_nonneg_left (QRACMModularSearchRate.prefix_rate shortest) (by norm_num)
      _ = _ := by ring

theorem balanced (ok : balancedTest ws (ws.length/10)=none) (z : WindowCappedPivot.Settings ws (ws.length/10))
    (red : ∀ a∈ws++os,a<q) (small : q<2^(ws.length+os.length))
    (shortest : 2^(ws.length+os.length)≤2*q) (balance : ws.length≤os.length+1) :
    ((IntegerShortWork.test ws (d₀)).2+tableOps (C ws os (ws.length/10) (Nat.div_le_self _ _) ok) (complete ws os (ws.length/10) (Nat.div_le_self _ _) ok z):ℕ)≤
      (factor (ell):ℝ)*(q:ℝ)^((11:ℝ)/40) := by
  let n := (5*ws.length+1)/2
  let c := C ws os (ws.length/10) (Nat.div_le_self ws.length 10) ok
  let rz := complete ws os (ws.length/10) (Nat.div_le_self ws.length 10) ok z
  let E := (2:ℝ)^(11*(n:ℝ)/50)
  have F := rate ws os q shortest balance
  have s := QRACMSectorBudget.span red small
  have sumSize := (Nat.size_le_size (Nat.le_add_right ws.sum os.sum)).trans s
  have k := (QRACMModularPhaseWork.limits ws os (d₀) (Nat.div_le_self ws.length 10) ok z q red small).1
  have ks : (c).w.size≤QRACMModularSearchRate.W (ell) := (Nat.size_le.mpr Nat.lt_two_pow_self).trans k
  have hl : ws.length≤ell := Nat.le_add_right ..
  have hr : os.length≤ell := Nat.le_add_left ..
  have l : 2*ws.length+os.length≤3*(ell) := by omega
  have coeff : tableCoeff ws.length os.length ws.sum.size (c).w≤rowsCost (ell) := by
    unfold tableCoeff rowsCost primeFactor prime radiusFactor radius rowPrepFactor rowCost
    dsimp only
    gcongr
  have captureFit : QRACMConcreteCaptureBudget.coeff c≤capture (ell) := by
    unfold QRACMConcreteCaptureBudget.coeff capture ResidueFamily.Parameters.labels
    dsimp only
    gcongr
  have st : QRACMFarShortWork.shortCoeff ws.length ws.sum.size≤short (ell) := by
    unfold QRACMFarShortWork.shortCoeff short; gcongr
  have A := table_exponent ws os n F.1 ok rz
  have B := QRACMConcreteCaptureBudget.capture_exponent c n F.1 rfl rz .exact
  have D := QRACMFarShortWork.short_exponent ws n F.1
  have coeffR : (tableCoeff ws.length os.length ws.sum.size (c).w:ℝ)≤rowsCost (ell) := by exact_mod_cast coeff
  have cR : (QRACMConcreteCaptureBudget.coeff c:ℝ)≤capture (ell) := by exact_mod_cast captureFit
  have sR : (QRACMFarShortWork.shortCoeff ws.length ws.sum.size:ℝ)≤short (ell) := by exact_mod_cast st
  let base := ((rowsCost (ell):ℝ)+capture (ell)+2*short (ell))
  have P : (0:ℝ)≤E := by dsimp only [E]; positivity
  have a := A.trans (mul_le_mul_of_nonneg_right coeffR P)
  have b := B.trans (mul_le_mul_of_nonneg_right cR P)
  have e := D.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sR (by norm_num : (0:ℝ)≤2)) P)
  calc
    _ ≤ 2*(short (ell):ℝ)*E+((rowsCost (ell):ℝ)*E+(capture (ell):ℝ)*E) := by
      unfold tableOps
      rw [Nat.cast_add,Nat.cast_add]
      exact add_le_add e (add_le_add a b)
    _ = base*E := by dsimp only [base]; ring
    _ ≤ base*(8*(q:ℝ)^((11:ℝ)/40)) := mul_le_mul_of_nonneg_left F.2 (by dsimp only [base]; positivity)
    _ = _ := by unfold factor base; push_cast; ring

end
end PESS.QRACMModularSetupWork
