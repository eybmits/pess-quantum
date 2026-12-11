import Analysis.QRACMPhysicalBank
import Analysis.QRACMConcreteTableWork

/-! Sieve, suffix automata, bounded enumeration, immutable pivot capture
and retention of the data referenced by the compiled half marker. -/
namespace PESS.QRACMPhysicalBudget
open PivotAccess CorrectionAccess CorrectionRank CountingEncoding CountingDigits CountingAutomaton
open QRACMPrepared QRACMModularSearchRate FiniteAbelianPolynomial WindowCappedPivot
open IntegerRunResources
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

def primeAllowance (n : ℕ) := 40*(n+1)+19
def compileAllowance (n : ℕ) := (14*n*2+4*2+n) + (14*(2*n)*((n+1)*2)+4*((n+1)*2)+2*n)
def enumerateAllowance (n : ℕ) := 4000*W n*((15*n+10)*(16*W n)+2)
def captureAllowance (n : ℕ) :=
  4000*W n*((8*n+2*(2*n)+5*(5+W n+n+1)+31)*(16*W n)+n+2*n+6)+2
def bankAllowance (n : ℕ) :=
  let w := W n
  4000*w + (9*n+2)*(4*(n+1)+1) + (64000*w^2)*(19+2*w+n)+1
def setupFactor (n : ℕ) :=
  primeAllowance n+compileAllowance n+enumerateAllowance n+captureAllowance n+2*bankAllowance n

theorem setup_poly : Bounded setupFactor := by
  let V := variable_bound
  let K := W_poly
  have P : Bounded primeAllowance := bound_of% 40*(V+1)+19
  have C : Bounded compileAllowance := bound_of% (14*V*2+4*2+V)+(14*(2*V)*((V+1)*2)+4*((V+1)*2)+2*V)
  have E : Bounded enumerateAllowance := bound_of% 4000*K*((15*V+10)*(16*K)+2)
  have T : Bounded captureAllowance := bound_of% 4000*K*((8*V+2*(2*V)+5*(5+K+V+1)+31)*(16*K)+V+2*V+6)+2
  have S : Bounded bankAllowance := bound_of% 4000*K+(9*V+2)*(4*(V+1)+1)+(64000*K^2)*(19+2*K+V)+1
  exact bound_of% P+C+E+T+2*S

variable (ws : List ℕ)
local notation "d₀" => (ws.length/10)
local notation "w₀" => SmallSchedule.w ws d₀
local notation "b₀" => pivotCap ws.length d₀ w₀
local notation "S" => scale ws.length
variable (n : ℕ) (len : ws.length ≤ n) (sm : ws.sum.size ≤ 2*n)
variable (z : Settings ws (ws.length/10))

def sieve := (IntegerPrimeRanks.prepare (ws.length.choose d₀)).2

def compileRows :=
  letI := halfEmptyPrime_ne ws d₀ z
  letI := halfPrime_ne ws d₀ z
  (rows (digits [] ws z.1.val)).2 + (rows (digits ws [] z.1.val)).2

def enumerateRows :=
  letI := halfEmptyPrime_ne ws d₀ z
  ∑ i, (enumerateCost (pivotBins ws z.1.val (z.2 i)) (boxSteps (digits [] ws z.1.val)) b₀).2

def setupWork := sieve ws + compileRows ws z + enumerateRows ws z +
    QRACMPreparedCaptureSetup.physicalWork ws d₀ z + 2*bankRecords ws d₀ z

include len
theorem sieve_le : sieve ws ≤ primeAllowance n*S := by
  let a := ws.length.choose d₀
  have ha : 1≤a := Nat.choose_pos (Nat.div_le_self ..)
  have sa : a.size≤n+1 := by
    have h := Nat.size_le_size (Nat.choose_le_two_pow ws.length d₀)
    rw [Nat.size_pow] at h
    exact h.trans (Nat.succ_le_succ len)
  have H := ConcretePrimes.ceiling ha
  have head := Nat.mul_le_mul (Nat.mul_le_mul_left 20 sa) H
  have tail := Nat.mul_le_mul_left 6 (Nat.add_le_add_right H 1)
  have s := IntegerPrimeRanks.setup_bound a
  apply le_trans _ (Nat.mul_le_mul_left (primeAllowance n) (show a ≤ S from
    (Nat.le_add_right ..).trans (Nat.le_succ _)))
  change (IntegerPrimeRanks.prepare a).2 ≤ (40*(n+1)+19)*a
  nlinarith only [s,head,tail,ha]

theorem compiled_le : compileRows ws z ≤ compileAllowance n*S := by
  let _ := halfEmptyPrime_ne ws d₀ z
  let _ := halfPrime_ne ws d₀ z
  let p := z.1.val
  have a := (compiled_resources [] ws p).1
  have b := (compiled_resources ws [] p).1
  simp only [List.length_nil,Nat.mul_zero,zero_add,modulus,one_mul] at a
  simp only [List.length_nil,add_zero,modulus] at b
  have hp := prime_le ws z
  have hs : 1≤S := Nat.le_add_left _ _
  have hn := len.trans (Nat.le_mul_of_pos_right n hs)
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul_left 14 len) hp
  have h₂ := Nat.mul_le_mul (Nat.succ_le_succ len) hp
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul_left 14 (Nat.mul_le_mul_left 2 len)) h₂
  apply (Nat.add_le_add a b).trans
  unfold compileAllowance
  dsimp only [p]
  nlinarith only [hn,h₁,h₂,h₃,hp]

include sm
theorem enumerate_le : enumerateRows ws z ≤ enumerateAllowance n*S := by
  let _ := halfEmptyPrime_ne ws d₀ z
  have length := digit_lengths [] ws z.1.val
  simp only [List.length_nil,Nat.mul_zero,zero_add] at length
  have h : enumerateRows ws z ≤ 4000*w₀*((15*ws.length+10)*b₀+2) := by
    calc
      _ ≤ ∑ _ : Fin (4000*w₀), ((15*ws.length+10)*b₀+2) := by
        apply Finset.sum_le_sum
        intro i _
        apply (enumerate_work (pivotBins ws z.1.val (z.2 i)) b₀).trans
        change (12*bitLength (digits [] ws z.1.val)+3*(digits [] ws z.1.val).length+10)*b₀+2≤_
        rw [length.1,length.2]
        exact le_of_eq (by ring)
      _ = _ := by simp
  have hs : 1≤S := Nat.le_add_left _ _
  have hc := pivot_le ws n len sm
  apply h.trans
  unfold enumerateAllowance
  conv_rhs => rw [Nat.mul_assoc (4000*W n),add_mul, Nat.mul_assoc (15*n+10)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (schedule_le ws d₀ n len sm))
    (Nat.add_le_add (Nat.mul_le_mul (by omega) hc) (Nat.le_mul_of_pos_right _ hs))

theorem capture_le : QRACMPreparedCaptureSetup.physicalWork ws d₀ z ≤ captureAllowance n*S := by
  have hs : 1≤S := Nat.le_add_left _ _
  have hc := pivot_le ws n len sm
  have hlog := (QRACMConcreteWidthWork.log2_le_size b₀).trans (pivot_size ws d₀ n len sm)
  apply (QRACMPreparedCaptureSetup.physical_work_bound ws d₀ z).trans
  unfold captureAllowance
  conv_rhs => rw [add_mul,Nat.mul_assoc (4000*W n),add_mul _ _ S,add_mul _ _ S,add_mul _ _ S,Nat.mul_assoc _ (16*W n)]
  have widen (x : ℕ) : x ≤ x*S := Nat.le_mul_of_pos_right _ hs
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ (schedule_le ws d₀ n len sm))
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (by omega) hc) (len.trans (widen _)))
      (sm.trans (widen _))) (widen _))) (widen _)

theorem setup_le : setupWork ws z ≤ setupFactor n*S := by
  unfold setupFactor
  conv_rhs => rw [add_mul,add_mul _ _ S,add_mul _ _ S,add_mul _ _ S,Nat.mul_assoc 2]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (sieve_le ws n len)
    (compiled_le ws n len z)) (enumerate_le ws n len sm z)) (capture_le ws n len sm z))
    (Nat.mul_le_mul_left 2 (bank_bound ws n len sm z))

end
end PESS.QRACMPhysicalBudget
