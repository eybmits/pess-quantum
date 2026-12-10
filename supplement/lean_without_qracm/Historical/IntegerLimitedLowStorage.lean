import Historical.IntegerLimitedLowStream
import Historical.IntegerPhaseMemory
import Historical.IntegerMeasuredBudget

/-! Ordinary word counts for the quarter-space low-excess
lookup. The two DP tables, retained dictionary rows and sieve are charged
at storage exponent 1/4. Streaming rank visits have exponent 11/36. -/
namespace PESS.IntegerLimitedLowStorage
open scoped BigOperators
set_option exponentiation.threshold 1024
open IntegerHeadlineBudget IntegerRunResources IntegerPhaseMemory IntegerMeasuredBudget
open PivotAccess IntegerLimitedLowStream IntegerMeasuredScan CorrectionAccess
open CorrectionRank CountingEncoding CountingAutomaton CountingDigits

private def calibrate (n : ℕ) :=
  max ((32*(n/4)+8)/9) ((1000*(n/4-8)+280)/281)

private theorem bits (n : ℕ) : budgetBits (calibrate n)=n/4 := by
  unfold budgetBits calibrate
  omega

def timeFactor (h o D w : ℕ) :=
  let R := 12*(2*h+o)+5*(h+o)+7*h+3*o+D+52+(h+o)+7
  (sieveCoeff h+prepCoeff h o D 1 w (4000*w)+enumCoeff h w (4000*w)) +
    (R*((h+o+1)*(16384000*w^2))+3*(h+o+2)*(4000*w+1)+4)

def memoryFactor (h o D w : ℕ) :=
  let t := 4000*w
  let M := 8*w*2^810*(h+1)^2
  2*sieveCoeff h+(4*(h+1)+h+4*(2*h+o+1)*(h+1)+(2*h+o))+
    (t*((D+1+h+5)*M+2*h+8)+2*t) + (t+2*(h+o+4)+h+o+10)

def addressCount (ws os : List ℕ) (w q r : ℕ) :=
  (lifts q r ((ws.sum+os.sum)/q)).length *((4000*w)*correctionCap (radius ws.length) os.length w)

theorem address_bound (n : ℕ) (ws os : List ℕ) (w q r : ℕ) (hq : 0<q) (red : ∀ x∈ws++os,x<q)
    (split : ws.length=min (ws.length+os.length) (2*(n/4)))
    (size : 4*(ws.length+os.length)≤3*n+24) :
    addressCount ws os w q r ≤ (ws.length+os.length+1)*(16384000*w^2)*2^(11*n/36) := by
  let h := ws.length
  let o := os.length
  have hr := (radius_bounds h).1
  have hb : radius h+o ≤ 9+11*n/36 := by
    change h=min (h+o) (2*(n/4)) at split
    change 4*(h+o)≤3*n+24 at size
    omega
  have pow : 2^(radius h)*2^o ≤ 512*2^(11*n/36) := by
    rw [←pow_add,show (512:ℕ)=2^9 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) hb
  have len := lift_length ws os q r hq red
  apply (Nat.mul_le_mul_right _ len).trans
  change (h+o+1)*((4000*w)*(8*w*(2^(radius h)*2^o))) ≤ (h+o+1)*(16384000*w^2)*2^(11*n/36)
  calc
    _ ≤ (h+o+1)*((4000*w)*(8*w*(512*2^(11*n/36)))) := by gcongr
    _ = _ := by ring

private theorem sieve (v h w : ℕ) (within : h≤2*budgetBits v) :
    (PrimeHashCost.sieveWithCost (h.choose (radius h)).size).2 ≤ sieveCoeff h * 2^budgetBits v := by
  have s := ((IntegerHeadline.prime_setup v h w within).2 _ (Or.inl rfl)).2
  change _ ≤ (40*(h+1)+10)*(2^810*(h+1)^2*2^budgetBits v)+5 at s
  have one := Nat.one_le_pow (budgetBits v) 2 (by decide)
  unfold sieveCoeff
  nlinarith only [s,one]

variable (n : ℕ) (ws os : List ℕ) (p w q r : ℕ)
variable [NeZero (modulus [] p)] [NeZero (modulus ws p)] (tape : Fin (4000*w) → Fin p)

private abbrev F := IntegerRunResources.build ws os p 1 (radius ws.length) w tape
private abbrev c := correctionCap (radius ws.length) os.length w
private abbrev ts := lifts q r ((ws.sum+os.sum)/q)
private abbrev streamed :=
  table (t:=4000*w) ws os p (F ws os p w tape)
    (boxSteps (digits ws os p)) (c ws os w) (ts ws os q r)

def attemptWork :=
  setup ws os p w tape + (streamed ws os p w q r tape).2

/-- Live named data plus the two complete mask payloads, metadata, label
vector and lifted targets. Temporary work of building the rows is bounded
separately by `construction_work`. -/
def buffers :=
  let h := ws.length
  sieveWords (h.choose (radius h)).size+(dpWords (digits [] ws p)+dpWords (digits ws os p))+
    retainedTable h (F ws os p w tape)+
    (4000*w+2*(ws.length+os.length+4)+(ts ws os q r).length+9)

theorem construction_work (hp : 0<p) (prime : p≤2*ws.length.choose (radius ws.length))
    (within : ws.length≤2*(n/4)) :
    setup ws os p w tape ≤ (sieveCoeff ws.length+
      prepCoeff ws.length os.length ws.sum.size 1 w (4000*w)+enumCoeff ws.length w (4000*w))*2^(n/4) := by
  let v := calibrate n
  have h : ws.length≤2*budgetBits v := by rwa [bits]
  have st := setup_work v ws os p 1 w hp tape h prime
  have en := all_enumerations v ws p w tape h
  have sv := sieve v ws.length w h
  rw [bits] at st en sv
  change _ ≤ prepCoeff ws.length os.length ws.sum.size 1 w (4000*w)*2^(n/4) at st
  dsimp only [setup]
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem buffers_bound (hq : 0<q) (red : ∀x∈ws++os,x<q) (hp : 0<p)
    (prime : p≤2*ws.length.choose (radius ws.length)) (within : ws.length≤2*(n/4)) :
    buffers ws os p w q r tape ≤ memoryFactor ws.length os.length ws.sum.size w*2^(n/4) := by
  let v := calibrate n
  have h : ws.length ≤ 2*budgetBits v := by rwa [bits]
  have sv := (sieve_work_space (ws.length.choose (radius ws.length)).size).trans
    (Nat.mul_le_mul_left 2 (sieve v ws.length w h))
  have D := dp_both v ws os p h prime
  have T := retainedTable_bound v ws os p 1 w hp tape h
  rw [bits] at sv D T
  have tsz := lift_length ws os q r hq red
  have tail : 4000*w+2*(ws.length+os.length+4)+(ts ws os q r).length+9
      ≤ 4000*w+2*(ws.length+os.length+4)+ws.length+os.length+10 := by
    dsimp only [ts]; omega
  have endcap := tail.trans (Nat.le_mul_of_pos_right _ (by positivity : 0<2^(n/4)))
  unfold buffers memoryFactor
  simp only [show (1:ℕ).size=1 by decide] at T
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add sv D) T) endcap

theorem time_bound (hp : 0<p) (hq : 0<q) (red : ∀x∈ws++os,x<q)
    (prime : p≤2*ws.length.choose (radius ws.length))
    (split : ws.length=min (ws.length+os.length) (2*(n/4)))
    (size : 4*(ws.length+os.length)≤3*n+24) :
    attemptWork ws os p w q r tape ≤ timeFactor ws.length os.length ws.sum.size w*2^(11*n/36) := by
  let h := ws.length
  let o := os.length
  let D := ws.sum.size
  let K := 12*(2*h+o)+5*(h+o)+7*h+3*o+D+52+(h+o)+7
  let S := 2^(11*n/36)
  let pre := sieveCoeff h+prepCoeff h o D 1 w (4000*w)+enumCoeff h w (4000*w)
  let A := (h+o+1)*(16384000*w^2)
  let ext := 3*(h+o+2)*(4000*w+1)+4
  have prebound : setup ws os p w tape ≤ pre*S :=
    (construction_work n ws os p w tape hp prime (split.trans_le (min_le_right ..))).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (show n/4≤11*n/36 by omega)))
  have addresses := address_bound n ws os w q r hq red split size
  have sweep := table_work ws os p (radius h) w tape (c ws os w) (ts ws os q r)
  have len := lift_length ws os q r hq red
  change (ts ws os q r).length ≤ h+o+1 at len
  change (streamed ws os p w q r tape).2 ≤ K*addressCount ws os w q r+3*((ts ws os q r).length+1)*(4000*w+1)+4 at sweep
  have mult := Nat.mul_le_mul_left K addresses
  have plus : 3*((ts ws os q r).length+1)*(4000*w+1)+4 ≤ ext :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.add_le_add_right len 1))) 4
  have ew := plus.trans (Nat.le_mul_of_pos_right _ (by dsimp [S]; positivity : 0<S))
  change attemptWork ws os p w q r tape ≤ (pre+(K*A+ext))*S
  rw [Nat.add_mul pre _ S,Nat.add_mul (K*A) ext S]
  apply Nat.add_le_add prebound
  change K*addressCount ws os w q r ≤ K*(A*S) at mult
  rw [←Nat.mul_assoc] at mult
  omega

end PESS.IntegerLimitedLowStorage
