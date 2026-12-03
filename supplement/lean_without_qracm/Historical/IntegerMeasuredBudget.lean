import Historical.IntegerMeasuredScan
import Historical.IntegerSmallResources

/-! Counts for a complete classical recovery attempt after an observed
modular sample. The allowance includes both suffix tables, the sieve, all
pivot rows, and the read/compare scans even when they fail. -/
namespace PESS.IntegerMeasuredBudget
open PivotAccess IntegerHeadlinePrimary IntegerMeasuredScan IntegerHeadlineRecovery
open IntegerRunResources IntegerHeadlineBudget IntegerHeadlineLifts IntegerHeadlineThreshold
open CorrectionRank CorrectionAccess CountingEncoding CountingDigits DictionaryWords
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
open scoped BigOperators

private theorem reduced (q : ℕ) (ws : List ℕ) (small : ∀ w∈ws,w<q) : reduce q ws=ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    have h := small x (List.mem_cons_self ..)
    simp [reduce,Nat.mod_eq_of_lt h] at ih ⊢
    apply ih
    exact fun w hw => small w (List.mem_cons_of_mem _ hw)

def setup (ws os : List ℕ) (p w : ℕ) [NeZero (modulus ws p)] [NeZero (modulus [] p)]
    (tape : Fin (4000*w) → Fin p) :=
  let d := radius ws.length
  let cap := pivotCap ws.length d w
  let steps := boxSteps (CorrectionAccess.digits [] ws p)
  (PrimeHashCost.sieveWithCost (ws.length.choose d).size).2+
    ((rows (CorrectionAccess.digits [] ws p)).2+(rows (CorrectionAccess.digits ws os p)).2+
      ∑ i, (prepareRow ws 1 (masksAt ws p cap (tape i))).2)+
    ∑ i, (enumerateCost (pivotBins ws p (tape i)) steps cap).2

def readFactor (h o bits : ℕ) := 12*(2*h+o)+5*(h+o)+7*h+3*o+bits+56

def scanOps (ws os : List ℕ) (p w q r : ℕ) [NeZero (modulus ws p)] [NeZero (modulus [] p)]
    (tape : Fin (4000*w) → Fin p) :=
  let d := radius ws.length
  let cap := correctionCap d os.length w
  let ts := lifts q r ((ws.sum+os.sum)/q)
  let table := IntegerRunResources.build ws os p 1 d w tape
  let result := gatherTable (t:=4000*w) ws os p table (boxSteps (CorrectionAccess.digits ws os p)) cap ts
  (setup ws os p w tape + result.2) +
    (scan result.1).2*(2*(ws.length+os.length)+5) +
    (4*(visits ts (4000*w) cap).length+4000*w+ws.length+os.length+10)

theorem attempt_bound (n : ℕ) (ws os : List ℕ) (p w q r : ℕ) (hp : 0<p) (hq : 0<q)
    [NeZero (modulus ws p)] [NeZero (modulus [] p)] (tape : Fin (4000*w) → Fin p)
    (primeBound : p ≤ 2*ws.length.choose (radius ws.length))
    (red : ∀x∈ws++os,x<q)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2) :
    let h := ws.length
    let o := os.length
    let B := ws.sum.size
    let t := 4000*w
    let A := (h+o+1)*(2048000*w^2)
    scanOps ws os p w q r tape ≤
      (sieveCoeff h + prepCoeff h o B 1 w t + enumCoeff h w t +
        (readFactor h o B + (2*(h+o)+5)+4)*A + t+h+o+10)*2^budgetBits n := by
  let S := 2^budgetBits n
  have one : 1≤S := Nat.one_le_pow _ _ (by decide)
  let h := ws.length
  let o := os.length
  let t := 4000*w
  let d := radius h
  let cap := correctionCap d o w
  let lim := (ws.sum+os.sum)/q
  let ts := lifts q r lim
  let dsize := reduce q ws
  have ew := reduced q ws (fun x hx => red x (List.mem_append_left _ hx))
  have eo := reduced q os (fun x hx => red x (List.mem_append_right _ hx))
  let F := PivotAccess.build ws os p d w tape
  let A := (h+o+1)*(2048000*w^2)
  have H := IntegerHeadline.ordinary_recovery_cap F n q r w hq ws os split small
  simp only [ew,eo] at H
  have aa : ts.length*(t*cap) ≤ A*S := H.1
  have hh : h ≤ 2*budgetBits n := split.trans_le (min_le_right ..)
  have prep := setup_work n ws os p 1 w hp tape hh primeBound
  have enum := all_enumerations n ws p w tape hh
  have sieve := ((IntegerHeadline.prime_setup n h w hh).2 _ (Or.inl rfl)).2
  have sieve' : (PrimeHashCost.sieveWithCost (h.choose d).size).2 ≤ sieveCoeff h*S := by
    change _ ≤ (40*(h+1)+10)*(2^810*(h+1)^2*S)+5 at sieve
    dsimp only [sieveCoeff]; nlinarith only [sieve,one]
  have set : setup ws os p w tape ≤ (sieveCoeff h + prepCoeff h o ws.sum.size 1 w t + enumCoeff h w t)*S := by
    change _ ≤ prepCoeff h o ws.sum.size 1 w t*S at prep
    change _ ≤ enumCoeff h w t*S at enum
    rw [Nat.add_mul,Nat.add_mul]
    dsimp only [setup,h,o,d,t] at prep enum sieve' ⊢
    omega
  let raw := gathered ws os p d w tape cap ts
  have gc : raw.2 ≤ readFactor h o ws.sum.size*(A*S) :=
    (gathered_work ..).trans (Nat.mul_le_mul_left _ aa)
  have sc : (scan raw.1).2 ≤ ts.length*(t*cap) := by
    dsimp only [raw]; rw [gathered_value]
    simpa only [ts,lifts,List.length_map,List.length_range] using (measured_lifts F ws os t cap lim q r).2
  have cs := Nat.mul_le_mul_right (2*(h+o)+5) (sc.trans aa)
  have va := Nat.mul_le_mul_left 4 aa
  have ct : t+h+o+10 ≤ (t+h+o+10)*S := by simpa using Nat.mul_le_mul_left (t+h+o+10) one
  change setup ws os p w tape + raw.2 + (scan raw.1).2*(2*(h+o)+5) +
      (4*(visits ts t cap).length+t+h+o+10) ≤ _
  rw [visits_length]
  change _ ≤ (sieveCoeff h+prepCoeff h o ws.sum.size 1 w t+enumCoeff h w t+
    (readFactor h o ws.sum.size+(2*(h+o)+5)+4)*A+t+h+o+10)*S
  nlinarith only [set,gc,cs,va,ct]

end PESS.IntegerMeasuredBudget
