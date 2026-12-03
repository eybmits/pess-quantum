import Historical.IntegerRunResourcesTrial
import Historical.IntegerRunResourcesEnumerate
import Historical.IntegerDenseRun

/-! Explicit numerical envelope on measured dictionary operations in one
dense trial, uniform over both primes, the label tape and the two query tapes.
The short-relation search, generation of uniform tickets and terminal sort
are separate procedures. -/
namespace PESS.IntegerRunResources
open PivotAccess CorrectionRank CorrectionAccess DictionaryWords CountingEncoding CountingDigits
open ResidueFamily IntegerHeadlineBudget
open scoped BigOperators
set_option exponentiation.threshold 1024

def prepCoeff (h o bits r w t : ℕ) :=
  let l := 2*h+o
  let M := 8*w*2^810*(h+1)^2
  let F := 4*h+2*bits+r.size+5*(3+w.size+h+1)+18
  (28*h+8+h)+(28*l*(h+1)+8*(h+1)+l)+t*M*(7*h+3)+t*(F*M+h+bits+3)

def samplesCoeff (n m D : ℕ) :=
  4*80*32000*(ConcreteDense.width m D)^2*ConcreteDense.bucketCap m D*(m+1)*(64*(2*n+1)^2)

def sieveCoeff (h : ℕ) := (40*(h+1)+10)*(2^810*(h+1)^2)+5

def pivotCoeff (h w : ℕ) := 16*w*(2^810*(h+1)^2)

def enumCoeff (h w t : ℕ) := t*((15*h+10)*pivotCoeff h w+2)

theorem all_enumerations (n : ℕ) (ws : List ℕ) (p w : ℕ) [NeZero (modulus [] p)]
    {t : ℕ} (tape : Fin t → Fin p) (within : ws.length ≤ 2*budgetBits n) :
    let cap := pivotCap ws.length (radius ws.length) w
    let prog := boxSteps (digits [] ws p)
    (∑ i, (enumerateCost (pivotBins ws p (tape i)) prog cap).2) ≤
      enumCoeff ws.length w t * 2^budgetBits n := by
  let h := ws.length
  let S := 2^budgetBits n
  let cap := pivotCap h (radius h) w
  have hc₀ := (IntegerHeadline.prime_setup n h w within).1
  have hc : cap ≤ pivotCoeff h w*S := by
    dsimp only [pivotCoeff]
    simpa only [Nat.mul_assoc] using hc₀
  have hs : 1≤S := Nat.one_le_pow _ _ (by decide)
  have bw := digit_lengths [] ws p
  simp only [List.length_nil,Nat.mul_zero,zero_add] at bw
  let L := ((15*h+10)*pivotCoeff h w+2)*S
  have one (i : Fin t) :
      (enumerateCost (pivotBins ws p (tape i)) (boxSteps (digits [] ws p)) cap).2 ≤ L := by
    apply (enumerate_work (pivotBins ws p (tape i)) cap).trans
    change (12*bitLength (digits [] ws p)+3*(digits [] ws p).length+10)*cap+2 ≤ L
    rw [bw.1,bw.2]
    dsimp only [L]
    have he := Nat.mul_le_mul_left (15*h+10) hc
    change (12*h+3*h+10)*cap+2 ≤ _
    nlinarith only [hs,he]
  calc
    _ ≤ ∑ _ : Fin t, L := Finset.sum_le_sum fun i _ => one i
    _ = _ := by simp [L,enumCoeff,h,S,Nat.mul_assoc]

/-- Counted portions of constructing both sieves, both DP tables, all compiled
pivot rows, and all reads on both full decode tapes of this arm. -/
def dictionaryOps {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings)
    (v : Fin C.cap) {K : ℕ} (a b : Fin K → Fin C.addressSize) : ℕ :=
  let _ := C.modulusNe z.1
  let _ := C.emptyNe z.1
  let R := ws.length.choose C.d
  let B := ConcreteDictionary.otherScale ws.length C.d
  let p := z.1.1.val
  let r := z.2.val
  let cap := pivotCap ws.length C.d C.w
  let prog := boxSteps (digits [] ws p)
  let prep := (rows (digits [] ws p)).2 + (rows (digits ws os p)).2 +
    (∑ i, (prepareRow ws r (masksAt ws p cap (z.1.2 i))).2)
  let enums := ∑ i, (enumerateCost (pivotBins ws p (z.1.2 i)) prog cap).2
  (PrimeHashCost.sieveWithCost R.size).2+(PrimeHashCost.sieveWithCost B.size).2+
    prep+enums+tapeCost C z v a b

theorem dictionary_ops_bound (n : ℕ) {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings)
    (v : Fin C.cap) (a b : Fin (IntegerDenseRun.draws n (ws++os)) → Fin C.addressSize)
    (within : ws.length ≤ 2*budgetBits n) (rad : C.d=radius ws.length) :
    let h := ws.length
    let o := os.length
    let m := (ws++os).length
    let D := (ws++os).sum.size
    let r := z.2.val
    dictionaryOps C z v a b ≤
      (2*sieveCoeff h + prepCoeff h o ws.sum.size r C.w C.labels + enumCoeff h C.w C.labels +
        2*(samplesCoeff n m D+1)*queryFactor h o ws.sum.size r C.T)*2^budgetBits n := by
  let _ := C.modulusNe z.1
  let _ := C.emptyNe z.1
  let h := ws.length
  let S := 2^budgetBits n
  let p := z.1.1.val
  let r := z.2.val
  let Q := queryFactor h os.length ws.sum.size r C.T
  let K := samplesCoeff n (ws++os).length (ws++os).sum.size
  have hs : 1≤S := Nat.one_le_pow _ _ (by decide)
  have mid := IntegerHeadline.prime_setup n h C.w within
  have primep : p ≤ 2*h.choose (radius h) := by simpa [p,h,← rad] using C.short _ z.1.1.property
  have setup := setup_work n ws os p r C.w (C.primeP _ z.1.1.property).pos z.1.2 within primep
  have enums := all_enumerations n ws p C.w z.1.2 within
  have sieves (U : ℕ) (ok : U=h.choose (radius h) ∨ U=ConcreteDictionary.otherScale h (radius h)) :
      (PrimeHashCost.sieveWithCost U.size).2 ≤ sieveCoeff h*S := by
    have t := (mid.2 _ ok).2
    dsimp only [sieveCoeff]
    change _ ≤ (40*(h+1)+10)*(2^810*(h+1)^2*S)+5 at t
    nlinarith only [t,hs]
  have p₁ := sieves _ (Or.inl rfl)
  have p₂ := sieves _ (Or.inr rfl)
  have kcap := IntegerHeadlineDense.draw_cap n (ws++os).length (ws++os).sum.size
  change IntegerDenseRun.draws n (ws++os) ≤ K*S+1 at kcap
  have kt : IntegerDenseRun.draws n (ws++os) ≤ (K+1)*S := by nlinarith only [kcap,hs]
  have qraw := tape_work C z v a b
  have qs : tapeCost C z v a b ≤ 2*(K+1)*Q*S := qraw.trans
    ((Nat.mul_le_mul_right (2*Q) kt).trans_eq (by ring))
  dsimp only [dictionaryOps]
  rw [rad]
  change _ ≤ (2*sieveCoeff h+prepCoeff h os.length ws.sum.size r C.w C.labels+
    enumCoeff h C.w C.labels+2*(K+1)*Q)*S
  change _ ≤ prepCoeff h os.length ws.sum.size r C.w C.labels*S at setup
  change _ ≤ enumCoeff h C.w C.labels*S at enums
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 (sieveCoeff h)]
  dsimp only [p,r,h] at p₁ p₂ setup enums ⊢
  omega


/-- The lookup cutoff, multiplicity and second-prime address width occurring
in the certificate are bounded by visible polynomial input parameters. -/
theorem concrete_parameters (ws os : List ℕ) (d : ℕ) (hd : d≤ws.length)
    (passed : PESSProof.Dictionary.balancedTest ws d=none)
    (z : (ConcreteDictionary.make ws os d hd passed).Settings) :
    let C := ConcreteDictionary.make ws os d hd passed
    let h := ws.length
    let D := ws.sum.size
    C.w ≤ ConcreteDense.width h D ∧ C.T ≤ ConcreteDense.bucketCap h D ∧
      z.2.val.size ≤ h+2 := by
  let h := ws.length
  let B := ConcreteDictionary.otherScale h d
  let R := h.choose d
  let w := ConcretePrimes.multiplicity R ws.sum.size
  have hw : w ≤ ConcreteDense.width h ws.sum.size := ConcretePrimes.cap_in_input_bits ..
  have hv : B ≤ 2^h := Nat.div_le_self ..
  have hb : B.size ≤ h+1 := by simpa only [Nat.size_pow] using Nat.size_le_size hv
  have hz : z.2.val ≤ 2^B.size := ((ConcretePrimes.mem B _).1 z.2.property).1
  have hdz : z.2.val.size ≤ h+2 := by
    apply (Nat.size_le_size hz).trans
    rw [Nat.size_pow]
    omega
  refine ⟨hw,?_,hdz⟩
  change ConcreteDictionary.secondCap h d w ws.sum.size ≤ ConcreteDense.bucketCap h ws.sum.size
  unfold ConcreteDictionary.secondCap ConcreteDense.bucketCap
  change 1+1000*(16*w)*(3*B.size)*ws.sum.size ≤ _
  gcongr

end PESS.IntegerRunResources
