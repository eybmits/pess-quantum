import Historical.IntegerSortMemory

/-! A simultaneous classical layout for a complete dense attempt on any
visited prefix. Its bound is uniform in both primes and in every raw ticket
on the two query tapes. -/
namespace PESS.IntegerPhaseMemory
open IntegerRunResources IntegerHeadlineBudget IntegerDenseRun PivotAccess ResidueFamily
open CorrectionAccess CorrectionRank IntegerHeadlineThreshold IntegerHeadlineBatches
open ConcreteDense PaperBirthday
open scoped Polynomial
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

def wLimit {R : Type*} [CommSemiring R] (L : R) := 1000*(1+3*(L+1)*L)
def tLimit {R : Type*} [CommSemiring R] (L : R) := 1+1000*(16*wLimit L)*(3*(L+1))*L
def kLimit {R : Type*} [CommSemiring R] (n L : R) :=
  4*80*32000*(wLimit L)^2*tLimit L*(L+1)*(64*(2*n+1)^2)+1

def denseLayoutFactor {R : Type*} [CommSemiring R] (n : R) :=
  let L := maxLen n
  let w := wLimit L
  let t := 4000*w
  let k := kLimit n L
  let M := 8*w*2^810*(L+1)^2
  let sieve := (40*(L+1)+10)*(2^810*(L+1)^2)+5
  4*sieve+
    (4*(L+1)+L+4*(2*L+L+1)*(L+1)+(2*L+L))+
    (t*((L+(L+2)+L+5)*M+2*L+8)+2*t)+
    2*k*(L+L+2)+(5*(2*k+n+1)+3)*(2*k)+2*k+t+5

/-- Both result sets of the prime sieves and all their materialized work
arrays, both compiled suffix DPs, the retained dictionary, the complete
raw and decoded tapes, all split/merge scratch and the vector of labels.
Sharing the input mask payload across sort entries is sufficient. -/
noncomputable def denseLayout {n : ℕ} {weights : List ℕ} (arm : Arm n weights) :=
  let ws := arm.ws
  let os := arm.os
  let h := ws.length
  let d := radius h
  let C := ConcreteDictionary.make ws os d arm.distance arm.passed
  let e := arm.history
  let z : C.Settings := e.1.1
  let _ := C.modulusNe z.1
  let _ := C.emptyNe z.1
  let p := z.1.1.val
  let r := z.2.val
  let K := draws n (ws++os)
  let xs := decodedTapes (C.flatPlan.decode z e.1.2) e.2
  let raw := (decorate (ws++os) xs).1
  sieveWords (h.choose d).size+sieveWords (ConcreteDictionary.otherScale h d).size+
    (dpWords (digits [] ws p)+dpWords (digits ws os p))+
    retainedTable h (IntegerRunResources.build ws os p r d C.w z.1.2)+
    (xs.map (fun x => x.length+2)).sum+(sortNodes byKey raw+3*raw.length)+
    2*K+C.labels+5

theorem dense_layout_bound {n : ℕ} {weights : List ℕ} (arm : Arm n weights)
    (len : weights.length ≤ maxLen n) (bits : weights.sum.size ≤ maxLen n) :
    denseLayout arm ≤ denseLayoutFactor n * 2^budgetBits n := by
  let ws := arm.ws
  let os := arm.os
  let h := ws.length
  let o := os.length
  let S := 2^budgetBits n
  let L := maxLen n
  let d := radius h
  let C := ConcreteDictionary.make ws os d arm.distance arm.passed
  let e := arm.history
  let z : C.Settings := e.1.1
  let _ := C.modulusNe z.1
  let _ := C.emptyNe z.1
  let p := z.1.1.val
  let r := z.2.val
  let K := draws n (ws++os)
  let xs := decodedTapes (C.flatPlan.decode z e.1.2) e.2
  let raw := (decorate (ws++os) xs).1
  let W := wLimit L
  let t := 4000*W
  let k := kLimit n L
  let M := 8*W*2^810*(L+1)^2
  let sieve := (40*(L+1)+10)*(2^810*(L+1)^2)+5
  let dp := 4*(L+1)+L+4*(2*L+L+1)*(L+1)+(2*L+L)
  let tt := t*((L+(L+2)+L+5)*M+2*L+8)+2*t
  have hs : 1≤S := Nat.one_le_pow _ _ (by decide)
  have he := congrArg List.length arm.split
  simp only [List.length_append] at he
  have hh : h≤L := by dsimp only [h,ws,L]; omega
  have ho : o≤L := by dsimp only [o,os,L]; omega
  have D : ws.sum.size≤L := by
    apply Nat.le_trans _ bits
    apply Nat.size_le_size
    have ss := congrArg List.sum arm.split
    rw [List.sum_append] at ss
    dsimp only [ws]; omega
  obtain ⟨w₀,_,r₀⟩ := concrete_parameters ws os d arm.distance arm.passed z
  have wr : C.w≤W := w₀.trans (by unfold width W wLimit; gcongr)
  have lr : C.labels≤t := Nat.mul_le_mul_left _ wr
  have rr : r.size≤L+2 := r₀.trans (Nat.add_le_add_right hh 2)
  have mid := IntegerHeadline.prime_setup n h C.w arm.within
  have sieveBound (U : ℕ) (hu : U=h.choose d ∨ U=ConcreteDictionary.otherScale h d) :
      sieveWords U.size ≤ 2*sieve*S := by
    have st := (mid.2 _ hu).2
    change _ ≤ (40*(h+1)+10)*(2^810*(h+1)^2*S)+5 at st
    have larger : (40*(h+1)+10)*(2^810*(h+1)^2*S) ≤ (40*(L+1)+10)*(2^810*(L+1)^2*S) := by gcongr
    have hwork := sieve_work_space U.size
    dsimp only [sieve]
    nlinarith only [st,larger,hwork,hs]
  have sv₁ := sieveBound _ (Or.inl rfl)
  have sv₂ := sieveBound _ (Or.inr rfl)
  have pp : p ≤ 2*h.choose d := C.short _ z.1.1.property
  have dpBound : dpWords (digits [] ws p)+dpWords (digits ws os p) ≤ dp*S := by
    apply (dp_both n ws os p arm.within pp).trans
    apply Nat.mul_le_mul_right
    dsimp only [dp]
    change 4*(h+1)+h+4*(2*h+o+1)*(h+1)+(2*h+o) ≤ _
    gcongr
  have tabBound : retainedTable h (IntegerRunResources.build ws os p r d C.w z.1.2) ≤ tt*S := by
    apply (retainedTable_bound n ws os p r C.w (C.primeP _ z.1.1.property).pos z.1.2 arm.within).trans
    apply Nat.mul_le_mul_right
    dsimp only [tt,M]
    change C.labels*((ws.sum.size+r.size+h+5)*(8*C.w*2^810*(h+1)^2)+2*h+8)+2*C.labels ≤ _
    gcongr
  have mlen : (ws++os).length≤L := by simpa only [ws,os,arm.split] using len
  have mb : (ws++os).sum.size≤L := by simpa only [ws,os,arm.split] using bits
  have dc := IntegerHeadlineDense.draw_cap n (ws++os).length (ws++os).sum.size
  have coeff : samplesCoeff n (ws++os).length (ws++os).sum.size+1 ≤ k := by
    unfold samplesCoeff k kLimit bucketCap width tLimit wLimit
    gcongr
  change K ≤ samplesCoeff n (ws++os).length (ws++os).sum.size*S+1 at dc
  have kBound : K≤k*S := by
    have cm := Nat.mul_le_mul_right S coeff
    nlinarith only [cm,dc,hs]
  have lenX : xs.length≤2*K := retained_le_draws (C.flatPlan.decode z e.1.2) e.2
  have lenX' : xs.length≤2*k*S := lenX.trans ((Nat.mul_le_mul_left 2 kBound).trans_eq (by ring))
  have exp : budgetBits n≤n := by unfold budgetBits; omega
  have lenpow : xs.length ≤ 2^(2*k+n) := by
    rw [pow_add]
    exact lenX'.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by decide) exp))
  have logX := CoreResourceExecution.log2_le_of_le_power _ _ lenpow
  have maskBound : (xs.map (fun x=>x.length+2)).sum≤ 2*k*(L+L+2)*S := by
    apply (retained_mask_words C K e).trans
    have factor : ws.length+os.length+2≤L+L+2 := Nat.add_le_add_right (Nat.add_le_add hh ho) 2
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 kBound) factor).trans_eq (by ring)
  have fl : 5*(xs.length.log2+1)+3 ≤ 5*(2*k+n+1)+3 := by omega
  have sortBound : sortNodes byKey raw+3*raw.length ≤ (5*(2*k+n+1)+3)*(2*k)*S :=
    (terminal_sort_cells (ws++os) xs).trans ((Nat.mul_le_mul fl lenX').trans_eq (by ring))
  have tail : C.labels+5 ≤ (t+5)*S := (Nat.add_le_add_right lr 5).trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (t+5) hs)
  change sieveWords (h.choose d).size+sieveWords (ConcreteDictionary.otherScale h d).size+
    (dpWords (digits [] ws p)+dpWords (digits ws os p))+
    retainedTable h (IntegerRunResources.build ws os p r d C.w z.1.2)+
    (xs.map (fun x=>x.length+2)).sum+(sortNodes byKey raw+3*raw.length)+2*K+C.labels+5 ≤
    (4*sieve+dp+tt+2*k*(L+L+2)+(5*(2*k+n+1)+3)*(2*k)+2*k+t+5)*S
  nlinarith only [sv₁,sv₂,dpBound,tabBound,maskBound,sortBound,kBound,tail]

end PESS.IntegerPhaseMemory
