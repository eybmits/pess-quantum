import Analysis.QRACMConcreteDraw
import Historical.IntegerRunResourcesEnumerate
import Historical.IntegerRunResourcesTrial
import Analysis.QRACMConcreteRadius
import Historical.IntegerPrimeRanks

/-! Classical preparation of the concrete QRACM dictionary. The counters
come from preparing both suffix automata, enumerating every retained pivot
class, and building the primary and secondary row indices. -/
namespace PESS.QRACMConcreteTableWork

open QRACMConcreteDraw QRACMConcreteTable
open ConcreteDictionary CorrectionAccess CorrectionRank PivotAccess
open PESSProof.Dictionary ResidueFamily CountingEncoding CountingDigits CountingAutomaton IntegerRunResources
open scoped BigOperators

noncomputable section

/-- The measured decoder formed from the charged prepared rows produces the
same outputs, including the canonical product-label check. -/
def readPrepared {ws os : List ℕ} (C : Parameters ws os)
    (capEq : C.cap=4*BlockSize ws) (z : C.Settings × Fin (4*BlockSize ws))
    (a : Address C) : Option (Input ws os) := do
  let ab ← IntegerRunResources.decode C z.1 (Fin.cast capEq.symm z.2) a
  if label C capEq z.1 (natKey ws os ab)=z.2 then encode ws os ab else none

theorem readPrepared_eq {ws os : List ℕ} (C : Parameters ws os)
    (capEq : C.cap=4*BlockSize ws) (z : C.Settings × Fin (4*BlockSize ws))
    (a : Address C) : readPrepared C capEq z a = readResidue C capEq z a := by
  simp only [readPrepared,readResidue,IntegerRunResources.decode_eq]

def preparation {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings) : ℕ :=
  letI := C.modulusNe z.1
  letI := C.emptyNe z.1
  let p := z.1.1.val
  let r := z.2.val
  let cap := pivotCap ws.length C.d C.w
  (rows (digits [] ws p)).2 + (rows (digits ws os p)).2 +
    (∑ i, (enumerateCost (pivotBins ws p (z.1.2 i)) (boxSteps (digits [] ws p)) cap).2) +
    (∑ i, (prepareRow ws r (masksAt ws p cap (z.1.2 i))).2)

def indexedWords {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings) : ℕ :=
  letI := C.emptyNe z.1
  ∑ i, storedWords ws.length
    (prepareRow ws z.2.val (masksAt ws z.1.1.val
      (pivotCap ws.length C.d C.w) (z.1.2 i))).1


private theorem enumerate_work_all (ws : List ℕ) (p cap : ℕ) [NeZero (modulus [] p)]
    {t : ℕ} (tape : Fin t → Fin p) :
    (∑ i, (enumerateCost (pivotBins ws p (tape i)) (boxSteps (digits [] ws p)) cap).2) ≤
      t*((15*ws.length+10)*cap+2) := by
  have length := digit_lengths [] ws p
  simp only [List.length_nil,Nat.mul_zero,zero_add] at length
  calc
    _ ≤ ∑ _i : Fin t, ((15*ws.length+10)*cap+2) := by
      apply Finset.sum_le_sum
      intro i _
      apply (enumerate_work (pivotBins ws p (tape i)) cap).trans
      change (12*bitLength (digits [] ws p)+3*(digits [] ws p).length+10)*cap+2≤_
      rw [length.1,length.2]
      ring_nf
      exact le_rfl
    _ = _ := by simp

private theorem scale_pos {h d : ℕ} (range : d≤h) : 0<otherScale h d :=
  Nat.div_pos (Nat.choose_le_two_pow h d) (Nat.choose_pos range)

private theorem size_two_pow {x h : ℕ} (hx : x≤2^h) : x.size≤h+1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have pos : (0:ℕ)<2^h := by positivity
  omega

private theorem primes_work (h R : ℕ) (hR : 0<R) (upper : R≤2^h) :
    (IntegerPrimeRanks.prepare R).2 ≤ (40*(h+1)+19)*R := by
  have head : 20*R.size*2^R.size≤20*(h+1)*(2*R) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (size_two_pow upper)) (ConcretePrimes.ceiling hR)
  have tail : 6*(2^R.size+1)≤6*(2*R+1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (ConcretePrimes.ceiling hR) 1)
  have one : 1≤R := hR
  have s := IntegerPrimeRanks.setup_bound R
  nlinarith only [s,head,tail,one]

variable (ws os : List ℕ) (d : ℕ) (hd : d≤ws.length) (ok : balancedTest ws d=none)

abbrev params := concrete ws os d hd ok

/-- Both prime arrays can be made by the counted sieves. -/
theorem prime_arrays_work (range : d≤ws.length) :
    let h := ws.length
    let R := h.choose d
    let U := otherScale h d
    (IntegerPrimeRanks.prepare R).2+(IntegerPrimeRanks.prepare U).2 ≤
      (40*(h+1)+19)*(R+U) := by
  dsimp only
  rw [Nat.mul_add]
  exact Nat.add_le_add (primes_work _ _ (Nat.choose_pos range) (Nat.choose_le_two_pow ..))
    (primes_work _ _ (scale_pos range) (Nat.div_le_self _ _))

/-- Uniform aggregate setup work, for every tape and every prime drawn from
the two concrete pools. Its coefficients are polynomial in list lengths,
key widths and fixed row parameters. -/
theorem preparation_work (z : (params ws os d hd ok).Settings) :
    let C := params ws os d hd ok
    let h := ws.length
    let l := 2*h+os.length
    let s := ws.sum.size
    let R := h.choose d
    let U := otherScale h d
    let f := 4*h+2*s+(h+2)+5*(3+C.w.size+h+1)+18
    preparation C z ≤ (28*h+8+h+28*l*(h+1)+8*(h+1)+l)*R +
      (C.labels*(15*h+10+f)*(16*C.w))*U+C.labels*(h+s+5) := by
  let C := params ws os d hd ok
  let h := ws.length
  let l := 2*h+os.length
  let s := ws.sum.size
  let R := h.choose d
  let U := otherScale h d
  let f := 4*h+2*s+(h+2)+5*(3+C.w.size+h+1)+18
  let p := z.1.1.val
  let r := z.2.val
  let cap := pivotCap h d C.w
  let _ := C.modulusNe z.1
  let _ := C.emptyNe z.1
  have hp : 0<p := (C.primeP _ z.1.1.property).pos
  have hpmax : p≤2*R := C.short _ z.1.1.property
  have hrmax : r≤2*U :=
    ((ConcretePrimes.mem U r).1 z.2.property).1.trans (ConcretePrimes.ceiling (scale_pos hd))
  have hrsize : r.size≤h+2 := by
    have hu : U≤2^h := Nat.div_le_self _ _
    have bound := Nat.mul_le_mul_left 2 hu
    apply (size_two_pow (h:=h+1) (hrmax.trans (by rw [pow_succ]; simpa [Nat.mul_comm] using bound))).trans
    omega
  have hc : cap≤16*C.w*U := pivot_bound hd _
  have small : 8*C.w*2^h ≤ 2^(3+C.w.size+h) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (Nat.lt_size_self C.w).le)
  have hlog : cap.log2≤3+C.w.size+h := by
    calc
      _ ≤ ((2:ℕ)^(3+C.w.size+h)).log2 := by
        simpa only [Nat.log2_eq_log_two,cap,pivotCap,R] using Nat.log_mono_right (b:=2)
          ((Nat.div_le_self (8*C.w*2^h) R).trans small)
      _ = _ := Nat.log2_two_pow
  have fac : rowFactor h s r cap≤f := by
    unfold rowFactor f
    omega
  have Ra : 1≤R := Nat.choose_pos hd
  have a0 := Nat.mul_le_mul_left (14*h) hpmax
  have a1 := Nat.mul_le_mul_left 4 hpmax
  have a2 := Nat.mul_le_mul_left (14*l*(h+1)) hpmax
  have a3 := Nat.mul_le_mul_left (4*(h+1)) hpmax
  have a4 := Nat.mul_le_mul_left (C.labels*(15*h+10)) hc
  have a5 := Nat.mul_le_mul_left C.labels (Nat.mul_le_mul fac hc)
  have a6 : h≤h*R := by simpa using Nat.mul_le_mul_left h Ra
  have a7 : l≤l*R := by simpa using Nat.mul_le_mul_left l Ra
  have automatonLeft := (compiled_resources [] ws p).1
  have automatonRight := (compiled_resources ws os p).1
  simp only [List.length_nil, Nat.mul_zero, zero_add, modulus, one_mul] at automatonLeft
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add automatonLeft automatonRight)
    (enumerate_work_all ws p cap z.1.2)) (rows_work ws p r d C.w hp z.1.2)).trans
  change (14*h*p+4*p+h)+(14*l*((h+1)*p)+4*((h+1)*p)+l)+C.labels*((15*h+10)*cap+2)+
      C.labels*(rowFactor h s r cap*cap+h+s+3) ≤
    (28*h+8+h+28*l*(h+1)+8*(h+1)+l)*R +
      (C.labels*(15*h+10+f)*(16*C.w))*U+C.labels*(h+s+5)
  nlinarith only [a0,a1,a2,a3,a4,a5,a6,a7]


/-- Measured size of the stored row payloads and primary and secondary trie
nodes. The correction suffix table is charged by its own constructor. -/
theorem indexed_words (z : (params ws os d hd ok).Settings) :
    let C := params ws os d hd ok
    let h := ws.length
    let r := z.2.val
    indexedWords C z ≤ C.labels*((ws.sum.size+r.size+h+5)*(16*C.w*otherScale h d)+(2*h+8)) := by
  let C := params ws os d hd ok
  let p := z.1.1.val
  let _ := C.emptyNe z.1
  have hp : 0<p := (C.primeP _ z.1.1.property).pos
  apply (rows_stored ws p z.2.val d C.w hp z.1.2).trans
  gcongr
  exact pivot_bound hd _


def primeFactor (h : ℕ) := 40*(h+1)+19

def radiusFactor (h o : ℕ) :=
  let l := 2*h+o
  28*h+8+h+28*l*(h+1)+8*(h+1)+l

def rowPrepFactor (h s w : ℕ) :=
  let f := 4*h+2*s+(h+2)+5*(3+w.size+h+1)+18
  (4000*w)*(15*h+10+f)*(16*w)

def tableCoeff (h o s w : ℕ) : ℕ :=
  (primeFactor h+radiusFactor h o)*2^30 +
    (primeFactor h+rowPrepFactor h s w)*2^9*(h+1) +
    (4000*w)*(h+s+5)

/-- The counted setup in a single far draw fits its exponent uniformly
over the sampled tape, including both prime arrays and mask materialization. -/
theorem table_exponent (ws os : List ℕ) (n : ℕ) (width : ws.length≤QRACMFarBudget.block n)
    (ok : balancedTest ws (ws.length/10)=none)
    (z : (params ws os (ws.length/10) (Nat.div_le_self _ _) ok).Settings) :
    let h := ws.length
    let d := h/10
    let C := params ws os d (Nat.div_le_self _ _) ok
    let R := h.choose d
    let U := otherScale h d
    ((IntegerPrimeRanks.prepare R).2+(IntegerPrimeRanks.prepare U).2+preparation C z:ℕ) ≤
      (tableCoeff h os.length ws.sum.size C.w:ℝ)*2^(11*(n:ℝ)/50) := by
  let h := ws.length
  let d := h/10
  let C := params ws os d (Nat.div_le_self _ _) ok
  let R := h.choose d
  let U := otherScale h d
  let E := (2:ℝ)^(11*(n:ℝ)/50)
  have size := prime_arrays_work ws d (Nat.div_le_self _ _)
  have setup := preparation_work ws os d (Nat.div_le_self _ _) ok z
  have bound : (IntegerPrimeRanks.prepare R).2+(IntegerPrimeRanks.prepare U).2+preparation C z ≤
      (primeFactor h+radiusFactor h os.length)*R +
      (primeFactor h+rowPrepFactor h ws.sum.size C.w)*U +
      (4000*C.w)*(h+ws.sum.size+5) := by
    change (IntegerPrimeRanks.prepare R).2+(IntegerPrimeRanks.prepare U).2≤
      primeFactor h*(R+U) at size
    change preparation C z≤radiusFactor h os.length*R+rowPrepFactor h ws.sum.size C.w*U+
      (4000*C.w)*(h+ws.sum.size+5) at setup
    nlinarith only [size,setup]
  have hw : (h:ℝ)≤QRACMFarBudget.block n := by exact_mod_cast width
  have base : (2:ℝ)^(11*(h:ℝ)/20)≤E :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
      (QRACMFarBudget.exponent_bounds 1 1 n).1
  obtain ⟨left,right⟩ := QRACMConcreteRadius.scales h
  have hl : (R:ℝ)≤(2:ℝ)^30*E :=
    left.trans (mul_le_mul_of_nonneg_left base (by positivity))
  have hr : (U:ℝ)≤(2:ℝ)^9*(h+1)*E :=
    right.trans (mul_le_mul_of_nonneg_left base (by positivity))
  have one : 1≤E := Real.one_le_rpow (by norm_num) (by positivity)
  have cast : (((IntegerPrimeRanks.prepare R).2+(IntegerPrimeRanks.prepare U).2+preparation C z:ℕ):ℝ) ≤
    ((primeFactor h:ℝ)+radiusFactor h os.length)*R +
      ((primeFactor h:ℝ)+rowPrepFactor h ws.sum.size C.w)*U +
      (4000*(C.w:ℝ))*(h+ws.sum.size+5) := by exact_mod_cast bound
  apply cast.trans
  calc
    _ ≤ ((primeFactor h:ℝ)+radiusFactor h os.length)*((2:ℝ)^30*E) +
        ((primeFactor h:ℝ)+rowPrepFactor h ws.sum.size C.w)*((2:ℝ)^9*(h+1)*E) +
        (4000*(C.w:ℝ))*(h+ws.sum.size+5)*E := by
      refine add_le_add (add_le_add ?_ ?_) (le_mul_of_one_le_right (by positivity) one)
      · exact mul_le_mul_of_nonneg_left hl (by positivity)
      · exact mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by
      change _=(tableCoeff h os.length ws.sum.size C.w:ℝ)*E
      unfold tableCoeff
      push_cast
      ring

end
end PESS.QRACMConcreteTableWork
