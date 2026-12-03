import Historical.WindowFactorsSource

/-! A signed, fixed-width selector for a pair of complex fixed-point factors.
The input words are frequency, both integer pairs, the preparation-half bit,
and the flag bit. The comparison squares *signed* numerators at a width
proven sufficient before the signed less-than. The zero frequency gets its
own rational factor. Only the selected preparation half loads the amplitude. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
namespace PESS.PaperWindowSelector
open RawProgram RawWordLowering NumericSafeTrace
open PaperWindowCompare
open scoped BigOperators

def bit (x : Bool) : ℤ := if x then 1 else 0

def input (k : ℕ) (l r : Pair) (half flag : Bool) : Fin 7 → ℤ :=
  ![(k:ℤ),l.1,l.2,r.1,r.2,bit half,bit flag]

def pick (k : ℕ) (l r : Pair) := if k=0 then true else decide (score l≤score r)

def unscaled (bits k : ℕ) (dc : ℤ) (den : ℕ) (hden : 0<den) (l r : Pair) : RawNumeric.Pair :=
  if k=0 then ⟨dc,0,den,hden⟩ else
    let x := if pick k l r then l else r
    ⟨x.1,x.2,2^bits,by positivity⟩

def number (bits k : ℕ) (dc : ℤ) (den scale : ℕ) (hd : 0<den) (hs : 0<scale)
    (l r : Pair) (half : Bool) : RawNumeric.Pair :=
  let x := unscaled bits k dc den hd l r
  ⟨if half=pick k l r then x.re else 0, if half=pick k l r then x.im else 0,
    x.denominator*scale,Nat.mul_pos x.positive hs⟩

/-- The result registers are selector 18, rational amplitude 30/31/33, and
controlled label toggle 34. The multiplication at 28 squares the difference
of two bits, yielding zero precisely when the incoming half is active. -/
def code (bits : ℕ) (dc : ℤ) (den scale : ℕ) : RawProgram.Program 7 35 :=
  .step (.multiply 1 1) <| -- 7 leftReSq
  .step (.multiply 2 2) <| -- 8 leftImSq
  .step (.add 7 8) <| -- 9 leftSq
  .step (.multiply 3 3) <| -- 10 rightReSq
  .step (.multiply 4 4) <| -- 11 rightImSq
  .step (.add 10 11) <| -- 12 rightSq
  .step (.less 12 9) <| -- 13 larger
  .step (.const 0) <| -- 14 zero
  .step (.less 14 0) <| -- 15 nonzero
  .step (.multiply 13 15) <| -- 16 takeRight
  .step (.const 1) <| -- 17 one
  .step (.subtract 17 16) <| -- 18 takeLeft
  .step (.select 18 1 3) <| -- 19 pickRe
  .step (.select 18 2 4) <| -- 20 pickIm
  .step (.const dc) <| -- 21 dcRe
  .step (.const den) <| -- 22 dcDen
  .step (.const ((2:ℤ)^bits)) <| -- 23 normalDen
  .step (.select 15 19 21) <| -- 24 factorRe
  .step (.select 15 20 14) <| -- 25 factorIm
  .step (.select 15 23 22) <| -- 26 factorDen
  .step (.subtract 5 18) <| -- 27 selectorDiff
  .step (.multiply 27 27) <| -- 28 mismatch
  .step (.subtract 17 28) <| -- 29 active
  .step (.multiply 24 29) <| -- 30 ampRe
  .step (.multiply 25 29) <| -- 31 ampIm
  .step (.const scale) <| -- 32 scaleWord
  .step (.multiply 26 32) <| -- 33 ampDen
  .step (.multiply 18 6) <| -- 34 toggle
  .done 35


theorem eval (bits k : ℕ) (dc : ℤ) (den scale : ℕ) (hd : 0<den) (hs : 0<scale)
    (l r : Pair) (half flag : Bool) :
    let v := (code bits dc den scale).eval (input k l r half flag)
    let z := number bits k dc den scale hd hs l r half
    v 18=bit (pick k l r) ∧ v 30=z.re ∧ v 31=z.im ∧ v 33=z.denominator ∧
      v 34=bit (flag && pick k l r) := by
  intro v z
  simp [v,code,input,Program.eval,Op.eval,extend]
  dsimp only [z]

  by_cases kz : k=0
  · subst k
    cases half <;> cases flag <;> simp [unscaled,number,pick,bit]
  · have kp := Nat.pos_of_ne_zero kz
    by_cases h : l.1*l.1+l.2*l.2 ≤ r.1*r.1+r.2*r.2
    · have hh := not_lt.mpr h
      cases half <;> cases flag <;> simp [unscaled,number,pick,score,pow_two,bit,kz,kp,h,hh]
    · have hh := lt_of_not_ge h
      cases half <;> cases flag <;> simp [unscaled,number,pick,score,pow_two,bit,kz,kp,h,hh]

def wordWidth (b : ℕ) := 2*b+5
instance (b : ℕ) : NeZero (wordWidth b) := ⟨by unfold wordWidth;omega⟩

def FitsPair (b : ℕ) (x : Pair) := x.1.natAbs≤2^b ∧ x.2.natAbs≤2^b

theorem score_fits (b : ℕ) (x : Pair) (hx : FitsPair b x) : SignedWord.Fits (wordWidth b) (score x) := by
  apply fits_of_natAbs_le_pow (b:=2*b+1) (by unfold wordWidth; omega)
  have re := Nat.mul_le_mul hx.1 hx.1
  have im := Nat.mul_le_mul hx.2 hx.2
  have h := Int.natAbs_add_le (x.1*x.1) (x.2*x.2)
  simp only [score,pow_two,Int.natAbs_mul] at h ⊢
  rw [show 2*b+1=b+b+1 by omega,pow_succ,pow_add]
  omega

theorem safe (b bits k : ℕ) (dc : ℤ) (den scale : ℕ) (l r : Pair) (half flag : Bool)
    (hk : k≤2^b) (hl : FitsPair b l) (hr : FitsPair b r) :
    SafeTrace (wordWidth b) (code bits dc den scale) (input k l r half flag) := by
  have L := score_fits b l hl
  have R := score_fits b r hr
  have K : SignedWord.Fits (wordWidth b) (k:ℤ) :=
    fits_of_natAbs_le_pow (b:=b) (by unfold wordWidth;omega) (by simpa using hk)
  have Z : SignedWord.Fits (wordWidth b) 0 :=
    fits_of_natAbs_le_pow (b:=0) (by unfold wordWidth; omega) (by decide)
  simp [code,SafeTrace,OpSafe,Op.eval,extend,input] 
  simpa only [score,pow_two] using And.intro (And.intro R L) (And.intro Z K)

end PESS.PaperWindowSelector
