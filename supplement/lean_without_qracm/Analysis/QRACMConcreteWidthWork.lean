import Analysis.QRACMConcretePayload

/-! Uniform bit bounds for either physical reader, independent of the
seed, the target, and which checked address is queried. -/
namespace PESS.QRACMConcreteWidthWork

open QRACMConcreteTable QRACMConcretePayload ResidueFamily PivotAccess CorrectionAccess

set_option maxHeartbeats 1500000

theorem size_mul_le (x y : ℕ) : (x*y).size≤x.size+y.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  calc
    x*y ≤ 2^x.size*y := Nat.mul_le_mul_right _ (Nat.lt_size_self x).le
    _ < 2^x.size*2^y.size := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self y) (by positivity)

theorem size_add_le (x y : ℕ) : (x+y).size≤x.size+y.size+1 := by
  apply Nat.size_le.mpr
  have xbound := (Nat.lt_size_self x).trans_le (Nat.pow_le_pow_right (by decide : 0<2)
    (show x.size≤x.size+y.size by omega))
  have ybound := (Nat.lt_size_self y).trans_le (Nat.pow_le_pow_right (by decide : 0<2)
    (show y.size≤x.size+y.size by omega))
  rw [pow_succ]
  omega

theorem log2_le_size (x : ℕ) : x.log2≤x.size := by
  by_cases zero : x=0
  · simp [zero]
  · exact (Nat.log2_lt zero |>.mpr (Nat.lt_size_self x)).le

variable {ws os : List ℕ} (C : Parameters ws os)

/-- The public cap also bounds the individual primes. -/
theorem seed_sizes (z : C.Settings) :
    z.1.1.val.size≤C.cap.size ∧ z.2.val.size≤C.cap.size ∧ (z.1.1.val*z.2.val).size≤C.cap.size := by
  have h := C.upper _ z.1.1.property _ z.2.property
  have p := (C.primeP _ z.1.1.property).pos
  have r := (C.primeR _ z.2.property).pos
  exact ⟨Nat.size_le_size ((Nat.le_mul_of_pos_right _ r).trans h),
    Nat.size_le_size ((Nat.le_mul_of_pos_left _ p).trans h),Nat.size_le_size h⟩

private theorem labels_size : C.labels.size≤12+C.w.size := size_mul_le ..

private theorem correction_size : C.corrections.size≤6+C.w.size+ws.length+os.length := by
  have a := size_mul_le (8*C.w) (2^C.d*2^os.length)
  have b := size_mul_le 8 C.w
  have c := size_mul_le (2^C.d) (2^os.length)
  have d := C.distance
  simp only [Nat.size_pow] at c
  change (8*C.w).size≤4+C.w.size at b
  unfold Parameters.corrections correctionCap
  omega

theorem address_size : C.addressSize.size≤18+2*C.w.size+ws.length+os.length+C.T.size := by
  have a := size_mul_le (C.labels*C.corrections) C.T
  have b := size_mul_le C.labels C.corrections
  have c := labels_size C
  have d := correction_size C
  change (C.labels*C.corrections*C.T).size≤_
  omega

private theorem pivot_size : (pivotCap ws.length C.d C.w).size≤5+C.w.size+ws.length := by
  have a := Nat.size_le_size (Nat.div_le_self (8*C.w*2^ws.length) (ws.length.choose C.d))
  have b := size_mul_le (8*C.w) (2^ws.length)
  have c := size_mul_le 8 C.w
  simp only [Nat.size_pow] at b
  change (8*C.w).size≤4+C.w.size at c
  unfold pivotCap
  omega

theorem bankLog (z : C.Settings) (kind : Mode) :
    (searchBank C z kind).entries.keys.length.log2≤17+2*C.w.size+ws.length := by
  have a := log2_le_size (searchBank C z kind).entries.keys.length
  have b := Nat.size_le_size (bank_cells C z kind)
  have c := size_mul_le C.labels (pivotCap ws.length C.d C.w)
  have d := labels_size C
  have e := pivot_size C
  omega

private theorem key_size (z : C.Settings) (kind : Mode) :
    (keyLimit C z kind).size≤(ws.sum+os.sum).size+C.cap.size+C.T.size+2 := by
  cases kind with
  | exact =>
    have a := size_add_le ws.sum 1
    have b := Nat.size_le_size (Nat.le_add_right ws.sum os.sum)
    change (ws.sum+1).size≤_
    simp only [Nat.size_one] at a
    omega
  | residue =>
    have a := size_mul_le z.2.val C.T
    have b := (seed_sizes C z).2.1
    change (z.2.val*C.T).size≤_
    omega

private theorem budget_size (z : C.Settings) (kind : Mode) :
    (wordBudget C z kind).size≤70+5*C.w.size+3*ws.length+2*os.length+2*C.T.size+
      4*C.cap.size+2*(ws.sum+os.sum).size := by
  let a := C.addressSize
  let b := C.cap
  let c := 2*(ws.sum+os.sum)
  let d := z.2.val
  let e := z.1.1.val*z.2.val
  let f := C.labels*keyLimit C z kind
  let g := C.labels*pivotCap ws.length C.d C.w
  let h := Population ws os
  have sa := address_size C
  have sc := size_mul_le 2 (ws.sum+os.sum)
  have ⟨_,sd,se⟩ := seed_sizes C z
  have sf := size_mul_le C.labels (keyLimit C z kind)
  have ss := key_size C z kind
  have si := labels_size C
  have sg := size_mul_le C.labels (pivotCap ws.length C.d C.w)
  have sj := pivot_size C
  have sh : h.size=ws.length+os.length+1 := Nat.size_pow
  have H := size_add_le (a+b+c+d+e+f+g+1) h
  have G := size_add_le (a+b+c+d+e+f+g) 1
  have F := size_add_le (a+b+c+d+e+f) g
  have E := size_add_le (a+b+c+d+e) f
  have D := size_add_le (a+b+c+d) e
  have B := size_add_le (a+b+c) d
  have A := size_add_le (a+b) c
  have L := size_add_le a b
  change (a+b+c+d+e+f+g+1+h).size≤_
  change a.size≤_ at sa
  change c.size≤2+(ws.sum+os.sum).size at sc
  change d.size≤C.cap.size at sd
  change e.size≤C.cap.size at se
  change f.size≤_ at sf
  change g.size≤_ at sg
  change _≤a.size+C.cap.size+1 at L
  simp only [Nat.size_one] at G
  omega

theorem word_width (z : C.Settings) (kind : Mode) :
    wordWidth C z kind≤80+5*C.w.size+6*ws.length+3*os.length+2*C.T.size+
      5*C.cap.size+2*(ws.sum+os.sum).size := by
  let p := z.1.1.val
  have a := budget_size C z kind
  have b := log2_le_size (2*modulus ws p)
  have c := size_mul_le 2 (modulus ws p)
  have d := size_mul_le (ws.length+1) p
  have e := (seed_sizes C z).1
  have f : (ws.length+1).size≤ws.length+1 := Nat.size_le.mpr (Nat.lt_two_pow_self ..)
  change (2*modulus ws p).size≤2+(modulus ws p).size at c
  change (modulus ws p).size≤_ at d
  change p.size≤C.cap.size at e
  unfold wordWidth
  change _ + 2*ws.length+os.length+(2*modulus ws p).log2+5≤_
  omega

end PESS.QRACMConcreteWidthWork
