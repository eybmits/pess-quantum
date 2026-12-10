import Analysis.QRACMFarRun

/-! A uniform finite cutoff for all the actually constructed far lists.
The bound uses the list length and coefficient widths from the original
instance, including tags whose lists have insufficient surplus. -/
namespace PESS.QRACMFarCutoff

open QRACMConcreteTable QRACMConcretePolynomialDraw QRACMConcreteDraw QRACMFarList
open IntegerStructure IntegerKey IntegerPermutation

noncomputable section

def overheadBySize (m bits : ℕ) : ℕ :=
  let w := ConcreteDense.width m bits
  1024*(ConcreteDense.hashLoss m bits+2)+32000*w^2*ConcreteDense.bucketCap m bits+8000*w^2

private theorem overhead_mono {m bits m' bits' : ℕ} (hm : m≤m') (hb : bits≤bits') :
    overheadBySize m bits≤overheadBySize m' bits' := by
  simp only [overheadBySize,ConcreteDense.hashLoss,ConcreteDense.width,ConcreteDense.bucketCap]
  gcongr

theorem overhead_bound {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n) (t : Tag a) :
    overhead (firstBlock a t) (remaining a t) ≤ overheadBySize (n+1) (2*n) := by
  have chunks := List.take_append_drop (QRACMFarBudget.block n) (list a t)
  have length := congrArg List.length chunks
  have span := congrArg List.sum chunks
  rw [List.length_append] at length
  rw [List.sum_append] at span
  change overheadBySize (inputWidth (firstBlock a t) (remaining a t))
      (bitWidth (firstBlock a t) (remaining a t)) ≤ _
  dsimp only [inputWidth,bitWidth,firstBlock,remaining]
  rw [length,span]
  exact overhead_mono (list_width a t) (list_bits a t promise)

private theorem size_polynomial (n : ℕ) : overheadBySize (n+1) (2*n) ≤ 2^78*(n+1)^8 := by
  let x := n+1
  have hx : 1≤x := by dsimp [x]; omega
  have ax : n+2≤2*x := by dsimp [x]; omega
  have bx : 2*n≤2*x := by dsimp [x]; omega
  have square : 1≤x^2 := Nat.one_le_pow 2 x (by omega)
  have fourth : 1≤x^4 := Nat.one_le_pow 4 x (by omega)
  have eighth : 1≤x^8 := Nat.one_le_pow 8 x (by omega)
  have width : ConcreteDense.width (n+1) (2*n) ≤ 2^14*x^2 := by
    unfold ConcreteDense.width
    calc
      _ ≤ 1000*(1+3*(2*x)*(2*x)) := by gcongr
      _ ≤ _ := by norm_num; nlinarith only [square]
  have buckets : ConcreteDense.bucketCap (n+1) (2*n) ≤ 2^33*x^4 := by
    unfold ConcreteDense.bucketCap
    calc
      _ ≤ 1+1000*(16*(2^14*x^2))*(3*(2*x))*(2*x) := by gcongr
      _ ≤ _ := by norm_num; nlinarith only [fourth]
  have hash : ConcreteDense.hashLoss (n+1) (2*n) ≤ 2^9*x^4 := by
    unfold ConcreteDense.hashLoss
    calc
      _ ≤ 18*(2*x)^2*(2*x)^2 := by gcongr
      _ = 288*x^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have h4 : x^4≤x^8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hhash : 1024*(ConcreteDense.hashLoss (n+1) (2*n)+2) ≤ 2^20*x^8 := by
    calc
      _ ≤ 1024*(2^9*x^4+2) := by gcongr
      _ ≤ 1024*(2^9*x^8+2*x^8) := by gcongr; omega
      _ = (1024*(2^9+2))*x^8 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have hbucket : 32000*(ConcreteDense.width (n+1) (2*n))^2*
      ConcreteDense.bucketCap (n+1) (2*n) ≤ 2^76*x^8 := by
    calc
      _ ≤ 32000*(2^14*x^2)^2*(2^33*x^4) := by gcongr
      _ ≤ (2^15)*(2^14*x^2)^2*(2^33*x^4) := by gcongr; decide
      _ = _ := by ring
  have hwidth : 8000*(ConcreteDense.width (n+1) (2*n))^2≤2^41*x^8 := by
    calc
      _ ≤ 8000*(2^14*x^2)^2 := by gcongr
      _ ≤ 2^13*(2^14*x^2)^2 := by gcongr; decide
      _ = 2^41*x^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h4
  unfold overheadBySize
  change _ ≤ 2^78*x^8
  calc
    _ ≤ 2^20*x^8+2^76*x^8+2^41*x^8 := Nat.add_le_add (Nat.add_le_add hhash hbucket) hwidth
    _ = (2^20+2^76+2^41)*x^8 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

private theorem geometric (u : ℕ) (hu : 32≤u) : 32*(u+1)≤2^u := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [pow_succ]
    omega

/-- Above an explicit finite cutoff, all scheduled lists satisfy the draw
budget. The finite prefix can be handled by exhaustive search. -/
theorem numeric_cutoff (n : ℕ) (large : 5120≤n) :
    32*(4096*(overheadBySize (n+1) (2*n))^2)*zeta n ≤ 2^(n/5) := by
  let b := n/5
  let u := b/32
  have b_large : 1024≤b := by dsimp [b]; omega
  have u_large : 32≤u := by dsimp [u]; omega
  have hpower : n+1≤8*2^u := by
    calc
      _ ≤ 8*(b+1) := by dsimp [b]; omega
      _ ≤ 8*(32*(u+1)) := Nat.mul_le_mul_left _ (by dsimp [u]; omega)
      _ ≤ _ := Nat.mul_le_mul_left _ (geometric u u_large)
  have hz : zeta n≤2^14*(n+1)^2 := by
    unfold zeta
    calc
      _ ≤ 64^2*(2*(n+1))^2 := by gcongr; omega
      _ = _ := by ring
  calc
    _ ≤ 32*(4096*(2^78*(n+1)^8)^2)*(2^14*(n+1)^2) := by
      gcongr
      exact size_polynomial n
    _ = 2^187*(n+1)^18 := by ring
    _ ≤ 2^187*(8*2^u)^18 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpower 18)
    _ = 2^(241+u*18) := by
      rw [mul_pow,← pow_mul,show (8:ℕ)^18=2^54 by decide,← pow_add,← pow_add]
      congr 1
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [u,b] at *; omega)

/-- Coefficient widths-checked large-instance cutoff for the whole family. -/
theorem uniform_cutoff {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n)
    (large : 5120≤n) (t : Tag a) : 32*QRACMFarRun.chi a t*zeta n≤2^(n/5) := by
  have h := overhead_bound a promise t
  unfold QRACMFarRun.chi QRACMFarRun.P
  refine le_trans ?_ (numeric_cutoff n large)
  gcongr

theorem far_success {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n) (large : 5120≤n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n)) :
    (2:ℝ)/3≤DenseAlgorithmLaw.success (QRACMFarRun.run a) :=
  QRACMFarRun.run_success a promise far (uniform_cutoff a promise large)

end
end PESS.QRACMFarCutoff
