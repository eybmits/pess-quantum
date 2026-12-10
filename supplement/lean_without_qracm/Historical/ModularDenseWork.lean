import Historical.IntegerFairMain
import Historical.ModularDenseWorkIO

/-! The large-excess fallback for modular PESS. It runs the ordinary
integer collision search on the binary-padded prefix, retains the two
original masks, and checks the collision modulo the input modulus.
The size parameter `n` budgets this search and need not equal the
number of original weights. -/
namespace PESS.ModularDenseWork
open IntegerFairComposition IntegerHeadlineBudget IntegerRunResources Polynomial
open DenseBin DenseAlgorithmLaw PivotAccess PaperSimpleSampler

noncomputable section
open Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
attribute [local irreducible] IntegerFairMain.densePolynomial

/-- Success of the fair-bit padded solver, for a fixed lower bound on the
excess. The use of the lower bound is confined to the proof. -/
theorem high_wins (n q : ℕ) [NeZero q] (ws : List ℕ) (len : ws.length ≤ n)
    (small : (2^ws.length)^2 < 256*2^n*(2^budgetBits n)^2)
    (red : ∀ x∈ws,x<q) (hi : (2^budgetBits n)^2 ≤ binaryExcess (residueWeights (q:=q) ws)) :
    (2:ℝ)/3 ≤ success (IntegerFairOriginal.high n q ws) := by
  let z := PaddedDense.padded ws q
  obtain ⟨one,two⟩ := IntegerHeadlinePadding.padded_ratios n q ws len small _
    (hi.trans (PaddedDense.modular_excess_le ws q red))
  have hs := IntegerDenseFairRun.success_of_ideal n z (IntegerDenseRun.run_success n z one two)
  unfold IntegerFairOriginal.high
  rw [ModularBranchLaw.push_options_success _ _ _ _ rfl]
  · exact hs
  · intro u nz
    obtain ⟨ne,eq⟩ := IntegerDenseFairRun.sound n z u nz
    obtain ⟨x,y,neq,key⟩ := IntegerHeadlineMasks.encode_collision z u.1 u.2 ne eq
    exact ⟨_,rfl,PaddedDense.project ws q (NeZero.pos q) _ _ x y neq key⟩

private def scanFactor {R : Type*} [CommSemiring R] (m b : R) :=
  (m+1)*((m+1)*(4*(7*m+b+18)+8*m+17)+m+3)
private def scanExtra {R : Type*} [CommSemiring R] (m : R) :=
  (m+1)*(10*m+9+8*(m+1)^2+12)
private def layout {R : Type*} [CommSemiring R] (m : R) := 40*(m+1)^2
private def outside {R : Type*} [CommSemiring R] (n : R) :=
  let m := maxLen n
  2*(scanFactor m m+scanExtra m)+layout m

/-- The two complete fair-bit attempts can each require the preliminary
scan. The quadratic word-operation reservation covers building the binary
padding, decoding two subsets by membership scans, and validating the result. -/
def extra (n q : ℕ) (ws : List ℕ) :=
  let z := PaddedDense.padded ws q
  2*(IntegerShortExecution.run n z).2+layout z.length

theorem extra_covers (n q : ℕ) (ws : List ℕ)
    (o : Option (IntegerDenseRun.Pair (PaddedDense.padded ws q).length)) :
    2*(IntegerShortExecution.run n (PaddedDense.padded ws q)).2+
      ((ModularDenseWorkIO.pad ws q).2+(ModularDenseWorkIO.decode ws q o).2) ≤ extra n q ws :=
  Nat.add_le_add_left (ModularDenseWorkIO.reservation ws q o) _

def polynomial : ℕ[X] := outside X+IntegerFairMain.densePolynomial

private theorem outside_eval (n : ℕ) : (outside X).eval n=outside n := by
  simp only [outside,scanFactor,scanExtra,layout,maxLen,eval_add,eval_mul,eval_pow,
    eval_X,eval_one,eval_ofNat]

private theorem extra_bound (n q : ℕ) (ws : List ℕ)
    (hl : (PaddedDense.padded ws q).length≤maxLen n)
    (hb : (PaddedDense.padded ws q).sum.size≤maxLen n) :
    extra n q ws≤outside n*2^budgetBits n := by
  let z := PaddedDense.padded ws q
  let M := maxLen n
  let S := 2^budgetBits n
  have hlen : z.length≤M := hl
  have hbits : z.sum.size≤M := hb
  have scale (u : ℕ) : u≤u*S := Nat.le_mul_of_pos_right _ (by dsimp [S]; positivity)
  have T : IntegerShortWork.scanTests n z ≤ scanFactor M M*S := by
    apply (IntegerShortWork.scan_work n z).trans
    dsimp only [scanFactor,IntegerShortWork.prefixFactor,S]
    gcongr
  have E : scanExtra z.length ≤ scanExtra M*S := (show scanExtra z.length ≤ scanExtra M by
    unfold scanExtra; gcongr).trans (scale _)
  have L : layout z.length≤layout M*S := (show layout z.length≤layout M by unfold layout; gcongr).trans (scale _)
  have W : (IntegerShortExecution.run n z).2 ≤ (scanFactor M M+scanExtra M)*S :=
    (IntegerShortExecution.work n z).trans (by
      exact (Nat.add_le_add T E).trans_eq (Nat.add_mul _ _ _).symm)
  change 2*(IntegerShortExecution.run n z).2+layout z.length ≤ (2*(scanFactor M M+scanExtra M)+layout M)*S
  rw [Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ W) L

/-- A bounded execution of the actual fair-bit padded fallback, with its
short tests, including both unsuccessful attempts. -/
def phase (n q : ℕ) (ws : List ℕ) (len : ws.length≤n)
    (fit : q<2^ws.length) (red : ∀ x∈ws,x<q)
    (dense : Dense n (IntegerFairMain.densePolynomial.eval n*2^budgetBits n)
      (IntegerQuantumRun.bitPolynomial.eval n) := IntegerFairMain.dense n) :
    Phase (IntegerFairOriginal.high n q ws) (polynomial.eval n*2^budgetBits n)
      (IntegerQuantumRun.bitPolynomial.eval n) := by
  let z := PaddedDense.padded ws q
  obtain ⟨hl,hb⟩ := IntegerSmallResources.padded_dimensions n q ws len fit red
  have hlen : z.length≤maxLen n := hl.trans (by unfold maxLen; omega)
  let P : Phase (IntegerFairOriginal.high n q ws)
      (IntegerFairMain.densePolynomial.eval n*2^budgetBits n) (IntegerQuantumRun.bitPolynomial.eval n) :=
    by
      have output : mapLaw (IntegerDenseFairRun.run n z) (fun o => (ModularDenseWorkIO.decode ws q o).1) =
          IntegerFairOriginal.high n q ws := by
        unfold IntegerFairOriginal.high ModularBranchLaw.push
        apply congrArg (mapLaw (IntegerDenseFairRun.run n z))
        exact funext (ModularDenseWorkIO.decode_value ws q)
      rw [←output]
      exact (dense z hlen hb).post _
  apply (P.charge (extra n q ws)).relax
  rw [polynomial,eval_add,outside_eval,Nat.add_mul]
  exact Nat.add_le_add_right (extra_bound n q ws hlen hb) _

end
end PESS.ModularDenseWork
