import Analysis.QRACMPhysicalCore

/-! A single execution with the measured table seeds, stopping ticket and
output on the same history. Caller-supplied allowances account for the
layout gates per recovery stage and the associated reusable workspace. -/
namespace PESS.QRACMPhysicalBudget
open HybridExecution DenseBin DenseAlgorithmLaw DenseAlgorithmTape QRACMExecutionBudget
open QRACMPrepared FiniteAbelianPolynomial WindowCappedPivot WindowCappedTables
open NumericSamplerResources SearchExecution
open Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

def time (routing : ℕ → ℕ) (n : ℕ) :=
  tapeCost n+(tablesFactor n+tapeCost n+coreFactor n+stageFactor n*routing n)
def space (scratch : ℕ → ℕ) (n : ℕ) := seedBits n+frame n+markerBits n+scratch n

theorem execution_poly {routing scratch : ℕ → ℕ} (a : Bounded routing) (b : Bounded scratch) :
    Bounded (time routing) ∧ Bounded (space scratch) := by
  obtain ⟨T,U⟩ := tape_polynomials
  let G := tables_poly
  let H := core_poly
  let J := stage_poly
  let F := register_poly.1
  let D := recovery_polynomials.2
  exact ⟨bound_of% T+(G+T+H+J*a),bound_of% U+F+D+b⟩

variable (routing scratch : ℕ → ℕ)
variable (l r : List ℕ) (q : ℕ) [NeZero q]
variable [NeZero (l.length+r.length)]
variable (red : ∀ a ∈ l++r, a < q) (small : q < 2^(l.length+r.length))
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
local notation "S" => ((q:ℝ)^((11:ℝ)/40))
variable (B : ℕ) (t : RoundedSeeds l r (l.length/10) (r.length/10)) (j : Fin (outerCap r))

/-- The measured rank tape is retained while preparing and reading the
tables. The complete setup charge also bounds temporary classical words. -/
def usage : Usage where
  classicalOps := tables l r t + tapeCost n₀
  nativeEvents := coreGates l r q small t B j + sourceCalls j.val * iterations l r q * routing n₀
  tableReads := coreReads l r q t j
  activeBits := space scratch n₀
  retainedRecords := tables l r t + tapeCost n₀

def perSeed : Execution (Option (ZMod q)) :=
  Execution.mixed (QRACMNativeRanks.law (outerCap r)) (fun k =>
    Execution.atom (ticketLaw l r small t B k) [] (usage routing scratch l r q small B t k))

def execute : Execution (Option (ZMod q)) :=
  (rankTape l r).bind (perSeed routing scratch l r q small B)

theorem perSeed_output :
    (perSeed routing scratch l r q small B t).output =
      jointPerSeed l r d₁ d₂ (Nat.div_le_self ..) (Nat.div_le_self ..) small.le t B := by
  rw [perSeed,Execution.mixed_output]
  simp only [Execution.atom_output]
  exact ticketLaw_output ..

theorem output : (execute routing scratch l r q small B).output =
    QRACMTotalAttempt.sampler l r q B := by
  rw [execute,Execution.bind_output,← jointSampler_eq l r small.le B]
  unfold jointSampler
  have H := rankTape_output l r
  have same {X : Type} [Fintype X] (e : Execution X) (d d' : DecidableEq X) :
      @Execution.output X _ d e = @Execution.output X _ d' e := by rw [Subsingleton.elim d d']
  refine congrArg₂ bindLaw ((same _ _ _).trans H) ?_
  funext tape
  exact perSeed_output ..

variable (shortest : 2^(l.length+r.length)≤2*q)
variable (h₁ : l.length ≤ r.length) (h₂ : r.length ≤ l.length+1)

include red shortest h₁ h₂
theorem perSeed_fit : Fits (perSeed routing scratch l r q small B t)
    (((tablesFactor n₀+tapeCost n₀+coreFactor n₀+stageFactor n₀*routing n₀:ℕ):ℝ)*S)
    (space scratch n₀) := by
  apply of_path
  intro i
  let k := i.1
  have one : 1≤S := Real.one_le_rpow (by exact_mod_cast NeZero.pos q) (by norm_num)
  have st := stages l r q red small shortest h₁ h₂ k.val (k.isLt.trans_eq (outerCap_eq _))
  have g := core_bound l r q red small t B k shortest h₁ h₂
  have setup := tables_bound l r t q red small shortest h₁ h₂
  have tape := le_mul_of_one_le_right (Nat.cast_nonneg (tapeCost n₀) : (0:ℝ)≤_) one
  let u := usage routing scratch l r q small B t k
  let limit := ((tablesFactor n₀+tapeCost n₀+coreFactor n₀+stageFactor n₀*routing n₀:ℕ):ℝ)*S
  have work : (u.work:ℝ) ≤ limit := by
    have route : ((sourceCalls k.val*iterations l r q*routing n₀:ℕ):ℝ) ≤
        ((stageFactor n₀*routing n₀:ℕ):ℝ)*S := by
      rw [Nat.cast_mul]
      apply (mul_le_mul_of_nonneg_right st (Nat.cast_nonneg _)).trans_eq
      rw [Nat.cast_mul]
      ring
    have body := add_le_add (add_le_add (add_le_add setup tape) g) route
    unfold limit
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,add_mul,add_mul,add_mul]
    apply le_trans _ body
    simp only [u,usage,Usage.work,Nat.cast_add]
    exact le_of_eq (by ring)
  have recs : u.retainedRecords ≤ u.work := by
    change u.classicalOps ≤ u.classicalOps + u.nativeEvents + u.tableReads
    omega
  exact ⟨work,le_rfl,(Nat.cast_le.mpr recs).trans work⟩

theorem all_paths :
    Fits (execute routing scratch l r q small B) ((time routing n₀:ℝ)*S) (space scratch n₀) := by
  have one : 1≤S := Real.one_le_rpow (by exact_mod_cast NeZero.pos q) (by norm_num)
  have head := mono (rankTape_fit l r q red small) (le_mul_of_one_le_right (Nat.cast_nonneg _) one)
    (show seedBits n₀≤space scratch n₀ by unfold space; omega)
  rw [time,Nat.cast_add,add_mul]
  exact QRACMExecutionBudget.bind _ head
    (fun tape => perSeed_fit routing scratch l r q red small B tape shortest h₁ h₂)
    (by positivity) (by positivity)

end
end PESS.QRACMPhysicalBudget
