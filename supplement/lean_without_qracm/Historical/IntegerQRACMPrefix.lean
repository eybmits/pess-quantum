import Historical.IntegerKernelRun
import Historical.Tradeoff

/-! The negative-span prefix in the QRACM refinement is an ordinary integer
PESS instance. The existing time-space trade-off on this prefix already fits
the overall exponent, including the rounding of the quarter-space budget.
The resource bounds here concern the prefix solver, with its output masks
interpreted on the supplied original indices. -/
namespace PESS.IntegerQRACMPrefix
open scoped BigOperators
open IntegerStructure IntegerPermutation IntegerKernelRun HybridExecution DenseAlgorithmLaw

/-- Prefix indices in the sorted order of an arbitrary original input. -/
def embedding {n l : ℕ} (a : Fin n → ℕ) (hl : l ≤ n) : Fin l ↪ Fin n :=
  (Fin.castLEEmb hl).trans (Tuple.sort a).toEmbedding

private theorem dyadic (n l : ℕ) (width : 500*l ≤ 401*n+2000) :
    Real.sqrt (2^l : ℕ)/(2^(l/4) : ℕ) ≤ 8*(2:ℝ)^(7*n/32) := by
  have lepow : (2:ℕ)^l ≤ (2^((l+1)/2))^2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have root : Real.sqrt (2^l : ℕ) ≤ (2:ℝ)^((l+1)/2) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast lepow⟩
  apply (div_le_iff₀ (by positivity)).2
  apply root.trans
  push_cast
  rw [show (8:ℝ)=2^3 by norm_num,←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem space (n l : ℕ) (width : 500*l ≤ 401*n+2000) :
    2^(l/4) ≤ 8*2^(7*n/32) := by
  rw [show 8=2^3 by decide,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Fits {n l : ℕ} (a : Fin n → ℕ) (hl : l ≤ n) (E : Execution (Option (Pair l))) : Prop :=
      event a (fun xy => ((PaperTradeoff.subset xy.1).map (embedding a hl),
        (PaperTradeoff.subset xy.2).map (embedding a hl))) E ∧
      (2:ℝ)/3 ≤ success E.output ∧
      E.WorkBound (8*(10^100:ℝ)*((n+11:ℕ):ℝ)^80*(2:ℝ)^(7*n/32)) ∧
      E.SpaceBound (10^80*(n+11)^80) (8*10^100*(n+11)^80*2^(7*n/32))

def PrefixSolver {n l : ℕ} (a : Fin n → ℕ) (hl : l ≤ n) : Prop :=
  ∃ E : Execution (Option (Pair l)), Fits a hl E

theorem prefix_weights {n l : ℕ} (a : Fin n → ℕ) (hl : l≤n) :
    IntegerKey.weights (sorted a) l = a ∘ embedding a hl := by
  funext i
  have h : i.val<n := i.isLt.trans_le hl
  simp [IntegerKey.weights,sorted,h,embedding]
  rfl

theorem prefix_promise {n l : ℕ} (a : Fin n → ℕ) (hl : l≤n)
    (neg : spanError (IntegerKey.weights (sorted a) l)<0) :
    (∑ i, (a ∘ embedding a hl) i)+1<2^l := by
  rw [prefix_weights a hl] at neg
  unfold spanError total at neg
  exact_mod_cast sub_neg.mp neg

noncomputable def rawSolver {n l : ℕ} (a : Fin n → ℕ) (positive : ∀ i,0<a i) (hl : l≤n)
    (neg : spanError (IntegerKey.weights (sorted a) l)<0) :=
  let c := a ∘ embedding a hl
  NativeIntegerExecution.run (fun _ : Fin l => 2) c (fun _ => by decide) (fun i => positive _)
    (NativeBinaryExecution.promise l c (prefix_promise a hl neg))
    (2^(l/4)) (Nat.one_le_pow _ 2 (by decide))

/-- For a sorted positive prefix with negative span error and the Appendix A
length bound, the verified QRACM solver returns original-index collisions.
Both its time and classical storage fit the (7/32) dyadic envelope. -/
theorem negative_span_run {n l : ℕ} (a : Fin n → ℕ) (positive : ∀ i,0<a i)
    (hl : l≤n) (width : 500*l ≤ 401*n+2000)
    (neg : spanError (IntegerKey.weights (sorted a) l)<0) :
    Fits a hl (rawSolver a positive hl neg) := by
  let e := embedding a hl
  let c := a ∘ e
  have hp := prefix_promise a hl neg
  let S := 2^(l/4)
  have hS : 1 ≤ S := Nat.one_le_pow _ 2 (by decide)
  have h4 : S^4 ≤ 2^l := by
    change (2^(l/4))^4≤2^l
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc (i : Fin l) : 0<c i := positive (e i)
  let E := NativeIntegerExecution.run (fun _ : Fin l => 2) c (fun _ => by decide) hc
    (NativeBinaryExecution.promise l c hp) S hS
  obtain ⟨sound,win,work,mem⟩ := PaperTradeoff.all_budgets l c hc hp S hS h4
  refine ⟨?_,win,Execution.workBound_mono E work ?_,Execution.space_mono E mem ?_ ?_⟩
  · intro xy bad
    apply sound
    rintro ⟨different,equal⟩
    apply bad
    constructor
    · exact fun eq => different (Finset.map_injective e eq)
    · unfold value
      rw [Finset.sum_map,Finset.sum_map]
      exact_mod_cast equal
  · have factor := dyadic n l width
    have hlen : ((l+11:ℕ):ℝ)^80 ≤ ((n+11:ℕ):ℝ)^80 := by exact_mod_cast Nat.pow_le_pow_left (Nat.add_le_add_right hl 11) 80
    calc
      _ ≤ (10^100:ℝ)*((n+11:ℕ):ℝ)^80*(8*(2:ℝ)^(7*n/32)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlen (by positivity)) factor (by positivity) (by positivity)
      _ = _ := by ring
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hl 11) 80)
  · calc
      _ ≤ 10^100*(8*2^(7*n/32))*(n+11)^80 := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (space n l width)) (Nat.pow_le_pow_left (Nat.add_le_add_right hl 11) 80)
      _ = _ := by ring

theorem negative_span {n l : ℕ} (a : Fin n → ℕ) (positive : ∀ i,0<a i)
    (hl : l≤n) (width : 500*l ≤ 401*n+2000)
    (neg : spanError (IntegerKey.weights (sorted a) l)<0) : PrefixSolver a hl :=
  ⟨_,negative_span_run a positive hl width neg⟩

/-- The population window of the original distance reduction is short enough
for the preceding solver throughout the small-distance region of Appendix A.
The second condition uses integer powers to state A ≤ 2^(401n/500). -/
theorem from_input {n : ℕ} (a : Fin n → ℕ) (positive : ∀ i,0<a i)
    (promise : total a+1<2^n)
    (small : 8*distance (IntegerKey.weights (sorted a) n) ≤ (2:ℤ)^n)
    (refined : distance (IntegerKey.weights (sorted a) n)^500 ≤ (2:ℤ)^(401*n)) :
    ∃ (l : ℕ) (hl : l≤n),
      8*distance (IntegerKey.weights (sorted a) n) ≤ (2:ℤ)^l ∧
      (2:ℤ)^l < 16*distance (IntegerKey.weights (sorted a) n) ∧
      (spanError (IntegerKey.weights (sorted a) l)<0 → PrefixSolver a hl) := by
  obtain ⟨l,hl,_,_,lo,hi,_,_,_,_⟩ := IntegerPermutation.from_input a promise small
  have hw : (2:ℤ)^(500*l) ≤ (2:ℤ)^(401*n+2000) := calc
    _ = ((2:ℤ)^l)^500 := by rw [←pow_mul,Nat.mul_comm]
    _ ≤ (16*distance (IntegerKey.weights (sorted a) n))^500 :=
      pow_le_pow_left₀ (by positivity) hi.le _
    _ ≤ (16:ℤ)^500 * (2:ℤ)^(401*n) := by rw [mul_pow]; gcongr
    _ = _ := by
      rw [show (16:ℤ)=2^4 by decide,←pow_mul,show 4*500=2000 by decide,←pow_add,Nat.add_comm]
  have width : 500*l ≤ 401*n+2000 := (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp hw
  exact ⟨l,hl,lo,hi,negative_span a positive hl width⟩

end PESS.IntegerQRACMPrefix
