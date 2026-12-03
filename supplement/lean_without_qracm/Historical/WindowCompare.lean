import Historical.WindowHalves

/-! The selector compares exact integer squared magnitudes of two fixed-point
approximations with a common binary scale. A shared deterministic tie rule is
used before and after loading. The hypotheses concern the accuracy of the
approximated Fourier products, with no separation required between their norms. -/
namespace PESS.PaperWindowCompare
open scoped BigOperators
open QuantumPreparation QuantumAmplification QuantumExcessExecution PaperWindowHalves
variable {q : ℕ} [NeZero q] {U V : Type*} [Fintype U] [Fintype V]

abbrev Pair := ℤ × ℤ

def score (x : Pair) : ℤ := x.1^2 + x.2^2
noncomputable def realize (bits : ℕ) (x : Pair) : ℂ :=
  ⟨(x.1:ℝ)/(2:ℝ)^bits,(x.2:ℝ)/(2:ℝ)^bits⟩

private theorem square (bits : ℕ) (x : Pair) :
    ‖realize bits x‖^2 = (score x:ℝ)/((2:ℝ)^bits)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [realize,score,Int.cast_add,Int.cast_pow]
  ring

theorem compare_iff (bits : ℕ) (x y : Pair) :
    score x ≤ score y ↔ ‖realize bits x‖ ≤ ‖realize bits y‖ := by
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),square,square,
    div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast Iff.rfl

def choose (l r : ZMod q → Pair) (k : ZMod q) : Bool :=
  if k=0 then true else decide (score (l k) ≤ score (r k))

omit [NeZero q] in
theorem tie (l r : ZMod q → Pair) (k : ZMod q) (h : score (l k)=score (r k)) :
    choose l r k = true := by simp [choose,h]

variable (a : U → ZMod q) (b : V → ZMod q) (l r : ZMod q → Pair)

def Accurate (bits : ℕ) (ε : ℝ) : Prop :=
  ∀ k:ZMod q, k≠0 →
    ‖realize bits (l k)-W a k‖≤ε ∧ ‖realize bits (r k)-W b k‖≤ε

noncomputable def trueLoad (k : ZMod q) : ℂ :=
  if k=0 then loadFactor a b k else if choose l r k then W a k else W b k

noncomputable def approxLoad (bits : ℕ) (k : ZMod q) : ℂ :=
  if k=0 then loadFactor a b k else if choose l r k then realize bits (l k) else realize bits (r k)

omit [NeZero q] in
private theorem ordered {x y X Y : ℂ} {ε : ℝ}
    (hx : ‖X-x‖≤ε) (hy : ‖Y-y‖≤ε) (h : ‖X‖≤‖Y‖) (hn : 0≤ε) :
    ‖x‖ ≤ min ‖x‖ ‖y‖ + 2*ε := by
  have A := (abs_le.mp ((abs_norm_sub_norm_le X x).trans hx)).1
  have B := (abs_le.mp ((abs_norm_sub_norm_le Y y).trans hy)).2
  rcases le_total ‖x‖ ‖y‖ with o|o
  · rw [min_eq_left o]; linarith
  · rw [min_eq_right o]; linarith

/-- The approximations can reverse the true ordering, even at very close
frequencies. The true factor selected for loading costs at most 2ε beyond
the smaller exact magnitude. -/
theorem near_tie (bits : ℕ) {ε : ℝ} (he : 0≤ε) (hs : Accurate a b l r bits ε)
    (k : ZMod q) (hk : k≠0) :
    ‖trueLoad a b l r k‖ ≤ min ‖W a k‖ ‖W b k‖ + 2*ε := by
  obtain ⟨ha,hb⟩ := hs k hk
  by_cases h : score (l k) ≤ score (r k)
  · simpa only [trueLoad,choose,ite_eq_right hk,decide_eq_true h,ite_true] using
      ordered ha hb ((compare_iff bits _ _).mp h) he
  · have h' := ordered hb ha ((compare_iff bits _ _).mp (le_of_not_ge h)) he
    simpa only [trueLoad,choose,ite_eq_right hk,decide_eq_false h,Bool.false_eq_true,ite_false,min_comm] using h'

theorem complex_error (bits : ℕ) {ε : ℝ} (he : 0≤ε) (hs : Accurate a b l r bits ε)
    (k : ZMod q) : ‖approxLoad a b l r bits k-trueLoad a b l r k‖ ≤ ε := by
  by_cases hz : k=0
  · simp [approxLoad,trueLoad,hz,he]
  · cases hc : choose l r k
    · simpa only [approxLoad,trueLoad,ite_eq_right hz,hc,Bool.false_eq_true,ite_false] using (hs k hz).2
    · simpa only [approxLoad,trueLoad,ite_eq_right hz,hc,ite_true] using (hs k hz).1

variable [Nonempty V]

theorem product (k : ZMod q) :
    preparedFactor a b (choose l r k) k * trueLoad a b l r k = coeff a b k := by
  by_cases hz : k=0
  · simpa only [trueLoad,choose,chooseHalf,hz,ite_true] using factor_product a b k
  · rw [product_formula a b k,ite_eq_right hz]
    cases hc : choose l r k <;> simp [preparedFactor,trueLoad,hz,hc,mul_comm]

/-- The zero mode is treated exactly; all other modes use the actual
minimum estimate and the product bound. -/
theorem load_bound (hq : q≤Fintype.card U*Fintype.card V) (huv : Fintype.card U≤Fintype.card V)
    (bits : ℕ) {ε : ℝ} (he : 0≤ε) (hs : Accurate a b l r bits ε) (k : ZMod q) :
    ‖trueLoad a b l r k‖ ≤ Real.sqrt ‖coeff a b k‖ + 2*ε := by
  have bound := Real.le_sqrt_of_sq_le (load_squared a b hq huv k)
  by_cases hz : k=0
  · rw [trueLoad,ite_eq_left hz]
    linarith
  · have hm : ‖loadFactor a b k‖ = min ‖W a k‖ ‖W b k‖ := by
      by_cases h : ‖W a k‖≤‖W b k‖
      · simp [loadFactor,chooseHalf,hz,h]
      · simp [loadFactor,chooseHalf,hz,h,min_eq_right (le_of_not_ge h)]
    rw [hm] at bound
    linarith [near_tie a b l r bits he hs k hz]

private theorem clip_bound (z : ℂ) (R : ℝ) (hR : 0<R) (hz : ‖z‖≤2*R) :
    Complex.normSq (z/((4*R:ℝ):ℂ)) ≤ 1/4 := by
  rw [Complex.normSq_div,Complex.normSq_ofReal,←Complex.sq_norm]
  apply (div_le_iff₀ (by positivity)).mpr
  have h := (sq_le_sq₀ (norm_nonneg _) (show 0≤2*R by positivity)).mpr hz
  nlinarith only [h]

/-- With 3ε of headroom both the selected exact value and its numerical
approximation stay inside the identity region of the paper's clipping map. -/
theorem no_clipping (hq : q≤Fintype.card U*Fintype.card V) (huv : Fintype.card U≤Fintype.card V)
    (bits : ℕ) {ε B : ℝ} (he : 0≤ε) (hs : Accurate a b l r bits ε) (hB : 0<B)
    (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)):ℝ)≤B)
    (slack : 3*ε≤Real.sqrt (2*B)) (k : ZMod q) :
    Complex.normSq (trueLoad a b l r k / ((4*Real.sqrt (2*B):ℝ):ℂ)) ≤ 1/4 ∧
    Complex.normSq (approxLoad a b l r bits k / ((4*Real.sqrt (2*B):ℝ):ℂ)) ≤ 1/4 := by
  have fs := FourierBounds.fourier_norm_le_twice_excess (combined a b) (by simpa [Fintype.card_prod] using hq) k
  change ‖coeff a b k‖ ≤ _ at fs
  have fs' := Real.sqrt_le_sqrt (show ‖coeff a b k‖ ≤ 2*B by linarith)
  have h := load_bound a b l r hq huv bits he hs k
  have e := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans (complex_error a b l r bits he hs k))).2
  constructor <;> apply clip_bound _ _ (by positivity) <;> linarith

noncomputable def selectedAmplitude (B : ℝ) (f : ZMod q → ℂ) (z : Bool × ZMod q) :=
  if z.1=choose l r z.2 then clip (f z.2/((4*Real.sqrt (2*B):ℝ):ℂ)) else 0

omit [NeZero q] in
private theorem selectedBounded (B : ℝ) (f : ZMod q → ℂ) (z : Bool × ZMod q) :
    Complex.normSq (selectedAmplitude l r B f z) ≤ 1 := by
  unfold selectedAmplitude; split
  · exact (clip_normSq _).trans (by norm_num)
  · simp

noncomputable def post (B : ℝ) (f : ZMod q → ℂ) :=
  QuantumCleanCircuit.permutationState (reset (choose l r))
    (controlledLoader (selectedAmplitude l r B f) (selectedBounded l r B f) (before a b))

omit [Nonempty V] in
/-- The exact same finite selector is reused on the return path, including
at a numerical tie. It erases the branch label exactly on every flagged mode. -/
theorem reset_amplitude (B : ℝ) (f : ZMod q → ℂ) (k : ZMod q)
    (hc : Complex.normSq (f k/((4*Real.sqrt (2*B):ℝ):ℂ)) ≤ 1/4) :
    post a b l r B f ((false,k),true) =
      preparedFactor a b (choose l r k) k * f k /
        ((4*Real.sqrt (2*B)*Real.sqrt ((q:ℝ)*((Fintype.card U:ℝ)+Fintype.card V)):ℝ):ℂ) ∧
    post a b l r B f ((true,k),true)=0 := by
  have ec := clip_eq _ hc
  simp at ec
  cases h : choose l r k <;>
    simp [post,QuantumCleanCircuit.permutationState,reset,resetBasis,h,controlledLoader_apply,
      controlledLoad,selectedAmplitude,before,preparedFactor,ec] <;> ring

/-- With an approximate ordering and the exact selected complex factor,
the flagged frequency state after reset is identical to the exact-comparison
reference, and hence has exactly its inverse-QFT excess profile and mass. -/
theorem same_flagged_state (hq : q≤Fintype.card U*Fintype.card V) (huv : Fintype.card U≤Fintype.card V)
    (bits : ℕ) {ε B : ℝ} (he : 0≤ε) (hs : Accurate a b l r bits ε) (hB : 0<B)
    (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)):ℝ)≤B)
    (slack : 3*ε≤Real.sqrt (2*B)) (j : Bool) (k : ZMod q) :
    post a b l r B (trueLoad a b l r) ((j,k),true) =
      afterReset a b B ((j,k),true) := by
  have h := reset_amplitude a b l r B _ k (no_clipping a b l r hq huv bits he hs hB hF slack k).1
  have h' := reset_flag a b B k
  cases j with
  | false => rw [h.1,product,h'.1,flag_eq a b hq huv B hB hF]; simp
  | true => exact h.2.trans h'.2.symm


/-- The squared error in the numerical flagged spectrum is at most
ε²/(32B). Parseval gives the identical bound after the inverse QFT.
This concerns the flagged subspace; it does not bound the errors of an
unimplemented rotation synthesis. -/
theorem numerical_spectrum (ha : Function.Injective a) (hb : Function.Injective b)
    (hq : q≤Fintype.card U*Fintype.card V) (huv : Fintype.card U≤Fintype.card V)
    (bits : ℕ) {ε B : ℝ} (he : 0≤ε) (hs : Accurate a b l r bits ε) (hB : 0<B)
    (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)):ℝ)≤B)
    (slack : 3*ε≤Real.sqrt (2*B)) :
    mass (fun k => post a b l r B (approxLoad a b l r bits) ((false,k),true) -
        afterReset a b B ((false,k),true)) ≤ ε^2/(32*B) := by
  let R := Real.sqrt (2*B)
  let D : ℝ := (q:ℝ)*((Fintype.card U:ℝ)+Fintype.card V)
  let C : ℂ := ((4*R*Real.sqrt D:ℝ):ℂ)
  have hd : 0<D := by
    have hq' : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
    have hv : (0:ℝ)<Fintype.card V := by exact_mod_cast Fintype.card_pos
    dsimp [D]; positivity
  have hC : Complex.normSq C = 32*B*D := by
    simp only [C,Complex.normSq_ofReal]
    calc _ = 16 * R^2 * (Real.sqrt D)^2 := by ring
         _ = _ := by rw [Real.sq_sqrt hd.le,show R^2=2*B from Real.sq_sqrt (by positivity)]; ring
  let w (k : ZMod q) := Complex.normSq (preparedFactor a b (choose l r k) k)
  have energy : ∑ k,w k ≤ D := by
    have h (k : ZMod q) : w k ≤ Complex.normSq (W a k) + Complex.normSq (W b k) := by
      cases hc : choose l r k <;> simp [w,preparedFactor,hc,Complex.normSq_nonneg]
    apply (Finset.sum_le_sum (fun k _ => h k)).trans
    rw [Finset.sum_add_distrib,half_energy a ha,half_energy b hb]; dsimp [D]; linarith
  have per (k : ZMod q) : Complex.normSq (post a b l r B (approxLoad a b l r bits) ((false,k),true) -
      afterReset a b B ((false,k),true)) ≤ w k*ε^2/(32*B*D) := by
    obtain ⟨hc,hn⟩ := no_clipping a b l r hq huv bits he hs hB hF slack k
    rw [←same_flagged_state a b l r hq huv bits he hs hB hF slack false k,
      (reset_amplitude a b l r B _ k hn).1,(reset_amplitude a b l r B _ k hc).1]
    change Complex.normSq (_ * _ / C - _ * _ / C) ≤ _
    rw [←sub_div,←mul_sub,Complex.normSq_div,Complex.normSq_mul,hC]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
    rw [←Complex.sq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) he).mpr (complex_error a b l r bits he hs k)
  unfold mass
  apply (Finset.sum_le_sum (fun k _ => per k)).trans
  rw [←Finset.sum_div,←Finset.sum_mul]
  apply (div_le_iff₀ (by positivity : 0<32*B*D)).mpr
  calc (∑ k,w k)*ε^2 ≤ D*ε^2 := mul_le_mul_of_nonneg_right energy (sq_nonneg _)
       _ = _ := by field_simp

end PESS.PaperWindowCompare
