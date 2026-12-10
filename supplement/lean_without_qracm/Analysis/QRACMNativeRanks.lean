import Analysis.FiniteAbelianUniformExecution
import Historical.IntegerFairProgram

/-! Measured binary ranks for table construction. A non-power-of-two prime
pool uses the same bounded native uniform preparation as the group sampler.
Adaptive choices can reuse the quantum register after each measurement. -/
namespace PESS.QRACMNativeRanks
open FiniteAbelianUniform FiniteAbelianUniformExecution QuantumPreparation QuantumPaddedExecution QuantumSourceCircuit
open IntegerFairProgram DenseBin DenseAlgorithmLaw PrimeHash
noncomputable section
open Classical
variable (m : ℕ) [NeZero m]

def address (i : Fin m) : Register m := (⟨i.val,i.isLt.trans_le (sourceDimension_bounds m).1⟩,true)
def amplitude := FiniteAbelianUniformExecution.run m false (ket (init m))
def weight (i : Fin m) := Complex.normSq (amplitude m (address m i))

theorem weight_uniform (i : Fin m) : weight m i = 1/(m:ℝ) := by
  simp only [weight,amplitude,run_apply,initialization_zero,state_at,address,i.isLt,decide_true,
    Bool.and_true,ite_true,Complex.normSq_inv,Complex.normSq_ofReal]
  rw [Real.mul_self_sqrt (Nat.cast_nonneg m),one_div]

theorem rejected_zero (x : Register m) (h : ¬(x.2=true ∧ x.1.val<m)) : amplitude m x=0 := by
  rw [amplitude,run_apply,initialization_zero,state_at]
  cases hc : x.2 <;> simp_all

def law : Law (Fin m) where
  weight := weight m
  weight_nonneg i := Complex.normSq_nonneg _
  weight_sum := by simp_rw [weight_uniform]; simpa only [uniformLaw,Fintype.card_fin] using (uniformLaw (Fin m)).weight_sum

theorem uniform : law m = uniformLaw (Fin m) := by
  have hw : (law m).weight=(uniformLaw (Fin m)).weight := funext fun i => by simp [law,weight_uniform,uniformLaw]
  cases h : law m; cases h' : uniformLaw (Fin m); rw [h,h'] at hw; cases hw; rfl

def events := cost m false+indexBits m+1
def eventBound (w : ℕ) := gateBound w+w+1

omit [NeZero m] in
theorem bounds (w : ℕ) (fits : indexBits m≤w) : events m≤eventBound w ∧ bits m≤bitBound w := by
  obtain ⟨ce,cb⟩ := costs m false
  have mono {b c : ℕ} (h : b≤c) : gateBound b≤gateBound c ∧ bitBound b≤bitBound c := by
    constructor
    · unfold gateBound; gcongr
    · unfold bitBound; gcongr
  exact ⟨Nat.add_le_add_right (Nat.add_le_add (ce.trans (mono fits).1) fits) 1,cb.trans (mono fits).2⟩

variable {A : Type} [Fintype A]

def run : {d : ℕ} → Program A d → Law A
  | _, .ret x => pureLaw x
  | _, .rank m pos next => letI : NeZero m := ⟨pos.ne'⟩; bindLaw (law m) (fun i => run (next i))

theorem run_eq {d : ℕ} (p : Program A d) : run p=idealLaw p := by
  induction p with
  | ret x => rfl
  | rank m pos next ih => let : NeZero m := ⟨pos.ne'⟩; simp only [run,idealLaw,uniform,ih]

/-- An outcome and continuation for each sampled rank. -/
def Path : {d : ℕ} → Program A d → Type
  | _, .ret _ => Unit
  | _, .rank m _ next => Σ i : Fin m, Path (next i)

def widthFits (w : ℕ) : {d : ℕ} → Program A d → Prop
  | _, .ret _ => True
  | _, .rank m _ next => indexBits m≤w ∧ ∀ i,widthFits w (next i)

/-- Events, maximum live qubits and bits for the complete measured rank tape. -/
def usage : {d : ℕ} → (p : Program A d) → Path p → ℕ × ℕ × ℕ
  | _, .ret _, _ => (0,0,0)
  | _, .rank m _ next, h =>
    let z : Σ i : Fin m, Path (next i) := h
    let (t,b,c) := usage (next z.1) z.2
    (events m+t,max (bits m) b,indexBits m+c)

omit [Fintype A] in
theorem path_bounds {d w : ℕ} (p : Program A d) (hw : widthFits w p) (h : Path p) :
    (usage p h).1≤d*eventBound w ∧ (usage p h).2.1≤bitBound w ∧ (usage p h).2.2≤d*w := by
  induction p with
  | ret x => simp [usage]
  | @rank m pos d next ih =>
    obtain ⟨i,z⟩ := h
    obtain ⟨time,space,tape⟩ := ih i (hw.2 i) z
    have H := bounds m w hw.1
    simp only [usage,Nat.succ_mul]
    exact ⟨(Nat.add_le_add H.1 time).trans_eq (Nat.add_comm ..),max_le H.2 space,
      (Nat.add_le_add hw.1 tape).trans_eq (Nat.add_comm ..)⟩

end
end PESS.QRACMNativeRanks
