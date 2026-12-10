import Analysis.FiniteAbelianUniform
import Analysis.FiniteAbelianMeasuredSampler

/-! The numerical sampler on a binary mixed-radix index. Invalid ranks receive
no amplitude. The public interval preparation replaces the arbitrary-order
Fourier transform previously used to specify its uniform starting column. -/
namespace PESS.FiniteAbelianRankedSource
open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumPaddedExecution QuantumSourceCircuit
open QuantumRotationExecution QuantumNumericLoader FiniteAbelianCoefficients FiniteAbelianUniform
noncomputable section
open Classical
set_option maxHeartbeats 1500000

variable {k m : ℕ} (q : Fin k → ℕ) [∀ i, NeZero (q i)]
variable (d : Fin m → ℕ) (a : ∀ i, Fin (d i) → Group q)

abbrev order := ∏ i, q i
instance : NeZero (order q) := ⟨(Finset.prod_pos (fun i _ => NeZero.pos (q i))).ne'⟩
private theorem cardinal : Fintype.card (Group q) = order q := by simp [order,Fintype.card_pi]

abbrev Reg := Register (order q)
abbrev Domain := FiniteAbelianSampler.Dual (Group q)

def read (r : Reg q) : Option (Fin (order q)) :=
  if h : r.1.val < order q then if r.2 then some ⟨r.1.val,h⟩ else none else none

def extend (v : State (Domain q × Bool)) (x : Reg q × Bool) : ℂ :=
  match read q x.1 with
  | none => 0
  | some i => v (label q i,x.2)

private theorem inner_eq (u v : State (Domain q × Bool)) :
    overlap (extend q u) (extend q v) = overlap u v := by
  let Q := order q
  let term (j : Fin Q) := ∑ b, star (u (label q j,b)) * v (label q j,b)
  have step (i : Fin (sourceDimension Q)) :
      (∑ b : Bool, ∑ c : Bool, star (extend q u ((i,b),c)) * extend q v ((i,b),c)) =
      if h : i.val<Q then term ⟨i.val,h⟩ else 0 := by
    by_cases h : i.val<order q <;> simp [extend,read,h,term,Q]
  simp only [overlap,Fintype.sum_prod_type,step]
  let e : ZMod Q ≃ Fin Q := {
    toFun := fun x => ⟨x.val,x.val_lt⟩
    invFun := fun i => (i.val:ZMod Q)
    left_inv := ZMod.natCast_zmod_val
    right_inv := fun i => Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt]) }
  have rep (i : Fin (sourceDimension Q)) : (if h : i.val<Q then term ⟨i.val,h⟩ else 0) =
      if i.val<Q then term (e (i.val:ZMod Q)) else 0 := by
    by_cases h : i.val<Q
    · simp [h,e,ZMod.val_natCast,Nat.mod_eq_of_lt h]
    · simp [h]
  simp_rw [rep]
  rw [sum_pad (sourceDimension_bounds Q).1 (fun r : ZMod Q => term (e r)),e.sum_comp]
  exact (label q).sum_comp (fun j => ∑ b, star (u (j,b)) * v (j,b))

private theorem run_extend (v : State (Domain q × Bool)) (j : ℕ) :
    run (extend q v) Prod.snd j = extend q (run v Prod.snd j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [run] at ih ⊢
    rw [ih]
    let w := run v Prod.snd j
    have ff : phaseFlip Prod.snd (extend q w) = extend q (phaseFlip Prod.snd w) := by
      funext x
      cases h : read q x.1 <;> cases b : x.2 <;> simp [phaseFlip,extend,h,b]
    unfold step sourceReflect
    rw [ff,inner_eq]
    funext x
    cases h : read q x.1 <;> simp [extend,h,w]

/-- Character arithmetic on decoded digits, including all out-of-range addresses. -/
def entry (p B : ℕ) (r : Reg q) : RationalComplex.Number :=
  match read q r with
  | none => RationalComplex.zero
  | some i => NumericClipping.clip (FiniteAbelianNumericSource.raw q d a p B (digits q i))

private theorem decode_entry (p B : ℕ) (r : Reg q) (i : Fin (order q)) (h : read q r = some i) :
    entry q d a p B r = FiniteAbelianNumericSource.entry q d a p B (label q i) := by
  simp [entry,h,FiniteAbelianNumericSource.entry,label]

def prepare (p B : ℕ) : Unitary (Reg q × Bool) :=
  (QuantumHadamard.liftLeft (initialization (order q))).comp (unitary p (entry q d a p B))

private theorem uniform_match :
    QuantumHadamard.liftLeft (initialization (order q)) (ket (init (order q),false)) =
      extend q (QuantumHadamard.liftLeft (FiniteAbelianNumericSource.uniform q)
        (ket (FiniteAbelianNumericSource.start q,false))) := by
  have abstract := uniform_with_zero_flag (FiniteAbelianNumericSource.uniform q) (FiniteAbelianNumericSource.start q)
    _ (FiniteAbelianNumericSource.uniform_zero q)
  rw [abstract]
  funext x
  rcases x with ⟨⟨j,b⟩,c⟩
  rw [QuantumHadamard.liftLeft_apply]
  cases c
  · have eq : (fun y : Reg q => ket (init (order q),false) (y,false)) = ket (init (order q)) := by
      funext y; simp [ket]
    rw [eq,initialization_zero,state_at]
    by_cases h : j.val<order q <;> cases b <;> simp [extend,read,h]
  · have eq : (fun y : Reg q => ket (init (order q),false) (y,true)) = 0 := by
      funext y; simp [ket]
    rw [eq]
    cases h : read q (j,b) <;> simp [extend,h]

private theorem rotation_match (p B : ℕ) (axis : Bool) (angle : RationalComplex.Number → ℝ)
    (v : State (Domain q × Bool)) :
    controlled axis (fun r => angle (entry q d a p B r)) (extend q v) =
    extend q (controlled axis (fun χ => angle (FiniteAbelianNumericSource.entry q d a p B χ)) v) := by
  funext x
  obtain ⟨r,b⟩ := x
  cases h : read q r with
  | none =>
    cases b <;> cases axis <;> simp [controlled,extend,h,rotate,QuantumRotationDecomposition.rotateX,
      QuantumRotationDecomposition.rotateY]
  | some i =>
    cases b <;> simp [controlled,extend,h,decode_entry q d a p B r i h]

theorem amplified (B j : ℕ) :
    execute (prepare q d a (FiniteAbelianNumericSource.precision B) B) (init (order q),false)
      Prod.snd (amplificationCode j) (ket (init (order q),false)) =
    extend q (FiniteAbelianNumericSource.amplified q d a B j) := by
  let p := FiniteAbelianNumericSource.precision B
  rw [FiniteAbelianNumericSource.amplified,amplificationCode_executes,amplificationCode_executes,show (FiniteAbelianSampler.flag : Domain q × Bool → Bool) = Prod.snd from rfl,← run_extend]
  apply congrArg (fun v => run v Prod.snd j)
  change unitary p (entry q d a p B) (QuantumHadamard.liftLeft (initialization (order q))
    (ket (init (order q),false))) = extend q (unitary p (FiniteAbelianNumericSource.entry q d a p B)
      (QuantumHadamard.liftLeft (FiniteAbelianNumericSource.uniform q) (ket (FiniteAbelianNumericSource.start q,false))))
  rw [uniform_match,unitary_apply,unitary_apply]
  unfold loader
  let alpha (t : RationalComplex.Number) : ℝ := alphaDyadic p t
  let beta (t : RationalComplex.Number) : ℝ := betaDyadic p t
  rw [rotation_match q d a p B false alpha,rotation_match q d a p B true beta,
    rotation_match q d a p B false alpha]

end
end PESS.FiniteAbelianRankedSource
