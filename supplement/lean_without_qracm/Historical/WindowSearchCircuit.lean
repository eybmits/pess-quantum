import Historical.WindowTickets
import PESS.NativeSearchReflection

/-! A coherent ticket circuit. Each scheduled Grover step is controlled by
a comparison against the same ticket register. This avoids enumerating
iterations separately for each possible ticket. The marker remains a
parameter furnished by the address decoder. -/
namespace PESS.PaperWindowSearchCircuit
open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumHadamard SearchExecution PaperWindowTickets

variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def phaseUnit (p : X → Bool) : Unitary X where
  toLinearEquiv := {
    toFun := phaseFlip p
    invFun := phaseFlip p
    left_inv := phaseFlip_twice p
    right_inv := phaseFlip_twice p
    map_add' := by intro u v; funext x; cases h : p x <;> simp [phaseFlip,h] ; ring
    map_smul' := by intro c v; funext x; cases h : p x <;> simp [phaseFlip,h] }
  preserves_overlap := by
    intro u v; unfold overlap; apply Finset.sum_congr rfl
    intro x _; cases h : p x <;> simp [phaseFlip,h]

/-- A block-diagonal controlled unitary, retaining the control index. -/
noncomputable def controlled (u : X → Unitary Y) : Unitary (X × Y) where
  toLinearEquiv := {
    toFun := fun v xy => u xy.1 (fun y => v (xy.1,y)) xy.2
    invFun := fun v xy => (u xy.1).inverse (fun y => v (xy.1,y)) xy.2
    left_inv := by intro v; funext xy; exact congrFun ((u xy.1).inverse_apply (fun y => v (xy.1,y))) xy.2
    right_inv := by intro v; funext xy; exact congrFun ((u xy.1).apply_inverse (fun y => v (xy.1,y))) xy.2
    map_add' := by intro a b; funext xy; exact congrFun ((u xy.1).toLinearEquiv.map_add
      (fun y => a (xy.1,y)) (fun y => b (xy.1,y))) xy.2
    map_smul' := by intro c v; funext xy; exact congrFun ((u xy.1).toLinearEquiv.map_smul c (fun y => v (xy.1,y))) xy.2 }
  preserves_overlap := by
    intro v w; simp only [overlap,Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _
    exact (u x).preserves_overlap (fun y => v (x,y)) (fun y => w (x,y))

noncomputable def tensor (u : Unitary X) (t : Unitary Y) : Unitary (X × Y) :=
  (liftLeft u).comp (liftRight t)

def separate (v : State X) (w : State Y) : State (X × Y) := fun xy => v xy.1 * w xy.2

theorem tensor_apply (u : Unitary X) (t : Unitary Y) (v : State X) (w : State Y) :
    tensor u t (separate v w) = separate (u v) (t w) := by
  have h : liftLeft (Y:=Y) u (separate v w) = separate (u v) w := by
    funext x; rw [liftLeft_apply]
    change (u (fun i => v i*w x.2)) x.1 = _
    have hfun : (fun i => v i*w x.2) = w x.2 • v := by funext i; exact mul_comm _ _
    rw [hfun,u.toLinearEquiv.map_smul]
    exact mul_comm _ _
  change liftRight t (liftLeft u _) = _
  rw [h]; funext y; rw [liftRight_apply]
  exact congrFun (t.toLinearEquiv.map_smul (u v y.1) w) y.2

noncomputable def replicate (u : Unitary X) : (n : ℕ) → Unitary (Fin n → X)
  | 0 => Unitary.identity
  | n+1 => reindex (Fin.consEquiv (fun _ : Fin (n+1) => X)) (tensor u (replicate u n))

noncomputable def plane (v : State X) (n : ℕ) (x : Fin n → X) : ℂ := ∏ i,v (x i)

theorem replicate_plane (u : Unitary X) (v : State X) (n : ℕ) :
    replicate u n (plane v n) = plane (u v) n := by
  induction n with
  | zero => funext x; simp [plane,replicate,Unitary.identity]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
    have h (w : State X) : (fun xy => plane w (n+1) (e xy)) = separate w (plane w n) := by
      funext xy
      simp [plane,Fin.prod_univ_succ,e,Fin.consEquiv,separate]
    funext x; change tensor u (replicate u n) (fun xy => plane v (n+1) (e xy)) (e.symm x) = _
    rw [h,tensor_apply,ih,←h (u v)]
    exact congrArg _ (e.apply_symm_apply x)

variable {A : Type*} [Fintype A] [Nonempty A]
private local instance : NeZero (searchDimension A) := ⟨(QuantumPaddedExecution.sourceDimension_pos _).ne'⟩
private local instance : NeZero (searchCap A) := ⟨searchCap_pos.ne'⟩

noncomputable def grover (p : A → Bool) : Unitary (SearchBasis A) :=
  let u := NativeSearchReflection.uniform A
  ((phaseUnit (searchMark p)).comp u.inverse).comp
    ((phaseUnit (fun z : SearchBasis A => decide (z ≠ (0,0)))).comp u)

theorem grover_step (p : A → Bool) (v : State (SearchBasis A)) :
    grover p v = step uniformSource (searchMark p) v := by
  let u := NativeSearchReflection.uniform A
  have h (w : State (SearchBasis A)) :
      phaseUnit (fun z : SearchBasis A => decide (z ≠ (0,0))) w = zeroPhase (0,0) w := by
    funext x; by_cases hx : x=(0,0) <;> simp [phaseUnit,phaseFlip,zeroPhase,hx]
  change u (phaseUnit _ (u.inverse (phaseFlip (searchMark p) v))) = _
  rw [h,reflection_from_preparation,NativeSearchReflection.uniform_zero]; rfl

noncomputable def ticketUniform : Unitary (Fin (searchCap A)) :=
  uniformUnitary (Nat.log2 (16*(Nat.sqrt (Fintype.card A)+1)))

noncomputable def initial : State (TicketSpace A) :=
  separate (ket (0 : Fin (searchCap A))) (ket ((0,0):SearchBasis A))

noncomputable def scheduled (p : A → Bool) : ℕ → Unitary (TicketSpace A)
  | 0 => tensor ticketUniform (NativeSearchReflection.uniform A)
  | k+1 => (scheduled p k).comp (controlled (fun j : Fin (searchCap A) =>
      if k < j.val then grover p else Unitary.identity))

theorem stage (p : A → Bool) (k : ℕ) (j : Fin (searchCap A)) (x : SearchBasis A) :
    scheduled p k initial (j,x) =
      run uniformSource (searchMark p) (min k j.val) x / (Real.sqrt (searchCap A):ℂ) := by
  let c := (Real.sqrt (searchCap A):ℂ)⁻¹
  induction k generalizing j x with
  | zero =>
    rw [scheduled,initial,tensor_apply,NativeSearchReflection.uniform_zero]
    have hu : ticketUniform (A:=A) (ket 0) = fun _ => c := uniformUnitary_zero _
    rw [hu]; simp [separate,run,c,div_eq_mul_inv,mul_comm]
  | succ k ih =>
    let old := fun z : SearchBasis A => scheduled p k initial (j,z)
    have ho : old = c • run uniformSource (searchMark p) (min k j.val) := by
      funext i; change scheduled p k initial (j,i) = _; rw [ih]; simp [c,div_eq_mul_inv,mul_comm]
    change ((if k<j.val then grover p else Unitary.identity) old) x = _
    rw [ho]
    by_cases hk : k<j.val
    · rw [ite_eq_left hk,min_eq_left hk.le,min_eq_left (by omega : k+1≤j.val)]
      rw [(grover p).toLinearEquiv.map_smul,grover_step]
      change c * _ = _; unfold c; rw [run,div_eq_mul_inv,mul_comm]
    · rw [ite_eq_right hk,min_eq_right (by omega),min_eq_right (by omega)]
      change c * _ = _; unfold c; rw [div_eq_mul_inv,mul_comm]

noncomputable def circuit (p : A → Bool) := scheduled p (searchCap A)

theorem circuit_prepares (p : A → Bool) : circuit p initial = ticketState p := by
  funext z; rw [circuit,stage,min_eq_right z.1.isLt.le]; rfl

noncomputable def searchCopies {b : ℕ} (rd : A → Option (BitVec b)) (t : ℕ) :=
  replicate (circuit (addressMark rd)) t

theorem copies_prepare {b : ℕ} (rd : A → Option (BitVec b)) (t : ℕ) :
    searchCopies rd t (plane initial t) = trials rd t := by
  rw [searchCopies,replicate_plane,circuit_prepares]; rfl

end PESS.PaperWindowSearchCircuit
