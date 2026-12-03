import Historical.WindowSearchCircuit

/-! Reversible recovery of an injective half-word from its residue. A
compressed address decoder must be sound and covered on occupied sectors.
The construction uses the same unitary on every coherent branch and
reverses its search scratch. Marking and validation are explicitly
parameterized by the decoder; their synthesis costs are separate. -/
set_option maxRecDepth 2000
namespace PESS.PaperWindowRecovery
open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumHadamard SearchExecution
open PaperWindowErasure PaperWindowTickets PaperWindowSearchCircuit

local instance (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {A Q X : Type*} [Fintype A] [Nonempty A] [Fintype Q] [Fintype X] {b : ℕ}

noncomputable def permutation (e : X ≃ X) : Unitary X :=
  QuantumQFT.ofMassPreservingEquiv {
    toFun := QuantumCleanCircuit.permutationState e
    invFun := QuantumCleanCircuit.permutationState e.symm
    left_inv := QuantumCleanCircuit.permutationState_inverse e
    right_inv := QuantumCleanCircuit.permutationState_inverse e.symm
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  } (QuantumCleanCircuit.permutationState_mass e)

noncomputable def eraseCircuit (rd : A → Option (BitVec b)) (t : ℕ) :
    Unitary ((Fin t → TicketSpace A) × BitVec b) :=
  let u := searchCopies rd t
  ((liftLeft u).comp (permutation (copyWord (readTrials rd t)))).comp (liftLeft u.inverse)

noncomputable def recovery (rd : Q → A → Option (BitVec b)) (t : ℕ) :=
  controlled (fun k => eraseCircuit (rd k) t)

noncomputable def input (amp : Q → ℂ) (want : Q → BitVec b) (t : ℕ) :
    State (Q × ((Fin t → TicketSpace A) × BitVec b)) :=
  fun p => amp p.1 * withWord (plane initial t) (want p.1) p.2

theorem recovery_apply (amp : Q → ℂ) (want : Q → BitVec b) (t : ℕ)
    (rd : Q → A → Option (BitVec b)) :
    recovery rd t (input amp want t) =
      erasedSectors amp (fun k => searchCopies (rd k) t)
        (fun k => readTrials (rd k) t) (plane initial t) want := by
  funext z
  change (eraseCircuit (rd z.1) t) (amp z.1 • withWord (plane initial t) (want z.1)) z.2 = _
  rw [(eraseCircuit (rd z.1) t).toLinearEquiv.map_smul]
  rfl

theorem after_recovery {amp : Q → ℂ} (unit : mass amp=1) (want : Q → BitVec b)
    (t : ℕ) (rd : Q → A → Option (BitVec b))
    (sound : ∀k,amp k≠0 → ∀x u, rd k x=some u → u=want k)
    (cover : ∀k,amp k≠0 → ∃x,rd k x=some (want k))
    (op : Unitary (Q × ((Fin t → TicketSpace A) × BitVec b))) :
    mass (op (recovery rd t (input amp want t)) -
      op (cleanSectors amp (plane initial t))) ≤ 2*(3/4:ℝ)^t := by
  rw [recovery_apply]
  apply after_QFT unit
  intro k h
  rw [copies_prepare]
  exact pointwise_error _ _ _ (sound k h) (cover k h)

theorem precision (ell : ℕ) : 2*(3/4:ℝ)^(20*(ell+1)) ≤ (1/64:ℝ)^ell := by
  rw [pow_mul]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ (3/4:ℝ)^20)
    (by norm_num : (3/4:ℝ)^20 ≤ 1/64) (ell+1)
  rw [show (1/64:ℝ)^(ell+1)=(1/64:ℝ)^ell*(1/64) by rw [pow_succ]] at h
  have hm := pow_nonneg (by norm_num : (0:ℝ)≤1/64) ell
  linarith

/-- Number of conditional Grover stages in all the forward and reverse
search copies. Each stage uses at most one call to the address marker,
irrespective of the number of iteration tickets. The separate XOR of
`readTrials` checks at most one address per copy. -/
theorem guarded_stages (t : ℕ) :
    ((2*t*searchCap A : ℕ):ℝ) ≤ 64*t*Real.sqrt (Fintype.card A) := by
  push_cast
  have h := mul_le_mul_of_nonneg_left (search_cap_bound (X:=A)) (show (0:ℝ)≤2*t by positivity)
  linarith

variable {q : ℕ} [NeZero q] {U V : Type*} [Fintype U] [Fintype V] [Nonempty V]

noncomputable def halfAmp (a : U → ZMod q) (b : V → ZMod q) (s : Bool × ZMod q) : ℂ :=
  (((Real.sqrt ((Fintype.card U:ℝ)+Fintype.card V):ℂ)⁻¹) •
      (if s.1 then ExcessFourier.profile b else ExcessFourier.profile a)) s.2

noncomputable def halfFourier : Unitary (Bool × ZMod q) :=
  liftRight QuantumQFT.inverseFourierUnitary.inverse

omit [Nonempty V] in
private theorem half_transform (a : U → ZMod q) (b : V → ZMod q) (z : Bool × ZMod q) :
    halfFourier (halfAmp a b) z = PaperWindowHalves.before a b (z,false) := by
  exact (PaperWindowHalves.prepared_qft a b z.1 z.2).symm

theorem halfAmp_mass (a : U → ZMod q) (b : V → ZMod q)
    (ha : Function.Injective a) (hb : Function.Injective b) : mass (halfAmp a b)=1 := by
  rw [← (halfFourier (q:=q)).mass_preserved (halfAmp a b),←PaperWindowHalves.before_normalized a b ha hb]
  unfold mass
  rw [Fintype.sum_prod_type (f:=fun z : (Bool × ZMod q) × Bool => Complex.normSq _)]
  simp only [Fintype.sum_bool,PaperWindowHalves.before,ite_true,Complex.normSq_zero,
    Bool.false_eq_true,ite_false,zero_add,half_transform]

noncomputable def idealHalf {ι : ℕ} (a : U → ZMod q) (b : V → ZMod q) (v : State X) :
    State ((Bool × ZMod q) × (X × BitVec ι)) :=
  cleanSectors (b:=ι) (fun s => PaperWindowHalves.before a b (s,false)) v

/-- After actual controlled search, XOR and reversal, the forward QFT
has the exact half-frequency amplitudes up to squared error 2^(-6 ell).
The two halves may use the same address type with invalid padding. -/
theorem half_QFT {w : ℕ} (a : U → ZMod q) (b : V → ZMod q)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (want : Bool × ZMod q → BitVec w) (rd : Bool × ZMod q → A → Option (BitVec w))
    (sound : ∀k,halfAmp a b k≠0 → ∀x u,rd k x=some u → u=want k)
    (cover : ∀k,halfAmp a b k≠0 → ∃x,rd k x=some (want k)) (ell : ℕ) :
    let t := 20*(ell+1)
    mass ((liftLeft halfFourier) (recovery rd t (input (halfAmp a b) want t)) -
      idealHalf a b (plane (initial (A:=A)) t)) ≤ (1/64:ℝ)^ell := by
  intro t
  have hh := after_recovery (halfAmp_mass a b ha hb) want t rd sound cover (liftLeft halfFourier)
  have he : liftLeft halfFourier (cleanSectors (b:=w) (halfAmp a b) (plane (initial (A:=A)) t)) =
      idealHalf a b (plane (initial (A:=A)) t) := by
    funext z
    rw [liftLeft_apply]
    change (halfFourier (fun i => halfAmp a b i * _)) z.1 = _
    have hs : (fun i => halfAmp a b i * withWord (plane (initial (A:=A)) t) (0:BitVec w) z.2) =
      withWord (plane (initial (A:=A)) t) (0:BitVec w) z.2 • halfAmp a b := by funext i; exact mul_comm _ _
    rw [hs,halfFourier.toLinearEquiv.map_smul]
    change _ * halfFourier (halfAmp a b) z.1 = _
    rw [half_transform]; exact mul_comm _ _
  rw [he] at hh
  exact hh.trans (precision ell)

end PESS.PaperWindowRecovery
