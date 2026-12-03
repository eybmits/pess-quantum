import Historical.WindowRecovery

/-! Recover an original half-word. A raw compressed address can report an
arbitrary candidate. The explicit validation step tests its residue before
it enters the Grover marker. Covering an original input somewhere is the
only correctness hypothesis on raw addresses. -/
namespace PESS.PaperWindowValidated
open scoped BigOperators
open QuantumPreparation QuantumAmplification QuantumHadamard
open PaperWindowTickets PaperWindowSearchCircuit PaperWindowRecovery
variable {q : ℕ} [NeZero q] {T U V A : Type*} [Fintype A] [Nonempty A] {b : ℕ}

noncomputable def owner (key : T → ZMod q) (name : T → BitVec b) (r : ZMod q) : BitVec b := by
  classical
  exact if h : ∃ x,key x=r then name h.choose else 0

def check (key : T → ZMod q) (name : T → BitVec b) (r : ZMod q) (candidate : Option T) : Option (BitVec b) :=
  match candidate with
  | none => none
  | some x => if key x = r then some (name x) else none

omit [NeZero q] in
theorem owner_at (key : T → ZMod q) (name : T → BitVec b) (hinj : Function.Injective key) (x : T) :
    owner key name (key x)=name x := by
  classical
  have h : ∃z,key z=key x := ⟨x,rfl⟩
  rw [owner,dite_eq_left h,hinj h.choose_spec]

omit [NeZero q] in
theorem checked_sound (key : T → ZMod q) (name : T → BitVec b) (hinj : Function.Injective key)
    (r : ZMod q) (o : Option T) (z : BitVec b) (h : check key name r o=some z) :
    z=owner key name r := by
  cases o with
  | none => simp [check] at h
  | some x =>
    by_cases e : key x=r
    · subst r; simpa [check,owner_at _ _ hinj] using h.symm
    · simp [check,e] at h

def Covered (key : T → ZMod q) (raw : ZMod q → A → Option T) := ∀x, ∃i,raw (key x) i=some x

omit [NeZero q] [Fintype A] [Nonempty A] in
theorem checked_cover (key : T → ZMod q) (name : T → BitVec b) (hinj : Function.Injective key)
    (raw : ZMod q → A → Option T) (hc : Covered key raw) (x : T) :
    ∃i, check key name (key x) (raw (key x) i)=some (owner key name (key x)) := by
  obtain ⟨i,h⟩ := hc x
  exact ⟨i,by simp [h,check,owner_at _ _ hinj]⟩

section
variable [Fintype U] [Fintype V] [Nonempty V]
variable (left : U → ZMod q) (right : V → ZMod q) (nl : U → BitVec b) (nr : V → BitVec b)

noncomputable def original (s : Bool × ZMod q) := if s.1 then owner right nr s.2 else owner left nl s.2

def validated (rl : ZMod q → A → Option U) (rr : ZMod q → A → Option V) (s : Bool × ZMod q) (i : A) :=
  if s.1 then check right nr s.2 (rr s.2 i) else check left nl s.2 (rl s.2 i)

omit [NeZero q] in
private theorem occupied {Y : Type*} [Fintype Y] (f : Y → ZMod q) (r : ZMod q)
    (p : ExcessFourier.profile f r ≠ 0) : ∃ u,f u=r := by
  classical
  by_contra! h
  apply p
  simp [ExcessFourier.profile_eq_sum,h]

local instance (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

/-- A soundness hypothesis on the lookup algorithm is unnecessary once
the original key is checked and half-injectivity established. Raw coverage
is pointwise on the finite set of original half-words. -/
theorem half_QFT (hl : Function.Injective left) (hr : Function.Injective right)
    (rl : ZMod q → A → Option U) (rr : ZMod q → A → Option V)
    (cl : Covered left rl) (cr : Covered right rr) (ell : ℕ) :
    let t := 20*(ell+1)
    mass (liftLeft halfFourier (recovery (validated left right nl nr rl rr) t
          (input (halfAmp left right) (original left right nl nr) t)) -
      idealHalf left right (plane (initial (A:=A)) t)) ≤ (1/64:ℝ)^ell := by
  apply PaperWindowRecovery.half_QFT left right hl hr
  · rintro ⟨j,r⟩ _ i u
    cases j
    · exact checked_sound _ _ hl r _ u
    · exact checked_sound _ _ hr r _ u
  · rintro ⟨j,r⟩ h
    cases j
    · obtain ⟨x,rfl⟩ := occupied left r (by intro hz; exact h (by simp [halfAmp,hz]))
      exact checked_cover _ _ hl _ cl x
    · obtain ⟨x,rfl⟩ := occupied right r (by intro hz; exact h (by simp [halfAmp,hz]))
      exact checked_cover _ _ hr _ cr x

end
end PESS.PaperWindowValidated
