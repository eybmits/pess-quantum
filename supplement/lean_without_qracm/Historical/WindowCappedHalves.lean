import Historical.WindowCappedCoverage

/-! Feed an independently repeated table builder to simultaneous coherent
erasure on the two halves. Each word need only be covered marginally. -/
namespace PESS.WindowCappedHalves
open DenseBin DenseAlgorithmTape DenseAlgorithmSampling WindowCappedCoverage
open PaperWindowValidated QuantumPreparation QuantumAmplification QuantumHadamard
open PaperWindowRecovery PaperWindowSearchCircuit PaperWindowTickets
open scoped BigOperators

section
variable {S U V A : Type} [Fintype S] [DecidableEq S]
variable {q b : ℕ} [NeZero q] [Fintype U] [Fintype V] [Nonempty V] [Fintype A] [Nonempty A]
variable (left : U → ZMod q) (right : V → ZMod q) (nl : U → BitVec b) (nr : V → BitVec b)
variable (rl : S → ZMod q → A → Option U) (rr : S → ZMod q → A → Option V)

def readAt {T : Type} (raw : S → ZMod q → A → Option T) {n : ℕ} (seeds : Tape S n)
    (r : ZMod q) (a : Fin n × A) := raw (select seeds a.1) r a.2

/-- Error is the squared Hilbert norm of the actual coherent recovery and QFT
against ideal half preparation with the search workspace reset. -/
noncomputable def error {n : ℕ} (seeds : Tape S (n+1)) (ell : ℕ) :=
  let t := 20*(ell+1)
  let rd := validated left right nl nr (readAt rl seeds) (readAt rr seeds)
  mass (liftLeft halfFourier (recovery rd t
      (input (halfAmp left right) (original left right nl nr) t)) -
    idealHalf left right (plane (initial (A:=Fin (n+1) × A)) t))

/-- Joint probability of small error after the tables are drawn. The same
fixed table tape applies to every amplitude of either original half. -/
theorem coherent_coverage (p : Law S) (n ell : ℕ) (ε : ℝ)
    (hl : Function.Injective left) (hr : Function.Injective right)
    (cl : ∀ x, 1-ε ≤ p.mass (fun s => ∃i, rl s (left x) i=some x))
    (cr : ∀ x, 1-ε ≤ p.mass (fun s => ∃i, rr s (right x) i=some x)) :
    1-((Fintype.card U:ℝ)+Fintype.card V)*ε^(n+1) ≤
      (tapeLaw p (n+1)).mass (fun t => error left right nl nr rl rr t ell ≤ (1/64:ℝ)^ell) := by
  classical
  let hit : U ⊕ V → S → Prop := Sum.elim
    (fun x s => ∃i, rl s (left x) i=some x) (fun x s => ∃i, rr s (right x) i=some x)
  have per : ∀ x,1-ε≤p.mass (hit x) := fun x => Sum.recOn x cl cr
  have both := all_words p hit (n+1) ε per
  rw [Fintype.card_sum,Nat.cast_add] at both
  apply both.trans (mass_mono _ _ _ ?_)
  intro t good
  apply PaperWindowValidated.half_QFT left right nl nr hl hr
  · intro x
    obtain ⟨i,j,h⟩ := good (Sum.inl x)
    exact ⟨(i,j),h⟩
  · intro x
    obtain ⟨i,j,h⟩ := good (Sum.inr x)
    exact ⟨(i,j),h⟩

end
end PESS.WindowCappedHalves
