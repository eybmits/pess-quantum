import Analysis.QRACMModularExecution
import Analysis.QRACMNear

/-! Feed the computed near-case modular key to the prepared-factor modular
solver and lift its two measured subsets back to original input indices. -/
namespace PESS.QRACMNearExecution
open DenseBin DenseAlgorithmLaw AlgorithmComposition IntegerStructure IntegerPermutation
open IntegerKey
open scoped BigOperators
noncomputable section

def signed {m : ℕ} (a : Fin m → ℕ) := List.ofFn (fun i => (a i:ℤ))

def index {m : ℕ} (a : Fin m → ℕ) : Fin (signed a).length ↪ Fin m :=
  (finCongr List.length_ofFn).toEmbedding

private theorem residue {m : ℕ} (a : Fin m → ℕ) (q : ℕ) [NeZero q]
    (s : Finset (Fin (signed a).length)) :
    ((value a (s.map (index a)) : ℕ) : ZMod q) = ∑ i ∈ s, ((signed a).get i : ZMod q) := by
  rw [value,Finset.sum_map,Nat.cast_sum]
  simp [index,signed,List.get_eq_getElem]
  rfl

def modular {m : ℕ} (a : Fin m → ℕ) (q : ℕ) [NeZero q] (fits : q < 2^m) :
    Law (Option (Finset (Fin m) × Finset (Fin m))) :=
  push (QRACMModularExecution.run q (signed a) (by simpa [signed] using fits))
    (fun p => (p.1.map (index a),p.2.map (index a)))

private theorem modular_correct {m : ℕ} (a : Fin m → ℕ) (q : ℕ) [NeZero q] (fits : q < 2^m) :
    (2:ℝ)/3 ≤ success (modular a q fits) ∧ ∀ xy, ¬(xy.1≠xy.2 ∧ value a xy.1%q=value a xy.2%q) →
    (modular a q fits).weight (some xy) = 0 := by
  have H := QRACMModularExecution.signed_list q (signed a) (by simpa [signed] using fits)
  refine ⟨?_, ?_⟩
  · rw [modular,push_success]; exact H.1
  apply push_support _ _ _ _ H.2
  rintro ⟨s,t⟩ ⟨ne,eq⟩
  refine ⟨fun h => ne (Finset.map_injective _ h),?_⟩
  have hh : ((value a (s.map (index a)):ℕ):ZMod q) = (value a (t.map (index a)):ZMod q) :=
    (residue a q s).trans (eq.trans (residue a q t).symm)
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hh

variable {n : ℕ} (a : Fin n → ℕ) (promise : total a+1 < 2^n)
variable (hn : 15 ≤ n) (near : (distance (weights (sorted a) n))^5 ≤ (2:ℤ)^(4*n))

def run : Law (Option (Finset (Fin n) × Finset (Fin n))) :=
  let p := QRACMNear.plan a promise hn near
  letI : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  push (modular p.weights p.key.q p.key.fits) (fun u => p.key.liftPair u.1 u.2)

theorem correct :
    (2:ℝ)/3 ≤ success (run a promise hn near) ∧ ∀ xy, ¬(xy.1≠xy.2 ∧ value a xy.1=value a xy.2) →
    (run a promise hn near).weight (some xy) = 0 := by
  let p := QRACMNear.plan a promise hn near
  let : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  have h := modular_correct p.weights p.key.q p.key.fits
  constructor
  · rw [run,push_success]; exact h.1
  · apply push_support _ _ _ _ h.2
    exact fun xy good => p.key.valid xy.1 xy.2 good.1 good.2

end
end PESS.QRACMNearExecution
