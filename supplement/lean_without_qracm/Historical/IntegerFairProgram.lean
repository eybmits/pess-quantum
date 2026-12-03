import Historical.IntegerRankControl
import Historical.BirthdayPrimes
import Mathlib.Data.Finset.Sort

/-! A finite output-producing program of bounded fair-bit rank draws. One
timeout discards this run. A vector of length k consumes k ranks. -/
namespace PESS.IntegerFairProgram
open DenseBin DenseAlgorithmLaw DenseAlgorithmRejection DenseAlgorithmTape PrimeHash IntegerRankControl
open scoped BigOperators

inductive Program (A : Type) : ℕ → Type where
  | ret (x : A) : Program A 0
  | rank (m : ℕ) (pos : 0<m) {d : ℕ} (next : Fin m → Program A d) : Program A (d+1)

noncomputable section
open Classical

variable {A : Type} [Fintype A]

def idealLaw : {d : ℕ} → Program A d → Law A
  | _, .ret x => pureLaw x
  | _, .rank m pos next =>
    letI : NeZero m := ⟨pos.ne'⟩
    bindLaw (uniformLaw (Fin m)) (fun i => idealLaw (next i))

def fairLaw (calls : ℕ) : {d : ℕ} → Program A d → Law (Option A)
  | _, .ret x => pureLaw (some x)
  | _, .rank m _ next =>
    bindLaw (rankLaw m (rejectionCap calls)) (fun o => match o with
      | none => pureLaw none | some i => fairLaw calls (next i))

def objective (f : A → Set.Icc (0:ℝ) 1) : {d : ℕ} → Program A d → Choice d
  | _, .ret x => .stop (f x)
  | _, .rank (m+1) _ next => .choose m (fun i => objective f (next i))

theorem ideal_objective {d : ℕ} (p : Program A d) (f : A → Set.Icc (0:ℝ) 1) :
    ideal (objective f p) = (idealLaw p).expect (fun x => (f x).val) := by
  induction p with
  | ret x => simp [objective,ideal,idealLaw,pure_expect]
  | rank m pos next ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [objective,ideal,idealLaw,bind_expect]
      exact congrArg (uniformLaw (Fin (m+1))).expect (funext ih)

def score (f : A → Set.Icc (0:ℝ) 1) : Option A → ℝ
  | none => 0
  | some a => (f a).val

theorem fair_objective (calls : ℕ) {d : ℕ} (p : Program A d) (f : A → Set.Icc (0:ℝ) 1) :
    bounded calls (objective f p) = (fairLaw calls p).expect
      (score f) := by
  induction p with
  | ret x => simp [objective,bounded,fairLaw,pure_expect,score]
  | rank m pos next ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [objective,bounded,fairLaw,bind_expect]
      apply congrArg (rankLaw (m+1) (rejectionCap calls)).expect
      funext o
      cases o with
      | none => symm; apply pure_expect
      | some i => exact ih i

theorem loss (calls : ℕ) {d : ℕ} (p : Program A d) (f : A → Set.Icc (0:ℝ) 1) :
    (idealLaw p).expect (fun x => (f x).val) - (fairLaw calls p).expect
      (score f)
      ≤ (d:ℝ)/(32*(calls+1)) := by
  simpa only [ideal_objective,fair_objective] using (deficiency calls (objective f p))

theorem uniform_equiv {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (e : X ≃ Y) (f : Y → ℝ) : (uniformLaw X).expect (fun x => f (e x))=(uniformLaw Y).expect f := by
  simp only [Law.expect,uniformLaw,Fintype.card_congr e]
  exact e.sum_comp (fun y => (1/(Fintype.card Y:ℝ))*f y)

theorem uniform_prod {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X×Y → ℝ) : (uniformLaw (X×Y)).expect f =
      (uniformLaw X).expect fun x => (uniformLaw Y).expect fun y => f (x,y) := by
  simp only [Law.expect,uniformLaw,Fintype.card_prod,Fintype.sum_prod_type,Nat.cast_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

def prime {d : ℕ} (s : Finset ℕ) (pos : s.Nonempty) (next : s → Program A d) : Program A (d+1) :=
  .rank s.card (Finset.card_pos.mpr pos) (fun i => next ((s.orderIsoOfFin rfl) i))

theorem prime_expect {d : ℕ} (s : Finset ℕ) [Nonempty s] (next : s → Program A d) (f : A → ℝ) :
    (idealLaw (prime s (Finset.nonempty_coe_sort.mp inferInstance) next)).expect f =
      (uniformLaw s).expect fun x => (idealLaw (next x)).expect f := by
  let : NeZero s.card := ⟨(Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp inferInstance)).ne'⟩
  dsimp only [prime,idealLaw]
  rw [bind_expect]
  exact uniform_equiv (s.orderIsoOfFin rfl).toEquiv (fun x => (idealLaw (next x)).expect f)

def vector (m : ℕ) (pos : 0<m) {d : ℕ} : (k : ℕ) → ((Fin k → Fin m) → Program A d) → Program A (d+k)
  | 0, next => next (fun i => Fin.elim0 i)
  | k+1, next => .rank m pos fun x => vector m pos k fun tail => next (Fin.cons x tail)

theorem vector_expect (m : ℕ) [NeZero m] {d : ℕ} (k : ℕ)
    (next : (Fin k → Fin m) → Program A d) (f : A → ℝ) :
    (idealLaw (vector m (NeZero.pos m) k next)).expect f =
      (uniformLaw (Fin k → Fin m)).expect fun x => (idealLaw (next x)).expect f := by
  induction k with
  | zero =>
    have uniq {X : Type} [Fintype X] [Unique X] (g : X → ℝ) :
        (uniformLaw X).expect g=g default := by simp [Law.expect,uniformLaw]
    rw [uniq]
    exact congrArg (fun z => (idealLaw (next z)).expect f) (Subsingleton.elim _ _)
  | succ k ih =>
    simp only [vector,idealLaw,bind_expect]
    simp only [ih]
    refine (uniform_prod (X:=Fin m) (Y:=Fin k → Fin m)
      (fun xt => (idealLaw (next (Fin.cons xt.1 xt.2))).expect f)).symm.trans ?_
    exact uniform_equiv (Fin.consEquiv (fun _ : Fin (k+1) => Fin m)) (fun x => (idealLaw (next x)).expect f)

end
end PESS.IntegerFairProgram
