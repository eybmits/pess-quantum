import Historical.IntegerFairProgram
import PESS.QuantumUniformSolver

/-! Fixed-depth composition and finite retries for physical rank programs.
Unused slots may read dummy ranks of cardinality one. A timeout always
returns failure and is included in the probability estimate. -/
namespace PESS.IntegerFairProgram
open DenseBin DenseAlgorithmLaw DenseAlgorithmTape ProbabilisticControl
open DenseAlgorithmRejection QuantumUniformSolver PrimeHash
noncomputable section
open Classical

variable {A B : Type}

def bind {e : ℕ} (f : A → Program B e) : {d : ℕ} → Program A d → Program B (e+d)
  | _, .ret x => f x
  | _, .rank m h next => .rank m h fun i => bind f (next i)

theorem bind_mean [Fintype A] [Fintype B] {e d : ℕ} (p : Program A d) (f : A → Program B e) (g : B → ℝ) :
    (idealLaw (bind f p)).expect g=(idealLaw p).expect fun a => (idealLaw (f a)).expect g := by
  induction p with
  | ret a => simp [bind,idealLaw,pure_expect]
  | rank m h next ih =>
    simp only [bind,idealLaw,bind_expect]
    let : NeZero m := ⟨h.ne'⟩
    exact congrArg (uniformLaw (Fin m)).expect (funext ih)

def mapped (f : A → B) : {d : ℕ} → Program A d → Program B d
  | _,.ret x => .ret (f x)
  | _,.rank m pos next => .rank m pos fun i => mapped f (next i)

theorem mapped_mean [Fintype A] [Fintype B] {d : ℕ} (p : Program A d) (f : A → B) (g : B → ℝ) :
    (idealLaw (mapped f p)).expect g = (idealLaw p).expect (fun a => g (f a)) := by
  induction p with
  | ret a => simp only [mapped,idealLaw,pure_expect]
  | rank m pos next ih =>
    simp only [mapped,idealLaw,bind_expect]
    let : NeZero m := ⟨pos.ne'⟩
    exact congrArg (uniformLaw (Fin m)).expect (funext ih)

def dummy (a : A) : (d : ℕ) → Program A d
  | 0 => .ret a
  | d+1 => .rank 1 (by decide) fun _ => dummy a d

theorem dummy_mean [Fintype A] (a : A) (d : ℕ) (f : A → ℝ) : (idealLaw (dummy a d)).expect f=f a := by
  induction d with
  | zero => simp [dummy,idealLaw,pure_expect]
  | succ d ih => simp only [dummy,idealLaw,bind_expect,ih,Law.expect_const]

def pad {d : ℕ} (p : Program A d) (k : ℕ) (h : d≤k) : Program A k :=
  (Nat.sub_add_cancel h) ▸ bind (fun a => dummy a (k-d)) p

theorem pad_mean [Fintype A] {d k : ℕ} (p : Program A d) (h : d≤k) (f : A → ℝ) :
    (idealLaw (pad p k h)).expect f=(idealLaw p).expect f := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [pad]
  have transport (j i : ℕ) (h : i=j) (v : Program A i) :
      (idealLaw (h ▸ v)).expect f=(idealLaw v).expect f := by subst j; rfl
  rw [transport,bind_mean]
  simp only [dummy_mean]

def repeatDepth (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => repeatDepth d t+d

theorem repeat_count (d t : ℕ) : repeatDepth d t=d*t := by
  induction t <;> simp [repeatDepth,Nat.mul_succ, *]

def retry {d : ℕ} (p : Program (Option A) d) : (t : ℕ) → Program (Option A) (repeatDepth d t)
  | 0 => .ret none
  | t+1 => bind (fun o => match o with | some a => dummy (some a) (repeatDepth d t) | none => retry p t) p

theorem retry_exact [Fintype A] {d : ℕ} (p : Program (Option A) d) (t : ℕ) :
    idealLaw (retry p t)=retryLaw (idealLaw p) t := by
  apply law_eq_of_expect
  intro f
  induction t with
  | zero =>
    simp only [retry,idealLaw,pure_expect]
    simp [retryLaw,retryWeight,Law.expect,Fintype.sum_option]
  | succ t ih =>
    simp only [retry,repeatDepth,bind_mean,retry_expect_succ]
    apply congrArg (idealLaw p).expect
    funext o
    cases o with
    | none => exact ih
    | some a => exact dummy_mean .. 

def flatten [Fintype A] {d : ℕ} (p : Program (Option A) d) (calls : ℕ) : Law (Option A) :=
  mapLaw (fairLaw calls p) Option.join

theorem wins [Fintype A] {d : ℕ} (p : Program (Option A) d) (calls : ℕ) (room : d≤calls)
    (won : (2:ℝ)/3 ≤ success (idealLaw p)) : (2:ℝ)/3 ≤ success (retryLaw (flatten p calls) 2) := by
  let f (o : Option A) : Set.Icc (0:ℝ) 1 := ⟨if o.isSome then 1 else 0,by split <;> norm_num⟩
  have L := loss calls p f
  have id : (idealLaw p).expect (fun x => (f x).val)=success (idealLaw p) := (success_expect _).symm
  have bo : (fairLaw calls p).expect (score f) =
      success (flatten p calls) := by
    rw [success_expect,flatten,DenseAlgorithmLaw.map_expect]
    apply congrArg (fairLaw calls p).expect
    funext o
    cases o <;> rfl
  rw [id,bo] at L
  have lossLe : (d:ℝ)/(32*((calls:ℝ)+1)) ≤ 1/32 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have : (d:ℝ)≤calls := by exact_mod_cast room
    linarith
  have half : (1:ℝ)/2 ≤ success (flatten p calls) := by linarith
  have low := attempt_sum_some (flatten p calls)
  change success _ = _ at low
  have q := (flatten p calls).weight_nonneg none
  have halfFail : (flatten p calls).weight none ≤ 1/2 := by linarith
  rw [success,attempt_sum_some,retry_failure]
  have p₂ := pow_le_pow_left₀ q halfFail 2
  linarith

/-- Finite-rank rejection can delete outcomes, but cannot introduce a
positive-weight value absent from the ideal rank program. -/
theorem support [Fintype A] (calls : ℕ) {d : ℕ} (p : Program A d) (a : A)
    (hz : (idealLaw p).weight a=0) : (fairLaw calls p).weight (some a)=0 := by
  induction p with
  | ret x =>
    have ne : x≠a := by intro e; subst a; simp [idealLaw,pureLaw] at hz
    simp [fairLaw,pureLaw,ne]
  | rank m pos next ih =>
    let : NeZero m := ⟨pos.ne'⟩
    have htotal : (∑ i, (uniformLaw (Fin m)).weight i*(idealLaw (next i)).weight a)=0 := hz
    have each (i : Fin m) : (idealLaw (next i)).weight a = 0 := by
      have nonneg (j : Fin m) := mul_nonneg ((uniformLaw (Fin m)).weight_nonneg j) ((idealLaw (next j)).weight_nonneg a)
      have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp htotal i (Finset.mem_univ i)
      have hp : 0 < (uniformLaw (Fin m)).weight i := by simp [uniformLaw,Fintype.card_fin]; positivity
      exact (mul_eq_zero.mp he).resolve_left hp.ne'
    simp only [fairLaw,bindLaw]
    apply Finset.sum_eq_zero
    intro o _
    cases o with
    | none => simp [pureLaw]
    | some i => simp [ih i (each i)]

theorem flatten_support [Fintype A] (calls : ℕ) {d : ℕ} (p : Program (Option A) d) (a : A)
    (hz : (idealLaw p).weight (some a)=0) : (flatten p calls).weight (some a)=0 := by
  apply map_weight_zero_of_support
  intro o eq
  cases o with
  | none => contradiction
  | some z =>
    change z=some a at eq
    subst z
    exact support calls p _ hz

end
end PESS.IntegerFairProgram
