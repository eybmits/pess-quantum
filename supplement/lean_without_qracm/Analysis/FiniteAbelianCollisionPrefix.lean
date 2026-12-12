import Analysis.FiniteAbelianCoefficients

/-! Fix all digits after the first prefix exceeding the group order
to zero. This uses the full index type, so lifting back is pointwise. -/
namespace PESS.FiniteAbelianCollision
open scoped BigOperators
open FiniteAbelianExcess FiniteAbelianCoefficients
noncomputable section
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4000

variable {k m : ℕ} (q : Fin k → ℕ) [∀ j, NeZero (q j)]
variable (d : Fin m → ℕ) (a : ∀ i, Fin (d i) → Group q)

abbrev Digits (sizes : Fin m → ℕ) := ∀ i, Fin (sizes i)

def front (n : ℕ) (i : Fin m) : ℕ := if i.val < n then d i else 1

theorem front_succ (n : ℕ) (hn : n<m) :
    (∏ i, front d (n+1) i) = (∏ i, front d n i)*d ⟨n,hn⟩ := by
  let j : Fin m := ⟨n,hn⟩
  have E : ∀ i, front d (n+1) i = front d n i * (if j=i then d j else 1) := by
    intro i
    by_cases h : j=i
    · subst i
      simp [front,j]
    · have hne : i.val ≠ n := fun e => h (Fin.ext e.symm)
      rw [ite_eq_right h,mul_one]
      unfold front
      split <;> split <;> first | rfl | omega
  simp_rw [E,Finset.prod_mul_distrib]
  simp [j]

theorem positive_digits {Q : ℕ} (hp : Q<∏ i,d i) (i : Fin m) : 0<d i := by
  by_contra! h
  have H := Finset.prod_eq_zero (s:=Finset.univ) (f:=d) (Finset.mem_univ i) (Nat.eq_zero_of_le_zero h)
  omega

theorem prefix_exists (Q : ℕ) (_hq : 1≤Q) (hp : Q<∏ i,d i) :
    ∃ n, n≤m ∧ Q < ∏ i,front d n i := by
  refine ⟨m,le_rfl,?_⟩
  simpa only [front,Fin.isLt,ite_true] using hp

def cut (Q : ℕ) (hq : 1≤Q) (hp : Q<∏ i,d i) :=
  Nat.find (prefix_exists d Q hq hp)

theorem cut_bounds (Q : ℕ) (hq : 1≤Q) (hp : Q<∏ i,d i) :
    let e := front d (cut d Q hq hp)
    (∀ i, e i ≤ d i) ∧ Q < ∏ i,e i ∧ (∏ i,e i) ≤ Q*(∑ i,d i) := by
  have spec : cut d Q hq hp ≤ m ∧ Q < ∏ i,front d (cut d Q hq hp) i :=
    Nat.find_spec (prefix_exists d Q hq hp)
  refine ⟨fun i => ?_,spec.2,?_⟩
  · unfold front
    split
    · exact le_rfl
    · exact positive_digits d hp i
  cases h : cut d Q hq hp with
  | zero =>
    rw [h] at spec
    simp [front] at spec
    omega
  | succ n =>
    have hm : n<m := by omega
    have H := Nat.find_min (prefix_exists d Q hq hp) (show n < cut d Q hq hp by omega)
    rw [front_succ d n hm]
    exact Nat.mul_le_mul (le_of_not_gt fun h' => H ⟨hm.le,h'⟩)
      (Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨n,hm⟩ : Fin m)))

/-- Recompute the current prefix product by a scan of all list lengths.
Each digit contributes a comparison and a multiplication. Charge two
more operations for the threshold comparison and cursor advance. -/
def scan (Q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | t+1 =>
    let p := scan Q t
    (if Q < ∏ i, front d p.1 i then p.1 else t+1, p.2+(2*m+2))

theorem scan_result (Q : ℕ) (hq : 1≤Q) (hp : Q<∏ i,d i) (t : ℕ) :
    scan d Q t = (min (cut d Q hq hp) t, t*(2*m+2)) := by
  let c := cut d Q hq hp
  have H : c ≤ m ∧ Q < ∏ i, front d c i := Nat.find_spec (prefix_exists d Q hq hp)
  induction t with
  | zero => simp [scan]
  | succ t ih =>
    rw [scan,ih,Nat.succ_mul t (2*m+2)]
    by_cases h : c ≤ t
    · simp only [←show c = cut d Q hq hp from rfl,min_eq_left h,
        min_eq_left (h.trans (Nat.le_succ _)),ite_eq_left H.2]
    · have lt := lt_of_not_ge h
      have K := Nat.find_min (prefix_exists d Q hq hp) lt
      have N : ¬Q < ∏ i,front d t i := fun v => K ⟨by omega,v⟩
      simp only [←show c = cut d Q hq hp from rfl,min_eq_right lt.le,
        min_eq_right (Nat.succ_le_of_lt lt),ite_eq_right N]

theorem scan_cut (Q : ℕ) (hq : 1≤Q) (hp : Q<∏ i,d i) :
    (scan d Q m).1 = cut d Q hq hp := by
  rw [scan_result d Q hq hp]
  exact min_eq_left (Nat.find_spec (prefix_exists d Q hq hp)).1

variable (e : Fin m → ℕ) (le : ∀ i, e i ≤ d i)

def extend (x : Digits e) : Digits d := fun i => Fin.castLE (le i) (x i)
def restrictLists (i : Fin m) (x : Fin (e i)) : Group q := a i (Fin.castLE (le i) x)

theorem extend_inj : Function.Injective (extend d e le) := by
  intro x y he
  funext i
  exact Fin.ext (congrArg (fun z : Digits d => (z i).val) he)

omit [∀ j, NeZero (q j)] in
theorem extend_value (x : Digits e) :
    value d a (extend d e le x) = value e (restrictLists q d a e le) x := rfl

end
end PESS.FiniteAbelianCollision
