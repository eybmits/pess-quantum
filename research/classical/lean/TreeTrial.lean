import Tree
import Variance

/-!
# From positive mass to a returned pair of subsets

The analytic weights may ignore as many representations as desired.
Every positively weighted matrix must satisfy the local support and
type tests and solve the exact equation with a nonzero ternary total.
Its prescribed label has to equal the residues of its proper blocks.
No hypothesis about membership in any search list is used.
-/

namespace PESS.ClassicalTree
open PESS.ClassicalSurvival
noncomputable section

variable {t u : ℕ}

/-- The two support caps and the empirical entropy tests, before
any modular restrictions. -/
def shape : (k : ℕ) → Block t u k → Prop
  | 0, x => sparse x.1 ∧ sparse x.2
  | k+1, x => (shape k x.1 ∧ shape k x.2) ∧ passes (k+1) x

/-- All residues of a block agree with the given label assignment.
The recursion follows the actual position j of each node. -/
def residues (P : Input t u) : (k j : ℕ) → Block t u k → Prop
  | 0, j, x => agrees P 0 j x
  | k+1, j, x => (residues P k (2*j) x.1 ∧ residues P k (2*j+1) x.2) ∧ agrees P (k+1) j x

theorem valid_iff (P : Input t u) (k j : ℕ) (x : Block t u k) :
    valid P k j x ↔ shape k x ∧ residues P k j x := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [valid, shape, residues, ih, ih]
    exact ⟨fun ⟨⟨⟨⟨a,b⟩,⟨c,d⟩⟩,e⟩,f⟩ => ⟨⟨⟨a,c⟩,f⟩,⟨⟨b,d⟩,e⟩⟩,
           fun ⟨⟨⟨a,c⟩,f⟩,⟨⟨b,d⟩,e⟩⟩ => ⟨⟨⟨⟨a,b⟩,⟨c,d⟩⟩,e⟩,f⟩⟩

/-- The properties of typical exact solutions needed by the search. -/
def supported (P : Input t u) (x : Block t u 4) : Prop :=
  (shape 3 x.1 ∧ shape 3 x.2) ∧ wt P 4 x = 0 ∧ ternary (total 4 x) ∧ total 4 x ≠ 0

def prescribed (P : Input t u) (x : Block t u 4) : Prop :=
  residues P 3 0 x.1 ∧ residues P 3 1 x.2

def collision (P : Input t u) (x : Block t u 4) : Prop :=
  let d := total 4 x
  Disjoint (positions d 1) (positions d (-1)) ∧
  positions d 1 ≠ positions d (-1) ∧
  ∑ i ∈ positions d 1, P.a i = ∑ i ∈ positions d (-1), P.a i

theorem enters (P : Input t u) (C : ℕ) (x : Block t u 4)
    (hc : (root P).peak ≤ C) (hx : supported P x) (hl : prescribed P x) :
    x ∈ capped P C ∧ collision P x := by
  obtain ⟨⟨s₀,s₁⟩,he,ht⟩ := hx
  have hm := (mem_capped P C x).mpr
    ⟨hc, ⟨⟨(valid_iff P 3 0 x.1).mpr ⟨s₀, hl.1⟩,
            (valid_iff P 3 1 x.2).mpr ⟨s₁, hl.2⟩⟩, he⟩, ht⟩
  exact ⟨hm, recover P C x hm⟩

variable {A R L : Type} [Fintype R] [Fintype L]

/-- At each prefix a, use the same integer weights and moduli for all
labels. The index r can encode extra data besides the matrix. -/
structure Model (t u : ℕ) (T : Trial A R L) where
  input : A → Input t u
  read : L → ℕ → ℕ → ℕ
  matrix : R → Block t u 4
  cap : ℕ
  cap_eq : T.cap = (cap : ℝ)
  work_le : ∀ a l,
    ((root {input a with label := read l}).peak : ℝ) ≤ T.work a l
  exact_on_support : ∀ a r, 0 < T.w a r → supported (input a) (matrix r)
  label_on_support : ∀ a r, 0 < T.w a r →
    prescribed {input a with label := read (T.label a r)} (matrix r)

namespace Model

variable {T : Trial A R L} (M : Model t u T)

def run (a : A) (l : L) : Input t u := {M.input a with label := M.read l}

def succeeds (a : A) (l : L) : Prop :=
  ∃ x ∈ capped (M.run a l) M.cap, collision (M.run a l) x

theorem positive_hit (a : A) (l : L) (r : R) (hw : 0 < T.w a r)
    (hl : T.label a r = l) (hc : T.work a l ≤ T.cap) :
    M.matrix r ∈ capped (M.run a l) M.cap ∧ collision (M.run a l) (M.matrix r) := by
  subst l
  apply enters
  · rw [M.cap_eq] at hc
    exact_mod_cast (M.work_le a (T.label a r)).trans hc
  · exact M.exact_on_support a r hw
  · exact M.label_on_support a r hw

theorem success_iff (a : A) (l : L) :
    M.succeeds a l ↔ (capped (M.run a l) M.cap).Nonempty := by
  constructor
  · exact fun ⟨x,hx,_⟩ => ⟨x,hx⟩
  · exact fun ⟨x,hx⟩ => ⟨x,hx,recover _ _ _ hx⟩

theorem failure_event (a : A) (l : L) (h : ¬ M.succeeds a l) :
    T.cap < T.work a l ∨ ¬∃ r, 0 < T.w a r ∧ T.label a r = l := by
  rcases lt_or_ge T.cap (T.work a l) with hc | hc
  · exact Or.inl hc
  · right
    rintro ⟨r, hw, hl⟩
    exact h ⟨M.matrix r, M.positive_hit a l r hw hl hc⟩

theorem failure_le_miss (a : A) (l : L) :
    ind (¬ M.succeeds a l) ≤ miss (T.w a) (T.label a) (T.work a) T.cap l := by
  unfold miss
  by_cases h : ¬ M.succeeds a l
  · rw [ind_true h, ind_true (M.failure_event a l h)]
  · rw [ind_false h]
    exact ind_nonneg _


theorem empty_implies_miss (a : A) (l : L) (h : capped (M.run a l) M.cap = ∅) :
    miss (T.w a) (T.label a) (T.work a) T.cap l = 1 := by
  apply ind_true
  apply M.failure_event
  rw [M.success_iff, h]
  simp

variable [Fintype A]

def failure : ℝ := avg fun a => ∑ l, T.law a l * ind (¬ M.succeeds a l)

theorem failure_le : M.failure ≤ T.failure := by
  apply avg_mono
  intro a
  exact Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left (M.failure_le_miss a l) (T.law_pos a l)

theorem failure_bound [Nonempty L] [DecidableEq L] :
    M.failure ≤ T.lowMass + T.waste + T.second + T.overflow + T.drift :=
  M.failure_le.trans T.failure_bound

/-- On a product box, the same comparison applies pointwise after
deterministic decoding. Only prefixes with large raw mass are charged.
The right side is the quantity bounded by SixSeed.high_mass_bound. -/
theorem high_mass_le {B : Type} [Fintype B] (decode : B → L) :
    avg (fun x : A × B => ind (2 * T.τ ≤ T.raw x.1) *
        ind (¬ M.succeeds x.1 (decode x.2))) ≤
      avg (fun x : A × B => ind (2 * T.τ ≤ T.raw x.1) *
        miss (T.w x.1) (T.label x.1) (T.work x.1) T.cap (decode x.2)) :=
  avg_mono fun x => mul_le_mul_of_nonneg_left (M.failure_le_miss x.1 (decode x.2)) (ind_nonneg _)

end Model

set_option pp.fullNames true
#print axioms valid_iff
#print axioms enters
#print axioms Model.positive_hit
#print axioms Model.success_iff
#print axioms Model.failure_event
#print axioms Model.failure_le_miss
#print axioms Model.empty_implies_miss
#print axioms Model.failure_le
#print axioms Model.failure_bound
#print axioms Model.high_mass_le

end
end PESS.ClassicalTree
