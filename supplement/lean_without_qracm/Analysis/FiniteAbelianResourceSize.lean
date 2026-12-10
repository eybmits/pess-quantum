import Analysis.FiniteAbelianNativeAngles
import PESS.NumericSamplerResources

/-! Polynomial envelopes use the binary lengths of the group orders and the
total number of explicitly listed elements. The product orders and the
number of combinations enter only through their logarithms. -/
namespace PESS.FiniteAbelianResourceSize
open scoped BigOperators
open FiniteAbelianArithmetic FiniteAbelianCompiledCoefficient FiniteAbelianCoefficients RawNumeric
open CoreResourceExecution
noncomputable section
set_option maxHeartbeats 1500000
variable {k m : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)] (d : Fin m → ℕ) (a : ∀ i,Fin (d i) → Group q)

def length := k+m+(∑ i,(q i).size)+(∑ i,d i)+16

private theorem product_le_power {h : ℕ} (f b : Fin h → ℕ) (hf : ∀ i,f i≤2^(b i)) :
    ∏ i,f i ≤ 2^(∑ i,b i) := by
  rw [←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun i _ => hf i)

omit [∀ i,NeZero (q i)] in
theorem sizes : (∏ i,q i) ≤ 2^(length q d) ∧ (∏ i,d i) ≤ 2^(length q d) := by
  constructor
  · exact (product_le_power q (fun i => (q i).size) (fun i => (Nat.lt_size_self _).le)).trans
      (Nat.pow_le_pow_right (by decide) (by unfold length; omega))
  · exact (product_le_power d d (fun i => (Nat.lt_two_pow_self (n:=d i)).le)).trans
      (Nat.pow_le_pow_right (by decide) (by unfold length; omega))

omit [∀ i,NeZero (q i)] in
private theorem digits_bound (i : Fin k) : q i≤2^(length q d) := by
  have ha := Finset.single_le_sum (f:=fun i => (q i).size) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
  exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by unfold length; omega))

theorem scalar_unit (n : ℕ) : scalarBits (Scalar.constant (mkRat 1 n))≤n.size+2 := by
  cases n with
  | zero => decide
  | succ n =>
    simp [scalarBits,Scalar.constant,Rat.num_mkRat,Rat.den_mkRat]

private theorem product_width (R : Fin k → ℕ) (p t : ℕ) (xs : List (Expr k))
    (h : ∀ x∈xs,x.width R≤t) : (product p xs).width R ≤ xs.length*(t+p+3)+3 := by
  induction xs with
  | nil => change 3 ≤ 0*(t+p+3)+3; omega
  | cons x xs ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [product,Expr.width,List.length_cons,Nat.succ_mul]
    omega

private theorem sum_width (R : Fin k → ℕ) (t : ℕ) (xs : List (Expr k))
    (h : ∀ x∈xs,x.width R≤t) : (sum xs).width R ≤ xs.length*(t+1)+3 := by
  induction xs with
  | nil => change 2 ≤ 0*(t+1)+3; omega
  | cons x xs ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [sum,Expr.width,List.length_cons,Nat.succ_mul]
    omega

def rootWidth (L T : ℕ) := 3*L+6+32*(13*T^2+L+6)*T^3+1

private theorem root_width (x : Group q) (i : Fin k) (t T : ℕ) (ht : t+64≤T) :
  (Expr.root t (q i) (x i).val (NeZero.pos _) i).width q ≤ rootWidth (length q d) T := by
  let L := length q d
  have hq := digits_bound q d i
  have hqq : (x i).val*q i ≤ 2^(2*L) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul ((x i).val_lt.le.trans hq) hq
  have hl := log2_le_of_le_power _ _ hqq
  have hq' := log2_le_of_le_power _ _ hq
  simp only [Expr.width,CoefficientProgramSafe.residueWidth,NumericOperandBounds.characterBits,rootWidth]
  have h₁ : ((x i).val*q i).log2+(q i).log2+6≤3*L+6 := by dsimp [L] at *; omega
  have h₂ : 32*(13*(t+64)^2+(q i).log2+6)*(t+64)^3 ≤ 32*(13*T^2+L+6)*T^3 := by gcongr
  dsimp only [L] at *
  omega

def prodWidth (L T : ℕ) := L*(rootWidth L T+T+3)+3
def avgWidth (L T : ℕ) := L+3+L*(prodWidth L T+1)+3
def coefficientWidth (L T : ℕ) := L+2+L*(avgWidth L T+T+3)+3

private theorem roots_width (x : Group q) (p T : ℕ) (ht : p+2*k+1+64≤T) :
    (roots q p x).width q≤prodWidth (length q d) T := by
  apply (product_width q _ (rootWidth (length q d) T) _ _).trans
  · simp only [List.length_ofFn,prodWidth]
    gcongr
    · unfold length; omega
    · omega
  · intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact root_width q d x i _ T ht

private theorem average_width (p T : ℕ) (i : Fin m) (ht : p+2*k+1+64≤T) :
    (average q d a p i).width q≤avgWidth (length q d) T := by
  have di := Finset.single_le_sum (f:=d) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
  have size_di : (d i).size≤length q d+1 := Nat.size_le.mpr ((Nat.lt_two_pow_self (n:=d i)).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold length; omega)))
  have hs := sum_width q (prodWidth (length q d) T) (List.ofFn fun j => roots q p (a i j)) (by
    intro x hx; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx; exact roots_width q d _ _ _ ht)
  rw [List.length_ofFn] at hs
  have hm := Nat.mul_le_mul_right (prodWidth (length q d) T+1) (show d i≤length q d by unfold length; omega)
  simp only [average,Expr.width,avgWidth]
  have hc := scalar_unit (d i)
  omega

def timeParameter (p L : ℕ) := p+5*L+70

theorem branch_width (p : ℕ) :
    (branch q d a p false).width q ≤ coefficientWidth (length q d) (timeParameter p (length q d)) := by
  let L := length q d
  let T := timeParameter p L
  let M := (List.ofFn d).prod
  have hm : M≤2^L := by simpa [M,L,List.prod_ofFn] using (sizes q d).2
  have ml := log2_le_of_le_power _ _ hm
  have ms : M.size ≤ L+1 := Nat.size_le.mpr (by
    rw [pow_succ]
    have hp : 0<2^L := by positivity
    omega)
  let t := p+M.log2+1+2*m+1
  have ht : t+2*k+1+64≤T := by
    have hk : k+m≤L := by unfold L length; omega
    dsimp only [t,T,timeParameter]; omega
  have h := product_width q t (avgWidth L T) (List.ofFn fun i => average q d a t i) (by
    intro z hz; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz; exact average_width q d a t T i ht)
  simp only [List.length_ofFn] at h
  have hc : scalarBits (Scalar.integer M) ≤ L+2 := by
    simp [Scalar.integer,scalarBits]; omega
  have hh : m*(avgWidth L T+t+3) ≤ L*(avgWidth L T+T+3) := by
    gcongr
    · unfold L length; omega
    · omega
  change scalarBits (Scalar.integer M)+(product t (List.ofFn fun i => average q d a t i)).width q ≤ _
  dsimp only [T,L,coefficientWidth] at *
  omega

end
end PESS.FiniteAbelianResourceSize
