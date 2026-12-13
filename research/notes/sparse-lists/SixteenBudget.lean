import Std
/- Conditional finite arithmetic in Section 7C. All units are 1/100000.
   The four rank differences plus b parametrize all feasible tuples.
   No project files or Mathlib imports are required. -/
namespace SixteenBudget

def num (b r c e j : Nat) : Nat :=
  100000*b + 18624*(r-b) + 19980*(c-b) + 19828*(e-b) + 19315*(j-b)

def fibre (b r c e j : Nat) : Nat :=
  let d1 := (8+c-r)*14182
  let d2 := d1+(4+e-c)*29348
  let d3 := d2+(2+j-e)*57686
  let d4 := d3+(1+b-j)*101850
  let g0 := (16-r)*(if b == 1 then 36027 else 38604)
  let g1 := (8-c)*62950 + d1
  let g2 := (4-e)*96220 + d2
  let g3 := (2-j)*133115 + d3
  let g4 := (1-b)*150001 + d4
  min (min g0 g1) (min g2 (min g3 g4))

def ok (b i l m n : Nat) : Bool :=
  let j := b+i
  let e := j+l
  let c := e+m
  let r := c+n
  let gap := if b == 0 then 366 else 31
  r == 0 || (num b r c e j + fibre b r c e j + gap ≤ 598050)

theorem all_ranks :
    ∀ b : Fin 2, ∀ i : Fin 2, ∀ l : Fin 3, ∀ m : Fin 5, ∀ n : Fin 9,
      ok b i l m n = true := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 24000000 in
  decide +kernel

def costs (t h h2 h4 a c e j : Nat) : Prop :=
  h ≤ 2*t ∧ h ≤ t+a ∧ 2*h ≤ t+2*a+c ∧ 2*h2 ≤ t+4*a+2*c+e ∧
  2*h4 ≤ t+8*a+4*c+2*e+j ∧ 16*h < 100000+t+15*a+7*c+3*e+j ∧
  a+c+e+j < 100000 ∧ 5*t < 100000

theorem charges : costs 19980 38604 77131 153929 18624 19980 19828 19315 := by
  unfold costs
  decide +kernel

#print axioms all_ranks
#print axioms charges
end SixteenBudget
