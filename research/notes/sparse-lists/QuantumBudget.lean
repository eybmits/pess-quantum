import Std
/- Conditional linear resource arithmetic, with rates represented on a common
   denominator D. Scientific assumptions such as entropy and search bounds
   are inputs to this accounting, not claims about the generated circuit. -/
namespace QuantumBudget

theorem interval (D S A K T : Nat)
    (pos : D > 0) (lo : 18*D ≤ 100*S) (hi : 5*S ≤ D) (a : A+S = D)
    (k : 10000*K+D = 20000*S) (t : 200*T+89*K = 100*A) :
    2*K ≤ A ∧ S+K < A ∧ S ≤ T ∧ 4*T < D ∧
    50009*K ≤ 100000*S ∧ 1585*A ≤ 2000*S+4000*T ∧
    200*S+11*K ≤ 200*T ∧ 100*D = 200*T+89*K+100*S := by
  omega

theorem shorter (A K T M B : Nat)
    (k : 2*K ≤ A) (t : 200*T+89*K = 100*A)
    (near : M ≤ A) (b : B = K ∨ (2*B=M ∧ B ≤ K)) :
    100*M ≤ 200*T+89*B := by
  omega

-- For the fixed 4/5 distance threshold, use a radius P/D and
-- an upper bound U/D on 1-H(P/D). S/D and T/D are the claimed rates.
def sameShape (D P U S T : Nat) : Bool :=
  2*U ≤ 5*S && D ≤ 5*S && 1585*2*D ≤ 15000*S &&
  D+P ≤ 5*T && S ≤ T && 4*T < D

theorem points :
    sameShape 1000000 100000 531005 212402 220000 &&
    sameShape 1000000 99550 532433 213000 219910 &&
    sameShape 1000000 94882 547442 218977 218977 := by
  decide +kernel

#print axioms interval
#print axioms shorter
#print axioms points
end QuantumBudget
