import Std
/- Conditional arithmetic, separate from the manuscript and its Lean project.
   The rational upper bounds are proved by interval evaluation in bounds.py.
   This file only checks their linear combination and elementary consequences.
   It does not formalize probability, the algorithm or its quantum operations. -/
namespace OrdinaryBudget

-- x and y give the relative weights of endpoints A and B. Units are 10^-7.
-- m, k, s, D have common denominator 10000000 * (x+y).
theorem interpolate (x y m k s D : Nat)
    (hm : m = 7761170*x + 10000000*y)
    (hk : k = 5522340*x + 6364000*y)
    (hs : s = 909000*y)
    (hd : D + 10000000*(x+y) = 2*m) :
    k + 4*s = D ∧
    5000010*x + 8590730*y ≤ D ∧
    2637613*y ≤ 2761170*(x+y) ∧
    2429779*y ≤ 2761170*(x+y) ∧
    1380581*x + 2240229*y ≤ 2761170*(x+y) ∧
    2761165*x + 2752252*y ≤ 2761170*(x+y) ∧
    2761169*x + 2752658*y ≤ 2761170*(x+y) ∧
    2761157*x + 2753000*y ≤ 2761170*(x+y) := by
  omega

-- Given a rational length L/N in [a,1], realize the weights in interpolate.
theorem weights (N L : Nat) (lo : 776117*N ≤ 1000000*L) (hi : L ≤ N) :
    ∃ x y : Nat, x+y = 223883*N ∧
      776117*x + 1000000*y = 223883*1000000*L := by
  refine ⟨1000000*(N-L),1000000*L - 776117*N, ?_⟩
  omega

theorem near (N L : Nat) (h : 1000000*L ≤ 776117*N) :
    355767*L ≤ 276117*N ∧ 314600*L ≤ 249900*N := by
  omega

theorem short (N L : Nat) (h : 1000*L ≤ 702*N) :
    355767*L ≤ 249900*N := by
  omega

-- F is the log-surplus here. These are exponents in common-denominator units.
theorem small (N L F : Nat)
    (hl : 1000*L ≤ 794*N) (hf : 10000*F ≤ 4998*N) :
    3146*L ≤ 2499*N ∧ 10000*F ≤ 2*2499*N := by
  omega

theorem large (N L K : Nat)
    (hl : 1000*L ≤ 794*N) (hk : 1000*K = 664*N) :
    11500*L ≤ 2499*N + 10000*K := by
  omega

-- At the crossover, E and R stand for m*p and the representation rate.
theorem charges (M T E R S K : Nat)
    (side : M+E ≤ 2*T+R+2*S)
    (join : M+E ≤ T+K+2*S)
    (cover : K+4*S ≤ 2*T) :
    M+E ≤ 3*T ∧ 2*M+2*E ≤ 5*T+R ∧ M ≤ 3*T := by
  omega

theorem quarter (N M T : Nat)
    (balance : 2*M=N+2*T) (paid : M ≤ 3*T) :
    N ≤ 4*T := by
  omega

-- 0.06730018597 is a strict lower enclosure of the small entropy root.
-- The premise carries the analytic inequality 3t ≥ m(1+p*) from the note.
theorem floor (N M T : Nat)
    (balance : 2*M=N+2*T)
    (analytic : 106730018597*M ≤ 300000000000*T) :
    2761163886*N ≤ 10000000000*T := by
  omega

-- C weights have injective, efficiently invertible integer subset sums.
-- U is the number of unstructured bits on a prefix of length L.
-- A is the log-distance cutoff. All rates have a common denominator.
theorem decodable (N C A T L U : Nat) (_hc : C ≤ N)
    (ht : 6*T+2*C=3*N) (ha : 3*A+C=3*N)
    (hl : L ≤ A) (hu : U+C ≤ N) :
    U ≤ 2*T ∧ L+U ≤ 4*T ∧ 2*N = 2*T+A+C ∧
    (7503*N ≤ 10000*C → 10000*T ≤ 2499*N) ∧
    (3*N < 4*C → 4*T < N) := by
  omega

#print axioms decodable
#print axioms interpolate
#print axioms weights
#print axioms near
#print axioms short
#print axioms small
#print axioms large
#print axioms charges
#print axioms quarter
#print axioms floor
end OrdinaryBudget
