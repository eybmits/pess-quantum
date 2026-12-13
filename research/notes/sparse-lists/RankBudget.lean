import Std
/- Finite arithmetic used by the sparse-list proof. This file is independent
   of the manuscript's Lean project. Rates use a scale of 100000.
   The analytic inequalities and algorithm are separate obligations. -/
namespace SparseList

structure Rates where
  t : Nat
  -- Upper bound for the non-entropy part of the special pair cost.
  -- Binary uses z, signed uses z + 0.021 rounded upward.
  pairRate : Nat
  h : Nat
  entropy : Nat
  gap : Nat

def fast : Rates := ⟨21950, 4212, 25200, 341480, 30⟩
def fair : Rates := ⟨22060, 4276, 25490, 342730, 70⟩
def target : Rates := ⟨22670, 4640, 27100, 351540, 2170⟩

def signedFast : Rates := ⟨21600, 5408, 24266, 337608, 8⟩
def signedFair : Rates := ⟨21685, 5446, 24492, 338585, 50⟩

def feasible (b r c e : Nat) : Bool :=
  0 < r && b ≤ r && r ≤ 7+b && b ≤ c && c ≤ 3+b && c ≤ r &&
  r ≤ c+4 && b ≤ e && e ≤ 1+b && e ≤ c && c ≤ e+2

def fourAnchor (b r c e : Nat) : Nat :=
  let raw := max r (max (2*c) (4*e))
  if b = 0 then raw else
    max raw (max (if r ≥ 2 then 5 else 4)
      (if c = 4 then 8 else if c = 3 then 7 else if c = 2 then 6 else 4))

def scaledFibre (p : Rates) (b r c e : Nat) : Nat :=
  let a := fourAnchor b r c e
  let generic := 4*(8-r)*p.h + (8-a)*(100000-p.h)
  let pairs := (8-r)*(2*p.h + 4*p.pairRate)
  if c = 4 then min generic pairs else generic

def pass (p : Rates) (b r c e : Nat) : Bool :=
  let cost := 4*(100000*b + p.t*(r+c+e-3*b) + p.gap)
  let fibre := scaledFibre p b r c e
  (cost + fibre ≤ 4*p.entropy) || (b == 1 && cost ≤ 4*130000)

def atRank (b : Fin 2) (r : Fin 9) (c : Fin 5) (e : Fin 3) : Bool :=
  !(feasible b r c e) ||
  (pass fast b r c e && pass fair b r c e && pass target b r c e &&
   pass signedFast b r c e && pass signedFair b r c e)

theorem all_ranks :
    ∀ b : Fin 2, ∀ r : Fin 9, ∀ c : Fin 5, ∀ e : Fin 3,
      atRank b r c e = true := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 8000000 in
  decide +kernel

def listCosts (p : Rates) : Bool :=
  200000 + 6*p.h ≤ 16*p.t && 4*p.t < 100000 &&
  100000 + 6*p.h < 12*p.t && 3*p.t < 100000 &&
  p.t ≤ 22670 && p.gap > 0

theorem charges : listCosts fast && listCosts fair && listCosts target &&
    listCosts signedFast && listCosts signedFair := by
  decide +kernel

#print axioms all_ranks
#print axioms charges
end SparseList
