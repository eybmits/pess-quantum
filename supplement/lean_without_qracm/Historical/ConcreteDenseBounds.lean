import Historical.ConcreteDictionary

/-! Explicit polynomial losses in the concrete two-prime birthday decoder.
The one exponential factor outside the usual compression ratio is 2^d. -/
namespace PESS.ConcreteDense
open ConcretePrimes ConcreteDictionary ResidueFamily PivotAccess PESSProof.Dictionary

def width (n D : ℕ) := 1000*(1+3*(n+1)*D)
def bucketCap (n D : ℕ) := 1+1000*(16*width n D)*(3*(n+1))*D
def addressLoss (n D maxRadius : ℕ) := 32000*(width n D)^2*bucketCap n D*2^maxRadius
def hashLoss (n D : ℕ) := 18*(n+1)^2*D^2

private theorem scale_bits (h d : ℕ) :
    (radius h d).size ≤ h+1 ∧ (otherScale h d).size ≤ h+1 := by
  rw [← Nat.size_pow (n:=h)]
  exact ⟨Nat.size_le_size (Nat.choose_le_two_pow ..), Nat.size_le_size (Nat.div_le_self ..)⟩

theorem hash_bound (ws os : List ℕ) (d n D : ℕ) (hd : d≤ws.length)
    (ok : balancedTest ws d=none) (hn : ws.length≤n) :
    let C := make ws os d hd ok
    ((D:ℝ)/C.P.card)*((D:ℝ)/C.R.card) ≤ (hashLoss n D:ℝ)/((2^ws.length:ℕ):ℝ) := by
  let C := make ws os d hd ok
  let A := (radius ws.length d).size
  let B := (otherScale ws.length d).size
  have hs := scale_bits ws.length d
  have a : A ≤ n+1 := hs.1.trans (Nat.succ_le_succ hn)
  have b : B ≤ n+1 := hs.2.trans (Nat.succ_le_succ hn)
  have product : 2^ws.length ≤ 18*(n+1)^2*(C.P.card*C.R.card) := by
    calc
      2^ws.length ≤ 18*A*B*(C.P.card*C.R.card) := hash_sizes hd
      _ ≤ _ := by rw [sq,mul_assoc 18 A B]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul a b))
  have p : 0<(C.P.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr C.nonemptyP
  have r : 0<(C.R.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr C.nonemptyR
  have h2 : 0<((2^ws.length:ℕ):ℝ) := by positivity
  change ((D:ℝ)/C.P.card)*((D:ℝ)/C.R.card) ≤ _
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos p r) h2]
  exact_mod_cast (show D*D*2^ws.length ≤ hashLoss n D*(C.P.card*C.R.card) by
    simpa only [hashLoss,sq,mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left (D*D) product)

theorem address_bound (ws os : List ℕ) (d n D maxRadius : ℕ) (hd : d≤ws.length)
    (ok : balancedTest ws d=none) (hn : ws.length≤n) (hD : ws.sum.size≤D) (hmax : d≤maxRadius) :
    (make ws os d hd ok).addressSize * 2^ws.length ≤
      addressLoss n D maxRadius * 2^(ws.length+os.length) := by
  let w := ConcretePrimes.multiplicity (radius ws.length d) ws.sum.size
  let T := secondCap ws.length d w ws.sum.size
  have wa : w≤width n D := by
    apply (cap_in_input_bits ws.sum.size).trans
    unfold width
    gcongr
  have sa := (scale_bits ws.length d).2.trans (Nat.succ_le_succ hn)
  have ta : T ≤ bucketCap n D := by
    unfold T secondCap bucketCap
    gcongr
  have pw : 2^d ≤ 2^maxRadius := Nat.pow_le_pow_right (by decide) hmax
  change (4000*w*(8*w*(2^d*2^os.length))*T)*2^ws.length ≤ _
  calc
    _ = (32000*w^2*T*2^d)*2^(ws.length+os.length) := by rw [pow_add]; ring
    _ ≤ _ := by unfold addressLoss; gcongr

end PESS.ConcreteDense
