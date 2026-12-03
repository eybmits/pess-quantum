import Historical.ConcretePrimes
import Historical.ResidueFamilyCoverage

/-! Both prime pools and cutoffs for a real compressed residue dictionary.
The padded target space has exactly 4·2^h entries, independent of the
sampling tape and the actual primes. -/
namespace PESS.ConcreteDictionary
open ConcretePrimes PivotAccess ResidueFamily PESSProof.Dictionary

abbrev radius (h d : ℕ) := h.choose d
def otherScale (h d : ℕ) := 2^h / radius h d

private theorem bounds {h d : ℕ} (hd : d≤h) :
    0<otherScale h d ∧ radius h d * otherScale h d ≤ 2^h ∧
    2^h ≤ 2*(radius h d * otherScale h d) := by
  have R := Nat.choose_pos hd
  have B : 0<otherScale h d := Nat.div_pos (Nat.choose_le_two_pow h d) R
  have low := Nat.mul_div_le (2^h) (radius h d)
  have hi := Nat.lt_mul_div_succ (2^h) R
  have H := Nat.mul_le_mul_left (radius h d) (show otherScale h d+1 ≤ 2*otherScale h d by omega)
  dsimp [otherScale,radius] at *
  exact ⟨B,low,by nlinarith only [hi,H]⟩

theorem pivot_bound {h d : ℕ} (hd : d≤h) (w : ℕ) :
    pivotCap h d w ≤ 16*w*otherScale h d := by
  have R := Nat.choose_pos hd
  have H := Nat.mul_le_mul_left (8*w) (bounds hd).2.2
  have M := Nat.div_mul_le_self (8*w*2^h) (radius h d)
  exact Nat.le_of_mul_le_mul_right (by
    change (8*w*2^h/radius h d)*radius h d ≤ (16*w*otherScale h d)*radius h d
    nlinarith only [H,M]) R

def secondCap (h d w D : ℕ) := 1+1000*(16*w)*(3*(otherScale h d).size)*D

def make (ws os : List ℕ) (d : ℕ) (hd : d≤ws.length) (ok : balancedTest ws d=none) :
    Parameters ws os := by
  let h := ws.length
  let R := radius h d
  let B := otherScale h d
  let w := ConcretePrimes.multiplicity R ws.sum.size
  have hr : 0<R := Nat.choose_pos hd
  obtain ⟨hb,bmax,_⟩ := bounds hd
  have bpos : 0<B := hb
  exact {
    d := d, w := w, T := secondCap h d w ws.sum.size, cap := 4*2^h
    P := pool R, R := pool B
    nonemptyP := Finset.nonempty_coe_sort.mp (nonempty hr)
    nonemptyR := Finset.nonempty_coe_sort.mp (nonempty bpos)
    primeP := primality R, primeR := primality B
    wpos := by dsimp [w,ConcretePrimes.multiplicity]; positivity
    Tpos := by unfold secondCap; omega
    capPos := by positivity
    upper := by
      intro p pp q pq
      have H := Nat.mul_le_mul (((mem R p).mp pp).1.trans (ceiling hr)) (((mem B q).mp pq).1.trans (ceiling bpos))
      have hh := Nat.mul_le_mul_left 4 bmax
      change 4*(R*B) ≤ 4*2^h at hh
      nlinarith only [hh,H]
    shortTest := ok, distance := hd, choosePos := hr
    short := fun p hp => ((mem R p).mp hp).1.trans (ceiling hr)
    mult := sufficient hr _
    second := by
      have H := (pivot_bound hd w).trans (Nat.mul_le_mul_left (16*w) (population bpos))
      have bound := Nat.mul_le_mul_left (1000*ws.sum.size) H
      unfold secondCap
      change _ ≤ (1+1000*(16*w)*(3*B.size)*ws.sum.size)*(pool B).card
      nlinarith only [bound,Nat.zero_le (pool B).card]
  }

theorem hash_sizes {h d : ℕ} (hd : d≤h) :
    2^h ≤ 18*(radius h d).size*(otherScale h d).size*
      ((pool (radius h d)).card*(pool (otherScale h d)).card) := by
  obtain ⟨b,_,H⟩ := bounds hd
  have c := Nat.mul_le_mul (population (Nat.choose_pos hd)) (population b)
  change radius h d * otherScale h d ≤ _ at c
  nlinarith only [H,c]

end PESS.ConcreteDictionary
