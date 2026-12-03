import Historical.PivotAccessAmplify
import PESS.PrimeHashList
import PESS.PrimeHashSieve

/-! A concrete first-prime family. Sieving through the first dyadic bound
above the Hamming-sphere size supplies enough primes for word retention.
The oversampling parameter is quadratic in the relevant bit lengths. -/
namespace PESS.ConcretePrimes
open PrimeHashSieve PivotAccess PaperBirthday PaperSimpleSampler
open DenseBin DenseAlgorithmRejection PESSProof.Dictionary

def pool (R : ℕ) : Finset ℕ := ⟨sievedPrimes R.size,sievedPrimes_nodup _⟩

theorem mem (R p : ℕ) : p∈pool R ↔ p≤2^R.size ∧ p.Prime := mem_sievedPrimes ..

theorem primality (R : ℕ) : ∀ p∈pool R,p.Prime := fun p h => ((mem R p).mp h).2

theorem nonempty {R : ℕ} (hr : 0<R) : Nonempty (pool R) := by
  have hk := Nat.size_pos.mpr hr
  exact ⟨2,(mem R 2).mpr ⟨by simpa using Nat.pow_le_pow_right (by decide : 0<2) hk,Nat.prime_two⟩⟩

theorem ceiling {R : ℕ} (hr : 0<R) : 2^R.size ≤ 2*R := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.size_pos.mpr hr).ne'
  have h : 2^k ≤ R := Nat.lt_size.mp (by omega)
  rw [hk,pow_succ]
  omega

theorem population {R : ℕ} (hr : 0<R) : R ≤ 3*R.size*(pool R).card := by
  let k := R.size
  let C := (pool R).card
  have co : C=Nat.primeCounting (2^k) := sievedPrimes_length _
  have pos : 0<C := Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp (nonempty hr))
  have hk : 1≤k := Nat.size_pos.mpr hr
  have cut : ¬ k*(C+1)+k+1 ≤ 2^k := by
    intro H
    have lim := PrimeHashList.primeCounting_power_two_ge k (C+1) hk H
    omega
  have cap : R<2^k := Nat.lt_size_self _
  have hc := Nat.mul_le_mul_left k (show 1≤C by omega)
  change R ≤ 3*k*C
  nlinarith

def multiplicity (R D : ℕ) := 1000*(1+3*R.size*D)

theorem sufficient {R : ℕ} (hr : 0<R) (D : ℕ) :
    1000*((pool R).card+R*D) ≤ multiplicity R D*(pool R).card := by
  have H := Nat.mul_le_mul_right D (population hr)
  unfold multiplicity
  nlinarith only [H]

theorem cap_in_input_bits {h d : ℕ} (D : ℕ) :
    multiplicity (h.choose d) D ≤ 1000*(1+3*(h+1)*D) := by
  have hr : h.choose d < 2^(h+1) := by
    have := Nat.choose_le_two_pow h d
    have : 0 < 2^h := by positivity
    rw [pow_succ]
    omega
  have hs := Nat.size_le.mpr hr
  unfold multiplicity
  gcongr

/-- Amplified small-deficit branch probability with all prime cardinality conditions
discharged. The only problem-specific branches are the checked short-relation
test, radius choice and whether the supplied dyadic guess is correct. -/
theorem sampled (ws os : List ℕ) (q d B : ℕ) [NeZero q]
    (hq : q<2^(ws++os).length) (hB : 0<B)
    (lo : binaryExcess (residueWeights (q:=q) (ws++os))≤B)
    (hi : B ≤ 2*binaryExcess (residueWeights (q:=q) (ws++os)))
    (ok : balancedTest ws d=none) (hd : d≤ws.length) :
    let R := ws.length.choose d
    let P := pool R
    letI := nonempty (Nat.choose_pos hd)
    let w := multiplicity R ws.sum.size
    let E := NativeSmallExecution.sample (fun _ : Fin (ws++os).length => 2)
      (residueWeights (q:=q) (ws++os)) B hB
    let trial := mixedTrial (fun _ : Option (ZMod q) => FirstDraw P (4000*w)) E.output
      (fun _ => firstPrimeLaw P (primality R) (4000*w))
    let good := fun h : Σ _o : Option (ZMod q), FirstDraw P (4000*w) =>
      ∃ xy, afterSample ws os d w P (primality R) h.2 h.1=some xy ∧ validPair ws os (residue q) xy
    (2:ℝ)/3 ≤ ∑ h,(cappedReject trial good 64).weight (some h) := by
  let R := ws.length.choose d
  have hp : 0<R := Nat.choose_pos hd
  let _ := nonempty hp
  exact (small_deficit_amplified ws os q d (multiplicity R ws.sum.size) B hq hB lo hi ok hd
    (pool R) (primality R) (fun p h => ((mem R p).mp h).1.trans (ceiling hp)) hp
    (sufficient hp _)).1
end PESS.ConcretePrimes
