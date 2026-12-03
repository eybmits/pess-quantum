import Historical.PivotAccessPair

/-! The measured modular target corresponds to a finite explicit list of
integer sums. Its length is at most the number of weights plus one when the
input weights have been reduced modulo q. -/
namespace PESS.PivotAccess
open DictionaryWords PESSProof.Integer PESSProof.Dictionary PaperBirthday

def natKey (ws os : List ℕ) (a : MaskPair) : ℕ := selectedSum ws a.1 + selectedSum os a.2

theorem intKey (ws os : List ℕ) (a : MaskPair) : fullKey ws os a = (natKey ws os a : ℤ) := by
  simp [fullKey,fullValue,natKey]

def lifts (q r limit : ℕ) : List ℤ :=
  (List.range (limit+1)).map (fun j => ((r+q*j:ℕ):ℤ))

theorem mem_lifts (ws os : List ℕ) (a : MaskPair) (q r : ℕ)
    (hmod : natKey ws os a % q = r) :
    fullKey ws os a ∈ lifts q r ((ws.sum+os.sum)/q) := by
  have hle : natKey ws os a ≤ ws.sum + os.sum := Nat.add_le_add (selectedSum_le _ _) (selectedSum_le _ _)
  have hh := Nat.div_le_div_right (c:=q) hle
  rw [intKey]
  apply List.mem_map.mpr
  exact ⟨natKey ws os a/q,List.mem_range.mpr (by omega),by
    exact_mod_cast (hmod ▸ (Nat.mod_add_div (natKey ws os a) q))⟩

theorem lift_length (ws os : List ℕ) (q r : ℕ) (hq : 0<q)
    (reduced : ∀ v ∈ ws++os, v < q) :
    (lifts q r ((ws.sum+os.sum)/q)).length ≤ ws.length+os.length+1 := by
  have bounded (a : List ℕ) (h : ∀ v ∈ a, v<q) : a.sum ≤ a.length*q := by
    induction a with
    | nil => simp
    | cons a xs ih =>
      have hu := h a (by simp)
      have ht := ih (fun z hz => h z (by simp [hz]))
      simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have h1 := bounded ws (fun v hv => reduced v (List.mem_append_left _ hv))
  have h2 := bounded os (fun v hv => reduced v (List.mem_append_right _ hv))
  have h3 : ws.sum+os.sum ≤ (ws.length+os.length)*q := by rw [Nat.add_mul]; omega
  have hh := Nat.div_le_div_right (c:=q) h3
  rw [Nat.mul_div_cancel _ hq] at hh
  simpa [lifts] using Nat.add_le_add_right hh 1

def residue (q : ℕ) (v : ℤ) : ℤ := v%(q:ℤ)

theorem post_eq (ws os : List ℕ) (q r : ℕ) (a : MaskPair) (h : natKey ws os a%q=r) :
    residue q (fullKey ws os a) = (r:ℤ) := by
  rw [intKey]
  unfold residue
  exact_mod_cast h

theorem modular_witness_recovery (ws os : List ℕ) (a b : MaskPair) (d w q r : ℕ)
    (ha : a.1.length=ws.length) (ha' : a.2.length=os.length)
    (hb : b.1.length=ws.length) (hb' : b.2.length=os.length) (hne : a≠b)
    (hra : natKey ws os a%q=r) (hrb : natKey ws os b%q=r)
    (ok : balancedTest ws d=none) (hd : d≤ws.length)
    (P : Finset ℕ) [Nonempty P] (pr : ∀ p ∈ P, p.Prime)
    (short : ∀ p ∈ P, p ≤ 2*ws.length.choose d) (hR : 0<ws.length.choose d)
    (mult : 1000*(P.card+ws.length.choose d*ws.sum.size) ≤ w*P.card) :
    (997:ℝ)/1001 ≤ (firstPrimeLaw P pr (4000*w)).mass (fun z =>
      let p := z.1.val
      letI : NeZero (CorrectionAccess.modulus ws p) := ⟨Nat.mul_ne_zero (by omega) (pr _ z.1.property).ne_zero⟩
      letI : NeZero (CorrectionAccess.modulus [] p) := ⟨Nat.mul_ne_zero (by decide) (pr _ z.1.property).ne_zero⟩
      let F := build ws os p d w z.2
      ∃ xy, findPair F ws os (4000*w) (correctionCap d os.length w)
        (lifts q r ((ws.sum+os.sum)/q)) (residue q) = some xy ∧ validPair ws os (residue q) xy) :=
  two_witness_recovery ws os a b d w ha ha' hb hb' hne ok hd P pr short hR mult _ _
    (mem_lifts ws os a q r hra) (mem_lifts ws os b q r hrb)
    ((post_eq ws os q r a hra).trans (post_eq ws os q r b hrb).symm)

end PESS.PivotAccess
