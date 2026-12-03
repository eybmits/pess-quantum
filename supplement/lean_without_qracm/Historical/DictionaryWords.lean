import Historical.DictionaryCoverage

/-! Concrete signed corrections and original binary witnesses for a retained
first-prime label. Enumerations in this specification describe the finite
lists and their sizes. They do not assert an efficient random-access DP. -/
namespace PESS.DictionaryWords
open PESSProof.Dictionary PESSProof.Integer PaperPivotLabels DictionaryCoverage
open scoped BigOperators

def patterns : ℕ → ℕ → List (List Sign)
  | 0,0 => [[]]
  | 0,_+1 => []
  | h+1,0 => (patterns h 0).map (.zero :: ·)
  | h+1,d+1 => (patterns h (d+1)).map (.zero :: ·) ++ (patterns h d).map (.minus :: ·) ++
    (patterns h d).map (.plus :: ·)

theorem patterns_length (h d : ℕ) : (patterns h d).length = h.choose d*2^d := by
  induction h generalizing d with
  | zero => cases d <;> simp [patterns]
  | succ h ih =>
    cases d with
    | zero => simp [patterns,ih]
    | succ d => simp [patterns,ih,Nat.choose_succ_succ,pow_succ]; ring

theorem mem_patterns (h d : ℕ) (s : List Sign) :
    s ∈ patterns h d ↔ s.length=h ∧ support s=d := by
  induction h generalizing d s with
  | zero => cases s <;> cases d <;> simp [patterns,support]
  | succ h ih =>
    cases s with
    | nil => cases d <;> simp [patterns]
    | cons b s => cases b <;> cases d <;> simp [patterns,ih,support] <;> omega

/-- Decode a signed correction coordinate by coordinate, rejecting values
outside {0,1}, inconsistent lengths, and invalid signs. -/
def restore : List Bool → List Sign → Option (List Bool)
  | [],[] => some []
  | u::us,.zero::zs => (restore us zs).map (u::·)
  | false::us,.plus::zs => (restore us zs).map (true::·)
  | true::us,.minus::zs => (restore us zs).map (false::·)
  | _,_ => none

theorem actual_difference (x u : List Bool) (h : x.length=u.length) :
    (difference x u).length=x.length ∧ support (difference x u)=dist x u ∧
    restore u (difference x u)=some x := by
  induction x generalizing u with
  | nil => cases u <;> simp_all [difference,support,PESSProof.Dictionary.dist,xorWord,ones,restore]
  | cons b x ih =>
    cases u with
    | nil => simp at h
    | cons c u =>
      have H := ih u (by simpa using h)
      cases b <;> cases c <;> simp_all [difference,support,PESSProof.Dictionary.dist,xorWord,ones,restore]

theorem difference_value (ws : List ℕ) (x u : List Bool) (h : x.length=u.length) :
    (selectedSum ws u:ℤ) + value ws (difference x u) = selectedSum ws x := by
  induction ws generalizing x u with
  | nil => simp [selectedSum,value]
  | cons w ws ih =>
    cases x with
    | nil => cases u <;> simp_all [selectedSum,value,difference]
    | cons b x =>
      cases u with
      | nil => simp at h
      | cons c u =>
        have H := ih x u (by simpa using h)
        cases b <;> cases c <;> simp [selectedSum,value,difference,term] <;> omega

abbrev Code := List Sign × List Bool
def domain (h d o : ℕ) : Finset Code := (patterns h d).toFinset ×ˢ (masks o).toFinset
def cost (ws outside : List ℕ) (z : Code) : ℤ := value ws z.1 + selectedSum outside z.2
def fullValue (ws outside : List ℕ) (x y : List Bool) : ℤ := (selectedSum ws x:ℤ)+selectedSum outside y

theorem domain_bound (h d o : ℕ) : (domain h d o).card ≤ h.choose d*(2^d*2^o) := by
  rw [domain,Finset.card_product]
  have A := (patterns h d).toFinset_card_le
  have B := (masks o).toFinset_card_le
  rw [patterns_length] at A
  rw [masks_length] at B
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul A B

theorem retained_representation (ws outside : List ℕ) (x y : List Bool) (d p w : ℕ)
    (hx : x.length=ws.length) (hy : y.length=outside.length) (hp : 0<p) (j : Fin p)
    (hj : j ∈ acceptable ws x d (domain ws.length d outside.length) (cost ws outside)
      (fullValue ws outside x y) p hp w (2^d*2^outside.length)) :
    let tag := PrimeHash.residueLabel p p hp le_rfl
    ∃ u ∈ sphere x d, ∃ z ∈ domain ws.length d outside.length,
      tag (selectedSum ws u)=j ∧ tag (fullValue ws outside x y-cost ws outside z)=j ∧
      restore u z.1=some x ∧ z.2=y ∧
      (selectedSum ws u:ℤ)+cost ws outside z=fullValue ws outside x y := by
  obtain ⟨⟨u,hu,ht⟩,_,_⟩ := (mem_acceptable ..).mp hj
  have hum : u ∈ masks x.length ∧ dist x u=d := by simpa [sphere] using hu
  have hxu := ((mem_masks_iff ..).mp hum.1).symm
  have H := actual_difference x u hxu
  let z : Code := (difference x u,y)
  have hz : z ∈ domain ws.length d outside.length := by
    apply Finset.mem_product.mpr
    exact ⟨List.mem_toFinset.mpr ((mem_patterns ..).mpr ⟨H.1.trans hx,H.2.1.trans hum.2⟩),
      List.mem_toFinset.mpr ((mem_masks_iff ..).mpr hy)⟩
  have eq : (selectedSum ws u:ℤ)+cost ws outside z=fullValue ws outside x y := by
    unfold cost fullValue; dsimp [z]; linarith only [difference_value ws x u hxu]
  exact ⟨u,hu,z,hz,ht,by rw [show fullValue ws outside x y-cost ws outside z = (selectedSum ws u:ℤ) by omega]; exact ht,
    H.2.2,rfl,eq⟩

theorem word_retention (ws outside : List ℕ) (x y : List Bool) (d w : ℕ)
    (hx : x.length=ws.length) (ok : balancedTest ws d=none)
    (P : Finset ℕ) (hP : P.Nonempty) (pr : ∀ p ∈ P, p.Prime)
    (short : ∀ p ∈ P, p ≤ 2*x.length.choose d) (hR : 0<x.length.choose d)
    (mult : 1000*(P.card+x.length.choose d*ws.sum.size) ≤ w*P.card) :
    (999:ℝ)/1001 ≤ (∑ p ∈ P, hit ws x d (domain ws.length d outside.length) (cost ws outside)
      (fullValue ws outside x y) p w (2^d*2^outside.length))/P.card :=
  fixed_input_retention ws x d hx ok _ _ _ w _ P hP pr short (by positivity) hR
    (by rw [hx]; exact domain_bound ..) mult
end PESS.DictionaryWords
