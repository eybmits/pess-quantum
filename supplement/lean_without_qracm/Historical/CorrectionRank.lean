import Historical.DictionaryWords
import PESS.CountingRankerCost

/-! Array-backed rank access to corrections with exactly d nonzero block
coordinates. A single modulus checks the correction residue and support.
The eager suffix rows are shared by all target residues and support counts. -/
namespace PESS.CorrectionRank
open CountingAutomaton CountingDigits CountingEncoding CountingBitAdditive
open PESSProof.Dictionary PESSProof.Integer
open scoped BigOperators

def signedDigit (H : ℤ) (a : ℕ) : List (Bool × ℤ) := [(true,1-H*a),(false,1+H*a)]
def binaryDigit (H : ℤ) (a : ℕ) : List (Bool × ℤ) := [(true,H*a)]
def program (H : ℤ) (ws outside : List ℕ) : Program :=
  ws.map (signedDigit H) ++ outside.map (binaryDigit H)
def signCode : Sign → ℕ | .zero => 0 | .plus => 1 | .minus => 2
def encoded (s : List Sign) (y : List Bool) := s.map signCode ++ y.map Bool.toNat

private theorem signed_value (H : ℤ) (a : ℕ) (s : Sign) :
    placeKey (signedDigit H a) (encodeBits 2 (signCode s)) =
      H*term a s + (if s=.zero then 0 else 1) := by
  cases s <;> simp [signCode,signedDigit,placeKey,encodeBits,term] <;> ring

private theorem bit_value (H : ℤ) (a : ℕ) (b : Bool) :
    placeKey (binaryDigit H a) (encodeBits 1 b.toNat) = H*(if b then (a:ℤ) else 0) := by
  cases b <;> simp [binaryDigit,placeKey,encodeBits]

private theorem signed_key (H : ℤ) (ws : List ℕ) (s : List Sign) (hs : s.length=ws.length) :
    listKey (ws.map (signedDigit H)) (s.map signCode) = H*PESSProof.Dictionary.value ws s + support s := by
  induction ws generalizing s with
  | nil => obtain rfl : s=[] := List.length_eq_zero_iff.mp hs; simp [listKey,PESSProof.Dictionary.value,support]
  | cons a ws ih =>
    cases s with
    | nil => simp at hs
    | cons b s =>
      have h := ih s (by simpa using hs)
      change placeKey (signedDigit H a) (encodeBits 2 (signCode b)) +
        listKey (ws.map (signedDigit H)) (s.map signCode) = _
      rw [signed_value,h]
      cases b <;> simp [PESSProof.Dictionary.value,support] <;> ring

private theorem binary_key (H : ℤ) (ws : List ℕ) (y : List Bool) (hy : y.length=ws.length) :
    listKey (ws.map (binaryDigit H)) (y.map Bool.toNat) = H*(selectedSum ws y:ℤ) := by
  induction ws generalizing y with
  | nil => obtain rfl : y=[] := List.length_eq_zero_iff.mp hy; simp [listKey,selectedSum]
  | cons a ws ih =>
    cases y with
    | nil => simp at hy
    | cons b y =>
      have h := ih y (by simpa using hy)
      change placeKey (binaryDigit H a) (encodeBits 1 b.toNat) +
        listKey (ws.map (binaryDigit H)) (y.map Bool.toNat) = _
      rw [bit_value,h]
      cases b <;> simp [selectedSum]; ring

theorem packed_key (H : ℤ) (ws outside : List ℕ) (s : List Sign) (y : List Bool)
    (hs : s.length=ws.length) (hy : y.length=outside.length) :
    listKey (program H ws outside) (encoded s y) = H*DictionaryWords.cost ws outside (s,y) + support s := by
  unfold program encoded listKey
  rw [List.zipWith_append (by simpa using hs.symm),List.sum_append]
  change listKey _ _ + listKey _ _ = _
  rw [signed_key _ _ _ hs,binary_key _ _ _ hy]
  unfold DictionaryWords.cost
  dsimp
  ring

theorem packed_congruence {m p : ℕ} (hm : 0<m) (v t : ℤ) {c d : ℕ} (hc : c<m) (hd : d<m) :
    ((m:ℤ)*v+c ≡ (m:ℤ)*t+d [ZMOD (m:ℤ)*p]) ↔ c=d ∧ (v ≡ t [ZMOD (p:ℤ)]) := by
  constructor
  · intro h
    have z := Int.ModEq.of_dvd (dvd_mul_right (m:ℤ) p) h
    change ((m:ℤ)*v+c) % m = ((m:ℤ)*t+d) % m at z
    rw [Int.mul_add_emod_self_left,Int.mul_add_emod_self_left,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hc),Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hd)] at z
    obtain rfl : c=d := by exact_mod_cast z
    exact ⟨rfl,Int.ModEq.mul_left_cancel' (by exact_mod_cast hm.ne') (Int.ModEq.add_right_cancel' (c:ℤ) h)⟩
  · rintro ⟨rfl,h⟩
    exact (Int.ModEq.mul_left' (c:=(m:ℤ)) h).add_right _

theorem encoded_valid (H : ℤ) (ws outside : List ℕ) (s : List Sign) (y : List Bool)
    (hs : s.length=ws.length) (hy : y.length=outside.length) :
    List.Forall₂ (fun b x : ℕ => x≤b) (programBounds (program H ws outside)) (encoded s y) := by
  induction ws generalizing s with
  | nil =>
    obtain rfl : s=[] := List.length_eq_zero_iff.mp hs
    induction outside generalizing y with
    | nil => obtain rfl : y=[] := List.length_eq_zero_iff.mp hy; exact .nil
    | cons a os ih =>
      cases y with
      | nil => simp at hy
      | cons b y =>
        exact .cons (by change b.toNat ≤ 1; cases b <;> decide) (ih y (by simpa using hy))
  | cons a ws ih =>
    cases s with
    | nil => simp at hs
    | cons b s => exact .cons (by change signCode b ≤ 2; cases b <;> decide) (ih s (by simpa using hs))

theorem support_bound (s : List Sign) : support s ≤ s.length := by
  induction s with | nil => rfl | cons a s ih => cases a <;> simp [support] <;> omega

variable {m : ℕ} [NeZero m]

/-- One eager construction; all residues subsequently share both the head row
and every suffix row. The rank traversal reads the captured rows. -/
def rows (digits : List (List (Place m))) := CountingCost.compileWithCost (terminal (p:=m)) (boxSteps digits)
def select (digits : List (List (Place m))) (c : Row (2*m) × List (Row (2*m))) (r : ZMod m) :
    PreparedBin m :=
  let s := stateEquiv m (false,r)
  ⟨digits,c.2,s,c.1[s]⟩

theorem select_eq (digits : List (List (Place m))) (r : ZMod m) :
    select digits (rows digits).1 r = prepareBin digits r := by
  unfold rows select prepareBin
  rw [CountingCost.compile_output]

theorem table_resources (digits : List (List (Place m))) :
    (rows digits).2 ≤ 14*bitLength digits*m + 4*m + bitLength digits ∧
    (∀ r : ZMod m, ∀ j : ℕ, let b := select digits (rows digits).1 r
      (CountingCost.unrankWithCost terminal (boxSteps b.digits) b.rows b.start j).2 ≤ 7*bitLength digits+3) := by
  constructor
  · have H := CountingCost.compile_work (terminal (p:=m)) (boxSteps digits)
    rw [boxSteps_length] at H
    unfold rows
    nlinarith only [H]
  · exact fun r j => CountingCost.prepared_query_work _ j

theorem support_residue_rank (ws outside : List ℕ) (s : List Sign) (y : List Bool)
    (p d : ℕ) [NeZero ((ws.length+1)*p)] (hd : d ≤ ws.length)
    (hs : s.length=ws.length) (hy : y.length=outside.length) (t : ℤ) :
    let m := ws.length+1
    let digits := reduced (m*p) (program m ws outside)
    let bin := select digits (rows digits).1 ((m:ℤ)*t+d)
    (support s=d ∧ DictionaryWords.cost ws outside (s,y) ≡ t [ZMOD (p:ℤ)]) ↔
      ∃! j, j<bin.size ∧ decodePrepared bin j=some (encoded s y) := by
  dsimp only
  rw [select_eq,← prepared_bin_bijection]
  have valid := encoded_valid ((ws.length+1:ℕ):ℤ) ws outside s y hs hy
  rw [← reduced_bounds (p:=(ws.length+1)*p)] at valid
  have v := (CountingBox.valid_iff _ _).mpr valid
  rw [and_iff_right v,numericKey_reduce,packed_key _ _ _ _ _ hs hy]
  have C := packed_congruence (m:=ws.length+1) (p:=p) (by omega)
    (DictionaryWords.cost ws outside (s,y)) t (c:=support s) (d:=d)
    (by have := support_bound s; omega) (by omega)
  have E := ZMod.intCast_eq_intCast_iff (((ws.length+1:ℕ):ℤ)*DictionaryWords.cost ws outside (s,y)+support s)
    (((ws.length+1:ℕ):ℤ)*t+d) ((ws.length+1)*p)
  push_cast at C E ⊢
  exact C.symm.trans E.symm
end PESS.CorrectionRank
