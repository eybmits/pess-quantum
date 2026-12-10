import Historical.CorrectionCircuit
import Historical.ResidueQuery

/-! The address-dependent start register for the shared signed correction
automaton. The same arithmetic applies to integer targets, padded product
residues, and nonnegative lifts of a measured modular target. -/
namespace PESS.QRACMConcreteCorrectionStart

open CorrectionAccess CountingDigits
open PESS.TableWordProgram PESS.SignedWordProgram PESS.UnrankWordProgram

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

def offset (p v j : ℕ) := ((v%p)+p-j)%p

private theorem offset_spec {p v j : ℕ} (hj : j<p) :
    (v:ℤ)-(j:ℤ) ≡ (offset p v j:ℤ) [ZMOD (p:ℤ)] := by
  have room : j≤v%p+p := by omega
  unfold Int.ModEq offset
  push_cast [Nat.cast_sub room]
  rw [Int.emod_emod]
  calc
    _ = ((v:ℤ)%(p:ℤ)-(j:ℤ))%(p:ℤ) := (Int.emod_sub_emod ..).symm
    _ = _ := by
      rw [show (v:ℤ)%(p:ℤ)+(p:ℤ)-(j:ℤ)=(v:ℤ)%(p:ℤ)-(j:ℤ)+(p:ℤ) by ring]
      simp

private theorem false_state_val {m : ℕ} [NeZero m] (r : ZMod m) :
    (stateEquiv m (false,r)).val=r.val := by
  cases m with
  | zero => exact (NeZero.ne (n:=0) rfl).elim
  | succ m =>
    simp [stateEquiv,finProdFinEquiv_apply_val,ZMod.finEquiv,ZMod.val,finTwoEquiv]
    rfl

private theorem register_lt {h d p v j : ℕ} (hd : d≤h) (hj : j<p) :
    (h+1)*offset p v j+d < (h+1)*p := by
  have pos : 0<p := by omega
  have hi := Nat.mod_lt (v%p+p-j) pos
  change offset p v j<p at hi
  have step := Nat.mul_le_mul_left (h+1) (show offset p v j+1≤p by omega)
  rw [Nat.mul_succ] at step
  omega

/-- The nonnegative target can enter the unranker after a modular reduction
against the first prime and a correction-support offset. -/
theorem state_value (ws os : List ℕ) (p d v j : ℕ) [NeZero (modulus ws p)]
    (hd : d≤ws.length) (hj : j<p) :
    (bin ws os p d ((v:ℤ)-(j:ℤ))).start.val = (ws.length+1)*offset p v j+d := by
  rw [ResidueQuery.same_bin ws os p d (offset_spec hj)]
  unfold bin CorrectionRank.select
  rw [false_state_val]
  have lt := register_lt (v:=v) hd hj
  change (((target ws d (offset p v j) : ℤ) : ZMod (modulus ws p))).val = _
  apply Int.ofNat_inj.mp
  rw [ZMod.val_intCast]
  change ((↑(ws.length+1):ℤ)*↑(offset p v j)+↑d) % ↑(modulus ws p)=_
  rw [← Nat.cast_mul, ← Nat.cast_add, ← Int.natCast_mod, Nat.mod_eq_of_lt lt]

/-- The arithmetic prefix emits the concrete correction state word, without
a scan over rows or over the target space. -/
def code {w n : ℕ} (h d p : ℕ) (v j : Fin n) : Program w n (n+9) :=
  .step (.arithmetic (.const (BitVec.ofNat w p))) <|
  .step (.arithmetic (.remainder (old v 1) (fresh (n:=n) (k:=1) 0 (by decide)))) <|
  .step (.arithmetic (.add (fresh (n:=n) (k:=2) 1 (by decide)) (fresh (n:=n) (k:=2) 0 (by decide)))) <|
  .step (.arithmetic (.subtract (fresh (n:=n) (k:=3) 2 (by decide)) (old j 3))) <|
  .step (.arithmetic (.remainder (fresh (n:=n) (k:=4) 3 (by decide))
    (fresh (n:=n) (k:=4) 0 (by decide)))) <|
  .step (.arithmetic (.const (BitVec.ofNat w (h+1)))) <|
  .step (.arithmetic (.multiply (fresh (n:=n) (k:=6) 5 (by decide))
    (fresh (n:=n) (k:=6) 4 (by decide)))) <|
  .step (.arithmetic (.const (BitVec.ofNat w (d+1)))) <|
  .step (.arithmetic (.add (fresh (n:=n) (k:=8) 6 (by decide))
    (fresh (n:=n) (k:=8) 7 (by decide)))) <|
  .done _

def out {n : ℕ} : Fin (n+9) := fresh 8 (by decide)

private theorem code_numeric {w n h d p v j : ℕ} (vr jr : Fin n) (values : Fin n → BitVec w)
    (hv : v<2^w) (hj : j<p) (bounds : 2*p<2^w)
    (hvr : values vr=BitVec.ofNat w v) (hjr : values jr=BitVec.ofNat w j) :
    (code h d p vr jr).eval values out = BitVec.ofNat w ((h+1)*offset p v j+d+1) := by
  have pos : 0<p := by omega
  have hp : p<2^w := by omega
  have hr := Nat.mod_lt v pos
  have oldValue : v%p+p<2^w := by omega
  have hdiff : v%p+p-j<2^w := (Nat.sub_le ..).trans_lt oldValue
  simp only [code,out,Program.eval,Op.eval,PESS.WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0), snoc_old (n:=n) (k:=1), snoc_old (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=0), snoc_fresh (n:=n) (k:=1), snoc_fresh (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=3), snoc_fresh (n:=n) (k:=4), snoc_fresh (n:=n) (k:=5),
    snoc_fresh (n:=n) (k:=6), snoc_fresh (n:=n) (k:=7), snoc_fresh (n:=n) (k:=8),
    old_zero,Nat.reduceLT,↓reduceDIte,hvr,hjr]
  rw [SignedWord.ofNat_mod hv hp,← BitVec.ofNat_add,
    BitVec.ofNat_sub_ofNat_of_le _ _ (hj.trans hp) (by omega),SignedWord.ofNat_mod hdiff hp,
    ← BitVec.ofNat_mul,← BitVec.ofNat_add]
  simp only [offset, Nat.add_assoc]

/-- Arithmetic on the address supplies the exact start word expected by
the existing clean correction unranker. -/
theorem code_correct {w n : ℕ} (ws os : List ℕ) (p d v j : ℕ) [NeZero (modulus ws p)]
    (vr jr : Fin n) (values : Fin n → BitVec w) (hd : d≤ws.length)
    (hv : v<2^w) (hj : j<p) (bounds : 2*p<2^w)
    (hvr : values vr=BitVec.ofNat w v) (hjr : values jr=BitVec.ofNat w j) :
    (code ws.length d p vr jr).eval values out =
      stateWord w (some (bin ws os p d ((v:ℤ)-(j:ℤ))).start) := by
  rw [code_numeric vr jr values hv hj bounds hvr hjr,stateWord,stateNumber,state_value ws os p d v j hd hj]

theorem code_steps {w n : ℕ} (h d p : ℕ) (v j : Fin n) : (code (w:=w) h d p v j).steps=9 := rfl

theorem code_records {w n : ℕ} (h d p : ℕ) (v j : Fin n) : (code (w:=w) h d p v j).capturedRecords=0 := rfl

end PESS.QRACMConcreteCorrectionStart
