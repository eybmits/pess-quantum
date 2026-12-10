import Analysis.QRACMConcreteRestoreWord
import Historical.IntegerRunResourcesTrial

/-! Identify the emitted correction choice wires with the grouped
two-bit signed prefix and the ordinary binary suffix. -/
namespace PESS.QRACMConcreteCorrectionBits

open CorrectionAccess CorrectionRank CountingEncoding CountingDigits CountingBitAdditive
open PESSProof.Dictionary QRACMConcreteRestoreWord

set_option maxHeartbeats 1500000

def signBits (s : Sign) : List Bool := encodeBits 2 (signCode s)

def choiceWord (s : List Sign) (y : List Bool) : List Bool := s.flatMap signBits++y

private theorem recover_aligned {p : ℕ} (d : List (List (Place p))) (bits : List (List Bool))
    (h : List.Forall₂ (fun xs (bs : List Bool) => bs.length = xs.length) d bits) :
    List.zipWith encodeBits (d.map List.length) (bits.map CountingDigits.value)=bits := by
  induction h with
  | nil => rfl
  | @cons a bs as bss eq next ih =>
    simp only [List.map_cons,List.zipWith_cons_cons,ih]
    rw [← eq,encodeBits_value_inverse]

private theorem ident_from_parsed {p : ℕ} (d : List (List (Place p))) (word ref : List Bool)
    (len : word.length=bitLength d) (refLen : ref.length=bitLength d)
    (same : (parseBits d word).map CountingDigits.value=(parseBits d ref).map CountingDigits.value) :
    word=ref := by
  obtain ⟨hl,flat⟩ := parseBits_correct d word len
  obtain ⟨hl',flat'⟩ := parseBits_correct d ref refLen
  have eq := (recover_aligned d _ hl).symm.trans ((congrArg
    (List.zipWith encodeBits (d.map List.length)) same).trans (recover_aligned d _ hl'))
  exact flat.symm.trans ((congrArg List.flatten eq).trans flat')

private theorem append_aligned {X Y : Type} {P : X → Y → Prop}
    {a b : List X} {x y : List Y} (h : List.Forall₂ P a x) (h' : List.Forall₂ P b y) :
    List.Forall₂ P (a++b) (x++y) := by
  induction h with
  | nil => exact h'
  | cons h ht ih => exact .cons h ih

private theorem canonical {p : ℕ} (ws os : List ℕ) (H : ℤ)
    (s : List Sign) (y : List Bool) (hs : s.length=ws.length) (hy : y.length=os.length) :
    let ds := reduced p (program H ws os)
    let witness := (s.map signBits)++y.map (fun b => [b])
    witness.flatten=choiceWord s y ∧
    List.Forall₂ (fun ds (bs : List Bool) => bs.length=ds.length) ds witness ∧
    witness.map CountingDigits.value=encoded s y := by
  dsimp only
  constructor
  · have cells : (List.map (fun b => [b]) y).flatten=y := by
      clear hy
      induction y with
      | nil => rfl
      | cons b y ih => simp [ih]
    simp [choiceWord,List.flatMap,cells]
  constructor
  · unfold program reduced
    rw [List.map_append]
    apply append_aligned
    · induction ws generalizing s with
      | nil =>
        obtain rfl : s=[] := List.length_eq_zero_iff.mp hs
        exact .nil
      | cons a ws ih =>
        cases s with
        | nil => simp at hs
        | cons z zs =>
          simp only [List.map_cons]
          exact .cons (by simp [signBits,encodeBits_length,signedDigit]) (ih _ (Nat.succ.inj hs))
    · induction os generalizing y with
      | nil =>
        obtain rfl : y=[] := List.length_eq_zero_iff.mp hy
        exact .nil
      | cons a os ih =>
        cases y with
        | nil => simp at hy
        | cons z zs =>
          exact .cons (by simp [binaryDigit]) (ih _ (Nat.succ.inj hy))
  · simp only [encoded,List.map_append,List.map_map,Function.comp_def]
    congr 1
    · apply List.map_congr_left
      intro sign _
      cases sign <;> rfl
    · apply List.map_congr_left
      intro b _
      cases b <;> rfl

/-- Raw choice bits are determined by the parsed words and their real widths. -/
theorem parsed_choice_word (ws os : List ℕ) (p : ℕ) (s : List Sign) (y : List Bool)
    (word : List Bool) (hs : s.length=ws.length) (hy : y.length=os.length)
    (len : word.length=2*ws.length+os.length)
    (parsed : (parseBits (digits ws os p) word).map CountingDigits.value=encoded s y) :
    word=choiceWord s y := by
  let ds := digits ws os p
  let ready := (s.map signBits)++y.map (fun b => [b])
  obtain ⟨flat,aligned,values⟩ := canonical (p:=modulus ws p) ws os (ws.length+1) s y hs hy
  have hlen : (choiceWord s y).length=bitLength ds := by
    rw [← flat]
    exact aligned_flatten_length ds ready aligned
  have parse : parseBits ds (choiceWord s y)=ready := by
    rw [← flat]
    exact parseBits_flatten ds ready aligned
  apply ident_from_parsed ds word (choiceWord s y)
    (len.trans (IntegerRunResources.digit_lengths ws os p).1.symm) hlen
  rw [parse]
  exact parsed.trans values.symm

def restoreInputs {n : ℕ} : List (Fin n) → List (Fin n) → List (Inputs n)
  | pivot::ps,hi::lo::cs => ⟨pivot,hi,lo⟩::restoreInputs ps cs
  | _,_ => []

/-- Pair the decoded sign wires with the little-endian pivot bit wires. -/
theorem restoreInputs_spec {w n : ℕ} (values : Fin n → BitVec w)
    (piv corr : List (Fin n)) (x : List Bool) (s : List Sign) (y : List Bool)
    (same : x.length=s.length)
    (hp : piv.map (fun i => (values i).getLsbD 0)=x)
    (hc : UnrankWordExecution.bits values corr=choiceWord s y) :
    List.Forall₂ (inputEquals values) (restoreInputs piv corr) (x.zip s) := by
  induction s generalizing piv corr x with
  | nil =>
    obtain rfl : x=[] := List.length_eq_zero_iff.mp same
    have ep : piv=[] := List.eq_nil_of_length_eq_zero (by simpa using congrArg List.length hp)
    subst piv
    exact .nil
  | cons sign ss ih =>
    cases x with
    | nil => simp at same
    | cons b bs =>
      cases piv with
      | nil => simp at hp
      | cons i piv =>
        cases corr with
        | nil => cases sign <;> simp [UnrankWordExecution.bits,choiceWord,signBits,encodeBits,signCode] at hc
        | cons a corr =>
          cases corr with
          | nil => cases sign <;> simp [UnrankWordExecution.bits,choiceWord,signBits,encodeBits,signCode] at hc
          | cons z corr =>
            obtain ⟨pbit,pnext⟩ := List.cons.inj hp
            have shape : ∃ hi lo, signBits sign=[hi,lo] := by
              cases sign <;> exact ⟨_,_,rfl⟩
            obtain ⟨hi,lo,he⟩ := shape
            have bits : (!(values a).getLsbD 0)=hi ∧ (!(values z).getLsbD 0)=lo ∧
                UnrankWordExecution.bits values corr=choiceWord ss y := by
              change (!(values a).getLsbD 0)::(!(values z).getLsbD 0)::UnrankWordExecution.bits values corr =
                signBits sign++choiceWord ss y at hc
              rw [he] at hc
              exact ⟨(List.cons.inj hc).1,(List.cons.inj (List.cons.inj hc).2).1,
                (List.cons.inj (List.cons.inj hc).2).2⟩
            refine .cons ⟨pbit,?_,?_⟩ (ih _ _ _ (Nat.succ.inj same) pnext bits.2.2)
            · cases sign <;> simp_all [signBits,encodeBits,signCode,highChoice]
            · cases sign <;> simp_all [signBits,encodeBits,signCode,lowChoice]

end PESS.QRACMConcreteCorrectionBits
