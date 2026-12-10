import Analysis.QRACMMeasuredPacking
import Analysis.QRACMModularReaderSpace
import Analysis.QRACMModularReaderWords

/-! A measured residue and an optional previously found mask specialize one
fixed QRACM program for either of the two witness searches. -/
namespace PESS.QRACMModularReader
open QRACMModularReaderLayout QRACMModularReaderSpace QRACMModularReaderWords
open TableWordProgram SignedWordProgram ResidueFamily PivotAccess WindowCappedPivot
open PESSProof.Dictionary QRACMConcreteTable QRACMConcretePayload
noncomputable section
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

variable (ws os : List ℕ) (d : ℕ) (hd : d≤ws.length) (ok : balancedTest ws d=none)
variable (z : seed ws d) (q : ℕ) [NeZero q]
local notation "c₀" => C ws os d hd ok
local notation "z₀" => complete ws os d hd ok z
local notation "w₀" => W (os:=os) hd ok z
local notation "N₀" => N (ws:=ws) (os:=os) (d:=d) q
local notation "A₀" => domain ws os d q
abbrev Mask := QRACMRecovery.Input ws os
def skipIndex (skip : Option (Mask ws os)) := (skip.map (fun x => (QRACMMeasuredPacking.pack (x.1.val++x.2.val)).value)).getD (Population ws os)

def read (r : ZMod q) (a : A₀) :=
  let _ := (c₀).modulusNe z
  QRACMRecovery.reader ws os d q ((c₀).firstTable z) r.val a

def front (v : ℕ) := head (w:=w₀) (0:Fin 1) (slots ws os d hd ok) (c₀).T q v (ws.sum+os.sum) N₀

def decoder := QRACMConcreteReaderWord.code c₀ z₀ .exact (target (n:=1)) ptr

private abbrev high := Fin.castLE (decoder ws os d hd ok z).code.le (tooHigh (n:=1))
private abbrev legal := Fin.castLE (decoder ws os d hd ok z).code.le (validAddr (n:=1))

def lastCode (skip : Option (Mask ws os)) :=
  let D := decoder ws os d hd ok z
  tailCode (w:=w₀) D.flag D.rank (high ws os d hd ok z) (legal ws os d hd ok z) (skipIndex ws os skip)

def code (r : ZMod q) (skip : Option (Mask ws os)) : SignedKeyWordProgram.Code w₀ 1 :=
  let D := decoder ws os d hd ok z
  let G := lastCode ws os d hd ok z skip
  ⟨D.out+6,((front ws os d hd ok z q r.val).append D.code).append G,out⟩

private theorem skipped (x : Mask ws os) (skip : Option (Mask ws os)) (fit : Population ws os<2^w₀) :
    Bool.not (BitVec.ofNat w₀ (wordRank ws os x).val == BitVec.ofNat w₀ (skipIndex ws os skip)) = decide (some x≠skip) := by
  let f := wordRank ws os
  have sm (v : Mask ws os) : (f v).val<2^w₀ := (f v).isLt.trans fit
  cases skip with
  | none =>
    have ne : BitVec.ofNat w₀ (f x).val≠BitVec.ofNat w₀ (Population ws os) := by
      intro eq
      have e := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (sm x),Nat.mod_eq_of_lt fit] at e
      exact (f x).isLt.ne e
    simpa [skipIndex,f,wordRank] using ne
  | some y =>
    have iff : BitVec.ofNat w₀ (f x).val=BitVec.ofNat w₀ (f y).val ↔ x=y := by
      refine ⟨fun h=>wordRank_inj ws os (Fin.ext ?_), by rintro rfl; rfl⟩
      simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (sm x),Nat.mod_eq_of_lt (sm y)] using congrArg BitVec.toNat h
    by_cases h : x=y
    · subst y; simp [skipIndex,wordRank]
    · have h' := mt iff.mp h
      simpa [skipIndex,f,wordRank,h] using h'

attribute [local irreducible] QRACMConcreteReaderWord.code wordWidth head tailCode

omit [NeZero q] in
private theorem finish (r : ZMod q) (skip : Option (Mask ws os)) (V : Fin 1 → BitVec w₀) :
    let D := code ws os d hd ok z q r skip
    let P := decoder ws os d hd ok z
    let u := (front ws os d hd ok z q r.val).eval V
    let v := P.code.eval u
    ((D.code.eval V) D.result).getLsbD 0 =
      ((u validAddr).getLsbD 0 && !(u tooHigh).getLsbD 0 && (v P.flag).getLsbD 0 &&
        !(v P.rank == BitVec.ofNat w₀ (skipIndex ws os skip))) := by
  intro D P u v
  have H := tail_correct (NeZero.pos w₀) P.flag P.rank (high ws os d hd ok z) (legal ws os d hd ok z)
    (skipIndex ws os skip) v
  have HL : v (legal ws os d hd ok z)=u validAddr := P.code.eval_prefix u _
  have HH : v (high ws os d hd ok z)=u tooHigh := P.code.eval_prefix u _
  rw [HL,HH] at H
  simpa only [D,code,lastCode,v,P,u,Program.eval_append] using H

theorem mark_legal (reduced : ∀ a∈ws++os,a<q) (hq : q≤Population ws os)
    (r : ZMod q) (skip : Option (Mask ws os)) (a : A₀) :
    let i := (rank ws os d q a).val
    let D := code ws os d hd ok z q r skip
    ((D.code.eval (fun _=>BitVec.ofNat w₀ i)) D.result).getLsbD 0 =
      (QRACMRecovery.allowed (read ws os d hd ok z q r) skip a).isSome := by
  intro i D
  let s := slots ws os d hd ok
  let S := ws.sum+os.sum
  let K := r.val+q*a.1.val
  let V : Fin 1 → BitVec w₀ := fun _=>BitVec.ofNat w₀ i
  let H := front ws os d hd ok z q r.val
  let u := H.eval V
  let P := decoder ws os d hd ok z
  let v := P.code.eval u
  let ptr' := addr ws os d hd ok q a
  obtain ⟨_,Nfit,sfit⟩ := range hd ok z q reduced
  obtain ⟨hw,_,_,_,_,_,_,_,_,popFit,spanFit,_⟩ := word_width c₀ z₀ .exact 0 (Nat.zero_le _)
  have wp : 0<w₀ := Nat.zero_lt_one.trans hw
  have valid : i < N₀ := (rank ws os d q a).isLt
  have kh := lift_fits hd ok z q hq r a
  obtain ⟨liftVal,position⟩ := positions ws os d hd ok q a
  have computed := head_correct (0:Fin 1) s (c₀).T q r.val S N₀ i V rfl sfit (valid.trans Nfit) Nfit spanFit wp
  have hv : r.val+i/s*q=K := by rw [liftVal,Nat.mul_comm a.1.val]
  change (u validAddr).getLsbD 0=decide (i < N₀) ∧ u ptr=BitVec.ofNat w₀ ((i%s)*(c₀).T) ∧
    u target=BitVec.ofNat w₀ (r.val+i/s*q) ∧
    (r.val+i/s*q<2^w₀ → (u tooHigh).getLsbD 0=decide (S<r.val+i/s*q)) at computed
  obtain ⟨legal₀,ptr₀,target₀,high₀⟩ := computed
  have htarget : u target=BitVec.ofNat w₀ K := target₀.trans (congrArg _ hv)
  have hptr : u ptr=BitVec.ofNat w₀ ptr'.val := ptr₀.trans (congrArg _ position)
  rw [hv] at high₀
  have f := finish ws os d hd ok z q r skip V
  change ((D.code.eval V) D.result).getLsbD 0 =
    ((u validAddr).getLsbD 0 && !(u tooHigh).getLsbD 0 && (v P.flag).getLsbD 0 &&
      !(v P.rank == BitVec.ofNat w₀ (skipIndex ws os skip))) at f
  rw [f, legal₀, decide_eq_true valid, high₀ kh]
  by_cases highTarget : S<K
  · have empty := large_empty hd ok z q r.val a highTarget
    change read ws os d hd ok z q r a=none at empty
    simp [highTarget,QRACMRecovery.allowed,empty]
  · have kt : K≤max (c₀).cap S := (Nat.le_of_not_gt highTarget).trans (le_max_right ..)
    have loaded := QRACMConcreteReaderWord.code_correct c₀ z₀ .exact (target (n:=1)) ptr ptr' K kt u hptr htarget
    have hr := QRACMConcreteReaderWord.exact_spec c₀ z₀ K ptr'
    have hm := reader ws os d hd ok q z r.val a
    change QRACMConcreteTable.readExact c₀ z₀ K ptr'=(read ws os d hd ok z q r a).map (wordRank ws os) at hm
    dsimp only at loaded
    rw [hr,hm] at loaded
    change (v P.flag).getLsbD 0=_ ∧ _ at loaded
    cases ex : read ws os d hd ok z q r a with
    | none =>
      have flag := loaded.1
      rw [ex] at flag
      simp [highTarget,flag,QRACMRecovery.allowed,ex]
    | some x =>
      have flag := loaded.1
      rw [ex] at flag
      have ret := (loaded.2 (wordRank ws os x) (by rw [ex]; rfl)).1
      change v P.rank=_ at ret
      simp only [highTarget,decide_false,Bool.not_false,Bool.true_and,ret,flag,Option.map_some,Option.isSome_some]
      rw [skipped ws os d hd ok z x skip popFit]
      simp only [QRACMRecovery.allowed,ex,Option.filter_some]
      by_cases ne : some x≠skip <;> simp [ne]

theorem mark_padding (reduced : ∀ a∈ws++os,a<q) (r : ZMod q) (skip : Option (Mask ws os))
    (i : ℕ) (invalid : N₀ ≤ i) (fit : i<2^w₀) :
    let D := code ws os d hd ok z q r skip
    ((D.code.eval (fun _=>BitVec.ofNat w₀ i)) D.result).getLsbD 0=false := by
  intro D
  let H := front ws os d hd ok z q r.val
  let u := H.eval (fun _ => BitVec.ofNat w₀ i)
  let P := decoder ws os d hd ok z
  let v := P.code.eval u
  obtain ⟨_,Nfit,sfit⟩ := range hd ok z q reduced
  obtain ⟨hw,_,_,_,_,_,_,_,_,_,spanFit,_⟩ := word_width c₀ z₀ .exact 0 (Nat.zero_le _)
  have wp : 0<w₀ := Nat.zero_lt_one.trans hw
  have F := (head_correct (0:Fin 1) (slots ws os d hd ok) (c₀).T q r.val (ws.sum+os.sum) N₀ i
    (fun _=>BitVec.ofNat w₀ i) rfl sfit fit Nfit spanFit wp).1
  have h := finish ws os d hd ok z q r skip (fun _=>BitVec.ofNat w₀ i)
  dsimp only at h
  change (u validAddr).getLsbD 0=_ at F
  change ((D.code.eval _) D.result).getLsbD 0=((u validAddr).getLsbD 0 && _ && _ && _) at h
  rw [F,decide_eq_false (not_lt.mpr invalid)] at h
  exact h.trans (by simp)

end
end PESS.QRACMModularReader
