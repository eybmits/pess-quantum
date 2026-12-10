import Analysis.QRACMModularReader

/-! Decode the rank physically returned at a measured address. The second
witness exclusion uses the same flag as the coherent phase. -/
namespace PESS.QRACMModularReadout
open QRACMModularReaderLayout QRACMModularReaderSpace QRACMModularReaderWords QRACMModularReader
open QRACMConcreteTable QRACMConcretePayload SignedWordProgram TableWordProgram
open PESSProof.Dictionary WindowCappedPivot
noncomputable section
open Classical
set_option maxHeartbeats 650000

variable (ws os : List ℕ) (d : ℕ) (hd : d≤ws.length) (ok : balancedTest ws d=none)
variable (z : seed ws d) (q : ℕ) [NeZero q]
local notation "c₀" => C ws os d hd ok
local notation "z₀" => complete ws os d hd ok z
local notation "w₀" => W (os:=os) hd ok z
local notation "A₀" => domain ws os d q
local notation "P₀" => decoder ws os d hd ok z

def digits (n : ℕ) : QRACMRecovery.Input ws os :=
  let v : Input ws os := ⟨n % Population ws os,Nat.mod_lt _ (by positivity)⟩
  let p := QRACMConcreteTable.split ws os v
  ⟨⟨p.1,(split_length ws os v).1⟩,⟨p.2,(split_length ws os v).2⟩⟩

theorem digits_rank (x : QRACMRecovery.Input ws os) : digits ws os (wordRank ws os x).val=x := by
  let y := wordRank ws os x
  have K : inputMask ws os y=x.1.val++x.2.val := by
    change PaddedDense.digits (ws.length+os.length) (PaddedDense.code (x.1.val++x.2.val))=_
    simpa only [List.length_append,x.1.property,x.2.property] using PaddedDense.digits_code (x.1.val++x.2.val)
  have f : (⟨y.val % Population ws os,Nat.mod_lt _ (Nat.zero_lt_of_lt y.isLt)⟩:Input ws os)=y :=
    Fin.ext (Nat.mod_eq_of_lt y.isLt)
  apply Prod.ext <;> apply Subtype.ext
  · change (inputMask ws os ⟨y.val%_,_⟩).take ws.length=_
    rw [f,K,List.take_left' x.1.property]
  · change (inputMask ws os ⟨y.val%_,_⟩).drop ws.length=_
    rw [f,K,List.drop_left' x.1.property]

def measured (r : ZMod q) (skip : Option (QRACMRecovery.Input ws os)) (a : A₀) :=
  let D := QRACMModularReader.code ws os d hd ok z q r skip
  let G := lastCode ws os d hd ok z skip
  let v := D.code.eval (fun _=>BitVec.ofNat w₀ (rank ws os d q a).val)
  if (v D.result).getLsbD 0 then some (digits ws os (v (Fin.castLE G.le (P₀).rank)).toNat) else none

attribute [local irreducible] QRACMConcreteReaderWord.code wordWidth head tailCode

theorem valid_payload (reduced : ∀ a∈ws++os,a<q) (r : ZMod q)
    (a : A₀) (x : QRACMRecovery.Input ws os) (hit : QRACMModularReader.read ws os d hd ok z q r a=some x) :
    let i := (rank ws os d q a).val
    let u := (front ws os d hd ok z q r.val).eval (fun _=>BitVec.ofNat w₀ i)
    ((P₀).code.eval u) (P₀).rank = BitVec.ofNat w₀ (wordRank ws os x).val := by
  intro i u
  let K := r.val+q*a.1.val
  let s := slots ws os d hd ok
  have notLarge : K≤ws.sum+os.sum := by
    by_contra! h
    have H := large_empty hd ok z q r.val a h
    change QRACMModularReader.read ws os d hd ok z q r a=none at H
    rw [hit] at H; contradiction
  have g := positions ws os d hd ok q a
  obtain ⟨_,Nfit,sfit⟩ := range hd ok z q reduced
  obtain ⟨hw,_,_,_,_,_,_,_,_,_,sumFit,_⟩ := word_width c₀ z₀ .exact 0 (Nat.zero_le _)
  have p := head_correct (0:Fin 1) s (c₀).T q r.val (ws.sum+os.sum) (N (ws:=ws) (os:=os) (d:=d) q)
    i (fun _=>BitVec.ofNat w₀ i) rfl sfit ((rank ws os d q a).isLt.trans Nfit) Nfit sumFit (Nat.zero_lt_one.trans hw)
  have ptrEq : u ptr=BitVec.ofNat w₀ (addr ws os d hd ok q a).val := p.2.1.trans (congrArg _ g.2)
  have targetEq : u target=BitVec.ofNat w₀ K := p.2.2.1.trans (congrArg _ (by rw [g.1,Nat.mul_comm a.1.val]))
  have H := QRACMConcreteReaderWord.code_correct c₀ z₀ .exact (target (n:=1)) ptr (addr ws os d hd ok q a) K
    (notLarge.trans (le_max_right ..)) u ptrEq targetEq
  apply (H.2 (wordRank ws os x) ?_).1
  rw [QRACMConcreteReaderWord.exact_spec]
  have E := reader ws os d hd ok q z r.val a
  change _=(QRACMModularReader.read ws os d hd ok z q r a).map (wordRank ws os) at E
  rw [E,hit]; rfl

theorem measured_eq (reduced : ∀ a∈ws++os,a<q) (hq : q≤Population ws os) (r : ZMod q)
    (skip : Option (QRACMRecovery.Input ws os)) (a : A₀) :
    measured ws os d hd ok z q r skip a =
      QRACMRecovery.allowed (QRACMModularReader.read ws os d hd ok z q r) skip a := by
  let rd := QRACMModularReader.read ws os d hd ok z q r
  let D := QRACMModularReader.code ws os d hd ok z q r skip
  let G := lastCode ws os d hd ok z skip
  let i := (rank ws os d q a).val
  let u := (front ws os d hd ok z q r.val).eval (fun _=>BitVec.ofNat w₀ i)
  let v := D.code.eval (fun _=>BitVec.ofNat w₀ i)
  have flag : (v D.result).getLsbD 0=(QRACMRecovery.allowed rd skip a).isSome :=
    mark_legal ws os d hd ok z q reduced hq r skip a
  have retained : v (Fin.castLE G.le (P₀).rank)=((P₀).code.eval u) (P₀).rank := by
    simp only [v,D,u,QRACMModularReader.code,Program.eval_append,Program.eval_prefix]
  change (if (v D.result).getLsbD 0 then some (digits ws os (v (Fin.castLE G.le (P₀).rank)).toNat) else none)=_
  rw [flag]; cases h : QRACMRecovery.allowed rd skip a with
  | none => rfl
  | some x =>
    have hit := (Option.filter_eq_some_iff.mp h).1
    have ret := valid_payload ws os d hd ok z q reduced r a x hit
    change (P₀).code.eval u (P₀).rank=BitVec.ofNat w₀ (wordRank ws os x).val at ret
    have fit := (word_width c₀ z₀ .exact 0 (Nat.zero_le _)).2.2.2.2.2.2.2.2.2.1
    simp only [Option.isSome_some,ite_true,retained,ret,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ((wordRank ws os x).isLt.trans fit),digits_rank]
end
end PESS.QRACMModularReadout
