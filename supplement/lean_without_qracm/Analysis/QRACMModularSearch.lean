import Analysis.QRACMModularReader
import Analysis.QRACMNativeRanks
import PESS.TableWordSearch

/-! The two measured witness searches use the retained word reader. Each
native iteration returns its workspace to zero before the next reflection. -/
namespace PESS.QRACMModularSearch
open QRACMModularReaderLayout QRACMModularReaderSpace QRACMModularReader
open TableWordProgram TableWordQuantum SearchExecution SearchReindex DenseBin DenseAlgorithmLaw QuantumAmplification
open ResidueFamily WindowCappedPivot PESSProof.Dictionary
noncomputable section
open Classical
set_option maxHeartbeats 650000

variable {ws os : List ℕ} {d : ℕ} (hd : d≤ws.length) (ok : balancedTest ws d=none)
variable (z : seed ws d) (q : ℕ) [NeZero q] (reduced : ∀ a∈ws++os,a<q)
variable (hq : q≤QRACMConcreteTable.Population ws os) (r : ZMod q) (skip : Option (Mask ws os))

local notation "w₀" => W (os:=os) hd ok z
local notation "A₀" => domain ws os d q
local notation "rd₀" => QRACMModularReader.read ws os d hd ok z q r
local notation "D₀" => QRACMModularReader.code ws os d hd ok z q r skip

def source (x : SearchBasis A₀) : Frame w₀ 1 1 (Fin 4 × Unit) :=
  (fun _=>BitVec.ofNat w₀ x.1.val,0,(x.2,()))

include reduced in
theorem source_inj : Function.Injective (source (os:=os) hd ok z q) := by
  intro x y he
  apply Prod.ext
  · have eq := congrArg (fun s : Frame w₀ 1 1 (Fin 4 × Unit) => (s.1 0).toNat) he
    change (BitVec.ofNat w₀ x.1.val).toNat=(BitVec.ofNat w₀ y.1.val).toNat at eq
    have H := (range hd ok z q reduced).1
    exact Fin.ext (by simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (x.1.isLt.trans_le H),
      Nat.mod_eq_of_lt (y.1.isLt.trans_le H)] using eq)
  · exact congrArg (fun s : Frame w₀ 1 1 (Fin 4 × Unit) => s.2.2.1) he

def selected : Fin (D₀).out × Fin w₀ := ((D₀).result,⟨0,NeZero.pos _⟩)

def phase (v : State (SearchBasis A₀)) := TableWordPhase.logicalTaggedPhase (D₀).code
  (selected hd ok z q r skip) (source (os:=os) hd ok z q) v

include reduced hq in
theorem phase_correct (v : State (SearchBasis A₀)) :
    phase hd ok z q r skip v=phaseFlip
      (markWith (order (ws:=ws) (os:=os) (d:=d) q) (fun a => (QRACMRecovery.allowed rd₀ skip a).isSome)) v := by
  unfold phase
  rw [TableWordPhase.logicalTaggedPhase_correct _ _ _ (source_inj hd ok z q reduced) (fun _=>rfl)]
  congr 1
  funext x
  change (((D₀).code.eval (fun _=>BitVec.ofNat w₀ x.1.val) (D₀).result).getLsbD 0 && decide (x.2=0))=_
  unfold markWith
  split
  next valid =>
    let e := order (ws:=ws) (os:=os) (d:=d) q
    let a := e.symm ⟨x.1.val,valid⟩
    have atRank : (rank ws os d q a).val=x.1.val := congrArg Fin.val (e.apply_symm_apply ⟨x.1.val,valid⟩)
    have H := mark_legal ws os d hd ok z q reduced hq r skip a
    dsimp only at H
    rw [atRank] at H
    rw [H]
  next invalid =>
    have H := mark_padding ws os d hd ok z q reduced r skip x.1.val
      (by rw [←card_eq]; exact Nat.le_of_not_gt invalid) (x.1.isLt.trans_le (range hd ok z q reduced).1)
    rw [H]
    simp

def nativeFlag (a : A₀) := (((D₀).code.eval (fun _=>BitVec.ofNat w₀ (rank ws os d q a).val)) (D₀).result).getLsbD 0

include reduced hq in
theorem flag_eq : nativeFlag hd ok z q r skip = (fun a => (QRACMRecovery.allowed rd₀ skip a).isSome) :=
  funext (mark_legal ws os d hd ok z q reduced hq r skip)

include reduced hq in
theorem nativePhase (v : State (SearchBasis A₀)) :
    phase hd ok z q r skip v=phaseFlip (markWith (order (ws:=ws) (os:=os) (d:=d) q)
      (nativeFlag hd ok z q r skip)) v := by
  rw [flag_eq hd ok z q reduced hq]
  exact phase_correct hd ok z q reduced hq r skip v

def search (cap : ℕ) [NeZero cap] := bindLaw (QRACMNativeRanks.law cap) (fun j => TableWordSearch.searchLaw
    (phase hd ok z q r skip) (order (ws:=ws) (os:=os) (d:=d) q)
    (nativeFlag hd ok z q r skip) (nativePhase hd ok z q reduced hq r skip) j.val)

theorem search_eq (cap : ℕ) [NeZero cap] : search hd ok z q reduced hq r skip cap =
    DenseAlgorithmLaw.searchLaw (fun a => (QRACMRecovery.allowed rd₀ skip a).isSome) cap := by
  unfold search
  rw [QRACMNativeRanks.uniform]
  rw [TableWordSearch.searchLaw_average,flag_eq hd ok z q reduced hq]

end
end PESS.QRACMModularSearch
