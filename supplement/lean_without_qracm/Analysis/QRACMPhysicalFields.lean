import Analysis.QRACMPhysicalRegisters

/-! Binary field concatenation. Padded ranks fit without modular wrap,
and the all-zero tuple has exactly the all-zero packed address. -/
namespace PESS.QRACMPhysicalBudget
open QuantumAmplification QuantumPreparation QuantumCleanCircuit QuantumHadamard
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

structure FieldCode {X : Type} (x : X) (w : ℕ) where
  write : X → Fin (2^w)
  inj : Function.Injective write
  clear : write x = 0

namespace FieldCode
variable {X Y : Type} {x : X} {y : Y} {a b : ℕ}

def product (u : FieldCode x a) (v : FieldCode y b) : FieldCode (x,y) (a+b) where
  write p := finCongr (pow_add 2 a b).symm (finProdFinEquiv (u.write p.1,v.write p.2))
  inj := by
    intro i j h
    have H := finProdFinEquiv.injective ((finCongr _).injective h)
    exact Prod.ext (u.inj (congrArg Prod.fst H)) (v.inj (congrArg Prod.snd H))
  clear := by
    apply Fin.ext
    simp [finProdFinEquiv_apply_val,u.clear,v.clear]

def vector (u : FieldCode x a) : (m : ℕ) → FieldCode (fun _ : Fin m => x) (a*m)
  | 0 => ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _,rfl⟩
  | m+1 => by
    rw [Nat.mul_succ]
    let c := (u.vector m).product u
    exact ⟨fun f => c.write (fun i => f i.succ,f 0),by
      intro f g h
      have H := c.inj h
      funext i
      refine Fin.cases (congrArg Prod.snd H) (fun k => ?_) i
      exact congrFun (congrArg Prod.fst H) k,c.clear⟩

def number (N w : ℕ) [NeZero N] (h : N ≤ 2^w) : FieldCode (0:Fin N) w :=
  ⟨Fin.castLE h,fun _ _ e => Fin.ext (congrArg (fun u : Fin (2^w) => u.val) e),rfl⟩

def bit : FieldCode false 1 :=
  ⟨fun b => if b then 1 else 0,by intro i j; cases i <;> cases j <;> decide,rfl⟩

def bv (n : ℕ) : FieldCode (0:BitVec n) n :=
  ⟨BitVec.toFin,fun _ _ h => congrArg BitVec.ofFin h,rfl⟩

def time (m : ℕ) : FieldCode (0:ZMod (2^m)) m :=
  ⟨fun z => ⟨z.val,z.val_lt⟩,fun _ _ h => ZMod.val_injective _ (congrArg Fin.val h),
    Fin.ext ZMod.val_zero⟩

def change (u : FieldCode x a) (e : a = b) : FieldCode x b := e ▸ u

end FieldCode
end
end PESS.QRACMPhysicalBudget
