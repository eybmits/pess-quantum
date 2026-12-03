import PESS.TableWordProgram
import PESS.SignedWordProgram

/-! A fixed classical table compiled to one ordinary reversible circuit.
Constants are inserted by a classical traversal. The generated circuit uses
no coherent memory primitive. -/
namespace PESS.PaperNativeRead

open WordArithmeticProgram SignedWordProgram

def update {w n : ℕ} (a prev : Fin n) (key mask : BitVec w) : Program w n (n+4) :=
  .step (.const key) <|
  .step (.const mask) <|
  .step (.equal (old a 2) (fresh (n:=n) (k:=2) 0 (by decide))) <|
  .step (.select (fresh (n:=n) (k:=3) 2 (by decide)) (fresh (n:=n) (k:=3) 1 (by decide))
    (old prev 3)) (.done _)

private theorem update_eval {w n : ℕ} (hw : 0<w) (a prev : Fin n) (key mask : BitVec w)
    (v : Fin n → BitVec w) :
    (update a prev key mask).eval v (fresh (n:=n) (k:=4) 3 (by decide)) =
      if v a = key then mask else v prev := by
  simp only [update, Program.eval, Op.eval, snoc_old (n:=n) (k:=0), snoc_old (n:=n) (k:=1),
    snoc_old (n:=n) (k:=2), snoc_fresh (n:=n) (k:=0), snoc_fresh (n:=n) (k:=1),
    snoc_fresh (n:=n) (k:=2), snoc_fresh (n:=n) (k:=3),
    old_zero, Nat.reduceLT, ↓reduceDIte, booleanWord_lsb hw, beq_iff_eq]

structure Packed (w : ℕ) where
  out : ℕ
  code : Program w 1 out
  result : Fin out

def build {w : ℕ} (base : ℕ) : List (BitVec w) → Packed w
  | [] => ⟨2, Program.single (.const 0), Fin.last 1⟩
  | b :: bs =>
    let t := build (base+1) bs
    ⟨t.out+4, t.code.append (update (Fin.castLE t.code.le 0) t.result (BitVec.ofNat w base) b),
        fresh (n:=t.out) (k:=4) 3 (by decide)⟩

private theorem build_eval {w : ℕ} (hw : 0<w) (bs : List (BitVec w)) (base : ℕ)
    (a : BitVec w) (bound : base + bs.length ≤ 2^w) :
    let p := build base bs
    p.code.eval (fun _ => a) p.result =
      if base ≤ a.toNat then bs[a.toNat-base]?.getD 0 else 0 := by
  induction bs generalizing base with
  | nil => simp [build, Program.single, Program.eval, Op.eval, Fin.snoc]
  | cons b bs ih =>
    have h : base < 2^w := by simp only [List.length_cons] at bound; omega
    have ht : base+1+bs.length ≤ 2^w := by simp only [List.length_cons] at bound; omega
    simp only [build]
    rw [Program.eval_append, update_eval hw, Program.eval_prefix, ih _ ht]
    have eq_iff : a = BitVec.ofNat w base ↔ a.toNat = base := by
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    change (if a = BitVec.ofNat w base then _ else _) = _
    simp only [eq_iff]
    by_cases e : a.toNat = base
    · simp [e]
    · by_cases lo : base ≤ a.toNat
      · have hs : a.toNat-base = a.toNat-(base+1)+1 := by omega
        simp [lo,e,hs,show base+1 ≤ a.toNat by omega]
      · simp [lo,e,show ¬base+1 ≤ a.toNat by omega]

theorem steps_bound {w : ℕ} (bs : List (BitVec w)) (base : ℕ) :
    (build base bs).code.steps ≤ 1+4*bs.length := by
  induction bs generalizing base with
  | nil => exact Nat.le_refl 1
  | cons b bs ih =>
    have ht := ih (base+1)
    have hu {n : ℕ} (i j : Fin n) (k v : BitVec w) : (update i j k v).steps = 4 := rfl
    simp only [build, List.length_cons]
    rw [Program.steps_append, hu]
    omega

def compiledTable {w : ℕ} (t : TableWordProgram.Table w) := build 0 (t.entries.toList.take (2^w))

theorem table_value {w : ℕ} [NeZero w] (t : TableWordProgram.Table w) (addr : BitVec w) :
    let p := compiledTable t
    p.code.eval (fun _ => addr) p.result = t.read addr := by
  dsimp only [compiledTable]
  rw [build_eval (Nat.pos_of_ne_zero (NeZero.ne w)) _ _ _ (by simp)]
  by_cases h : addr.toNat < t.size <;> simp [TableWordProgram.Table.read, h, addr.isLt]

def outputs {w : ℕ} (t : TableWordProgram.Table w) (j : Fin w) :=
  ((compiledTable t).result, j)

theorem gate_count {w : ℕ} [NeZero w] (t : TableWordProgram.Table w) :
    (WordArithmeticNative.native (compiledTable t).code (outputs t)).eventCost.card ≤
      12 * (w + 1 + 43 * (w+1)^2 * (1 + 4*t.size)) + 2*w := by
  apply (WordArithmeticNative.native_event_bound _ _).trans
  have hl := steps_bound (t.entries.toList.take (2^w)) 0
  have ht : (t.entries.toList.take (2^w)).length ≤ t.size := by simp
  have hb := hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 ht) 1)
  simp only [one_mul, compiledTable]
  gcongr

open QuantumAlg AIGNative WordArithmeticNative

/-- Concrete reversible circuit on clean scratch, including every output bit,
restoration, and the size of its native event list. -/
theorem read_circuit {w : ℕ} [NeZero w] (t : TableWordProgram.Table w) (a : BitVec w)
    (x : BooleanCompiler.State (1*w + 3*(compiled (compiledTable t).code).aig.decls.size + w))
    (hin : ∀ i : Fin (1*w), BooleanCompiler.read (inputWire (by omega) i) x =
      assignment (fun _ : Fin 1 => a) i)
    (hc : BooleanCompiler.CleanFrom (1*w) (3*(compiled (compiledTable t).code).aig.decls.size) x) :
    let p := (compiledTable t).code
    let o := outputs t
    (native p o).eventCost.card ≤ 12*(w+1+43*(w+1)^2*(1+4*t.size))+2*w ∧
    ∃ y : BooleanCompiler.State (1*w + 3*(compiled p).aig.decls.size + w),
      (native p o).applyNormalized OracleModel.emptyInterpretation
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm x)) =
        NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm y) ∧
      (∀ i : Fin (1*w+3*(compiled p).aig.decls.size+w),
        i.val < 1*w+3*(compiled p).aig.decls.size → BooleanCompiler.read i y = BooleanCompiler.read i x) ∧
      (∀ j : Fin w, BooleanCompiler.read (refOutput (compiled p).aig (refs p o) j).target y =
        (BooleanCompiler.read (refOutput (compiled p).aig (refs p o) j).target x ^^
        (t.read a).getLsbD j.val)) := by
  obtain ⟨_,y,hy,hr,hout⟩ := native_refines (compiledTable t).code (outputs t)
    (fun _ : Fin 1 => a) x hin hc
  refine ⟨gate_count t, y, hy, hr, ?_⟩
  intro j
  have hj := hout j
  change _ = (_ ^^ (((compiledTable t).code.eval (fun _ => a) (compiledTable t).result).getLsbD j.val)) at hj
  rw [table_value t a] at hj
  exact hj

end PESS.PaperNativeRead
