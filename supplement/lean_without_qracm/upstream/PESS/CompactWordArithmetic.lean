module

public import PESS.TableWordProgram
public import PESS.SignedWordProgram

@[expose] public section

/-! Literal word arithmetic for mixed-radix coordinates and modular dictionary keys. -/

namespace PESS.CompactWordArithmetic

open PESS.TableWordProgram PESS.SignedWordProgram

set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

theorem div_ofNat {w : ℕ} (x y : ℕ) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    BitVec.ofNat w x / BitVec.ofNat w y = BitVec.ofNat w (x / y) := by
  rw [BitVec.udiv_def]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem mod_ofNat {w : ℕ} (x y : ℕ) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    BitVec.ofNat w x % BitVec.ofNat w y = BitVec.ofNat w (x % y) := by
  rw [BitVec.umod_def]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

def digitCode {w n : ℕ} (place radix : ℕ) (rank : Fin n) : Program w n (n + 4) :=
  .step (.arithmetic (.const (BitVec.ofNat w place))) <|
  .step (.arithmetic (.divide (old rank 1) (fresh (n := n) (k := 1) 0 (by decide)))) <|
  .step (.arithmetic (.const (BitVec.ofNat w radix))) <|
  .step (.arithmetic (.remainder (fresh (n := n) (k := 3) 1 (by decide))
    (fresh (n := n) (k := 3) 2 (by decide)))) <|
  .done _

def digitResult {n : ℕ} : Fin (n + 4) := fresh 3 (by decide)

theorem digitCode_value {w n : ℕ} (place radix : ℕ) (rank : Fin n)
    (values : Fin n → BitVec w) (r : ℕ) (hr : r < 2 ^ w)
    (hp : place < 2 ^ w) (hd : radix < 2 ^ w)
    (hv : values rank = BitVec.ofNat w r) :
    (digitCode place radix rank).eval values digitResult =
      BitVec.ofNat w (r / place % radix) := by
  simp only [digitCode, Program.eval, Op.eval, PESS.WordArithmeticProgram.Op.eval,
    digitResult, snoc_old (n := n) (k := 0), snoc_old (n := n) (k := 1),
    snoc_old (n := n) (k := 2), snoc_fresh (n := n) (k := 0),
    snoc_fresh (n := n) (k := 1), snoc_fresh (n := n) (k := 2),
    snoc_fresh (n := n) (k := 3), old_zero, Nat.reduceLT, ↓reduceDIte]
  rw [hv, div_ofNat r place hr hp,
    mod_ofNat (r / place) radix ((Nat.div_le_self _ _).trans_lt hr) hd]

structure Item where
  place : ℕ
  radix : ℕ
  weight : ℕ

def Item.value (item : Item) (r : ℕ) : ℕ := r / item.place % item.radix * item.weight

def accumulateCode {w n : ℕ} (item : Item) (rank accumulator : Fin n) : Program w n (n + 7) :=
  (digitCode item.place item.radix rank).append <|
  .step (.arithmetic (.const (BitVec.ofNat w item.weight))) <|
  .step (.arithmetic (.multiply (old (digitResult (n := n)) 1)
    (fresh (n := n + 4) (k := 1) 0 (by decide)))) <|
  .step (.arithmetic (.add (old (old accumulator 4) 2) (fresh (n := n + 4) (k := 2) 1 (by decide)))) <|
  .done _

def accumulatorResult {n : ℕ} : Fin (n + 7) := fresh (n := n + 4) (k := 3) 2 (by decide)

theorem accumulateCode_value {w n : ℕ} (item : Item) (rank accumulator : Fin n)
    (values : Fin n → BitVec w) (r A : ℕ) (hr : r < 2 ^ w)
    (hp : item.place < 2 ^ w) (hd : item.radix < 2 ^ w)
    (hv : values rank = BitVec.ofNat w r) (ha : values accumulator = BitVec.ofNat w A) :
    (accumulateCode item rank accumulator).eval values accumulatorResult =
      BitVec.ofNat w (A + item.value r) := by
  have h := digitCode_value item.place item.radix rank values r hr hp hd hv
  have hacc := (digitCode (w := w) item.place item.radix rank).eval_prefix values accumulator
  have hcast : Fin.castLE (digitCode (w := w) item.place item.radix rank).le accumulator =
      old accumulator 4 := Fin.ext rfl
  rw [hcast] at hacc
  simp only [accumulateCode, Program.eval_append, Program.eval, Op.eval,
    PESS.WordArithmeticProgram.Op.eval, accumulatorResult,
    snoc_old (n := n + 4) (k := 0), snoc_old (n := n + 4) (k := 1),
    snoc_fresh (n := n + 4) (k := 0), snoc_fresh (n := n + 4) (k := 1),
    snoc_fresh (n := n + 4) (k := 2), old_zero, Nat.reduceLT, ↓reduceDIte]
  change (digitCode item.place item.radix rank).eval values (old accumulator 4) +
    (digitCode item.place item.radix rank).eval values digitResult * BitVec.ofNat w item.weight = _
  rw [h, hacc, ha, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  rfl

structure Code (w n : ℕ) where
  out : ℕ
  code : Program w n out
  result : Fin out

def sumValue (items : List Item) (r : ℕ) : ℕ := (items.map (fun item => item.value r)).sum

def build {w n : ℕ} (items : List Item) (rank : Fin n) : Code w n :=
  match items with
  | [] => ⟨n + 1, .single (.arithmetic (.const 0)), Fin.last n⟩
  | item :: rest =>
      let tail := build rest rank
      ⟨tail.out + 7, tail.code.append
        (accumulateCode item (Fin.castLE tail.code.le rank) tail.result), accumulatorResult⟩

theorem build_value {w n : ℕ} (items : List Item) (rank : Fin n)
    (values : Fin n → BitVec w) (r : ℕ) (hr : r < 2 ^ w)
    (hitems : ∀ item ∈ items, item.place < 2 ^ w ∧ item.radix < 2 ^ w)
    (hv : values rank = BitVec.ofNat w r) :
    (build items rank).code.eval values (build items rank).result =
      BitVec.ofNat w (sumValue items r) := by
  induction items with
  | nil => simp [build, Program.single, Program.eval, Op.eval,
      PESS.WordArithmeticProgram.Op.eval, sumValue]
  | cons item rest ih =>
      have ht := ih (fun t ht => hitems t (List.mem_cons_of_mem item ht))
      have hi := hitems item (List.mem_cons_self)
      have hp := (build (w := w) rest rank).code.eval_prefix values rank
      have he := accumulateCode_value item (Fin.castLE (build rest rank).code.le rank)
        (build rest rank).result ((build rest rank).code.eval values) r (sumValue rest r)
        hr hi.1 hi.2 (hp.trans hv) ht
      simpa only [build, Program.eval_append, sumValue, List.map_cons, List.sum_cons,
        Nat.add_comm] using he

theorem build_steps {w n : ℕ} (items : List Item) (rank : Fin n) :
    (build (w := w) items rank).code.steps = 7 * items.length + 1 := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      simp only [build, Program.steps_append, ih, accumulateCode, digitCode,
        Program.steps, List.length_cons]
      omega

/-- Reduce the accumulated weighted sum, subtract it from the target modulo q. -/
def targetCode {w n : ℕ} (q target : ℕ) (sum : Fin n) : Program w n (n + 5) :=
  .step (.arithmetic (.const (BitVec.ofNat w q))) <|
  .step (.arithmetic (.remainder (old sum 1) (fresh (n := n) (k := 1) 0 (by decide)))) <|
  .step (.arithmetic (.const (BitVec.ofNat w (target + q)))) <|
  .step (.arithmetic (.subtract (fresh (n := n) (k := 3) 2 (by decide))
    (fresh (n := n) (k := 3) 1 (by decide)))) <|
  .step (.arithmetic (.remainder (fresh (n := n) (k := 4) 3 (by decide))
    (fresh (n := n) (k := 4) 0 (by decide)))) <|
  .done _

def targetResult {n : ℕ} : Fin (n + 5) := fresh 4 (by decide)

theorem targetCode_value {w n : ℕ} (q target : ℕ) (sum : Fin n)
    (values : Fin n → BitVec w) (A : ℕ) (hq : 0 < q)
    (hA : A < 2 ^ w) (hqt : target + q < 2 ^ w)
    (hv : values sum = BitVec.ofNat w A) :
    (targetCode q target sum).eval values targetResult =
      BitVec.ofNat w ((target + q - A % q) % q) := by
  have hqfit : q < 2 ^ w := by omega
  have hr : A % q < q := Nat.mod_lt _ hq
  simp only [targetCode, Program.eval, Op.eval, PESS.WordArithmeticProgram.Op.eval,
    targetResult, snoc_old (n := n) (k := 0), snoc_old (n := n) (k := 1),
    snoc_old (n := n) (k := 2), snoc_old (n := n) (k := 3),
    snoc_fresh (n := n) (k := 0), snoc_fresh (n := n) (k := 1),
    snoc_fresh (n := n) (k := 2), snoc_fresh (n := n) (k := 3),
    snoc_fresh (n := n) (k := 4), old_zero, Nat.reduceLT, ↓reduceDIte]
  rw [hv, mod_ofNat A q hA hqfit,
    BitVec.ofNat_sub_ofNat_of_le _ _ (hr.trans hqfit) (by omega),
    mod_ofNat _ q ((Nat.sub_le _ _).trans_lt hqt) hqfit]

def keyCode {w n : ℕ} (items : List Item) (q target : ℕ) (rank : Fin n) : Code w n :=
  let first := build items rank
  ⟨first.out + 5, first.code.append (targetCode q target first.result), targetResult⟩

theorem keyCode_value {w n : ℕ} (items : List Item) (q target : ℕ) (rank : Fin n)
    (values : Fin n → BitVec w) (r : ℕ) (hr : r < 2 ^ w) (hq : 0 < q)
    (hitems : ∀ item ∈ items, item.place < 2 ^ w ∧ item.radix < 2 ^ w)
    (hsum : sumValue items r < 2 ^ w) (hqt : target + q < 2 ^ w)
    (hv : values rank = BitVec.ofNat w r) :
    (keyCode items q target rank).code.eval values (keyCode items q target rank).result =
      BitVec.ofNat w ((target + q - sumValue items r % q) % q) := by
  simpa only [keyCode, Program.eval_append] using
    targetCode_value q target (build items rank).result ((build items rank).code.eval values)
      (sumValue items r) hq hsum hqt (build_value items rank values r hr hitems hv)

theorem keyCode_steps {w n : ℕ} (items : List Item) (q target : ℕ) (rank : Fin n) :
    (keyCode (w := w) items q target rank).code.steps = 7 * items.length + 6 := by
  simp only [keyCode, Program.steps_append, build_steps, targetCode, Program.steps]

end PESS.CompactWordArithmetic
