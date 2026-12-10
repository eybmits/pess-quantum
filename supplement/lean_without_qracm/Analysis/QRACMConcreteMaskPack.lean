import Analysis.QRACMConcreteValidateWord

/-! Encode the ordinary outside choices and append them to the restored
pivot prefix. This is the original-index encoding used by the search laws. -/
namespace PESS.QRACMConcreteMaskPack

open TableWordProgram SignedWordProgram SignedKeyWordProgram

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

private def placeValues {n : ℕ} : ℤ → List (Fin n) → List (ℤ × Fin n)
  | _,[] => []
  | v,a::as => (v,a)::placeValues (2*v) as

private theorem placeValues_length {n : ℕ} (p : ℤ) (xs : List (Fin n)) :
    (placeValues p xs).length=xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih => simp [placeValues,ih]

private theorem place_sum {w n : ℕ} (p : ℤ) (values : Fin n → BitVec w) (xs : List (Fin n)) :
    sumValue values (placeValues p xs)=
      p*(PaddedDense.code (UnrankWordExecution.bits values xs):ℤ) := by
  induction xs generalizing p with
  | nil => simp [placeValues,sumValue,UnrankWordExecution.bits,PaddedDense.code]
  | cons a xs ih =>
    simp only [placeValues,sumValue,ih,contribution,UnrankWordExecution.bits,List.map_cons,PaddedDense.code]
    generalize (values a).getLsbD 0 = b
    cases b <;> simp <;> ring

def outsideCode {w n : ℕ} (choices : List (Fin n)) : SignedKeyWordProgram.Code w n :=
  SignedKeyWordProgram.build (placeValues 1 choices)

theorem outside_correct {w n : ℕ} (choices : List (Fin n)) (values : Fin n → BitVec w)
    (tail : List Bool) (out : UnrankWordExecution.bits values choices=tail) :
    let D := outsideCode (w:=w) choices
    D.code.eval values D.result=BitVec.ofNat w (PaddedDense.code tail) := by
  dsimp only [outsideCode]
  rw [SignedKeyWordProgram.build_value,place_sum,out,one_mul,SignedWord.encode,BitVec.ofInt_natCast]

theorem outside_steps {w n : ℕ} (choices : List (Fin n)) :
    (outsideCode (w:=w) choices).code.steps=4*choices.length+1 := by
  rw [outsideCode,SignedKeyWordProgram.build_steps,placeValues_length]

theorem code_append (x y : List Bool) :
    PaddedDense.code (x++y)=PaddedDense.code x+2^x.length*PaddedDense.code y := by
  induction x with
  | nil => simp [PaddedDense.code]
  | cons b x ih =>
    simp only [List.cons_append,PaddedDense.code,List.length_cons,ih,pow_succ]
    ring

def joinCode {w n : ℕ} (pivotLength : ℕ) (pivot outside : Fin n) : SignedKeyWordProgram.Code w n :=
  let step : Program w n (n+3) :=
    .step (.arithmetic (.const (BitVec.ofNat w (2^pivotLength)))) <|
    .step (.arithmetic (.multiply (fresh (n:=n) (k:=1) 0 (by decide)) (old outside 1))) <|
    .step (.arithmetic (.add (old pivot 2) (fresh (n:=n) (k:=2) 1 (by decide)))) <|
    .done _
  ⟨n+3,step,fresh 2 (by decide)⟩

theorem join_correct {w n : ℕ} (pivot outside : Fin n) (values : Fin n → BitVec w)
    (x y : List Bool) (hx : values pivot=BitVec.ofNat w (PaddedDense.code x))
    (hy : values outside=BitVec.ofNat w (PaddedDense.code y)) :
    let D := joinCode (w:=w) x.length pivot outside
    D.code.eval values D.result=BitVec.ofNat w (PaddedDense.code (x++y)) := by
  simp only [joinCode,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_old (n:=n) (k:=1),snoc_fresh (n:=n) (k:=0),
    snoc_fresh (n:=n) (k:=1),snoc_fresh (n:=n) (k:=2),
    old_zero,Nat.reduceLT,↓reduceDIte,hx,hy,code_append,BitVec.ofNat_add,BitVec.ofNat_mul]

end PESS.QRACMConcreteMaskPack
