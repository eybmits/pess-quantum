import Analysis.QRACMConcretePivotWord

/-! Counted materialization of the immutable key and payload vectors from
already enumerated ordered pivot entries. Each entry is visited once. -/
namespace PESS.QRACMConcreteCapturedWords

open PivotAccess QRACMConcretePivotWord TableWordProgram

structure Collected where
  keys : List ℤ
  payloads : List ℕ
  work : ℕ

/-- The measured mask encoder counts both bit inspection and place-value
arithmetic on each original pivot bit. -/
def pack : Mask → ℕ × ℕ
  | [] => (0,1)
  | b::bs =>
    let (word,steps) := pack bs
    ((if b then 1 else 0)+2*word,steps+3)

theorem pack_eq (x : Mask) : (pack x).1=PaddedDense.code x := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [pack,PaddedDense.code,ih]

theorem pack_work (x : Mask) : (pack x).2=3*x.length+1 := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [pack,List.length_cons,ih]; omega

/-- The base counter pays for creating the two initially empty streams.
The recursive step encodes one payload and emits the two values. -/
def collect : List (ℤ × Mask) → Collected
  | [] => ⟨[],[],2⟩
  | (key,mask)::xs =>
    let (word,steps) := pack mask
    let rest := collect xs
    ⟨key::rest.keys,(word+1)::rest.payloads,steps+4+rest.work⟩

theorem collect_eq (xs : List (ℤ × Mask)) :
    (collect xs).keys=xs.map Prod.fst ∧
      (collect xs).payloads=xs.map (fun x => packed (some x.2)) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rcases x with ⟨k,x⟩
    simp only [collect,List.map_cons,ih.1,ih.2,pack_eq,packed,Option.map_some,Option.getD_some,and_self]

structure Capture (n : ℕ) where
  keys : Vector ℤ n
  payloads : Vector ℕ n
  work : ℕ

/-- Converting the streams to arrays emits one further entry per stream
and leaves a single copy of each physical word in the capture. -/
def prepare (xs : List (ℤ × Mask)) : Capture xs.length :=
  let c := collect xs
  let keys := c.keys.toArray
  let payloads := c.payloads.toArray
  ⟨⟨keys,by simp [keys,c,(collect_eq xs).1]⟩,⟨payloads,by simp [payloads,c,(collect_eq xs).2]⟩,
    c.work+2*xs.length⟩

theorem key_get (xs : List (ℤ × Mask)) (i : Fin xs.length) :
    (prepare xs).keys[i]=(xs[i.val]).1 := by simp [prepare,(collect_eq xs).1]

theorem payload_get (xs : List (ℤ × Mask)) (i : Fin xs.length) :
    (prepare xs).payloads[i]=packed (some (xs[i.val]).2) := by simp [prepare,(collect_eq xs).2]

theorem work (xs : List (ℤ × Mask)) (h : ℕ) (fits : ∀ p∈xs,p.2.length≤h) :
    (prepare xs).work≤(3*h+7)*xs.length+2 := by
  have c : (collect xs).work≤(3*h+5)*xs.length+2 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have py := fits x (by simp)
      have hx := ih (fun y hy => fits y (by simp [hy]))
      rcases x with ⟨k,x⟩
      change x.length≤h at py
      simp only [collect,pack_work,List.length_cons,Nat.mul_succ]
      omega
  change (collect xs).work+2*xs.length≤_
  rw [show (3*h+7)=(3*h+5)+2 by omega,Nat.add_mul]
  exact Nat.add_le_add_right c _ |>.trans_eq (by omega)

end PESS.QRACMConcreteCapturedWords
