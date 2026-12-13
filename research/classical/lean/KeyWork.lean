import ListBuild
import Matrices

/-!
A scan charges the arithmetic in the column, the local operation, and
three ticks for the index, traversal and lookup. Dot products, the root
test and extraction use the same scan. The key budget reserves two more
operations for subtraction and modular reduction.
-/
namespace PESS.ClassicalTree.Execution.Index.Key
open Finset
set_option maxHeartbeats 600000
variable {m t u : ℕ}

def digit (a : Fin 3) : Counted ℤ := ⟨sign a,2⟩

def col : (k : ℕ) → Block t u k → Fin (t+u) → Counted ℤ
  | 0,x,i => digit (Fin.append x.1 x.2 i)
  | k+1,x,i =>
    let l := col k x.1 i
    let r := col k x.2 i
    ⟨l.data + r.data,l.ticks+r.ticks+1⟩

theorem col_data (k : ℕ) (x : Block t u k) (i : Fin (t+u)) :
    (col k x i).data = total k x i := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [col,ih,total]

theorem col_ticks (k : ℕ) (x : Block t u k) (i : Fin (t+u)) :
    (col k x i).ticks + 1 = 3*2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [col,pow_succ]
    dsimp only
    have := ih x.1
    have := ih x.2
    omega

theorem col_small (k : ℕ) (x : Block t u k) (hk : k ≤ 4) (i : Fin (t+u)) :
    (col k x i).ticks ≤ 48 :=
  (Nat.le_succ _).trans ((col_ticks k x i).le.trans
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hk)))

variable {R : Type}

def scan (f : Fin m → Counted ℤ) (step : Fin m → ℤ → R → Counted R) (base : R) :
    List (Fin m) → Counted R
  | [] => ⟨base,1⟩
  | i::is =>
    let x := f i
    let ys := scan f step base is
    let r := step i x.data ys.data
    ⟨r.data,x.ticks + ys.ticks + r.ticks + 3⟩

theorem scan_bound (f : Fin m → Counted ℤ) (step : Fin m → ℤ → R → Counted R) (base : R)
    (hf : ∀ i, (f i).ticks ≤ 48) (ht : ∀ i z a, (step i z a).ticks ≤ 10)
    (l : List (Fin m)) : (scan f step base l).ticks ≤ 61*l.length + 1 := by
  induction l with
  | nil => simp [scan]
  | cons i l ih =>
    simp only [scan,List.length_cons]
    have := hf i
    have := ht i (f i).data (scan f step base l).data
    omega

private theorem scan_ticks (f : Fin m → Counted ℤ) (step : Fin m → ℤ → R → Counted R)
    (base : R) (hf : ∀ i, (f i).ticks ≤ 48) (ht : ∀ i z a, (step i z a).ticks ≤ 10) :
    (scan f step base (List.finRange m)).ticks ≤ 61*m + 1 := by
  simpa only [List.length_finRange] using scan_bound f step base hf ht (List.finRange m)

private theorem allowance {l n : ℕ} (h : l ≤ n) : 150*l+10 ≤ 1000000*(n+1)^2 := by
  have hn : n+1 ≤ (n+1)*(n+1) := Nat.le_mul_of_pos_right (n+1) (Nat.succ_pos n)
  rw [sq]
  omega

def addTerm (a : Fin m → ℕ) (i : Fin m) (x r : ℤ) : Counted ℤ :=
  ⟨(a i:ℤ)*x+r,3⟩

theorem dot_list (a : Fin m → ℕ) (f : Fin m → Counted ℤ) (l : List (Fin m)) :
    (scan f (addTerm a) 0 l).data = (l.map fun i => (a i:ℤ)*(f i).data).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [scan,addTerm,ih,List.map_cons,List.sum_cons]

def evaluate (a : Fin m → ℕ) (f : Fin m → Counted ℤ) :=
  scan f (addTerm a) 0 (List.finRange m)

theorem evaluate_data (a : Fin m → ℕ) (f : Fin m → Counted ℤ) :
    (evaluate a f).data = ∑ i, (a i:ℤ)*(f i).data := by
  rw [evaluate,dot_list, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

theorem evaluate_ticks (a : Fin m → ℕ) (f : Fin m → Counted ℤ)
    (hf : ∀ i, (f i).ticks ≤ 48) {n : ℕ} (h : m ≤ n) :
    (evaluate a f).ticks + 2 ≤ 1000000*(n+1)^2 := by
  have h₀ := scan_ticks f (addTerm a) 0 hf (fun _ _ _ => by exact (by decide : 3 ≤ 10))
  unfold evaluate
  exact le_trans (by omega) (allowance h)

variable (P : Input t u)

def first (x : Word t) :=
  evaluate (fun i : Fin t => P.a ((i.castAdd u).castAdd 6)) (fun i => digit (x i))

def last (x : Word u) :=
  evaluate (fun i : Fin u => P.a ((Fin.natAdd t i).castAdd 6)) (fun i => digit (x i))

def weight (k : ℕ) (x : Block t u k) :=
  evaluate (fun i : Fin (t+u) => P.a (i.castAdd 6)) (col k x)

theorem first_data (x : Word t) : (first P x).data = firstWeight P x := by
  rw [first,evaluate_data]
  rfl

theorem last_data (x : Word u) : (last P x).data = lastWeight P x := by
  rw [last,evaluate_data]
  rfl

theorem weight_data (k : ℕ) (x : Block t u k) : (weight P k x).data = wt P k x := by
  simp only [weight,evaluate_data,col_data,wt,dot]

theorem first_ticks (x : Word t) : (first P x).ticks + 2 ≤ 1000000*(t+u+1)^2 :=
  evaluate_ticks _ _ (fun _ => by exact (by decide : 2 ≤ 48)) (by omega)

theorem last_ticks (x : Word u) : (last P x).ticks + 2 ≤ 1000000*(t+u+1)^2 :=
  evaluate_ticks _ _ (fun _ => by exact (by decide : 2 ≤ 48)) (by omega)

theorem weight_ticks (k : ℕ) (x : Block t u k) (hk : k ≤ 4) :
    (weight P k x).ticks + 2 ≤ 1000000*(t+u+1)^2 :=
  evaluate_ticks _ _ (col_small k x hk) le_rfl

def checkDigit (_ : Fin m) (a : ℤ) (rest : Bool × Bool) : Counted (Bool × Bool) :=
  ⟨(decide (a = -1 ∨ a = 0 ∨ a = 1) && rest.1, decide (a ≠ 0) || rest.2),8⟩

theorem check_list (f : Fin m → Counted ℤ) (l : List (Fin m)) :
    (scan f checkDigit (true,false) l).data =
      (l.all (fun i => decide ((f i).data = -1 ∨ (f i).data = 0 ∨ (f i).data = 1)),
       l.any (fun i => decide ((f i).data ≠ 0))) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [scan,checkDigit,ih,List.all_cons,List.any_cons]

def root (k : ℕ) (x : Block t u k) : Counted Bool :=
  let r := scan (col k x) checkDigit (true,false) (List.finRange (t+u))
  ⟨r.data.1 && r.data.2,r.ticks+1⟩

theorem root_data (k : ℕ) (x : Block t u k) :
    (root k x).data = rootTest (total k x) := by
  simp only [root,rootTest,check_list,col_data]

theorem root_ticks (k : ℕ) (x : Block t u k) (hk : k ≤ 4) :
    (root k x).ticks ≤ 1000000*(t+u+1)^2 := by
  have h := scan_ticks _ checkDigit (true,false) (col_small k x hk)
    (fun _ _ _ => by exact (by decide : 8 ≤ 10))
  dsimp only [root]
  exact le_trans (by omega) (allowance (le_refl (t+u)))

/-! The two signed index lists are built directly in input order. Their
no-duplicate proofs allow conversion to finite sets without deduplication. -/

def select (s : ℤ) (i : Fin m) (x : ℤ) (r : List (Fin m)) : Counted (List (Fin m)) :=
  ⟨if x = s then i::r else r,2⟩

theorem select_list (s : ℤ) (f : Fin m → Counted ℤ) (l : List (Fin m)) :
    (scan f (select s) [] l).data = l.filter (fun i => decide ((f i).data = s)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [scan,select,ih,List.filter_cons,decide_eq_true_eq]

def selected (s : ℤ) (f : Fin m → Counted ℤ) : Counted (Finset (Fin (m+6))) :=
  let r := scan f (select s) [] (List.finRange m)
  have hn : r.data.Nodup := by
    dsimp only [r]
    rw [select_list]
    exact (List.nodup_finRange m).filter _
  let a : Finset (Fin m) := ⟨r.data, hn⟩
  ⟨a.map (Fin.castAddEmb 6), r.ticks + m⟩

theorem selected_data (s : ℤ) (f : Fin m → Counted ℤ) :
    (selected s f).data = positions (fun i => (f i).data) s := by
  unfold selected
  dsimp only
  rw [List.toFinset_eq,select_list,List.toFinset_filter,List.toFinset_finRange]
  simp only [positions,decide_eq_true_eq]

theorem selected_ticks (s : ℤ) (f : Fin m → Counted ℤ) (hf : ∀ i, (f i).ticks ≤ 48) :
    (selected s f).ticks ≤ 62*m+1 := by
  have h := scan_ticks f (select s) [] hf (fun _ _ _ => by exact (by decide : 2 ≤ 10))
  dsimp only [selected]
  omega

open PESS.ClassicalBridge.Matrices

def extract (x : Block (left m) (right m) 4) :
    Counted (Finset (Fin (m+6)) × Finset (Fin (m+6))) :=
  let up := selected 1 (col 4 x)
  let down := selected (-1) (col 4 x)
  let e := (finCongr (congrArg (fun n => n+6) (lengths m))).toEmbedding
  ⟨(up.data.map e, down.data.map e), up.ticks+down.ticks+2*m+1⟩

theorem extract_data (x : Block (left m) (right m) 4) :
    (extract x).data = (answer x 1,answer x (-1)) := by
  simp only [extract,selected_data,col_data,answer]

theorem extract_ticks (x : Block (left m) (right m) 4) :
    (extract x).ticks ≤ 1000000*(m+1)^2 := by
  have h₁ := selected_ticks 1 _ (col_small 4 x le_rfl)
  have h₂ := selected_ticks (-1) _ (col_small 4 x le_rfl)
  have hlen := lengths m
  dsimp only [extract]
  exact le_trans (by omega) (allowance (le_refl m))

set_option pp.fullNames true
#print axioms selected_data
#print axioms extract_data
#print axioms extract_ticks
#print axioms col_data
#print axioms scan_bound
#print axioms first_data
#print axioms first_ticks
#print axioms last_data
#print axioms last_ticks
#print axioms weight_data
#print axioms weight_ticks
#print axioms root_data
#print axioms root_ticks
end PESS.ClassicalTree.Execution.Index.Key
