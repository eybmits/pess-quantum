import Historical.PaddedDenseEncoding

/-! The same modular multiplicity excess used by the native Fourier sampler
is dominated by the deficit of the actual list of augmented integer weights. -/
namespace PESS.PaddedDense
open scoped BigOperators
open PivotAccess ResidueFamily PESSProof.Integer PaperSimpleSampler CarryCore

private theorem mass_count {X : Type*} [Fintype X] {q : ℕ} [NeZero q] (σ : X → ZMod q) :
    ExcessProfile.excess (ExcessFourier.multiplicity σ)=excess σ Finset.univ := by
  classical
  rw [excess_eq_sum_fiber_excess]
  unfold ExcessProfile.excess ExcessFourier.multiplicity
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro r _ hr
  have h : (Finset.univ.filter fun x => σ x=r)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hr (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩)
  simp [h]

private theorem box_length {ws : List ℕ} (x : BinaryBox ws) : (boxBits x).length=ws.length :=
  List.length_ofFn

private theorem box_inj (ws : List ℕ) : Function.Injective (@boxBits ws) := by
  intro x y h
  apply split_injective [] ws
  change ((boxBits x).take 0,(boxBits x).drop 0)=((boxBits y).take 0,(boxBits y).drop 0)
  rw [h]

/-- With canonical representatives for the input residues, at most n carry
units are needed, so exactly n.size extra bits suffice for all inputs. -/
theorem modular_excess_le (ws : List ℕ) (q : ℕ) [NeZero q] (reduced : ∀ a∈ws,a<q) :
    binaryExcess (residueWeights (q:=q) ws) ≤
      (inputs (padded ws q)).card-((inputs (padded ws q)).image (pivotKey (padded ws q))).card := by
  classical
  let n := ws.length
  let s := n.size
  let σ := ExcessFourier.boxSum (fun _ : Fin ws.length => 2) (residueWeights (q:=q) ws)
  let g (x : BinaryBox ws) := selectedSum ws (boxBits x)
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have castkey (x : BinaryBox ws) : (g x : ZMod q)=σ x := by
    simpa only [g,σ,natKey,splitBox,List.length_nil,List.nil_append,List.drop_zero,selectedSum,List.take_zero,
      Nat.zero_add] using box_key [] ws q x
  have comm (x : BinaryBox ws) : g x%q=(σ x).val := by
    rw [← castkey,ZMod.val_natCast]
  have ve := excess_image_of_commuting (f:=σ) (g:=fun x => g x%q) (φ:=id)
    (τ:=ZMod.val) Finset.univ Function.injective_id (ZMod.val_injective q) comm
  have count : binaryExcess (residueWeights (q:=q) ws)=excess (fun x => g x%q) Finset.univ := by
    simpa only [binaryExcess,mass_count,Finset.image_id,σ] using ve.symm
  have sum_bound (xs : List ℕ) (h : ∀ a∈xs,a<q) : xs.sum≤xs.length*q := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have r := h x (by simp)
      have t := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have quotient (x : BinaryBox ws) : g x/q≤n := by
    have u := Nat.div_le_div_right (c:=q) ((selectedSum_le ws (boxBits x)).trans (sum_bound ws reduced))
    simpa [n,Nat.mul_div_cancel _ hq] using u
  have paddedEx := PaperPadding.deficit_preserved g q s n (Nat.lt_size_self _) quotient
  let embed (z : BinaryBox ws × Fin (2^s)) := boxBits z.1 ++ digits s z.2.val
  have einj : Function.Injective embed := by
    intro a b eq
    apply Prod.ext
    · apply box_inj ws
      simpa only [embed,n,List.take_left' (box_length a.1),List.take_left' (box_length b.1)] using
        congrArg (List.take n) eq
    · apply Fin.ext
      have same : digits s a.2.val=digits s b.2.val := by
        simpa only [embed,n,List.drop_left' (box_length a.1),List.drop_left' (box_length b.1)] using
          congrArg (List.drop n) eq
      simpa only [code_digits s a.2.val a.2.isLt,code_digits s b.2.val b.2.isLt] using congrArg code same
  have eh (z : BinaryBox ws × Fin (2^s)) :
      pivotKey (padded ws q) (embed z)=(PaperPadding.key g q s z:ℤ) := by
    apply congrArg Int.ofNat
    change selectedSum (ws++binaryWeights q s) (boxBits z.1++digits s z.2.val)=g z.1+q*z.2.val
    rw [selected_append _ _ _ _ (box_length z.1),selected_binary q s _ (digits_length ..),code_digits _ _ z.2.isLt]
  have e := excess_image_of_commuting Finset.univ einj Int.ofNat_injective eh
  rw [count]
  apply paddedEx.trans
  rw [← e]
  apply excess_mono
  intro a ha
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ha
  apply mem_inputs.mpr
  simp [embed,padded,box_length,n,s]

end PESS.PaddedDense
