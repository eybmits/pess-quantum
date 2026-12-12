import Analysis.QRACMPhysicalStart

/-! From the all-zero input to the joint source. Matching the amplitude
of each occupied rank and total mass rules out leakage at padded ranks. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared QuantumAmplification QuantumPreparation QuantumCleanCircuit QuantumHadamard
open QuantumAngleEncoding QuantumAngleCircuit QuantumAngleWorkspace QuantumSourceCircuit QuantumPaddedExecution
open WindowCappedPivot WindowCappedTables DenseAlgorithmTape SearchExecution
open PaperWindowTickets PaperWindowSearchCircuit NumericSamplerResources
open Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

private local instance stateBV (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

private local instance capNZ (A : Type) [Fintype A] [Nonempty A] : NeZero (searchCap A) :=
  ⟨Nat.ne_of_gt searchCap_pos⟩

variable (l r : List ℕ) (q : ℕ) [NeZero q]
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
local notation "m₀" => coherentTimeBits n₀ (3*(n₀+2))
local notation "A₀" => TapeAddress (q:=q) l r d₁ d₂ (n₀+1)
local notation "J₀" => JointPreparedLayout (q:=q) l r d₁ d₂ (n₀+1) (copies n₀) n₀ m₀ n₀ (n₀+25)
local notation "N₀" => QRACMSectorRank.count l r
local notation "R₀" => FiniteAbelianUniform.Register N₀
variable (bal : l.length ≤ r.length) (small : q < 2^(l.length+r.length))
local notation "S₀" => QRACMSectorExecution.Source l r
local notation "keyed₀" => QRACMSectorSource.logicalOut l r q
local notation "src₀" => jointNativeCleanSource (q:=q) l r d₁ d₂ (n₀+1) m₀ n₀ (n₀+25) (n₀+2)
local notation "pos₀" => QRACMSectorSource.address l r

private theorem rank_initial {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (U : Unitary X) (x : X) (y : Y) (a : X) :
    liftLeft U (ket (x,y)) (a,y) = U (ket x) a := by
  rw [liftLeft_apply]
  simp [ket]
  rfl

def occupied (x : S₀) : Input l r q := (pos₀ x,blank l r q)

omit [NeZero q] in
theorem occupied_inj : Function.Injective (occupied l r q) := by
  intro x y he
  apply (QRACMSectorRank.rank_equiv l r).1
  exact Fin.ext (congrArg (fun z => z.1.1.val) he)

omit [NeZero q] in
theorem rank_at (x : S₀) :
    rankUnit l r q (ket (origin l r q)) (occupied l r q x) = QRACMSectorExecution.amp l r := by
  unfold rankUnit origin occupied
  rw [rank_initial,←FiniteAbelianUniformExecution.run_apply]
  exact QRACMSectorRank.amplitudes l r x

theorem sector_mass (h : q≤2^n₀) : mass src₀ = 1 := by
  rw [jointNativeCleanSource_eq_embed l r d₁ d₂ (n₀+1) (n₀+2) m₀ n₀ (n₀+25) h,
    embedState_mass _ (cleanRecoveryColumn_injective l r d₁ d₂ (n₀+1) (n₀+2) m₀ n₀ (n₀+25) h)]
  exact QRACMTotalPreparation.initialWord_mass _ _ _ _
    (wordName_injective l n₀ (by omega)) (wordName_injective r n₀ (by omega)) _

include bal small
theorem sector_at (x : S₀) :
    src₀ (sectorWires l r q bal (occupied l r q x)) = QRACMSectorExecution.amp l r := by
  rw [occupied,sector_address]
  let z : Half q × RecoveryWorkspace A₀ (n₀+2) n₀ :=
    ((keyed₀ x).1,fun _ => (0,0,0),(keyed₀ x).2)
  have E := jointNativeCleanSource_initialWord l r d₁ d₂ (n₀+1) m₀ n₀ (n₀+25) (n₀+2) small.le z
  apply E.trans
  have H := QRACMTotalPreparation.encode_injective (key l q) (key r q) (wordName n₀) (wordName n₀)
    (wordName_injective l n₀ (by omega)) (wordName_injective r n₀ (by omega))
  change QRACMSectorSource.raw l r q (keyed₀ x) *
    plane (initial (A:=A₀)) (copies n₀) (fun _ => (0,0,0)) = _
  unfold QRACMSectorSource.raw QRACMTotalPreparation.rawSector
  rw [embedState_apply _ H]
  have P : plane (initial (A:=A₀)) (copies n₀) (fun _ => (0,0,0)) = 1 := by
    unfold plane
    exact Finset.prod_eq_one (fun _ _ => by simp [initial,separate,ket])
  rw [P,mul_one]
  rfl

theorem sector_source :
    (fun z => rankUnit l r q (ket (origin l r q)) ((sectorWires l r q bal).symm z)) = src₀ := by
  let e := sectorWires l r q bal
  let v := rankUnit l r q (ket (origin l r q))
  have M : mass v = 1 := (Unitary.mass_preserved _ _).trans (ket_mass _)
  have N : mass (v ∘ e.symm) = 1 := by
    unfold mass
    exact (Equiv.sum_comp e.symm (fun x => Complex.normSq (v x))).trans M
  have H : mass (fun _ : S₀ => QRACMSectorExecution.amp l r) = 1 := by
    have H := QRACMSectorSource.native_source l r
    have J : Function.Injective (pos₀) := by
      intro x y hx
      exact occupied_inj l r q (Prod.ext hx rfl)
    rw [←embedState_mass (pos₀) J,←H]
    unfold QRACMNativeRanks.amplitude
    rw [FiniteAbelianUniformExecution.run_apply,Unitary.mass_preserved,ket_mass]
  have inj := e.injective.comp (occupied_inj l r q)
  have A := eq_embed_of_mass _ inj (fun _ => QRACMSectorExecution.amp l r) (v ∘ e.symm)
    (by intro x; simp only [Function.comp_apply,Equiv.symm_apply_apply]; exact rank_at l r q x) (N.trans H.symm)
  exact A.trans (eq_embed_of_mass _ inj _ _ (sector_at l r q bal small)
    ((sector_mass l r q small.le).trans H.symm)).symm

end
end PESS.QRACMPhysicalBudget
