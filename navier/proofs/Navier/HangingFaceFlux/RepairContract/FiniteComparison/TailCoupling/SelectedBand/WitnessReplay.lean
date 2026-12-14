import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessFields
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessPacked
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessConformity

/-! The rounded residuals of the intact patch, measured in the same diagonal metric as the
physical field. The squared norms use the unscaled conforming stream. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessReplay

open RangeCertificate WitnessFields
open RectangularSweep.RT0Weak (weakKernel)
open MeasureTheory

noncomputable section

/-- Embed a finite modal table, assigning zero to the unused slots. -/
def scatter {k r : ℕ} (e : Slot k ↪ Slot r) (x : Coeff k) : Coeff r :=
  fun j => ∑ i with e i = j, x i

theorem scatter_at {k r : ℕ} (e : Slot k ↪ Slot r) (x : Coeff k) (i : Slot k) :
    scatter e x (e i) = x i := by
  simp [scatter, e.injective.eq_iff, Finset.sum_filter, Finset.sum_ite_eq']

theorem scatter_outside {k r : ℕ} (e : Slot k ↪ Slot r) (x : Coeff k) (j : Slot r)
    (hj : j ∉ Set.range e) : scatter e x j = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact (hj ⟨i, (Finset.mem_filter.mp hi).2⟩).elim

private theorem field_scatter {k r : ℕ} (e : Slot k ↪ Slot r) (x : Coeff k) :
    field (scatter e x) = ∑ i, (x i : ℝ) • basisField (e i) := by
  simp only [field, evaluate, Fintype.linearCombination_apply, scatter, Rat.cast_sum,
    Finset.sum_smul, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [apply_ite ((↑) : ℚ → ℝ), Rat.cast_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

def raiseEmbedding {k r : ℕ} (h : k ≤ r) : Slot k ↪ Slot r where
  toFun := raiseSlot h
  inj' := by
    rintro ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩ ⟨d, ⟨p,q⟩ | ⟨p,q⟩⟩ <;> simp [raiseSlot]

def pad {k r : ℕ} (h : k ≤ r) (x : Coeff k) : Coeff r := scatter (raiseEmbedding h) x

theorem field_pad {k r : ℕ} (h : k ≤ r) (x : Coeff k) :
    field (pad h x) = field x := by
  rw [pad, field_scatter]
  unfold field evaluate
  rw [Fintype.linearCombination_apply]
  apply Finset.sum_congr rfl
  rintro ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩ _
  all_goals rfl

def turnSlot (k : ℕ) : Slot k ↪ Slot (k+1) where
  toFun s := (s.1, match s.2 with
    | .inl (i,j) => .inr (i, j.castLE (by omega))
    | .inr (i,j) => .inl (i.castLE (by omega), j))
  inj' := by
    rintro ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩ ⟨d, ⟨p,q⟩ | ⟨p,q⟩⟩ <;> simp

def turnSign {k : ℕ} (s : Slot k) : ℚ :=
  match s.2 with
  | .inl _ => 1
  | .inr _ => -1

/-- Put the quarter-turned gradient in a rectangular cap one degree larger. -/
def turned {k : ℕ} (x : Coeff k) : Coeff (k+1) :=
  scatter (turnSlot k) (fun s => turnSign s * x s)

private theorem turn_basis {k : ℕ} (s : Slot k) :
    (turnSign s : ℝ) • basisField (turnSlot k s) = Complex.I • basisField s := by
  apply PiLp.ext
  intro c
  have hcell : (turnSlot k s).1 = s.1 := rfl
  by_cases hc : c = s.1
  · subst c
    have ha := basisField_on_cell (turnSlot k s)
    rw [hcell] at ha
    rw [PiLp.smul_apply, PiLp.smul_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (turnSign s : ℝ) (basisField (turnSlot k s) s.1),
      Lp.coeFn_smul Complex.I (basisField s s.1), ha, basisField_on_cell s] with z hl hr ha hb
    rw [hl, hr, Pi.smul_apply, Pi.smul_apply, ha, hb]
    rcases s with ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩
    all_goals
      apply Complex.ext <;>
        simp [turnSlot, turnSign, cellMode, degrees, componentAxis, smul_eq_mul,
          Complex.mul_re, Complex.mul_im]
  · rw [PiLp.smul_apply, PiLp.smul_apply, basisField_off_cell s hc,
      basisField_off_cell (turnSlot k s) (hcell ▸ hc), smul_zero, smul_zero]

theorem field_turned {k : ℕ} (x : Coeff k) :
    field (turned x) = WitnessConformity.packetGradient k x := by
  rw [turned, field_scatter, WitnessConformity.packetGradient]
  simp only [evaluate, Fintype.linearCombination_apply, Finset.smul_sum, Rat.cast_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_comm, mul_smul, turn_basis, smul_comm]

private theorem field_sub {k : ℕ} (x y : Coeff k) :
    field (x-y) = field x - field y := by
  rw [field, field, field, ← map_sub]
  congr
  ext i
  simp

private theorem field_scale {k : ℕ} (a : ℚ) (x : Coeff k) :
    field (a • x) = (a : ℝ) • field x := by
  rw [field, field, ← map_smul]
  congr
  ext i
  simp

def denominator : ℕ := 2^40
def maxAxisWeightDenominator : ℕ := 3205
def metricFraction : ℚ := 1 - (maxAxisWeightDenominator : ℚ)/denominator
def area {k : ℕ} (s : Slot k) : ℚ := if s.1 = 0 then 1 else 1/4

def roundedEnergy {k : ℕ} (x : Coeff k) : ℚ :=
  WitnessPacked.energy Finset.univ (WitnessPacked.roundedWeight denominator)
    (fun s => (degrees s.2).1) (fun s => (degrees s.2).2) area x

private theorem exact_energy {k : ℕ} (x : Coeff k) :
    WitnessPacked.energy Finset.univ WitnessPacked.weight
      (fun s => (degrees s.2).1) (fun s => (degrees s.2).2) area x = gram x x := by
  unfold WitnessPacked.energy gram massPair dotProduct
  apply Finset.sum_congr rfl
  intro s _
  simp only [WitnessPacked.weight, area, slotMass, div_eq_mul_inv, mul_inv_rev]
  ring

theorem rounded_energy_bounds {k : ℕ} (hk : k ≤ 1601) (x : Coeff k) :
    metricFraction^2 * gram x x ≤ roundedEnergy x ∧ roundedEnergy x ≤ gram x x := by
  unfold metricFraction roundedEnergy
  rw [← exact_energy]
  apply WitnessPacked.energy_bounds (D := denominator) (M := maxAxisWeightDenominator)
  · decide
  · decide
  · intro s _
    unfold area
    split <;> positivity
  · rintro ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩ _
    all_goals
      simp only [degrees, maxAxisWeightDenominator]
      have hi := i.isLt
      have hj := j.isLt
      omega

/-- The four complete squared energies suffice. Each entry is an exact sum in the same
downward-rounded diagonal tensor metric. -/
structure Ledger where
  trial : ℚ
  residual : ℚ
  projected : ℚ
  mismatch : ℚ

def Ledger.Accepts (l : Ledger) : Prop :=
  0 < l.trial ∧
  l.residual ≤ metricFraction^2 * ((11393/50000)*l.trial) ∧
  l.projected ≤ metricFraction^2 * ((3/1000)^2*l.trial) ∧
  l.mismatch ≤ metricFraction^2 * ((151/10000)^2*l.trial)

instance (l : Ledger) : Decidable l.Accepts := by
  unfold Ledger.Accepts
  infer_instance

abbrev streamLarge (s : Coeff 1444) := pad (show 1444 ≤ 1601 by decide) s
abbrev trialWider (x : Coeff 320) := pad (show 320 ≤ 1601 by decide) x
abbrev streamOnTrial (s : Coeff 1444) := crop (show 320 ≤ 1444 by decide) s

abbrev upperResidual (x : Coeff 320) (s : Coeff 1444) :=
  pad (show 320 ≤ 1444 by decide) x - s

abbrev croppedResidual (x : Coeff 320) (s : Coeff 1444) :=
  (1-(11393/50000:ℚ)) • x - streamOnTrial s

abbrev conformingMismatch (x : Coeff 320) (s : Coeff 1444) (g : Coeff 1600) :=
  trialWider x - streamLarge s - turned g

def replayLedger (x : Coeff 320) (s : Coeff 1444) (g : Coeff 1600) : Ledger :=
  { trial := roundedEnergy x
    residual := roundedEnergy (upperResidual x s)
    projected := roundedEnergy (croppedResidual x s)
    mismatch := roundedEnergy (conformingMismatch x s g) }

private theorem squared_bound {k r : ℕ} {x : Coeff k} {y : Coeff r} {a : ℚ} {n : ℝ}
    (hr : r ≤ 1601) (ha : 0 ≤ a) (hn : n = (gram x x : ℝ))
    (h : roundedEnergy y ≤ metricFraction^2 * (a * roundedEnergy x))
    (hx : roundedEnergy x ≤ gram x x) : ‖field y‖^2 ≤ (a : ℝ) * n := by
  have hm : 0 < metricFraction := by
    norm_num [metricFraction, maxAxisWeightDenominator, denominator]
  have h' : gram y y ≤ a * gram x x :=
    WitnessPacked.residual_ratio hm ha (rounded_energy_bounds hr y).1 hx h
  rw [field_norm_sq, hn, ← Rat.cast_mul]
  exact Rat.cast_le.mpr h'

private theorem physical_conditions {k r t : ℕ} (hkr : k ≤ r) (hkt : k ≤ t+1)
    (hrt : r ≤ t+1) (hk : k ≤ 1601) (hr : r ≤ 1601) (ht : t+1 ≤ 1601)
    (u : nativeQuotient k) (x : Coeff k) (s : Coeff r) (g : Coeff t)
    (hu : (u : PatchField) = field x)
    (h : (Ledger.mk (roundedEnergy x) (roundedEnergy (pad hkr x-s))
      (roundedEnergy ((1-(11393/50000:ℚ)) • x-crop hkr s))
      (roundedEnergy (pad hkt x-pad hrt s-turned g))).Accepts) :
    u ≠ 0 ∧
    ‖(u : PatchField)-field s‖^2 ≤ (11393/50000)*‖u‖^2 ∧
    ‖(FiveCell.trial k).starProjection ((1-11393/50000 : ℝ) • (u : PatchField) - field s)‖^2
      ≤ (3/1000)^2*‖u‖^2 ∧
    ‖(u : PatchField)-field s-WitnessConformity.packetGradient t g‖^2
      ≤ (151/10000)^2*‖u‖^2 := by
  obtain ⟨htrial, hupper, hproject, hmismatch⟩ := h
  have hx := (rounded_energy_bounds hk x).2
  have hN : ‖u‖^2 = (gram x x : ℝ) := by
    change ‖(u : PatchField)‖^2 = _
    rw [hu, field_norm_sq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hn : (0 : ℚ) < gram x x := lt_of_lt_of_le htrial hx
    have hp : (0 : ℝ) < ‖u‖^2 := by rw [hN]; exact_mod_cast hn
    intro hz
    simp [hz] at hp
  · rw [hu, ← field_pad hkr x, ← field_sub]
    have hcast : ((11393/50000:ℚ) : ℝ) = 11393/50000 := by norm_num
    rw [← hcast]
    exact squared_bound hr (by norm_num) hN hupper hx
  · rw [hu, map_sub, map_smul, Submodule.starProjection_eq_self_iff.mpr
      (show field x ∈ FiveCell.trial k from ⟨_,rfl⟩), project_field hkr]
    have hc : ((1-(11393/50000:ℚ) : ℚ) : ℝ) = 1-11393/50000 := by norm_num
    have hd : (((3/1000:ℚ)^2 : ℚ) : ℝ) = (3/1000)^2 := by norm_num
    rw [← hc, ← hd, ← field_scale, ← field_sub]
    exact squared_bound hk (sq_nonneg (3/1000:ℚ)) hN hproject hx
  · rw [hu, ← field_pad hkt x, ← field_pad hrt s, ← field_turned, ← field_sub, ← field_sub]
    have hd : (((151/10000:ℚ)^2 : ℚ) : ℝ) = (151/10000)^2 := by norm_num
    rw [← hd]
    exact squared_bound ht (sq_nonneg (151/10000:ℚ)) hN hmismatch hx

/-- Acceptance is a consequence of the physical coefficient identities and the four
computed entries. The rounded metric is used only to enclose the original one. -/
theorem band_of_ledger (u : nativeQuotient 320) (x : Coeff 320) (s : Coeff 1444)
    (g : Coeff 1600) (hu : (u : PatchField) = field x)
    (hs : field s ∈ weakKernel) (hg : WitnessConformity.packetGradient 1600 g ∈ weakKernelᗮ)
    (checked : (replayLedger x s g).Accepts) :
    (∃ μ : ℝ, μ ∈ Set.Ioo (1/20) (2299/10000) ∧
      Module.End.HasEigenvalue (FiveCell.operator 320).toLinearMap μ) ∧ FiveCell.selected ≠ ⊥ := by
  obtain ⟨hnz, he, hp, hm⟩ := physical_conditions (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) u x s g hu checked
  exact FiveCell.nonempty u hnz hs hg he hp hm

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessReplay
