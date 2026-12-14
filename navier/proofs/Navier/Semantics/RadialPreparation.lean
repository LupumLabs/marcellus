import Navier.Semantics.MovingKinetics

/-! Conservative preparation and an exact obstruction to a total-amount-only surface law. -/

namespace Navier.Semantics.RadialPreparation

open Finset MovingRadial MovingKinetics MinervaOrder.PetriNet

noncomputable section

def redistribute {cells : ℕ} (amount near far : Fin cells → ℝ) (transfer : ℝ) : Fin cells → ℝ :=
  fun i => amount i + transfer * (near i - far i)

/-- Band overlap volumes normalized by their respective total volumes sum to one. -/
theorem redistributed_total {cells : ℕ} (amount near far : Fin cells → ℝ) (transfer : ℝ)
    (hnear : ∑ i, near i = 1) (hfar : ∑ i, far i = 1) :
    ∑ i, redistribute amount near far transfer i = ∑ i, amount i := by
  simp [redistribute, sum_add_distrib, ← mul_sum, sum_sub_distrib, hnear, hfar]

theorem concentration_admission (volume amount change : ℝ) (hv : 0 < volume)
    (lower : 0 ≤ amount + change) (upper : amount + change ≤ volume) :
    (amount + change) / volume ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨div_nonneg lower (le_of_lt hv), (div_le_iff₀ hv).2 (by simpa using upper)⟩

/-- The internal face moves signed amount without touching solid or exterior accounts. -/
theorem internal_redistribution (stock first second escaped transfer : ℝ) :
    advance (account stock ![first, second] escaped) ![0, -transfer, 0] =
      account stock ![first + transfer, second - transfer] escaped := by
  funext p
  change account stock ![first, second] escaped p +
    (∑ f : Fin 3, (![0, -transfer, 0] : Fin 3 → ℝ) f *
      (effect (faceNet 2) p f : ℝ)) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_two]
  fin_cases p <;>
    norm_num [account, faceNet, effect, Fin.ext_iff, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
  ring

theorem internal_total (stock first second escaped transfer : ℝ) :
    (∑ i, account stock ![first + transfer, second - transfer] escaped i) =
      ∑ i, account stock ![first, second] escaped i := by
  rw [← internal_redistribution stock first second escaped transfer, advance_total]

/-- At zero swept volume both kinetic conventions have this eliminated face transfer. -/
def frozenTransfer (capacity diffusion cell : ℝ) : ℝ :=
  diffusion * (diffusiveTrace capacity diffusion cell - cell)

theorem frozen_transfer_formula (k d x : ℝ) (hden : k + d ≠ 0) :
    frozenTransfer k d x = k * d * (1 - x) / (k + d) := by
  unfold frozenTransfer diffusiveTrace
  field_simp
  ring

theorem frozen_transfer_difference (k d x y : ℝ) (hden : k + d ≠ 0) :
    frozenTransfer k d x - frozenTransfer k d y = k * d * (y - x) / (k + d) := by
  rw [frozen_transfer_formula k d x hden, frozen_transfer_formula k d y hden]
  ring

theorem frozen_transfer_strict (k d x y : ℝ) (hk : 0 < k) (hd : 0 < d) (hxy : x < y) :
    frozenTransfer k d y < frozenTransfer k d x := by
  have hden : k + d ≠ 0 := by positivity
  have positive : 0 < k * d * (y - x) / (k + d) := by
    exact div_pos (mul_pos (mul_pos hk hd) (sub_pos.mpr hxy)) (by linarith)
  have difference := frozen_transfer_difference k d x y hden
  linarith

/-- Mesh edges 1,2,3 give liquid volumes 7/3,19/3 and inner conductance 3. -/
theorem radial_counterexample :
    (7 / 3 : ℝ) * 0 + (19 / 3 : ℝ) * (3 / 10) =
      (7 / 3 : ℝ) * (1 / 2) + (19 / 3 : ℝ) * (11 / 95) ∧
    frozenTransfer 1 3 0 = (3 / 4 : ℝ) ∧
    frozenTransfer 1 3 (1 / 2) = (3 / 8 : ℝ) := by
  norm_num [frozenTransfer, diffusiveTrace]

theorem radial_counterexample_balanced (stock escaped : ℝ) :
    advance (account stock ![0, 19 / 10] escaped) ![0, -(7 / 6), 0] =
      account stock ![7 / 6, 11 / 15] escaped := by
  have h := internal_redistribution stock 0 (19 / 10) escaped (7 / 6)
  norm_num at h ⊢
  exact h

/-- Even at fixed geometry and coefficients, total liquid amount cannot determine this face law. -/
theorem no_total_only_face_law :
    ¬ ∃ rate : ℝ → ℝ, ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      rate ((7 / 3) * x + (19 / 3) * y) = frozenTransfer 1 3 x := by
  rintro ⟨rate, law⟩
  have first := law 0 (3 / 10) (by norm_num) (by norm_num)
  have second := law (1 / 2) (11 / 95) (by norm_num) (by norm_num)
  norm_num [frozenTransfer, diffusiveTrace] at first second
  linarith

end

end Navier.Semantics.RadialPreparation

/-- info: 'Navier.Semantics.RadialPreparation.redistributed_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.RadialPreparation.redistributed_total

/-- info: 'Navier.Semantics.RadialPreparation.concentration_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.RadialPreparation.concentration_admission

/-- info: 'Navier.Semantics.RadialPreparation.internal_redistribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.RadialPreparation.internal_redistribution

/-- info: 'Navier.Semantics.RadialPreparation.internal_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.RadialPreparation.internal_total

/-- info: 'Navier.Semantics.RadialPreparation.frozen_transfer_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.RadialPreparation.frozen_transfer_formula

/-- info: 'Navier.Semantics.RadialPreparation.frozen_transfer_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.RadialPreparation.frozen_transfer_difference

/-- info: 'Navier.Semantics.RadialPreparation.frozen_transfer_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.RadialPreparation.frozen_transfer_strict

/-- info: 'Navier.Semantics.RadialPreparation.radial_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.RadialPreparation.radial_counterexample

/-- info: 'Navier.Semantics.RadialPreparation.radial_counterexample_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.RadialPreparation.radial_counterexample_balanced

/-- info: 'Navier.Semantics.RadialPreparation.no_total_only_face_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.RadialPreparation.no_total_only_face_law
