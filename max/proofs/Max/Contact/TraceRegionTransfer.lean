import Max.Frontiers.MaskedPairing
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed-allocation transfer from actual trace regions and bounded patch remainders. -/

namespace Max.TraceRegionTransfer

set_option autoImplicit false

noncomputable section

/-- Algebraic region energies and sixth moments in shared trace and local private coordinates.
The selected region depends on the trace alone. The remainder bound is uniform in the
private coordinates and the trace. -/
structure Patch (Z U : Type*) where
  traceEnergy : Z → ℝ
  traceMoment : Z → ℝ
  remainderEnergy : U → Z → ℝ
  remainderMoment : U → Z → ℝ
  remainderConstant : ℝ
  traceEnergy_nonneg : ∀ z, 0 ≤ traceEnergy z
  remainderEnergy_nonneg : ∀ u z, 0 ≤ remainderEnergy u z
  remainderMoment_le : ∀ u z, remainderMoment u z ≤ remainderConstant * remainderEnergy u z ^ 3

variable {Z U V : Type*}

def Patch.energy (p : Patch Z U) (u : U) (z : Z) : ℝ :=
  p.traceEnergy z + p.remainderEnergy u z

def Patch.moment (p : Patch Z U) (u : U) (z : Z) : ℝ :=
  p.traceMoment z + p.remainderMoment u z

def Patch.residual (p : Patch Z U) (K : ℝ) (u : U) (z : Z) : ℝ :=
  K * p.energy u z ^ 3 - p.moment u z

theorem Patch.energy_nonneg (p : Patch Z U) (u : U) (z : Z) : 0 ≤ p.energy u z :=
  add_nonneg (p.traceEnergy_nonneg z) (p.remainderEnergy_nonneg u z)

def traceResidual (K₀ : ℝ) (left : Patch Z U) (right : Patch Z V) (z : Z) : ℝ :=
  K₀ * (left.traceEnergy z ^ 3 + right.traceEnergy z ^ 3) -
    left.traceMoment z - right.traceMoment z

/-- Half the difference of the right and left trace residuals. -/
def transfer (K₀ : ℝ) (left : Patch Z U) (right : Patch Z V) (z : Z) : ℝ :=
  (left.traceMoment z - right.traceMoment z - K₀ * left.traceEnergy z ^ 3 +
    K₀ * right.traceEnergy z ^ 3) / 2

private theorem transfer_swap (K₀ : ℝ) (left : Patch Z U) (right : Patch Z V) (z : Z) :
    transfer K₀ right left z = -transfer K₀ left right z := by
  unfold transfer
  ring

private theorem traceResidual_swap (K₀ : ℝ) (left : Patch Z U) (right : Patch Z V) (z : Z) :
    traceResidual K₀ right left z = traceResidual K₀ left right z := by
  unfold traceResidual
  ring

/-- The local slack consists of half the trace residual, the remainder slack,
the mixed energy inside the patch, and the target increase. -/
theorem left_residual_lower_bound (left : Patch Z U) (right : Patch Z V)
    (K₀ K : ℝ) (u : U) (z : Z) :
    traceResidual K₀ left right z / 2 + (K₀ - left.remainderConstant) * left.remainderEnergy u z ^ 3 +
      3 * K₀ * left.traceEnergy z * left.remainderEnergy u z * left.energy u z +
      (K - K₀) * left.energy u z ^ 3 ≤ left.residual K u z + transfer K₀ left right z := by
  have identity : left.residual K u z + transfer K₀ left right z =
      traceResidual K₀ left right z / 2 + (K₀ - left.remainderConstant) * left.remainderEnergy u z ^ 3 +
        3 * K₀ * left.traceEnergy z * left.remainderEnergy u z * left.energy u z +
        (K - K₀) * left.energy u z ^ 3 +
        (left.remainderConstant * left.remainderEnergy u z ^ 3 - left.remainderMoment u z) := by
    unfold Patch.residual Patch.energy Patch.moment traceResidual transfer
    ring
  rw [identity]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (left.remainderMoment_le u z))

private theorem left_margin {left : Patch Z U} {right : Patch Z V} {K₀ K : ℝ} {z : Z}
    (K₀_nonneg : 0 ≤ K₀) (remainderLimit : left.remainderConstant ≤ K₀)
    (trace_nonneg : 0 ≤ traceResidual K₀ left right z) (u : U) :
    (K - K₀) * left.energy u z ^ 3 ≤ left.residual K u z + transfer K₀ left right z := by
  have traceSlack := div_nonneg trace_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  have remainderSlack := mul_nonneg (sub_nonneg.mpr remainderLimit)
    (pow_nonneg (left.remainderEnergy_nonneg u z) 3)
  have mixedSlack := mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) K₀_nonneg)
      (left.traceEnergy_nonneg z)) (left.remainderEnergy_nonneg u z)) (left.energy_nonneg u z)
  exact (le_add_of_nonneg_left (add_nonneg (add_nonneg traceSlack remainderSlack) mixedSlack)).trans
    (left_residual_lower_bound left right K₀ K u z)

/-- Both inequalities quantify over the full local private spaces at the same trace. -/
theorem local_margins (left : Patch Z U) (right : Patch Z V) {K₀ K : ℝ} {z : Z}
    (K₀_nonneg : 0 ≤ K₀) (leftLimit : left.remainderConstant ≤ K₀)
    (rightLimit : right.remainderConstant ≤ K₀) (trace_nonneg : 0 ≤ traceResidual K₀ left right z) :
    (∀ u, (K - K₀) * left.energy u z ^ 3 ≤ left.residual K u z + transfer K₀ left right z) ∧
    (∀ v, (K - K₀) * right.energy v z ^ 3 ≤ right.residual K v z - transfer K₀ left right z) := by
  refine ⟨left_margin K₀_nonneg leftLimit trace_nonneg, fun v => ?_⟩
  have swapped : 0 ≤ traceResidual K₀ right left z := by
    rwa [traceResidual_swap]
  simpa only [transfer_swap K₀ left right z, sub_eq_add_neg] using
    left_margin K₀_nonneg rightLimit swapped v

def mixedEnergy (K eL eR : ℝ) : ℝ := 3 * K * eL * eR * (eL + eR)

/-- Exact recovery of the fixed mixed-energy contribution to the physical residual. -/
theorem total_residual_eq (left : Patch Z U) (right : Patch Z V)
    (K h : ℝ) (u : U) (v : V) (z : Z) :
    K * (left.energy u z + right.energy v z) ^ 3 - (left.moment u z + right.moment v z) =
      (left.residual K u z + h) + (right.residual K v z - h) +
        mixedEnergy K (left.energy u z) (right.energy v z) := by
  unfold Patch.residual mixedEnergy
  ring

/-- The transfer cancels in the additive residual, leaving the joint relative margin. -/
theorem additive_margin_of_local (left : Patch Z U) (right : Patch Z V)
    {K η h : ℝ} {u : U} {v : V} {z : Z}
    (leftMargin : η * left.energy u z ^ 3 ≤ left.residual K u z + h)
    (rightMargin : η * right.energy v z ^ 3 ≤ right.residual K v z - h) :
    η * (left.energy u z ^ 3 + right.energy v z ^ 3) ≤
      K * (left.energy u z ^ 3 + right.energy v z ^ 3) - (left.moment u z + right.moment v z) := by
  have joint := add_le_add leftMargin rightMargin
  unfold Patch.residual at joint
  linarith only [joint]

/-- For `K₀ ≤ K`, the total residual dominates the additive margin and retains
the nonnegative mixed-energy contribution. -/
theorem total_margin_of_local (left : Patch Z U) (right : Patch Z V)
    {K₀ K h : ℝ} {u : U} {v : V} {z : Z}
    (K₀_nonneg : 0 ≤ K₀) (target : K₀ ≤ K)
    (leftMargin : (K - K₀) * left.energy u z ^ 3 ≤ left.residual K u z + h)
    (rightMargin : (K - K₀) * right.energy v z ^ 3 ≤ right.residual K v z - h) :
    0 ≤ (K - K₀) * (left.energy u z ^ 3 + right.energy v z ^ 3) +
        mixedEnergy K (left.energy u z) (right.energy v z) ∧
      (K - K₀) * (left.energy u z ^ 3 + right.energy v z ^ 3) +
        mixedEnergy K (left.energy u z) (right.energy v z) ≤
        K * (left.energy u z + right.energy v z) ^ 3 - (left.moment u z + right.moment v z) := by
  have hK := K₀_nonneg.trans target
  have hη := sub_nonneg.mpr target
  have hL := left.energy_nonneg u z
  have hR := right.energy_nonneg v z
  refine ⟨by unfold mixedEnergy; positivity, ?_⟩
  rw [total_residual_eq left right K h, mul_add]
  exact add_le_add (add_le_add leftMargin rightMargin) le_rfl

open MvPolynomial

/-- Rational trace forms give an explicit rational polynomial in the two trace coordinates. -/
def binaryTransfer (K₀ : ℚ) (Aₗ Aᵣ Bₗ Bᵣ : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
  C (1 / 2) * (Bₗ - Bᵣ - C K₀ * Aₗ ^ 3 + C K₀ * Aᵣ ^ 3)

theorem binaryTransfer_homogeneous (K₀ : ℚ) {Aₗ Aᵣ Bₗ Bᵣ : MvPolynomial (Fin 2) ℚ}
    (hAₗ : Aₗ.IsHomogeneous 2) (hAᵣ : Aᵣ.IsHomogeneous 2)
    (hBₗ : Bₗ.IsHomogeneous 6) (hBᵣ : Bᵣ.IsHomogeneous 6) :
    (binaryTransfer K₀ Aₗ Aᵣ Bₗ Bᵣ).IsHomogeneous 6 := by
  have hL : (C K₀ * Aₗ ^ 3).IsHomogeneous 6 := (hAₗ.pow 3).C_mul K₀
  have hR : (C K₀ * Aᵣ ^ 3).IsHomogeneous 6 := (hAᵣ.pow 3).C_mul K₀
  exact (((hBₗ.sub hBᵣ).sub hL).add hR).C_mul (1 / 2)

theorem binaryTransfer_eval (K₀ : ℚ) {z : Fin 2 → ℝ} (left : Patch (Fin 2 → ℝ) U)
    (right : Patch (Fin 2 → ℝ) V) {Aₗ Aᵣ Bₗ Bᵣ : MvPolynomial (Fin 2) ℚ}
    (hAₗ : left.traceEnergy z = Aₗ.eval₂ (Rat.castHom ℝ) z)
    (hAᵣ : right.traceEnergy z = Aᵣ.eval₂ (Rat.castHom ℝ) z)
    (hBₗ : left.traceMoment z = Bₗ.eval₂ (Rat.castHom ℝ) z)
    (hBᵣ : right.traceMoment z = Bᵣ.eval₂ (Rat.castHom ℝ) z) :
    (binaryTransfer K₀ Aₗ Aᵣ Bₗ Bᵣ).eval₂ (Rat.castHom ℝ) z = transfer (K₀ : ℝ) left right z := by
  rw [transfer, hAₗ, hAᵣ, hBₗ, hBᵣ]
  simp only [binaryTransfer, eval₂_mul, eval₂_sub, eval₂_add, eval₂_C, eval₂_pow,
    Rat.coe_castHom, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  ring

section Reconstruction

open MeasureTheory MaskedPairing
open scoped BigOperators

variable {Ω W : Type*} [MeasurableSpace Ω] [NormedAddCommGroup W]

/-- The Bochner integral of the sixth power of the field norm on the given measure.
Physical certificates require the integrability evidence below. -/
def sixthMoment (μ : Measure Ω) (w : Ω → W) : ℝ := ∫ p, ‖w p‖ ^ 6 ∂μ

/-- The three finite integrals used by the physical graph energy and sixth moment. -/
structure ReconstructionIntegrable (μ : Measure Ω) (w curl : Ω → W) : Prop where
  fieldSquare : Integrable (fun p => ‖w p‖ ^ 2) μ
  curlSquare : Integrable (fun p => ‖curl p‖ ^ 2) μ
  fieldSixth : Integrable (fun p => ‖w p‖ ^ 6) μ

/-- A field, its curl, and their integrability evidence on one cell of the measure partition. -/
structure CellReconstruction (μ : Measure Ω) (W : Type*) [NormedAddCommGroup W] where
  field : Ω → W
  curl : Ω → W
  integrable : ReconstructionIntegrable μ field curl

def CellReconstruction.energy {μ : Measure Ω} (cell : CellReconstruction μ W) (ℓ : ℝ) : ℝ :=
  graphEnergy μ ℓ cell.field cell.curl

def CellReconstruction.moment {μ : Measure Ω} (cell : CellReconstruction μ W) : ℝ :=
  sixthMoment μ cell.field

/-- The assembled integrals are finite and give the supplied total energy and moment. -/
structure ReconstructionIntegrals (μ : Measure Ω) (ℓ : ℝ) (w curl : Ω → W) (energy moment : ℝ) : Prop where
  integrable : ReconstructionIntegrable μ w curl
  energy_agrees : graphEnergy μ ℓ w curl = energy
  moment_agrees : sixthMoment μ w = moment

/-- Integrate the pointwise squared-norm budget against the mass on the same cell. -/
theorem sixthMoment_le_of_evaluation {μ : Measure Ω} {w curl : Ω → W} {ℓ c : ℝ}
    (integrable : ReconstructionIntegrable μ w curl)
    (evaluation : ∀ᵐ p ∂μ, ‖w p‖ ^ 2 ≤ c * graphEnergy μ ℓ w curl) :
    sixthMoment μ w ≤ c ^ 2 * graphEnergy μ ℓ w curl ^ 3 := by
  let E := graphEnergy μ ℓ w curl
  have dominated : ∀ᵐ p ∂μ, ‖w p‖ ^ 6 ≤ (c * E) ^ 2 * ‖w p‖ ^ 2 := by
    filter_upwards [evaluation] with p hp
    have bound := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg ‖w p‖) hp 2)
      (sq_nonneg ‖w p‖)
    simpa only [E, ← pow_mul, Nat.reduceMul, ← pow_add] using bound
  calc
    sixthMoment μ w ≤ ∫ p, (c * E) ^ 2 * ‖w p‖ ^ 2 ∂μ :=
      integral_mono_ae integrable.fieldSixth (integrable.fieldSquare.const_mul _) dominated
    _ = (c * E) ^ 2 * volumeEnergy μ w := integral_const_mul _ _
    _ ≤ (c * E) ^ 2 * E :=
      mul_le_mul_of_nonneg_left (volumeEnergy_le_graphEnergy μ ℓ w curl) (sq_nonneg _)
    _ = c ^ 2 * E ^ 3 := by ring

private theorem sum_cubes_le_cube_sum {I : Type*} (s : Finset I) (e : I → ℝ)
    (nonneg : ∀ i ∈ s, 0 ≤ e i) : (∑ i ∈ s, e i ^ 3) ≤ (∑ i ∈ s, e i) ^ 3 := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    have hi_nonneg := nonneg i (Finset.mem_cons_self i s)
    have hs_nonneg : ∀ j ∈ s, 0 ≤ e j := fun j hj => nonneg j (Finset.mem_cons_of_mem hj)
    have hsum := Finset.sum_nonneg hs_nonneg
    refine (add_le_add le_rfl (ih hs_nonneg)).trans ?_
    have mixed : 0 ≤ mixedEnergy 1 (e i) (∑ j ∈ s, e j) := by
      unfold mixedEnergy
      positivity
    unfold mixedEnergy at mixed
    nlinarith only [mixed]

/-- A uniform cubic bound on each remainder cell gives the same bound on the whole remainder. -/
theorem sum_moments_le {I : Type*} [Fintype I] {e m : I → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (energy_nonneg : ∀ i, 0 ≤ e i) (cellBound : ∀ i, m i ≤ c * e i ^ 3) :
    (∑ i, m i) ≤ c * (∑ i, e i) ^ 3 := calc
  _ ≤ ∑ i, c * e i ^ 3 := Finset.sum_le_sum fun i _ => cellBound i
  _ = c * ∑ i, e i ^ 3 := (Finset.mul_sum _ _ _).symm
  _ ≤ _ := mul_le_mul_of_nonneg_left (sum_cubes_le_cube_sum _ _ fun i _ => energy_nonneg i) hc

private theorem CellReconstruction.energy_nonneg {μ : Measure Ω} (cell : CellReconstruction μ W)
    (ℓ : ℝ) : 0 ≤ cell.energy ℓ :=
  (volumeEnergy_nonnegative μ cell.field).trans (volumeEnergy_le_graphEnergy μ ℓ cell.field cell.curl)

/-- Form a patch from actual cell energies and sixth moments. The two index types
enumerate the selected trace cells and the remaining cells. -/
def Patch.ofCells {I J : Type*} [Fintype I] [Fintype J] (ℓ c : ℝ)
    (traceMeasure : I → Measure Ω) (remainderMeasure : J → Measure Ω)
    (traceCells : Z → (i : I) → CellReconstruction (traceMeasure i) W)
    (remainderCells : U → Z → (j : J) → CellReconstruction (remainderMeasure j) W)
    (hc : 0 ≤ c)
    (cellBound : ∀ u z j, (remainderCells u z j).moment ≤ c * ((remainderCells u z j).energy ℓ) ^ 3) :
    Patch Z U where
  traceEnergy z := ∑ i, (traceCells z i).energy ℓ
  traceMoment z := ∑ i, (traceCells z i).moment
  remainderEnergy u z := ∑ j, (remainderCells u z j).energy ℓ
  remainderMoment u z := ∑ j, (remainderCells u z j).moment
  remainderConstant := c
  traceEnergy_nonneg z := Finset.sum_nonneg fun i _ => (traceCells z i).energy_nonneg ℓ
  remainderEnergy_nonneg u z := Finset.sum_nonneg fun j _ => (remainderCells u z j).energy_nonneg ℓ
  remainderMoment_le u z :=
    sum_moments_le hc (fun j => (remainderCells u z j).energy_nonneg ℓ) (cellBound u z)

private theorem integral_sum_of_agreement {I : Type*} [Fintype I] (cellMeasure : I → Measure Ω)
    {f : Ω → ℝ} (cellValues : I → Ω → ℝ)
    (integrable : ∀ i, Integrable (cellValues i) (cellMeasure i))
    (agrees : ∀ i, f =ᵐ[cellMeasure i] cellValues i) :
    Integrable f (∑ i, cellMeasure i) ∧
      (∫ p, f p ∂(∑ i, cellMeasure i)) = ∑ i, ∫ p, cellValues i p ∂cellMeasure i := by
  have allCells : ∀ i ∈ Finset.univ, Integrable f (cellMeasure i) :=
    fun i _ => (integrable i).congr (agrees i).symm
  refine ⟨integrable_finsetSum_measure.mpr allCells, ?_⟩
  rw [integral_finsetSum_measure allCells]
  exact Finset.sum_congr rfl fun i _ => integral_congr_ae (agrees i)

/-- A finite measure partition and a.e. agreement on each cell give the finite global
integrals and identify them with the sums of the corresponding cell quantities. -/
theorem reconstruction_integrals {I : Type*} [Fintype I]
    {μ : Measure Ω} (cellMeasure : I → Measure Ω) (partition : μ = ∑ i, cellMeasure i)
    (ℓ : ℝ) {w curl : Ω → W} (cells : (i : I) → CellReconstruction (cellMeasure i) W)
    (fieldAgrees : ∀ i, w =ᵐ[cellMeasure i] (cells i).field)
    (curlAgrees : ∀ i, curl =ᵐ[cellMeasure i] (cells i).curl) :
    ReconstructionIntegrals μ ℓ w curl (∑ i, (cells i).energy ℓ) (∑ i, (cells i).moment) := by
  subst μ
  have mass := integral_sum_of_agreement cellMeasure (fun i p => ‖(cells i).field p‖ ^ 2)
    (fun i => (cells i).integrable.fieldSquare) (fun i => (fieldAgrees i).fun_comp (fun q : W => ‖q‖ ^ 2))
  have rot := integral_sum_of_agreement cellMeasure (fun i p => ‖(cells i).curl p‖ ^ 2)
    (fun i => (cells i).integrable.curlSquare) (fun i => (curlAgrees i).fun_comp (fun q : W => ‖q‖ ^ 2))
  have moment := integral_sum_of_agreement cellMeasure (fun i p => ‖(cells i).field p‖ ^ 6)
    (fun i => (cells i).integrable.fieldSixth) (fun i => (fieldAgrees i).fun_comp (fun q : W => ‖q‖ ^ 6))
  simp only [Function.comp_apply] at mass rot
  refine ⟨⟨mass.1, rot.1, moment.1⟩, ?_, moment.2⟩
  unfold CellReconstruction.energy graphEnergy volumeEnergy
  rw [mass.2, rot.2, Finset.sum_add_distrib, Finset.mul_sum]

/-- Apply the two local certificates to the graph energy of one assembled field and its curl. -/
theorem graph_bound_of_local (left : Patch Z U) (right : Patch Z V)
    {K₀ K h ℓ : ℝ} {u : U} {v : V} {z : Z} {μ : Measure Ω} {w curl : Ω → W}
    (K₀_nonneg : 0 ≤ K₀) (target : K₀ ≤ K)
    (leftMargin : (K - K₀) * left.energy u z ^ 3 ≤ left.residual K u z + h)
    (rightMargin : (K - K₀) * right.energy v z ^ 3 ≤ right.residual K v z - h)
    (assembled : ReconstructionIntegrals μ ℓ w curl
      (left.energy u z + right.energy v z) (left.moment u z + right.moment v z)) :
    sixthMoment μ w ≤ K * graphEnergy μ ℓ w curl ^ 3 := by
  have ⟨margin_nonneg, margin_le⟩ :=
    total_margin_of_local left right K₀_nonneg target leftMargin rightMargin
  rw [assembled.energy_agrees, assembled.moment_agrees]
  exact sub_nonneg.mp (margin_nonneg.trans margin_le)

/-- The field `x ↦ x^(-1/4)` on `(0,1)` has finite mass. Its divergent sixth moment
has Bochner integral value zero and rules out the integrability evidence for any curl. -/
theorem finite_mass_divergent_moment_rejected :
    let μ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
    let w : ℝ → ℝ := fun x => x ^ (-(1 / 4 : ℝ))
    Integrable (fun x => ‖w x‖ ^ 2) μ ∧ sixthMoment μ w = 0 ∧
      ∀ curl : ℝ → ℝ, ¬ ReconstructionIntegrable μ w curl := by
  intro μ w
  have fieldPower (n : ℕ) : (fun x => ‖w x‖ ^ n) =ᵐ[μ] fun x => x ^ (-(1 / 4 : ℝ) * n) := by
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 from ae_restrict_mem measurableSet_Ioo]
      with x hx
    have nonneg : 0 ≤ w x := Real.rpow_nonneg hx.1.le _
    rw [Real.norm_of_nonneg nonneg, Real.rpow_mul_natCast hx.1.le]
  have intervalPower (s : ℝ) : Integrable (fun x : ℝ => x ^ s) μ ↔ -1 < s :=
    intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)
  have mass : Integrable (fun x => ‖w x‖ ^ 2) μ :=
    ((intervalPower _).mpr (by norm_num)).congr (fieldPower 2).symm
  have moment : ¬ Integrable (fun x => ‖w x‖ ^ 6) μ := by
    intro h
    have powerBound := (intervalPower _).mp (h.congr (fieldPower 6))
    norm_num at powerBound
  exact ⟨mass, integral_undef moment, fun _ h => moment h.fieldSixth⟩

end Reconstruction

end

end Max.TraceRegionTransfer
