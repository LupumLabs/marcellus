import Max.Fracture.FrozenPatchLifetimeHeat
import Max.Fracture.FrozenPatchMomentCertificates
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Exact raw-heat endpoint with no tight measured bound

Two prescribed heat reads and known unit initial mass determine lifetime heat
exactly on a separated drive set. Both measured bounds approach the attained
physical lifetime, but neither measured bound attains it.
-/

namespace Max.FrozenPatchNoisyDualContact

open Polynomial Set Filter
open scoped BigOperators Topology
open FrozenPatchMomentCertificates (heatPolynomial weightedEval weightedEval_apply
  weightedEval_eq_zero_iff)

set_option autoImplicit false

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The admissible nonzero drives. -/
def activeDrives : Set ℝ := Icc (-1) (-(1/4)) ∪ Icc (1/4) 1

def support : Set ℝ := {0} ∪ activeDrives

def firstHeat : ℝ[X] := heatPolynomial 0 (-292/527)
def secondHeat : ℝ[X] := heatPolynomial 1 (-9/16)

def firstReading : ℚ := 344305/2221832
def secondReading : ℚ := 655/4096

def lifetimeContribution (x : ℝ) : ℝ := if x = 0 then 0 else 2

def lifetime (e g : ι → ℝ) : ℝ := ∑ i, g i * lifetimeContribution (e i)

/-- The prescribed two-read record at noise radius zero and total initial mass one. -/
def Compatible (e g : ι → ℝ) : Prop :=
  (∀ i, e i ∈ support) ∧ (∀ i, 0 ≤ g i) ∧ (∑ i, g i) = 1 ∧
    weightedEval e g firstHeat = firstReading ∧ weightedEval e g secondHeat = secondReading

private theorem firstHeat_eval (x : ℝ) : firstHeat.eval x = (-292/527+x)^2 := by
  simp [firstHeat]

private theorem secondHeat_eval (x : ℝ) :
    secondHeat.eval x = (1-x^2/2)*(-9/16+x)^2 := by
  simp [secondHeat]

private theorem firstReading_mean :
    (firstReading : ℝ) = (firstHeat.eval 0 + firstHeat.eval (1/2))/2 := by
  norm_num [firstReading, firstHeat_eval]

private theorem secondReading_mean :
    (secondReading : ℝ) = (secondHeat.eval 0 + secondHeat.eval (1/2))/2 := by
  norm_num [secondReading, secondHeat_eval]

private theorem zero_mem_support : 0 ∈ support := Or.inl rfl

private theorem half_active : (1/2 : ℝ) ∈ activeDrives :=
  Or.inr ⟨by norm_num, by norm_num⟩

private theorem half_mem_support : (1/2 : ℝ) ∈ support := Or.inr half_active

private theorem lifetimeContribution_active {x : ℝ} (hx : x ∈ activeDrives) :
    lifetimeContribution x = 2 := by
  have nz : x ≠ 0 := by
    rcases hx with h | h
    · exact ne_of_lt (lt_of_le_of_lt h.2 (by norm_num))
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num) h.1)
  simp [lifetimeContribution, nz]

private theorem support_bounds {x : ℝ} (hx : x ∈ support) : -1 ≤ x ∧ x ≤ 1 := by
  rcases hx with hx | (hx | hx)
  · have : x = 0 := hx
    norm_num [this]
  · exact ⟨hx.1, le_trans hx.2 (by norm_num)⟩
  · exact ⟨le_trans (by norm_num) hx.1, hx.2⟩

/-- An affine combination of the known mass and the two raw heat reads. -/
def measuredPolynomial (c₀ c₁ c₂ : ℝ) : ℝ[X] := C c₀ + c₁ • firstHeat + c₂ • secondHeat

def measuredValue (c₀ c₁ c₂ : ℝ) : ℝ := c₀ + c₁ * firstReading + c₂ * secondReading

def Majorizes (q : ℝ[X]) : Prop := ∀ x ∈ support, lifetimeContribution x ≤ q.eval x

def Minorizes (q : ℝ[X]) : Prop := ∀ x ∈ support, q.eval x ≤ lifetimeContribution x

private theorem measured_eval (c₀ c₁ c₂ x : ℝ) :
    (measuredPolynomial c₀ c₁ c₂).eval x =
      c₀ + c₁ * firstHeat.eval x + c₂ * secondHeat.eval x := by
  simp only [measuredPolynomial, eval_add, eval_C, eval_smul, smul_eq_mul]

private theorem measuredValue_mean (c₀ c₁ c₂ : ℝ) :
    measuredValue c₀ c₁ c₂ =
      ((measuredPolynomial c₀ c₁ c₂).eval 0 + (measuredPolynomial c₀ c₁ c₂).eval (1/2))/2 := by
  simp only [measuredValue, measured_eval, firstReading_mean, secondReading_mean]
  ring

private theorem weightedEval_C (e g : ι → ℝ) (c : ℝ) :
    weightedEval e g (C c) = (∑ i, g i) * c := by
  simp only [weightedEval_apply, eval_C, Finset.sum_mul]

private theorem measured_eval_compatible {e g : ι → ℝ} (record : Compatible e g)
    (c₀ c₁ c₂ : ℝ) :
    weightedEval e g (measuredPolynomial c₀ c₁ c₂) = measuredValue c₀ c₁ c₂ := by
  obtain ⟨_, _, mass, h₀, h₁⟩ := record
  simp only [measuredPolynomial, measuredValue, map_add, map_smul, smul_eq_mul,
    weightedEval_C, mass, one_mul, h₀, h₁]

private def ratio : ℝ := 527/512

private def exposingConstant : ℝ := secondHeat.eval 0 - ratio * firstHeat.eval 0

/-- The two raw heat readings expose the support `{0, 1/2}`. -/
private def exposingPolynomial : ℝ[X] := measuredPolynomial exposingConstant ratio (-1)

private theorem exposing_factor (x : ℝ) :
    exposingPolynomial.eval x = 1/2*x*(x-1/8)*(x-1/2)^2 := by
  simp only [exposingPolynomial, exposingConstant, measured_eval, firstHeat_eval,
    secondHeat_eval, ratio]
  ring

private theorem exposing_at_zero : exposingPolynomial.eval 0 = 0 := by
  norm_num [exposing_factor]

private theorem exposing_at_half : exposingPolynomial.eval (1/2) = 0 := by
  norm_num [exposing_factor]

private theorem exposing_quadratic_lower {x : ℝ} (hx : x ∈ activeDrives) :
    1/64*(x-1/2)^2 ≤ exposingPolynomial.eval x := by
  have factor : 1/64 ≤ 1/2*x*(x-1/8) := by
    rcases hx with h | h
    · have left : (1/4 : ℝ) ≤ -x := by linarith only [h.2]
      have right : (1/8 : ℝ) ≤ 1/8-x := by linarith only [h.2]
      have product := mul_le_mul left right (by norm_num) (by linarith only [left])
      nlinarith only [product]
    · have right : (1/8 : ℝ) ≤ x-1/8 := by linarith only [h.1]
      have product := mul_le_mul h.1 right (by norm_num) (by linarith only [h.1])
      linarith only [product]
  rw [exposing_factor]
  exact mul_le_mul_of_nonneg_right factor (sq_nonneg _)

private theorem exposing_nonnegative {x : ℝ} (hx : x ∈ support) :
    0 ≤ exposingPolynomial.eval x := by
  rcases hx with hx | hx
  · have : x = 0 := hx
    simp only [this, exposing_at_zero, le_rfl]
  · exact le_trans (by positivity) (exposing_quadratic_lower hx)

private theorem exposing_zero_iff {x : ℝ} (hx : x ∈ support) :
    exposingPolynomial.eval x = 0 ↔ x = 0 ∨ x = 1/2 := by
  constructor
  · intro hz
    rcases hx with hx | hx
    · exact Or.inl hx
    · have quadratic := exposing_quadratic_lower hx
      rw [hz] at quadratic
      have square : (x-1/2)^2 = 0 := le_antisymm (by linarith only [quadratic]) (sq_nonneg _)
      exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp square))
  · rintro (rfl | rfl)
    · exact exposing_at_zero
    · exact exposing_at_half

private theorem exposing_read_zero {e g : ι → ℝ} (record : Compatible e g) :
    weightedEval e g exposingPolynomial = 0 := by
  rw [exposingPolynomial, measured_eval_compatible record, measuredValue_mean]
  change (exposingPolynomial.eval 0 + exposingPolynomial.eval (1/2))/2 = 0
  norm_num [exposing_at_zero, exposing_at_half]

/-- Every positive face of every compatible finite patch is at one of the two contacts. -/
theorem compatible_contact {e g : ι → ℝ} (record : Compatible e g) :
    ∀ i, 0 < g i → e i = 0 ∨ e i = 1/2 := by
  intro i hi
  have zeros := (weightedEval_eq_zero_iff record.2.1
    (fun j => exposing_nonnegative (record.1 j))).mp (exposing_read_zero record)
  exact (exposing_zero_iff (record.1 i)).mp (zeros i hi)

private def interpolationSlope : ℝ := -4216/641

private def interpolatingPolynomial : ℝ[X] :=
  measuredPolynomial (-interpolationSlope * firstHeat.eval 0) interpolationSlope 0

private theorem interpolating_eval (x : ℝ) :
    interpolatingPolynomial.eval x = interpolationSlope * (firstHeat.eval x - firstHeat.eval 0) := by
  rw [interpolatingPolynomial, measured_eval]
  ring

private theorem interpolating_at_zero : interpolatingPolynomial.eval 0 = 0 := by
  rw [interpolating_eval, sub_self, mul_zero]

private theorem interpolating_at_half : interpolatingPolynomial.eval (1/2) = 2 := by
  norm_num [interpolating_eval, interpolationSlope, firstHeat_eval]

/-- All compatible finite patches have the same lifetime, including those with optional rows. -/
theorem compatible_lifetime_eq_one {e g : ι → ℝ} (record : Compatible e g) :
    lifetime e g = 1 := by
  have interp : lifetime e g = weightedEval e g interpolatingPolynomial := by
    simp only [lifetime, weightedEval_apply]
    apply Finset.sum_congr rfl
    intro i _
    rcases (record.2.1 i).eq_or_lt with hz | hi
    · simp [← hz]
    · rcases compatible_contact record i hi with atZero | atHalf
      · simp [atZero, lifetimeContribution, interpolating_at_zero]
      · norm_num [atHalf, lifetimeContribution, interpolating_at_half]
  rw [interp, interpolatingPolynomial, measured_eval_compatible record, measuredValue_mean]
  change (interpolatingPolynomial.eval 0 + interpolatingPolynomial.eval (1/2))/2 = 1
  norm_num [interpolating_at_zero, interpolating_at_half]

/-- The polynomial record agrees with the rational frozen-patch heat reads. -/
theorem compatible_iff_raw (e g : ι → ℚ) :
    Compatible (fun i => (e i : ℝ)) (fun i => (g i : ℝ)) ↔
      (∀ i, (e i : ℝ) ∈ support) ∧ (∀ i, 0 ≤ g i) ∧ (∑ i, g i) = 1 ∧
      (FrozenPatchReachableSummary.read e (FrozenPatchReachableSummary.evolve e g 0)
        (-292/527)).heat = firstReading ∧
      (FrozenPatchReachableSummary.read e (FrozenPatchReachableSummary.evolve e g 1)
        (-9/16)).heat = secondReading := by
  have h₀ := FrozenPatchMomentCertificates.prescribed_heat e g 0 (-292/527)
  have h₁ := FrozenPatchMomentCertificates.prescribed_heat e g 1 (-9/16)
  push_cast at h₀ h₁
  change _ = weightedEval _ _ firstHeat at h₀
  change _ = weightedEval _ _ secondHeat at h₁
  rw [Compatible, ← h₀, ← h₁, ← Rat.cast_sum]
  norm_cast

def witnessDrives : Fin 2 → ℚ := ![0, 1/2]
def witnessWeights : Fin 2 → ℚ := fun _ => 1/2

/-- A rational patch with one inert and one active face realizes both raw reads. -/
theorem record_feasible :
    (∀ i, 0 < witnessWeights i) ∧
      Compatible (fun i => (witnessDrives i : ℝ)) (fun i => (witnessWeights i : ℝ)) := by
  constructor
  · intro i
    norm_num [witnessWeights]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [witnessDrives] using zero_mem_support
    · simpa [witnessDrives] using half_mem_support
  · intro i
    norm_num [witnessWeights]
  · norm_num [Fin.sum_univ_two, witnessWeights]
  · norm_num [weightedEval_apply, Fin.sum_univ_two, witnessDrives, witnessWeights,
      firstHeat_eval, firstReading]
  · norm_num [weightedEval_apply, Fin.sum_univ_two, witnessDrives, witnessWeights,
      secondHeat_eval, secondReading]

/-- For a rational compatible fit, the future zero-drop heats sum to one. -/
theorem compatible_remaining_hasSum {e g : ι → ℚ}
    (record : Compatible (fun i => (e i : ℝ)) (fun i => (g i : ℝ))) :
    HasSum (fun n : ℕ => (FrozenPatchLifetimeHeat.heatAt e g n : ℝ)) 1 := by
  have safe (i : ι) : e i ^ 2 ≤ 2 := by
    obtain ⟨hl, hu⟩ := support_bounds (record.1 i)
    change -1 ≤ (e i : ℝ) at hl
    change (e i : ℝ) ≤ 1 at hu
    have lower : -1 ≤ e i := by exact_mod_cast hl
    have upper : e i ≤ 1 := by exact_mod_cast hu
    have bound := mul_nonneg (sub_nonneg.mpr upper) (by linarith only [lower] : 0 ≤ 1+e i)
    nlinarith only [bound]
  have cast_remaining : (FrozenPatchLifetimeHeat.remaining e g 0 : ℝ) =
      lifetime (fun i => (e i : ℝ)) (fun i => (g i : ℝ)) := by
    simp only [FrozenPatchLifetimeHeat.remaining, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum,
      lifetime, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : e i = 0 <;>
      simp [FrozenPatchLifetimeHeat.activeWeight, FrozenPatchReachableSummary.evolve,
        lifetimeContribution, hz, mul_comm]
  have total := FrozenPatchLifetimeHeat.remaining_hasSum e g safe 0
  simpa only [zero_add, cast_remaining, compatible_lifetime_eq_one record] using total

private theorem measured_eval_in_exposing_basis (c₀ c₁ c₂ x : ℝ) :
    (measuredPolynomial c₀ c₁ c₂).eval x =
      c₀ + c₂ * exposingConstant + (c₁ + ratio*c₂) * firstHeat.eval x -
        c₂ * exposingPolynomial.eval x := by
  simp only [exposingPolynomial, measured_eval]
  ring

private theorem measured_derivative (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun x => (measuredPolynomial c₀ c₁ c₂).eval x)
      ((c₁ + ratio*c₂) * (-57/527)) (1/2) := by
  have base := hasDerivAt_id (1/2 : ℝ)
  have first : HasDerivAt (fun x => firstHeat.eval x) (-57/527) (1/2) := by
    simp_rw [firstHeat_eval]
    have result := ((hasDerivAt_const (1/2 : ℝ) (-292/527 : ℝ)).fun_add base).fun_pow 2
    exact result.congr_deriv (by norm_num)
  have exposing : HasDerivAt (fun x => exposingPolynomial.eval x) 0 (1/2) := by
    simp_rw [exposing_factor]
    have left := (hasDerivAt_const (1/2 : ℝ) (1/2 : ℝ)).mul base
    have center := base.sub (hasDerivAt_const (1/2 : ℝ) (1/8 : ℝ))
    have right := (base.sub (hasDerivAt_const (1/2 : ℝ) (1/2 : ℝ))).pow 2
    have result := (left.mul center).mul right
    norm_num [id] at result
    exact result
  simp_rw [measured_eval_in_exposing_basis]
  have constant := hasDerivAt_const (1/2 : ℝ) (c₀ + c₂ * exposingConstant)
  have result := (constant.fun_add (first.const_mul (c₁ + ratio*c₂))).fun_sub (exposing.const_mul c₂)
  exact result.congr_deriv (by ring)

private theorem stationary_equal_contacts {c₀ c₁ c₂ : ℝ}
    (stationary : (c₁ + ratio*c₂) * (-57/527) = 0) :
    (measuredPolynomial c₀ c₁ c₂).eval (1/2) = (measuredPolynomial c₀ c₁ c₂).eval 0 := by
  have coefficient : c₁ + ratio*c₂ = 0 := (mul_eq_zero.mp stationary).resolve_right (by norm_num)
  simp only [measured_eval_in_exposing_basis, coefficient, zero_mul, exposing_at_half,
    exposing_at_zero, mul_zero, add_zero, sub_zero]

private theorem half_nhds : Icc (1/4 : ℝ) 1 ∈ 𝓝 (1/2 : ℝ) :=
  Icc_mem_nhds (by norm_num) (by norm_num)

/-- Exact physical lifetime is attained, but its measured majorant is never tight. -/
theorem no_tight_majorant {c₀ c₁ c₂ : ℝ} (majorant : Majorizes (measuredPolynomial c₀ c₁ c₂)) :
    measuredValue c₀ c₁ c₂ ≠ 1 := by
  let q := measuredPolynomial c₀ c₁ c₂
  intro tight
  have mean : (q.eval 0 + q.eval (1/2))/2 = 1 := (measuredValue_mean c₀ c₁ c₂).symm.trans tight
  have atZero : 0 ≤ q.eval 0 := by simpa [lifetimeContribution] using majorant 0 zero_mem_support
  have atHalf : 2 ≤ q.eval (1/2) := by
    simpa only [lifetimeContribution_active half_active] using majorant (1/2) half_mem_support
  have z : q.eval 0 = 0 := by linarith only [mean, atHalf, atZero]
  have a : q.eval (1/2) = 2 := by linarith only [mean, atHalf, atZero]
  have minimum : IsLocalMin (fun x => q.eval x) (1/2) := by
    change ∀ᶠ x in 𝓝 (1/2 : ℝ), q.eval (1/2) ≤ q.eval x
    filter_upwards [half_nhds] with x hx
    rw [a, ← lifetimeContribution_active (Or.inr hx)]
    exact majorant x (Or.inr (Or.inr hx))
  have flat := stationary_equal_contacts (c₀ := c₀)
    (minimum.hasDerivAt_eq_zero (measured_derivative c₀ c₁ c₂))
  linarith only [show q.eval (1/2) = q.eval 0 from flat, z, a]

/-- Exact physical lifetime is attained, but its measured minorant is never tight. -/
theorem no_tight_minorant {c₀ c₁ c₂ : ℝ} (minorant : Minorizes (measuredPolynomial c₀ c₁ c₂)) :
    measuredValue c₀ c₁ c₂ ≠ 1 := by
  let q := measuredPolynomial c₀ c₁ c₂
  intro tight
  have mean : (q.eval 0 + q.eval (1/2))/2 = 1 := (measuredValue_mean c₀ c₁ c₂).symm.trans tight
  have atZero : q.eval 0 ≤ 0 := by simpa [lifetimeContribution] using minorant 0 zero_mem_support
  have atHalf : q.eval (1/2) ≤ 2 := by
    simpa only [lifetimeContribution_active half_active] using minorant (1/2) half_mem_support
  have z : q.eval 0 = 0 := by linarith only [mean, atHalf, atZero]
  have a : q.eval (1/2) = 2 := by linarith only [mean, atHalf, atZero]
  have maximum : IsLocalMax (fun x => q.eval x) (1/2) := by
    change ∀ᶠ x in 𝓝 (1/2 : ℝ), q.eval x ≤ q.eval (1/2)
    filter_upwards [half_nhds] with x hx
    rw [a, ← lifetimeContribution_active (Or.inr hx)]
    exact minorant x (Or.inr (Or.inr hx))
  have flat := stationary_equal_contacts (c₀ := c₀)
    (maximum.hasDerivAt_eq_zero (measured_derivative c₀ c₁ c₂))
  linarith only [show q.eval (1/2) = q.eval 0 from flat, z, a]

private theorem interpolation_error {x : ℝ} (hx : x ∈ activeDrives) :
    |interpolatingPolynomial.eval x - 2| ≤ 14*|x-1/2| := by
  obtain ⟨lower, upper⟩ := support_bounds (Or.inr hx)
  have factor : interpolatingPolynomial.eval x - 2 =
      interpolationSlope * ((x-1/2)*(x-641/1054)) := by
    simp only [interpolating_eval, interpolationSlope, firstHeat_eval]
    ring
  have inner : |x-641/1054| ≤ 2 := abs_le.mpr
    ⟨by linarith only [lower], by linarith only [upper]⟩
  have slope : |interpolationSlope| ≤ 7 := by norm_num [interpolationSlope]
  have product : |interpolationSlope| * |x-641/1054| ≤ 14 :=
    (mul_le_mul slope inner (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [factor, abs_mul, abs_mul]
  calc
    _ = (|interpolationSlope| * |x-641/1054|) * |x-1/2| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right product (abs_nonneg _)

private theorem interpolation_error_le_penalty {ε x : ℝ} (positive : 0 < ε) (hx : x ∈ activeDrives) :
    |interpolatingPolynomial.eval x - 2| ≤ ε + (3136/ε)*exposingPolynomial.eval x := by
  have exposed := mul_le_mul_of_nonneg_left (exposing_quadratic_lower hx)
    (by positivity : 0 ≤ 3136/ε)
  have square : 0 ≤ (7*|x-1/2| - ε)^2/ε := by positivity
  have identity : ε + (3136/ε)*(1/64*(x-1/2)^2) - 14*|x-1/2| = (7*|x-1/2| - ε)^2/ε := by
    rw [← sq_abs (x-1/2)]
    field_simp [positive.ne']
    ring
  rw [← identity] at square
  linarith only [interpolation_error hx, exposed, square]

private theorem shifted_eval (offset scale x : ℝ) :
    (measuredPolynomial (-interpolationSlope * firstHeat.eval 0 + offset + scale*exposingConstant)
      (interpolationSlope + scale*ratio) (-scale)).eval x =
      interpolatingPolynomial.eval x + offset + scale*exposingPolynomial.eval x := by
  simp only [exposingPolynomial, interpolating_eval, measured_eval]
  ring

private theorem shifted_value (offset scale : ℝ) :
    measuredValue (-interpolationSlope * firstHeat.eval 0 + offset + scale*exposingConstant)
      (interpolationSlope + scale*ratio) (-scale) = 1 + offset := by
  rw [measuredValue_mean, shifted_eval, shifted_eval, interpolating_at_zero, interpolating_at_half,
    exposing_at_zero, exposing_at_half]
  ring

/-- Certified values approach both endpoints to every positive tolerance. -/
theorem approximate_endpoint_bounds {ε : ℝ} (positive : 0 < ε) :
    (∃ c₀ c₁ c₂, Majorizes (measuredPolynomial c₀ c₁ c₂) ∧ measuredValue c₀ c₁ c₂ = 1 + ε) ∧
    (∃ c₀ c₁ c₂, Minorizes (measuredPolynomial c₀ c₁ c₂) ∧ measuredValue c₀ c₁ c₂ = 1 - ε) := by
  let penalty : ℝ := 3136/ε
  constructor
  · refine ⟨-interpolationSlope * firstHeat.eval 0 + ε + penalty*exposingConstant,
      interpolationSlope + penalty*ratio, -penalty, ?_, shifted_value ε penalty⟩
    intro x hx
    rw [shifted_eval]
    rcases hx with hx | hx
    · have : x = 0 := hx
      simp [this, lifetimeContribution, interpolating_at_zero, exposing_at_zero, positive.le]
    · rw [lifetimeContribution_active hx]
      have error : |interpolatingPolynomial.eval x - 2| ≤ ε + penalty*exposingPolynomial.eval x :=
        interpolation_error_le_penalty positive hx
      linarith only [error, neg_abs_le (interpolatingPolynomial.eval x - 2)]
  · refine ⟨-interpolationSlope * firstHeat.eval 0 + (-ε) + (-penalty)*exposingConstant,
      interpolationSlope + (-penalty)*ratio, -(-penalty), ?_, ?_⟩
    · intro x hx
      rw [shifted_eval]
      rcases hx with hx | hx
      · have : x = 0 := hx
        simp [this, lifetimeContribution, interpolating_at_zero, exposing_at_zero, positive.le]
      · rw [lifetimeContribution_active hx]
        have error : |interpolatingPolynomial.eval x - 2| ≤ ε + penalty*exposingPolynomial.eval x :=
          interpolation_error_le_penalty positive hx
        linarith only [error, le_abs_self (interpolatingPolynomial.eval x - 2)]
    · simpa only [sub_eq_add_neg] using shifted_value (-ε) (-penalty)

end

end Max.FrozenPatchNoisyDualContact

/-- info: 'Max.FrozenPatchNoisyDualContact.compatible_iff_raw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyDualContact.compatible_iff_raw

/-- info: 'Max.FrozenPatchNoisyDualContact.record_feasible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyDualContact.record_feasible

/-- info: 'Max.FrozenPatchNoisyDualContact.compatible_contact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyDualContact.compatible_contact

/-- info: 'Max.FrozenPatchNoisyDualContact.compatible_lifetime_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyDualContact.compatible_lifetime_eq_one

/-- info: 'Max.FrozenPatchNoisyDualContact.compatible_remaining_hasSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyDualContact.compatible_remaining_hasSum

/-- info: 'Max.FrozenPatchNoisyDualContact.no_tight_majorant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyDualContact.no_tight_majorant

/-- info: 'Max.FrozenPatchNoisyDualContact.no_tight_minorant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyDualContact.no_tight_minorant

/-- info: 'Max.FrozenPatchNoisyDualContact.approximate_endpoint_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyDualContact.approximate_endpoint_bounds
