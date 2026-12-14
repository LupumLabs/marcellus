import Navier.FreeSurfaceResponseVerticalEnstrophy.DepthGram

/-! The vertical-enstrophy form on exact endpoint coefficient words. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (decoded)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev PhaseWords := Array U64 8#usize
abbrev ModeWords := Array PhaseWords 2#usize
abbrev EndpointWords := Array ModeWords 3#usize

def endpointCoefficient (words : PhaseWords) (order : Usize) (i : Fin 8) : ℝ :=
  if i.val < order.val then decoded words i else 0

def endpointGram (words : PhaseWords) (order : Usize) : ℝ :=
  let active := Finset.univ.filter (fun i : Fin 8 => i.val < order.val)
  ∑ i ∈ active, ∑ j ∈ active, decoded words i * decoded words j * (gramNumerator i j : ℝ)

private theorem endpointGram_eq (words : PhaseWords) (order : Usize) :
    (∑ i : Fin 8, ∑ j : Fin 8, endpointCoefficient words order i *
      endpointCoefficient words order j * (gramNumerator i j : ℝ)) = endpointGram words order := by
  unfold endpointGram
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases inside : i.val < order.val
  · simp only [if_pos inside, Finset.sum_filter, endpointCoefficient]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  · simp [endpointCoefficient, inside]

def coefficientSlope (values : Fin 3 → Fin 2 → Fin 8 → ℝ) : Profiles :=
  fun mode r => WithLp.toLp 2 (fun phase =>
    ∑ i : Fin 8, values mode phase i * (transversePotential i).profile.slope r)

theorem coefficientSlope_continuous (values : Fin 3 → Fin 2 → Fin 8 → ℝ) (mode : Fin 3) :
    Continuous (coefficientSlope values mode) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro phase
  exact continuous_finsetSum _ (fun _ _ => (Polynomial.continuous _).const_mul _)

def endpointSlope (words : EndpointWords) (order : Usize) : Profiles :=
  coefficientSlope (fun mode phase => endpointCoefficient (entry (entry words mode) phase) order)

theorem endpointSlope_continuous (words : EndpointWords) (order : Usize) (mode : Fin 3) :
    Continuous (endpointSlope words order mode) :=
  coefficientSlope_continuous _ _

theorem endpoint_phase_integral (words : PhaseWords) (order : Usize) :
    (∫ r in (0 : ℝ)..1, (∑ i : Fin 8,
      endpointCoefficient words order i * (transversePotential i).profile.slope r) ^ 2) =
      endpointGram words order / (840 ^ 2 * 12252240) := by
  rw [transverse_square_integral, endpointGram_eq]

theorem endpoint_mode_integral (words : EndpointWords) (order : Usize) (mode : Fin 3) :
    phaseSquareIntegral (endpointSlope words order mode) =
      (∑ phase : Fin 2, endpointGram (entry (entry words mode) phase) order) / (840 ^ 2 * 12252240) := by
  unfold phaseSquareIntegral
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, endpointSlope, coefficientSlope]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [Finset.sum_div, endpoint_phase_integral]
  · intro phase _
    exact ((continuous_finsetSum _ (fun _ _ => (Polynomial.continuous _).const_mul _)).pow 2).intervalIntegrable _ _

end
end Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction
