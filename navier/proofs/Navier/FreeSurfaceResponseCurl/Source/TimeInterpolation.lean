import Navier.FreeSurfaceResponseCurl.Source.SharedArithmetic
import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.TimeArithmetic

/-! The shared exact time interpolant at the original receipt's vertices. -/

open Aeneas Aeneas.Std Result WP NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source.TimeInterpolation

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.FreeSurfaceResponseVerticalEnstrophy.Source (TimeMeaning weightAt)
open free_surface.response
open free_surface.response.catalogue_observation (CellLocalTime)
open free_surface.response.residual.arithmetic
open free_surface.response.vertical_enstrophy.kernel (CellInterpolation)
open SharedArithmetic
open scoped BigOperators Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

noncomputable section

private theorem register_zero_eq : @reference.Register.ZERO = @NavierVerticalEnstrophySource.reference.Register.ZERO := by
  with_unfolding_all rfl
private theorem integer_zero_eq : @residual.arithmetic.Integer.ZERO =
    @NavierVerticalEnstrophySource.free_surface.response.residual.arithmetic.Integer.ZERO := by
  with_unfolding_all rfl
private theorem multiply_eq : @residual.arithmetic.multiply =
    @NavierVerticalEnstrophySource.free_surface.response.residual.arithmetic.multiply := by
  unfold residual.arithmetic.multiply NavierVerticalEnstrophySource.free_surface.response.residual.arithmetic.multiply
  rw [register_zero_eq]
  rfl
private theorem parts_eq : residual.parts = NavierVerticalEnstrophySource.free_surface.response.residual.parts := by rfl

private theorem integer_multiply_eq : @residual.arithmetic.Integer.multiply =
    @NavierVerticalEnstrophySource.free_surface.response.residual.arithmetic.Integer.multiply := by
  unfold residual.arithmetic.Integer.multiply
    NavierVerticalEnstrophySource.free_surface.response.residual.arithmetic.Integer.multiply
  rw [multiply_eq]
  rfl

private theorem integer_subtract_eq : @residual.arithmetic.Integer.subtract =
    @NavierVerticalEnstrophySource.free_surface.response.residual.arithmetic.Integer.subtract := by rfl

private theorem shifted_word_eq : @vertical_enstrophy.kernel.shifted_word =
    @NavierVerticalEnstrophySource.free_surface.response.vertical_enstrophy.kernel.shifted_word := by rfl

private theorem scaled_coefficient_eq : @vertical_enstrophy.kernel.scaled_coefficient =
    @NavierVerticalEnstrophySource.free_surface.response.vertical_enstrophy.kernel.scaled_coefficient := by
  unfold vertical_enstrophy.kernel.scaled_coefficient
    NavierVerticalEnstrophySource.free_surface.response.vertical_enstrophy.kernel.scaled_coefficient
  rw [shifted_word_eq, parts_eq, integer_zero_eq]
  rfl

private theorem time_weights_eq : @vertical_enstrophy.kernel.time_weights =
    @NavierVerticalEnstrophySource.free_surface.response.vertical_enstrophy.kernel.time_weights := by
  unfold vertical_enstrophy.kernel.time_weights
    NavierVerticalEnstrophySource.free_surface.response.vertical_enstrophy.kernel.time_weights
  rw [shifted_word_eq, integer_subtract_eq, parts_eq, integer_zero_eq, multiply_eq]
  rfl

private theorem interpolate_eq : @vertical_enstrophy.kernel.interpolate =
    @NavierVerticalEnstrophySource.free_surface.response.vertical_enstrophy.kernel.interpolate := by
  unfold vertical_enstrophy.kernel.interpolate
    NavierVerticalEnstrophySource.free_surface.response.vertical_enstrophy.kernel.interpolate
    vertical_enstrophy.kernel.interpolate_loop
    NavierVerticalEnstrophySource.free_surface.response.vertical_enstrophy.kernel.interpolate_loop
    vertical_enstrophy.kernel.interpolate_loop.body
    NavierVerticalEnstrophySource.free_surface.response.vertical_enstrophy.kernel.interpolate_loop.body
  rw [scaled_coefficient_eq, integer_multiply_eq, integer_zero_eq]
  rfl

theorem interpolation_successful (time : CellLocalTime) (stages : Usize) (weights : CellInterpolation)
    (admitted : CatalogueObservation.TimeWord.Admitted time.bits.val)
    (actual : CellInterpolation.new time stages = ok (.Ok weights)) :
    TimeMeaning time stages weights := by
  unfold CellInterpolation.new at actual
  unwrap_checked (free_surface.response.vertical_enstrophy.kernel.time_weights time stages)
    as returned, called at actual
  cases actual
  rw [time_weights_eq] at called
  exact Navier.FreeSurfaceResponseVerticalEnstrophy.Source.time_weights_successful _ _ _ admitted called

theorem interpolate_successful (words : Array U64 3#usize) (exponent : I32)
    (weights : CellInterpolation) (time : CellLocalTime) (stages : Usize)
    (meaning : TimeMeaning time stages weights) (returned : Integer 67#usize)
    (actual : CellInterpolation.at weights words exponent = ok (.Ok returned)) :
    (intDenote returned : ℝ) * (2 : ℝ) ^ (exponent.val - weights.fractional_bits.val) =
      ∑ vertex : Fin 3, weightAt (wordValue time.bits.val) stages vertex *
        wordValue (entry words vertex).val := by
  unfold CellInterpolation.at at actual
  rw [interpolate_eq] at actual
  exact Navier.FreeSurfaceResponseVerticalEnstrophy.Source.interpolate_successful
    _ _ _ _ _ meaning _ actual

end
end Navier.FreeSurfaceResponseCurl.Source.TimeInterpolation
