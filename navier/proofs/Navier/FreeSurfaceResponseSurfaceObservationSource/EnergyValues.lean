import Navier.FreeSurfaceResponseSurfaceObservationSource.OriginalWords
import Navier.FreeSurfaceResponseResidualSource.SignedArithmetic

/-! Algebraic meanings for the actual six signed fixed-integer heights and
three natural energy accumulators. The producer supplies these equations only
after extracting their successful emitted arithmetic calls. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.EnergyValues

open Navier.FreeSurfaceResponse CatalogueObservation
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic (denote)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev Heights := Array (free_surface.response.residual.arithmetic.Integer 96#usize) 6#usize

def slot (mode : Fin 3) (phase : Fin 2) : Fin (6#usize).val :=
  ⟨2 * mode.val + phase.val, by have := mode.isLt; have := phase.isLt; change _ < 6; omega⟩

def weight (mode : Fin 3) : ℕ := ![1,4,5] mode

def numerator (heights : Heights) (mode : Fin 3) (phase : Fin 2) : ℝ :=
  (SignedArithmetic.denote (entry heights (slot mode phase)) : ℝ)

def modal (k0 : ℕ) (heights : Heights) (mode : Fin 3) : ℕ :=
  k0 ^ 2 * weight mode *
    (denote (entry heights (slot mode 0)).magnitude ^ 2 +
      denote (entry heights (slot mode 1)).magnitude ^ 2)

def selected (selection : Mask) (k0 : ℕ) (heights : Heights) : ℕ :=
  ∑ mode, if selection mode then modal k0 heights mode else 0

theorem weight_cast (mode : Fin 3) : (weight mode : ℝ) = modeWeight mode := by
  fin_cases mode <;> norm_num [weight, modeWeight]

theorem signed_square {N : Usize} (value : free_surface.response.residual.arithmetic.Integer N) :
    (SignedArithmetic.denote value : ℝ) ^ 2 = (denote value.magnitude : ℝ) ^ 2 := by
  change ((show ℤ from if value.negative then -(denote value.magnitude : ℤ) else
    (denote value.magnitude : ℤ)) : ℝ) ^ 2 = _
  cases value.negative <;> simp

theorem modal_cast (k0 : ℕ) (heights : Heights) (mode : Fin 3) :
    (modal k0 heights mode : ℝ) = (k0 : ℝ) ^ 2 * modeWeight mode *
      (numerator heights mode 0 ^ 2 + numerator heights mode 1 ^ 2) := by
  unfold modal numerator
  push_cast
  rw [weight_cast, signed_square, signed_square]

theorem selected_full (k0 : ℕ) (heights : Heights) :
    selected (fun _ => true) k0 heights = ∑ mode, modal k0 heights mode := by
  simp [selected]

theorem selected_partition (mask : Mask) (k0 : ℕ) (heights : Heights) :
    selected (fun _ => true) k0 heights =
      selected mask k0 heights + selected (fun mode => !(mask mode)) k0 heights := by
  unfold selected
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro mode _
  cases chosen : mask mode <;> simp [chosen]

/-- Common positive height and coefficient scales give exactly the normalized
torus energy of the selected pair of phases in every retained mode. -/
theorem selected_quotient (selection : Mask) (k0 : ℕ) (heights : Heights)
    (scale heightDenominator : ℝ) (scalePositive : 0 < scale)
    (heightDenominatorPositive : 0 < heightDenominator) (a : Coefficients)
    (heightExact : ∀ mode phase, numerator heights mode phase / heightDenominator = a mode phase) :
    (selected selection k0 heights : ℝ) / (scale * heightDenominator) ^ 2 =
      energy ((k0 : ℝ) / scale) (retain selection a) := by
  unfold selected energy
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro mode _
  by_cases chosen : selection mode = true
  · simp [retain, chosen]
    rw [modal_cast, ← heightExact mode 0, ← heightExact mode 1]
    field_simp [scalePositive.ne', heightDenominatorPositive.ne']
  · simp [retain, chosen]

theorem full_quotient (k0 : ℕ) (heights : Heights)
    (scale heightDenominator : ℝ) (scalePositive : 0 < scale)
    (heightDenominatorPositive : 0 < heightDenominator) (a : Coefficients)
    (heightExact : ∀ mode phase, numerator heights mode phase / heightDenominator = a mode phase) :
    (selected (fun _ => true) k0 heights : ℝ) / (scale * heightDenominator) ^ 2 =
      energy ((k0 : ℝ) / scale) a := by
  have same : retain (fun _ => true) a = a := by funext mode phase; simp [retain]
  rw [← same]
  exact selected_quotient _ k0 heights scale heightDenominator scalePositive heightDenominatorPositive a heightExact

theorem omitted_quotient (mask : Mask) (k0 : ℕ) (heights : Heights)
    (scale heightDenominator : ℝ) (scalePositive : 0 < scale)
    (heightDenominatorPositive : 0 < heightDenominator) (a : Coefficients)
    (heightExact : ∀ mode phase, numerator heights mode phase / heightDenominator = a mode phase) :
    (selected (fun mode => !(mask mode)) k0 heights : ℝ) / (scale * heightDenominator) ^ 2 =
      energy ((k0 : ℝ) / scale) (omitted mask a) := by
  have same : retain (fun mode => !(mask mode)) a = omitted mask a := by
    funext mode phase
    cases chosen : mask mode <;> simp [retain, omitted, chosen]
  rw [← same]
  exact selected_quotient _ k0 heights scale heightDenominator scalePositive heightDenominatorPositive a heightExact

end
end Navier.FreeSurfaceResponseSurfaceObservationSource.EnergyValues
