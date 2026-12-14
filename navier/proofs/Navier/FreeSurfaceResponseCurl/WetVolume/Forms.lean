import Navier.FreeSurfaceResponseCurl.GraphKinetic.SpectrumDepth
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Energy

/-! Physical Gram forms on a water column with a fixed graph at the top. -/

namespace Navier.FreeSurfaceResponseCurl.WetVolume

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Transport (SlabVelocity)
open ReciprocalGraph (strain)
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The density-weighted velocity pairing per horizontal area. -/
def massPair (p : Parameters) (eta : Horizontal → ℝ) (u v : SlabVelocity) : ℝ :=
  GraphKinetic.columnMean p eta (fun z x =>
    p.physical.1.density * ∑ i : Fin 3, u z x i * v z x i)

/-- Dynamic viscosity times twice the pairing of symmetric gradients. -/
def viscousPair (p : Parameters) (eta : Horizontal → ℝ) (u v : SlabVelocity) : ℝ :=
  GraphKinetic.columnMean p eta (fun z x =>
    p.physical.1.viscosity / 2 * ∑ i : Fin 3, ∑ j : Fin 3, strain u z x i j * strain v z x i j)

theorem massPair_symm (p : Parameters) (eta : Horizontal → ℝ) (u v : SlabVelocity) :
    massPair p eta u v = massPair p eta v u := by
  unfold massPair
  congr 1
  funext z x
  exact congrArg (fun a => p.physical.1.density * a)
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem viscousPair_symm (p : Parameters) (eta : Horizontal → ℝ) (u v : SlabVelocity) :
    viscousPair p eta u v = viscousPair p eta v u := by
  unfold viscousPair
  congr 1
  funext z x
  exact congrArg (fun a => p.physical.1.viscosity / 2 * a)
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem massPair_nonneg (p : Parameters) {eta : Horizontal → ℝ}
    (wet : ∀ x, -p.physical.1.depth ≤ eta x) (u : SlabVelocity) :
    0 ≤ massPair p eta u u :=
  GraphKinetic.columnMean_nonneg p wet fun z x =>
    mul_nonneg p.physical.2.density.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg (u z x _))

theorem viscousPair_eq_dissipation (p : Parameters) (eta : Horizontal → ℝ) (u : SlabVelocity) :
    viscousPair p eta u u = GraphKinetic.dissipation p u eta := by
  unfold viscousPair GraphKinetic.dissipation
  congr 1
  funext z x
  simp only [GraphKinetic.dissipationDensity, strain, pow_two]

theorem viscousPair_nonneg (p : Parameters) {eta : Horizontal → ℝ}
    (wet : ∀ x, -p.physical.1.depth ≤ eta x) (u : SlabVelocity) :
    0 ≤ viscousPair p eta u u := by
  rw [viscousPair_eq_dissipation]
  exact GraphKinetic.dissipation_nonneg p u wet

/-- This is the volume normalization for wet-column RMS. A zero-mean
surface leaves the volume per period-cell area equal to the reference depth. -/
theorem volume_per_area (p : Parameters) {eta : Horizontal → ℝ} (continuous : Continuous eta) :
    GraphKinetic.columnMean p eta (fun _ _ => 1) =
      p.physical.1.depth + normalizedMean p eta := by
  change normalizedMean p (fun x => ∫ z in -p.physical.1.depth..eta x, (1 : ℝ)) = _
  simp_rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_neg_eq_add]
  rw [GraphKinetic.normalizedMean_add p continuous continuous_const]
  rw [show normalizedMean p (fun _ => p.physical.1.depth) = p.physical.1.depth from patchMean_const _]
  exact add_comm _ _

/-- An upper-triangular diagonal slot holds the original derivative. -/
def strainSlot {R : Type*} [Add R] (grad : Fin 3 → Fin 3 → R) (i j : Fin 3) : R :=
  if i = j then grad i i else grad i j + grad j i

def strainWeight (i j : Fin 3) : ℕ := if i = j then 2 else 1

/-- Both orders of every off-diagonal term are accounted for once. -/
theorem upper_strain_eq (u v : Fin 3 → Fin 3 → ℝ) :
    (∑ i, ∑ j, if i ≤ j then (strainWeight i j : ℝ) * (strainSlot u i j * strainSlot v i j) else 0) =
      (∑ i, ∑ j, (u i j + u j i) * (v i j + v j i)) / 2 := by
  simp (config := {decide := true}) [Fin.sum_univ_three, strainWeight, strainSlot]
  ring

end
end Navier.FreeSurfaceResponseCurl.WetVolume
