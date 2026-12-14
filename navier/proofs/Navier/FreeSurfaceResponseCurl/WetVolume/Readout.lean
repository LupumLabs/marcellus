import Navier.FreeSurfaceResponseCurl.WetVolume.Matrix

/-! Transport the separate endpoint energy bounds through the common finite
Cartesian curl readout. -/

namespace Navier.FreeSurfaceResponseCurl.WetVolume

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open ReciprocalGraph (Coordinates Metric rowMap rowMap_apply surface surface_continuous)
open ContinuousLinearMap (adjoint_inner_right)
open Transport (SlabVelocity)
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {ν κ τ : Type} [Fintype ν] [Fintype κ] [Fintype τ] [DecidableEq ν]

local notation "V" => Coordinates ν
local notation "H" => Coordinates κ

/-- The scalar dual mass norm for each common readout row. Its square is
`ℓ M⁻¹ ℓᵀ` under the accepted mass factor. -/
def rowDualL2 (s : Metric V H) (rows : τ → V) : ℝ :=
  Real.sqrt (∑ j, ‖s.dual (rows j)‖ ^ 2)

omit [DecidableEq ν] in
theorem kinetic_norm_mono (small large : Metric V H)
    (domination : ∀ x, inner ℝ x (small.mass x) ≤ inner ℝ x (large.mass x)) (x : V) :
    ‖small.velocity x‖ ≤ ‖large.velocity x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [Metric.mass, ContinuousLinearMap.comp_apply, adjoint_inner_right,
    ContinuousLinearEquiv.coe_coe, real_inner_self_eq_norm_sq] using domination x

private theorem rowMap_eq_inner (rows : τ → V) (x : V) (j : τ) :
    rowMap (fun k i => rows k i : Matrix τ ν ℝ) x j = inner ℝ (rows j) x := by
  rw [rowMap_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq ν] in
private theorem row_inner_bound (s : Metric V H) (row x : V) :
    |inner ℝ row x| ≤ ‖s.velocity x‖ * ‖s.dual row‖ := by
  have eq : inner ℝ (s.velocity x) (s.dual row) = inner ℝ row x := by
    rw [Metric.dual, adjoint_inner_right, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, real_inner_comm]
  rw [← eq]
  exact abs_real_inner_le_norm _ _

theorem rows_l2_bound (s : Metric V H) (rows : τ → V) (x : V) :
    ‖rowMap (fun j i => rows j i : Matrix τ ν ℝ) x‖ ≤ ‖s.velocity x‖ * rowDualL2 s rows := by
  apply (sq_le_sq₀ (norm_nonneg _) (by unfold rowDualL2; positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, rowDualL2, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [rowMap_eq_inner, Real.norm_eq_abs, ← mul_pow]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (row_inner_bound s (rows j) x)

/-- Each solve uses its own energy radius and dual mass. A lower mass metric
may be used once domination has transferred the radius to that metric. -/
theorem rows_difference_error (wet slab : Metric V H) (rows : τ → V)
    (wetApprox slabApprox wetExact slabExact : V) (wetRadius slabRadius : ℝ)
    (wetBound : ‖wet.velocity (wetApprox - wetExact)‖ ≤ wetRadius)
    (slabBound : ‖slab.velocity (slabApprox - slabExact)‖ ≤ slabRadius) :
    let L := rowMap (fun j i => rows j i : Matrix τ ν ℝ)
    |‖L (wetApprox - slabApprox)‖ - ‖L (wetExact - slabExact)‖| ≤
      wetRadius * rowDualL2 wet rows + slabRadius * rowDualL2 slab rows := by
  let L := rowMap (fun j i => rows j i : Matrix τ ν ℝ)
  change |‖L (wetApprox - slabApprox)‖ - ‖L (wetExact - slabExact)‖| ≤ _
  calc
    _ ≤ ‖L (wetApprox - slabApprox) - L (wetExact - slabExact)‖ := abs_norm_sub_norm_le _ _
    _ = ‖L (wetApprox - wetExact) - L (slabApprox - slabExact)‖ := by
      rw [← map_sub, show (wetApprox - slabApprox) - (wetExact - slabExact) =
        (wetApprox - wetExact) - (slabApprox - slabExact) by abel, map_sub]
    _ ≤ ‖L (wetApprox - wetExact)‖ + ‖L (slabApprox - slabExact)‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add
      ((rows_l2_bound wet rows _).trans (mul_le_mul_of_nonneg_right wetBound (Real.sqrt_nonneg _)))
      ((rows_l2_bound slab rows _).trans (mul_le_mul_of_nonneg_right slabBound (Real.sqrt_nonneg _)))

variable {ι : Type} [Fintype ι]

abbrev CurlIndex (ι : Type) := Fin 3 × (ι × Fin 2)

def curlRms (p : Parameters) (f : Horizontal → Fin 3 → ℝ) : ℝ :=
  Real.sqrt (normalizedMean p (fun x => ∑ i, f x i ^ 2))

/-- Both normalized phases and every Cartesian curl component contribute to
one RMS value on the physical horizontal period. -/
theorem curlRms_eq_phases (p : Parameters) (band : Band ι) (a : Coordinates (CurlIndex ι)) :
    curlRms p (fun x i => surface p band (fun m ph => a (i, m, ph)) x) = ‖a‖ := by
  have average (i : Fin 3) :
      normalizedMean p (fun x => surface p band (fun m ph => a (i, m, ph)) x ^ 2) =
        ∑ m, ‖WithLp.toLp 2 (fun ph : Fin 2 => a (i, m, ph))‖ ^ 2 := by
    simpa only [normalizedMean, surface, smul_smul, mul_inv_cancel₀ p.fundamental_pos.ne', one_smul]
      using bandHeight_mean_square band (fun m => WithLp.toLp 2 (fun ph => a (i, m, ph)))
  have square : normalizedMean p (fun x => ∑ i, surface p band (fun m ph => a (i, m, ph)) x ^ 2) = ‖a‖ ^ 2 := by
    rw [ReciprocalGraph.mean_sum p _ (fun i => (surface_continuous p band _).pow 2), PiLp.norm_sq_eq_of_L2,
      Fintype.sum_prod_type]
    simp_rw [average, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun i _ =>
      (Fintype.sum_prod_type (fun j : ι × Fin 2 => a (i, j) ^ 2)).symm
  rw [curlRms, square, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- Contact with the same physical mid-depth for both solves. The
row match identifies the assembled modal curl with the Cartesian derivative. -/
theorem midDepthCurl_error (p : Parameters) (band : Band ι) (basis : ν → SlabVelocity)
    (wet slab : Metric V H) (rows : CurlIndex ι → V)
    (contact : ∀ a x i, cartesianCurl (velocity basis a) (-p.physical.1.depth / 2) x i =
      surface p band (fun m ph => rowMap (fun j k => rows j k : Matrix (CurlIndex ι) ν ℝ) a (i, m, ph)) x)
    (wetApprox slabApprox wetExact slabExact : V) (wetRadius slabRadius : ℝ)
    (wetBound : ‖wet.velocity (wetApprox - wetExact)‖ ≤ wetRadius)
    (slabBound : ‖slab.velocity (slabApprox - slabExact)‖ ≤ slabRadius) :
    |curlRms p (cartesianCurl (velocity basis (wetApprox - slabApprox)) (-p.physical.1.depth / 2)) -
      curlRms p (cartesianCurl (velocity basis (wetExact - slabExact)) (-p.physical.1.depth / 2))| ≤
      wetRadius * rowDualL2 wet rows + slabRadius * rowDualL2 slab rows := by
  have field (a : V) : cartesianCurl (velocity basis a) (-p.physical.1.depth / 2) =
      fun x i => surface p band (fun m ph => rowMap (fun j k => rows j k : Matrix (CurlIndex ι) ν ℝ) a (i, m, ph)) x :=
    funext fun x => funext fun i => contact a x i
  simp_rw [field, curlRms_eq_phases]
  exact rows_difference_error wet slab rows _ _ _ _ _ _ wetBound slabBound

end
end Navier.FreeSurfaceResponseCurl.WetVolume
