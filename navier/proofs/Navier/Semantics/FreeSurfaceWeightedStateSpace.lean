import Navier.Semantics.FreeSurfaceGlobalStateSpace

/-! The s=2 energy lane stores scaled coordinates. Physical coordinates are decoded explicitly. -/

namespace Navier.Semantics.FreeSurfaceWeightedStateSpace

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeIndex
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def weight (i : Index) : ℝ := 1 + waveSquare (frequency i)

theorem weight_ge_one (i : Index) : 1 ≤ weight i := by
  have := waveSquare_pos (frequency i)
  unfold weight
  linarith

theorem weight_pos (i : Index) : 0 < weight i := lt_of_lt_of_le zero_lt_one (weight_ge_one i)

theorem weight_ne_zero (i : Index) : weight i ≠ 0 := ne_of_gt (weight_pos i)

/-- A distinct wrapper prevents using stored scaled coordinates as an unweighted physical state. -/
structure State (p : Point) where
  scaled : FreeSurfaceGlobalStateSpace.State p

def stateEquiv (p : Point) : State p ≃ FreeSurfaceGlobalStateSpace.State p where
  toFun := State.scaled
  invFun := State.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance (p : Point) : AddCommGroup (State p) := (stateEquiv p).addCommGroup
instance (p : Point) : Module ℝ (State p) := (stateEquiv p).module ℝ
instance (p : Point) : NormedAddCommGroup (State p) :=
  NormedAddCommGroup.induced _ _ (stateEquiv p).addEquiv (stateEquiv p).injective
instance (p : Point) : NormedSpace ℝ (State p) :=
  NormedSpace.induced ℝ _ _ ((stateEquiv p).linearEquiv ℝ)
instance (p : Point) : InnerProductSpace ℝ (State p) :=
  InnerProductSpace.induced ((stateEquiv p).linearEquiv ℝ)

def scaling (p : Point) : State p ≃ₗᵢ[ℝ] FreeSurfaceGlobalStateSpace.State p where
  toLinearEquiv := (stateEquiv p).linearEquiv ℝ
  norm_map' := fun _ => rfl

instance (p : Point) : CompleteSpace (State p) := (scaling p).toIsometryEquiv.completeSpace

theorem scaled_add {p : Point} (x y : State p) : (x + y).scaled = x.scaled + y.scaled := rfl
theorem scaled_smul {p : Point} (c : ℝ) (x : State p) : (c • x).scaled = c • x.scaled := rfl
theorem scaled_sub {p : Point} (x y : State p) : (x - y).scaled = x.scaled - y.scaled := rfl
theorem scaled_norm {p : Point} (x : State p) : ‖x.scaled‖ = ‖x‖ := rfl
theorem norm_mk {p : Point} (x : FreeSurfaceGlobalStateSpace.State p) : ‖(State.mk x : State p)‖ = ‖x‖ := rfl
theorem norm_sub_scaled {p : Point} (x y : State p) : ‖x - y‖ = ‖x.scaled - y.scaled‖ := rfl
theorem dist_mk {p : Point} (x y : FreeSurfaceGlobalStateSpace.State p) :
    dist (State.mk x : State p) (State.mk y) = dist x y := rfl

def physicalCoordinate (p : Point) (x : State p) (i : Index) : X p (frequency i) :=
  (weight i)⁻¹ • x.scaled i

def coordinate (p : Point) (i : Index) : State p →L[ℝ] X p (frequency i) :=
  ((weight i)⁻¹ • FreeSurfaceGlobalStateSpace.coordinate p i).comp (scaling p).toLinearIsometry.toContinuousLinearMap

theorem coordinate_apply (p : Point) (i : Index) (x : State p) :
    coordinate p i x = physicalCoordinate p x i := rfl

theorem scale_physicalCoordinate (p : Point) (x : State p) (i : Index) :
    weight i • physicalCoordinate p x i = x.scaled i := by
  rw [physicalCoordinate, smul_smul, mul_inv_cancel₀ (weight_ne_zero i), one_smul]

theorem physicalCoordinate_norm_le (p : Point) (x : State p) (i : Index) :
    ‖physicalCoordinate p x i‖ ≤ ‖x.scaled i‖ := by
  have inverse : (weight i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (weight_ge_one i)
  rw [physicalCoordinate, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (weight_pos i).le)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right inverse (norm_nonneg (x.scaled i))

theorem physicalCoordinate_summable (p : Point) (x : State p) :
    Summable (fun i => ‖physicalCoordinate p x i‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (physicalCoordinate_norm_le p x i)) (FreeSurfaceGlobalStateSpace.lp2_summable x.scaled)

/-- The inverse diagonal is a contraction into the original unweighted energy space. -/
def erase (p : Point) : State p →L[ℝ] FreeSurfaceGlobalStateSpace.State p :=
  ({ toFun := fun x => FreeSurfaceGlobalStateSpace.ofFamily (physicalCoordinate p x)
       (physicalCoordinate_summable p x)
     map_add' := fun x y => lp.ext (funext (fun i => by
       simp only [FreeSurfaceGlobalStateSpace.ofFamily_apply, physicalCoordinate,
         scaled_add, lp.coeFn_add, Pi.add_apply, smul_add]))
     map_smul' := fun c x => lp.ext (funext (fun i => by
       simp only [FreeSurfaceGlobalStateSpace.ofFamily_apply, physicalCoordinate,
         scaled_smul, lp.coeFn_smul, Pi.smul_apply, smul_smul, RingHom.id_apply]
       rw [mul_comm])) } : State p →ₗ[ℝ] FreeSurfaceGlobalStateSpace.State p).mkContinuous 1 (fun x => by
    change ‖FreeSurfaceGlobalStateSpace.ofFamily (physicalCoordinate p x) (physicalCoordinate_summable p x)‖ ≤ 1 * ‖x‖
    have bound := lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (y := x.scaled)
      (x := FreeSurfaceGlobalStateSpace.ofFamily (physicalCoordinate p x) (physicalCoordinate_summable p x))
      (physicalCoordinate_norm_le p x)
    simpa only [one_mul, scaled_norm] using bound)

theorem erase_apply (p : Point) (x : State p) (i : Index) :
    erase p x i = physicalCoordinate p x i := rfl

theorem erase_injective (p : Point) : Function.Injective (erase p) := by
  intro x y same
  apply (stateEquiv p).injective
  apply lp.ext
  funext i
  change x.scaled i = y.scaled i
  have coordinateSame := congrArg (fun z : FreeSurfaceGlobalStateSpace.State p => z i) same
  change physicalCoordinate p x i = physicalCoordinate p y i at coordinateSame
  rw [← scale_physicalCoordinate p x i, ← scale_physicalCoordinate p y i, coordinateSame]

theorem weighted_coordinate_norm_sq (p : Point) (x : State p) (i : Index) :
    weight i ^ 2 * ‖physicalCoordinate p x i‖ ^ 2 = ‖x.scaled i‖ ^ 2 := by
  have identity := congrArg (fun z : X p (frequency i) => ‖z‖ ^ 2) (scale_physicalCoordinate p x i)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos i), mul_pow] using identity

theorem weighted_energy_summable (p : Point) (x : State p) :
    Summable (fun i => weight i ^ 2 * ‖physicalCoordinate p x i‖ ^ 2) := by
  simpa only [weighted_coordinate_norm_sq] using FreeSurfaceGlobalStateSpace.lp2_summable x.scaled

theorem norm_sq (p : Point) (x : State p) :
    ‖x‖ ^ 2 = ∑' i, weight i ^ 2 * ‖physicalCoordinate p x i‖ ^ 2 := by
  simpa only [weighted_coordinate_norm_sq, scaled_norm] using FreeSurfaceGlobalStateSpace.lp2_norm_sq x.scaled

theorem physical_energy (p : Point) (x : State p) :
    ‖x‖ ^ 2 = ∑' i, weight i ^ 2 *
      (‖velocity p (frequency i) (physicalCoordinate p x i)‖ ^ 2 +
        restoringWeight p (frequency i) * ‖physicalHeight p (frequency i) (physicalCoordinate p x i)‖ ^ 2) := by
  rw [norm_sq]
  apply tsum_congr
  intro i
  rw [physical_state_norm_sq]

def truncate {p : Point} (s : Finset Index) (x : State p) : State p :=
  ⟨FreeSurfaceGlobalStateSpace.truncate s x.scaled⟩

theorem erase_truncate (p : Point) (s : Finset Index) (x : State p) :
    erase p (truncate s x) = FreeSurfaceGlobalStateSpace.truncate s (erase p x) := by
  apply lp.ext
  funext i
  simp only [erase_apply, physicalCoordinate, truncate,
    FreeSurfaceGlobalStateSpace.truncate_apply]
  split_ifs <;> simp

theorem weighted_tail (p : Point) (s : Finset Index) (x : State p) :
    ‖x - truncate s x‖ ^ 2 = ∑' i : {i // i ∉ s},
      weight i.1 ^ 2 * ‖physicalCoordinate p x i.1‖ ^ 2 := by
  simp only [weighted_coordinate_norm_sq]
  exact FreeSurfaceGlobalStateSpace.norm_tail_sq x.scaled s

end
end Navier.Semantics.FreeSurfaceWeightedStateSpace
