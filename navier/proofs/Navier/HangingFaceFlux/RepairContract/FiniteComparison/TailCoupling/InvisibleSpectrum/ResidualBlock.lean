import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.FixedCoreLimit

/-! The residual minimum and its defect for the full physical compression. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.InvisibleSpectrum

noncomputable section

open Submodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Rayleigh infimum on the actual residual space, with the physical inner product. -/
def residualFloor (T : H →L[ℝ] H) (Y : Submodule ℝ H) : ℝ :=
  ⨅ y : {y : Y // y ≠ 0}, inner ℝ (T (y.val : H)) (y.val : H) / ‖(y.val : H)‖ ^ 2

/-- On the physical quotient the native compression has exactly the existing projection-energy
floor. This identification holds for every nonzero residual subspace of the quotient. -/
theorem residualFloor_compression (U W Y : Submodule ℝ H)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] (hYU : Y ≤ U) (hne : Y ≠ ⊥) :
    residualFloor ((U.starProjection.comp W.starProjection).comp U.starProjection) Y =
      projectionEnergyFloor W Y := by
  have hform (y : Y) : inner ℝ (U.starProjection (W.starProjection (U.starProjection (y : H)))) (y : H) =
      ‖W.starProjection (y : H)‖ ^ 2 := by
    rw [U.inner_starProjection_left_eq_right, U.starProjection_eq_self_iff.mpr (hYU y.property),
      ← inner_projection_projection W, real_inner_self_eq_norm_sq]
  rw [residualFloor, projectionEnergyFloor_eq_sInf W Y hne]
  simp_rw [ContinuousLinearMap.comp_apply, hform]
  apply congrArg sInf
  ext a
  exact ⟨fun ⟨⟨v, hv⟩, ha⟩ => ⟨v, ⟨v.property, fun h => hv (Subtype.ext h)⟩, ha⟩,
    fun ⟨v, ⟨hy, hv⟩, ha⟩ => ⟨⟨⟨v, hy⟩, fun h => hv (congrArg Subtype.val h)⟩, ha⟩⟩

theorem residualFloor_le_unit_energy (T : H →L[ℝ] H) (Y : Submodule ℝ H)
    {y : H} (hy : y ∈ Y) (hu : ‖y‖ = 1) : residualFloor T Y ≤ inner ℝ (T y) y := by
  let z : Y := ⟨y, hy⟩
  have hz : z ≠ 0 := fun h => by simp [show y = 0 from congrArg Subtype.val h] at hu
  have hbelow : BddBelow (Set.range fun x : {x : Y // x ≠ 0} =>
      inner ℝ (T (x.val : H)) (x.val : H) / ‖(x.val : H)‖ ^ 2) := by
    refine ⟨-‖T‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (abs_le.mp (T.rayleighQuotient_le_norm (x.val : H))).1
  simpa [residualFloor, z, hu] using ciInf_le hbelow (⟨z, hz⟩ : {x : Y // x ≠ 0})

/-- The physical residual floor is attained by a unit eigenvector of the residual block. -/
theorem exists_unit_residual_ground (T : H →L[ℝ] H) (Y : Submodule ℝ H)
    [FiniteDimensional ℝ Y] [Nontrivial Y] (hsym : T.toLinearMap.IsSymmetric) :
    ∃ y ∈ Y, ‖y‖ = 1 ∧ Y.starProjection (T y) = residualFloor T Y • y := by
  let D : Y →L[ℝ] Y := (Y.orthogonalProjectionOnto.comp T).comp Y.subtypeL
  have hD (v w : Y) : inner ℝ (D v) w = inner ℝ (T (v : H)) (w : H) := by
    change inner ℝ (Y.starProjection (T (v : H))) (w : H) = _
    rw [Y.inner_starProjection_left_eq_right, Y.starProjection_eq_self_iff.mpr w.property]
  have hsymD : D.toLinearMap.IsSymmetric := by
    intro v w
    change inner ℝ (D v) w = inner ℝ v (D w)
    rw [hD, real_inner_comm (D w) v, hD, hsym.apply_clm, real_inner_comm (T (w : H)) (v : H)]
  have hmin : Module.End.HasEigenvalue D.toLinearMap (residualFloor T Y) := by
    simpa only [residualFloor, ContinuousLinearMap.coe_coe, hD, RCLike.re_to_real,
      RCLike.ofReal_real_eq_id, id_eq, Submodule.coe_norm] using hsymD.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v, hv, hv0⟩ := hmin.exists_hasEigenvector
  let y : Y := ‖v‖⁻¹ • v
  have heig : D y = residualFloor T Y • y := by
    rw [show D y = ‖v‖⁻¹ • D v from D.map_smul _ _,
      show D v = _ from Module.End.mem_eigenspace_iff.mp hv, smul_comm]
  refine ⟨(y : H), y.property, ?_, congrArg Subtype.val heig⟩
  change ‖‖v‖⁻¹ • v‖ = 1
  simp [norm_smul, hv0]

/-- The physical operator norm bounds each finite residual minimum on both sides. -/
theorem abs_residualFloor_le_norm (T : H →L[ℝ] H) (Y : Submodule ℝ H)
    [FiniteDimensional ℝ Y] [Nontrivial Y] (hsym : T.toLinearMap.IsSymmetric) :
    |residualFloor T Y| ≤ ‖T‖ := by
  obtain ⟨y, _, hy, he⟩ := exists_unit_residual_ground T Y hsym
  calc
    _ = ‖Y.starProjection (T y)‖ := by rw [he, norm_smul, hy, mul_one, Real.norm_eq_abs]
    _ ≤ ‖T y‖ := Y.norm_starProjection_apply_le _
    _ ≤ ‖T‖ * ‖y‖ := T.le_opNorm _
    _ = _ := by rw [hy, mul_one]

/-- A core-to-residual coupling bound controls the reverse block by symmetry. -/
theorem norm_core_projection_le (T : H →L[ℝ] H) (X Y : Submodule ℝ H)
    [X.HasOrthogonalProjection] [Y.HasOrthogonalProjection] {γ : ℝ}
    (hsym : T.toLinearMap.IsSymmetric) (hγ : 0 ≤ γ)
    (hc : ∀ x ∈ X, ‖Y.starProjection (T x)‖ ≤ γ * ‖x‖) {y : H} (hy : y ∈ Y) :
    ‖X.starProjection (T y)‖ ≤ γ * ‖y‖ := by
  let x := X.starProjection (T y)
  by_cases h : x = 0
  · change ‖x‖ ≤ _
    simpa only [h, norm_zero] using mul_nonneg hγ (norm_nonneg y)
  have heq : ‖x‖ ^ 2 = inner ℝ (Y.starProjection (T x)) y := by
    rw [Y.inner_starProjection_left_eq_right, Y.starProjection_eq_self_iff.mpr hy,
      hsym.apply_clm]
    calc
      _ = inner ℝ x x := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ x (T y) := by
        change inner ℝ x (X.starProjection (T y)) = _
        rw [← X.inner_starProjection_left_eq_right,
          X.starProjection_eq_self_iff.mpr (X.starProjection_apply_mem _)]
  have hle := (real_inner_le_norm (Y.starProjection (T x)) y).trans <|
    mul_le_mul_of_nonneg_right (hc x (X.starProjection_apply_mem _)) (norm_nonneg y)
  change ‖x‖ ≤ _
  exact le_of_mul_le_mul_left (a := ‖x‖) (by nlinarith [heq, hle]) (norm_pos_iff.mpr h)

/-- An eigenvector of the residual block has full residual exactly its core projection,
provided the full compression maps the residual space into the physical sum. -/
theorem residual_eq_core_projection (T : H →L[ℝ] H) (X Y : Submodule ℝ H)
    [X.HasOrthogonalProjection] [Y.HasOrthogonalProjection] (horth : Y ≤ Xᗮ)
    {y : H} {d : ℝ} (hphys : T y ∈ X ⊔ Y) (heig : Y.starProjection (T y) = d • y) :
    T y - d • y = X.starProjection (T y) := by
  obtain ⟨x, hx, z, hz, hsum⟩ := Submodule.mem_sup.mp hphys
  have hperp : X ≤ Yᗮ := Submodule.le_orthogonal_iff_le_orthogonal.mp horth
  rw [← heig, ← hsum, map_add, map_add, X.starProjection_eq_self_iff.mpr hx,
    X.starProjection_apply_eq_zero_iff.mpr (horth hz), Y.starProjection_apply_eq_zero_iff.mpr (hperp hx),
    Y.starProjection_eq_self_iff.mpr hz, zero_add, add_zero, add_sub_cancel_right]

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.InvisibleSpectrum
