import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening

/-! Broken-parent recovery from retained exact data.

The admitted parent space includes the internal normal matches. In the flux
application the linear data map records the complete divergence and signed
outer normals on every boundary half. A zero-data field then has zero
divergence and zero complete normal. Green's formula supplies its orthogonality
to the parent gradients. The ring interpretation uses isometric zero extension
of these modes, which is conforming because of the zero normal, and copies the
retained neighbors. The same extension gives legal variations in a global
affine problem when its other constraints leave these modes free.
-/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.BrokenRecovery

noncomputable section

variable {P D : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [AddCommGroup D] [Module ℝ D] {V : Submodule ℝ P} (data : V →ₗ[ℝ] D)

/-- The kernel of the retained data map, viewed in the physical ambient space. -/
def zeroData : Submodule ℝ P :=
  (LinearMap.ker data).map V.subtype

instance [FiniteDimensional ℝ V] : FiniteDimensional ℝ (zeroData data) := by
  unfold zeroData
  infer_instance

theorem zeroData_le : zeroData data ≤ V := by
  rintro _ ⟨w, _, rfl⟩
  exact w.property

theorem coe_mem_zeroData_iff {w : V} : (w : P) ∈ zeroData data ↔ data w = 0 := by
  constructor
  · rintro ⟨t, ht, htw⟩
    have heq : t = w := Subtype.ext htw
    exact heq ▸ LinearMap.mem_ker.mp ht
  · intro hw
    exact ⟨w, LinearMap.mem_ker.mpr hw, rfl⟩

theorem sub_mem_zeroData_iff {w t : V} :
    (t : P) - (w : P) ∈ zeroData data ↔ data t = data w := by
  change ((t - w : V) : P) ∈ zeroData data ↔ _
  rw [coe_mem_zeroData_iff, map_sub, sub_eq_zero]

/-- The admitted fields orthogonal to the eliminated modes in the physical inner product. -/
def retainedSpace : Submodule ℝ P :=
  V ⊓ (zeroData data)ᗮ

def retainedInclusion : retainedSpace data →ₗ[ℝ] V :=
  Submodule.inclusion inf_le_left

variable [(zeroData data).HasOrthogonalProjection]

/-- Recover the representative by removing the projection onto the data kernel. -/
def reconstruct : V →ₗ[ℝ] retainedSpace data :=
  (V.subtype - (zeroData data).starProjection.toLinearMap.comp V.subtype).codRestrict _
    fun w => ⟨V.sub_mem w.property (zeroData_le data ((zeroData data).starProjection_apply_mem _)),
      (zeroData data).sub_starProjection_mem_orthogonal _⟩

theorem coe_reconstruct (w : V) :
    (reconstruct data w : P) = (w : P) - (zeroData data).starProjection (w : P) := rfl

theorem sub_reconstruct (w : V) :
    (w : P) - (reconstruct data w : P) = (zeroData data).starProjection (w : P) := by
  rw [coe_reconstruct, sub_sub_cancel]

@[simp] theorem reconstruct_data (w : V) :
    data (retainedInclusion data (reconstruct data w)) = data w := by
  apply (sub_mem_zeroData_iff data).mp
  change (reconstruct data w : P) - (w : P) ∈ zeroData data
  rw [← neg_sub, sub_reconstruct]
  exact (zeroData data).neg_mem ((zeroData data).starProjection_apply_mem _)

@[simp] theorem reconstruct_retained (w : retainedSpace data) :
    reconstruct data (retainedInclusion data w) = w := by
  apply Subtype.ext
  rw [coe_reconstruct]
  exact sub_eq_self.mpr ((zeroData data).starProjection_apply_eq_zero_iff.mpr w.property.2)

theorem reconstruct_retraction :
    (reconstruct data).comp (retainedInclusion data) = LinearMap.id :=
  LinearMap.ext (reconstruct_retained data)

theorem reconstruct_eq_of_data_eq {w t : V} (h : data w = data t) :
    reconstruct data w = reconstruct data t := by
  rw [← sub_eq_zero, ← map_sub]
  apply Subtype.ext
  change (reconstruct data (w - t) : P) = 0
  rw [coe_reconstruct, Submodule.coe_sub, (zeroData data).starProjection_eq_self_iff.mpr
    ((sub_mem_zeroData_iff data).mpr h), sub_self]

/-- Admitted data parametrize the retained space, including when the data have redundant rows. -/
def reconstructionEquiv : LinearMap.range data ≃ₗ[ℝ] retainedSpace data :=
  (LinearEquiv.ofBijective (data.rangeRestrict.comp (retainedInclusion data)) (by
    constructor
    · intro w t h
      have heq : data (retainedInclusion data w) = data (retainedInclusion data t) :=
        congrArg Subtype.val h
      simpa only [reconstruct_retained] using reconstruct_eq_of_data_eq data heq
    · rintro ⟨_, w, rfl⟩
      exact ⟨reconstruct data w, Subtype.ext (reconstruct_data data w)⟩)).symm

@[simp] theorem reconstructionEquiv_rangeRestrict (w : V) :
    reconstructionEquiv data (data.rangeRestrict w) = reconstruct data w := by
  apply (reconstructionEquiv data).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact Subtype.ext (reconstruct_data data w).symm

theorem finrank_retainedSpace :
    Module.finrank ℝ (retainedSpace data) = Module.finrank ℝ (LinearMap.range data) :=
  (reconstructionEquiv data).symm.finrank_eq

/-- A linear readout survives data-only recovery exactly when it annihilates the
eliminated directions. -/
theorem reconstruct_preserves_readout_iff {R : Type*} [AddCommGroup R] [Module ℝ R]
    (readout : P →ₗ[ℝ] R) :
    (∀ w : V, readout (reconstruct data w : P) = readout (w : P)) ↔
      zeroData data ≤ LinearMap.ker readout := by
  constructor
  · intro preserved x hx
    obtain ⟨w, hw, rfl⟩ := hx
    have hz : (w : P) ∈ zeroData data := ⟨w, hw, rfl⟩
    have h := preserved w
    rw [coe_reconstruct, (zeroData data).starProjection_eq_self_iff.mpr hz,
      sub_self, map_zero] at h
    exact LinearMap.mem_ker.mpr h.symm
  · intro annihilates w
    have proj := LinearMap.mem_ker.mp
      (annihilates ((zeroData data).starProjection_apply_mem (w : P)))
    rw [coe_reconstruct, map_sub, proj, sub_zero]

/-- Green orthogonality gives a factor-one bound against distance to the full gradient space. -/
theorem reconstruct_le_infDist {G : Submodule ℝ P} (horth : zeroData data ≤ Gᗮ) (w : V) :
    ‖(w : P) - (reconstruct data w : P)‖ ≤ Metric.infDist (w : P) (G : Set P) := by
  rw [sub_reconstruct]
  apply (Metric.le_infDist ⟨0, G.zero_mem⟩).mpr
  intro g hg
  have hp : (zeroData data).starProjection g = 0 :=
    (zeroData data).starProjection_apply_eq_zero_iff.mpr
      (Submodule.orthogonal_le horth (G.le_orthogonal_orthogonal hg))
  calc
    ‖(zeroData data).starProjection (w : P)‖ =
        ‖(zeroData data).starProjection ((w : P) - g)‖ := by rw [map_sub, hp, sub_zero]
    _ ≤ dist (w : P) g := by
      rw [dist_eq_norm]
      exact (zeroData data).norm_starProjection_apply_le _

theorem reconstruct_eq_of_infDist_eq_zero {G : Submodule ℝ P} (horth : zeroData data ≤ Gᗮ)
    {w : V} (hzero : Metric.infDist (w : P) (G : Set P) = 0) :
    (reconstruct data w : P) = (w : P) := by
  have h := reconstruct_le_infDist data horth w
  rw [hzero] at h
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))).symm

/-- Every nonzero zero-data field attains equality at positive detector value. -/
theorem reconstruct_sharp {G : Submodule ℝ P} (horth : zeroData data ≤ Gᗮ)
    {w : V} (hzero : data w = 0) (hne : w ≠ 0) :
    (reconstruct data w : P) = 0 ∧
      Metric.infDist (w : P) (G : Set P) = ‖(w : P)‖ ∧ 0 < ‖(w : P)‖ := by
  have hw := (coe_mem_zeroData_iff data).mpr hzero
  refine ⟨?_, ?_, norm_pos_iff.mpr (fun h => hne (Subtype.ext h))⟩
  · rw [coe_reconstruct, (zeroData data).starProjection_eq_self_iff.mpr hw, sub_self]
  · simpa only [sub_zero] using gradientDistance_eq_norm_sub G.zero_mem
      (show (w : P) - 0 ∈ Gᗮ by rw [sub_zero]; exact horth hw)

/-- The best representative for an ambient target adds its eliminated component. -/
def targetRecovery (w : V) (q : P) : V :=
  ⟨(reconstruct data w : P) + (zeroData data).starProjection q,
    V.add_mem (reconstruct data w).property.1
      (zeroData_le data ((zeroData data).starProjection_apply_mem _))⟩

theorem coe_targetRecovery (w : V) (q : P) :
    (targetRecovery data w q : P) = (reconstruct data w : P) +
      (zeroData data).starProjection q := rfl

theorem targetRecovery_eq_affineMinimizer (w : V) (q : P) :
    (targetRecovery data w q : P) = affineMinimizer (zeroData data) (w : P) q := by
  rw [coe_targetRecovery, coe_reconstruct, affineMinimizer, map_sub]
  abel

@[simp] theorem targetRecovery_data (w : V) (q : P) :
    data (targetRecovery data w q) = data w := by
  apply (sub_mem_zeroData_iff data).mp
  rw [targetRecovery_eq_affineMinimizer]
  exact affineMinimizer_feasible _ _ _

/-- The squared excess of any feasible recovery is its squared error in the eliminated component. -/
theorem targetRecovery_error_sq {w t : V} (q : P) (ht : data t = data w) :
    ‖q - (t : P)‖ ^ 2 = ‖q - (targetRecovery data w q : P)‖ ^ 2 +
      ‖(zeroData data).starProjection (q - (t : P))‖ ^ 2 := by
  have hproj : (zeroData data).starProjection (q - (t : P)) =
      (targetRecovery data w q : P) - (t : P) := by
    rw [map_sub, coe_targetRecovery, ← reconstruct_eq_of_data_eq data ht, coe_reconstruct]
    abel
  rw [hproj, targetRecovery_eq_affineMinimizer]
  exact feasible_error_sq _ ((sub_mem_zeroData_iff data).mpr ht)

theorem targetRecovery_optimal {w t : V} (q : P) (ht : data t = data w) :
    ‖q - (targetRecovery data w q : P)‖ ≤ ‖q - (t : P)‖ ∧
      (‖q - (t : P)‖ ≤ ‖q - (targetRecovery data w q : P)‖ ↔ t = targetRecovery data w q) := by
  have hgap := feasible_error_sq (q := q) (zeroData data) ((sub_mem_zeroData_iff data).mpr ht)
  rw [minimumError, ← targetRecovery_eq_affineMinimizer data w q] at hgap
  refine ⟨?_, ⟨?_, fun h => by rw [h]⟩⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hgap]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro h
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    rw [hgap] at hsq
    have hz : ‖(targetRecovery data w q : P) - (t : P)‖ = 0 := by
      nlinarith only [hsq, sq_nonneg ‖(targetRecovery data w q : P) - (t : P)‖]
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

/-- Data-only reconstruction is the unique minimizing field for the physical norm. -/
theorem reconstruct_minimumEnergy {w t : V} (ht : data t = data w) :
    ‖(reconstruct data w : P)‖ ≤ ‖(t : P)‖ ∧
      (‖(t : P)‖ ≤ ‖(reconstruct data w : P)‖ ↔ (t : P) = (reconstruct data w : P)) := by
  simpa only [coe_targetRecovery, map_zero, add_zero, zero_sub, norm_neg, Subtype.ext_iff]
    using targetRecovery_optimal data (0 : P) ht

/-- The data-only reconstruction is optimal for a target exactly when its eliminated component vanishes. -/
theorem targetRecovery_eq_reconstruct_iff (w : V) (q : P) :
    (targetRecovery data w q : P) = (reconstruct data w : P) ↔
      (zeroData data).starProjection q = 0 := by
  rw [coe_targetRecovery, add_eq_left]

/-- The cost of using a data-only recovery for a general target is explicit. -/
theorem reconstruct_target_error_sq (w : V) (q : P) :
    ‖q - (reconstruct data w : P)‖ ^ 2 = ‖q - (targetRecovery data w q : P)‖ ^ 2 +
      ‖(zeroData data).starProjection q‖ ^ 2 := by
  have hp : (zeroData data).starProjection (reconstruct data w : P) = 0 :=
    (zeroData data).starProjection_apply_eq_zero_iff.mpr (reconstruct data w).property.2
  simpa only [retainedInclusion, Submodule.coe_inclusion, map_sub, hp, sub_zero] using
    targetRecovery_error_sq data q (reconstruct_data data w)

/-- A nonzero zero-data direction is exactly recoverable as a target, with
positive mismatch from the minimum-energy representative of the same data. -/
theorem zeroData_recovery_counterexample (w : V) (data_zero : data w = 0) (nonzero : w ≠ 0) :
    targetRecovery data 0 (w : P) = w ∧ 0 < ‖(w : P) - (reconstruct data 0 : P)‖ := by
  have proj := (zeroData data).starProjection_eq_self_iff.mpr
    ((coe_mem_zeroData_iff data).mpr data_zero)
  have norm_pos : 0 < ‖(w : P)‖ := norm_pos_iff.mpr (fun h => nonzero (Subtype.ext h))
  exact ⟨Subtype.ext (by simpa only [coe_targetRecovery, map_zero, Submodule.coe_zero,
    zero_add] using proj), by simpa only [map_zero, Submodule.coe_zero, sub_zero] using norm_pos⟩

/-- Orthogonality of the target gives the condensation identity (58). -/
theorem reconstruct_error_sq_of_target_orthogonal (w : V) {q : P}
    (hq : q ∈ (zeroData data)ᗮ) :
    ‖q - (w : P)‖ ^ 2 = ‖q - (reconstruct data w : P)‖ ^ 2 +
      ‖(w : P) - (reconstruct data w : P)‖ ^ 2 := by
  have hp := (zeroData data).starProjection_apply_eq_zero_iff.mpr hq
  rw [targetRecovery_error_sq data q (w := w) (t := w) rfl,
    (targetRecovery_eq_reconstruct_iff data w q).mpr hp, sub_reconstruct, map_sub,
    hp, zero_sub, norm_neg]

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.BrokenRecovery
