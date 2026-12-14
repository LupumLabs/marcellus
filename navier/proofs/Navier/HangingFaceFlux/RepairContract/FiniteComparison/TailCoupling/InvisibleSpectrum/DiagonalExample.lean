import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EscapingModes
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.InvisibleSpectrum.Profiles

/-! An exact escaping eigenbranch below a completely recovered simple model ground state. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.InvisibleSpectrum.DiagonalExample

noncomputable section

open Filter Topology Submodule

abbrev H := EscapingModes.SequenceSpace
def basis : HilbertBasis ℕ ℝ H := .ofRepr (LinearIsometryEquiv.refl ℝ _)
abbrev axis (n : ℕ) : Submodule ℝ H := ℝ ∙ basis n

/-- Model eigenvalue one fifth on the first coordinate, and one on its complement. -/
def model : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - (4 / 5 : ℝ) • (axis 0).starProjection

/-- A moving diagonal entry one tenth, on a fresh coordinate at each index. -/
def sectionOp (n : ℕ) : H →L[ℝ] H := model - (9 / 10 : ℝ) • (axis (n + 1)).starProjection

private theorem axis_perp (n : ℕ) : axis (n + 1) ≤ (axis 0)ᗮ := by
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (basis.orthonormal.inner_eq_zero (Nat.succ_ne_zero n).symm)

private theorem subtract_multiple (c : ℝ) (x : H) : x - c • x = (1 - c) • x := by
  rw [sub_smul, one_smul]

private theorem model_core {x : H} (hx : x ∈ axis 0) : model x = (1 / 5 : ℝ) • x := by
  change x - (4 / 5 : ℝ) • (axis 0).starProjection x = _
  rw [(axis 0).starProjection_eq_self_iff.mpr hx, subtract_multiple]
  norm_num

/-- The retained line contains every eigenvector below the report's cutoff, with equality. -/
theorem lowModes_eq : lowModes model (23 / 100) = axis 0 := by
  apply le_antisymm
  · refine iSup_le fun b x hx => ?_
    have he : x - (4 / 5 : ℝ) • (axis 0).starProjection x = b.val • x :=
      Module.End.mem_eigenspace_iff.mp hx
    apply ((axis 0).smul_mem_iff (show (1 : ℝ) - b.val ≠ 0 by linarith [b.property])).mp
    rw [sub_smul, one_smul, ← he, sub_sub_cancel]
    exact (axis 0).smul_mem _ ((axis 0).starProjection_apply_mem _)
  · refine le_trans ?_ (le_iSup (fun b : {b : ℝ // b < 23 / 100} =>
      Module.End.eigenspace model.toLinearMap b.val) ⟨1 / 5, by norm_num⟩)
    exact fun x hx => Module.End.mem_eigenspace_iff.mpr (model_core hx)

private theorem entries (n : ℕ) :
    (∀ x ∈ axis 0, sectionOp n x = (1 / 5 : ℝ) • x) ∧
    ∀ x ∈ axis (n + 1), sectionOp n x = (1 / 10 : ℝ) • x := by
  constructor
  · intro x hx
    have hp := Submodule.le_orthogonal_iff_le_orthogonal.mp (axis_perp n) hx
    change model x - (9 / 10 : ℝ) • (axis (n + 1)).starProjection x = _
    rw [model_core hx, (axis _).starProjection_apply_eq_zero_iff.mpr hp, smul_zero, sub_zero]
  · intro x hx
    change (x - (4 / 5 : ℝ) • (axis 0).starProjection x) - (9 / 10 : ℝ) • (axis (n+1)).starProjection x = _
    rw [(axis 0).starProjection_apply_eq_zero_iff.mpr (axis_perp n hx), smul_zero, sub_zero,
      (axis _).starProjection_eq_self_iff.mpr hx, subtract_multiple]
    norm_num

private theorem weak_coordinate : WeakProfile atTop (fun n => basis (n + 1)) 0 := by
  intro x
  have h := (basis.orthonormal.inner_products_summable x).tendsto_atTop_zero
  have hs := (Real.continuous_sqrt.tendsto 0).comp h
  rw [inner_zero_right]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  rw [Real.sqrt_zero] at hs
  have hnorm := hs.congr (fun n => Real.sqrt_sq (norm_nonneg (inner ℝ (basis n) x)))
  exact (hnorm.comp (tendsto_add_atTop_nat 1)).congr fun n => by
    simp only [Function.comp_apply, real_inner_comm x]

private theorem strong_section (x : H) :
    Tendsto (fun n => sectionOp n x) atTop (𝓝 (model x)) := by
  have hp : Tendsto (fun n => (axis (n + 1)).starProjection x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hw := (weak_coordinate x).norm
    simpa only [axis, Submodule.starProjection_singleton, basis.orthonormal.norm_eq_one, one_pow,
      RCLike.ofReal_real_eq_id, id_eq, div_one, norm_smul, mul_one, real_inner_comm x,
      inner_zero_right, norm_zero] using hw
  simpa only [sectionOp, sub_apply, smul_apply,
    smul_zero, sub_zero] using (hp.const_smul (9 / 10 : ℝ)).const_sub (model x)

/-- Recovered core, exactly zero physical coupling, strong convergence and a strictly lower
normalized full eigenbranch weakly invisible in the identity channel. -/
theorem escaping_below_complete_core :
    lowModes model (23 / 100) = axis 0 ∧
    (∀ x, (1 / 5 : ℝ) * ‖x‖ ^ 2 ≤ inner ℝ (model x) x) ∧
    (∀ n, (sectionOp n).toLinearMap.IsSymmetric) ∧
    (∀ x, Tendsto (fun n => sectionOp n x) atTop (𝓝 (model x))) ∧
    (∀ n x, x ∈ axis 0 → sectionOp n x = (1 / 5 : ℝ) • x ∧
      (axis 0)ᗮ.starProjection (sectionOp n x) = 0) ∧
    (∀ n, basis (n + 1) ∈ (axis 0)ᗮ ∧ ‖basis (n + 1)‖ = 1 ∧
      sectionOp n (basis (n + 1)) = (1 / 10 : ℝ) • basis (n + 1)) ∧
    WeakProfile atTop (fun n => basis (n + 1)) 0 := by
  refine ⟨lowModes_eq, fun x => ?_, fun n => ?_, strong_section, fun n x hx => ?_, fun n => ?_, weak_coordinate⟩
  · change _ ≤ inner ℝ (x - (4 / 5 : ℝ) • (axis 0).starProjection x) x
    rw [inner_sub_left, real_inner_smul_left, ← inner_projection_projection (axis 0) x x,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith [norm_sq_projection_le (axis 0) x]
  · exact (LinearMap.IsSymmetric.id.sub (.smul (c := (4 / 5 : ℝ)) rfl (axis 0).starProjection_isSymmetric)).sub
      (.smul (c := (9 / 10 : ℝ)) rfl (axis (n+1)).starProjection_isSymmetric)
  · refine ⟨(entries n).1 x hx, ?_⟩
    rw [(entries n).1 x hx, map_smul, Submodule.starProjection_orthogonal_val,
      (axis 0).starProjection_eq_self_iff.mpr hx, sub_self, smul_zero]
  · have hx : basis (n + 1) ∈ axis (n + 1) := Submodule.mem_span_singleton_self _
    exact ⟨axis_perp n hx, basis.orthonormal.norm_eq_one _, (entries n).2 _ hx⟩

/-- In a two-dimensional ground eigenspace, retaining only the first basis vector leaves a
detectable exact residual eigenvector even when the coupling vanishes identically. -/
theorem missing_multiplicity_is_detectable :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let A := (1 / 5 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let X := ℝ ∙ e 0
    lowModes A (23 / 100) = ⊤ ∧ (∀ x ∈ X, Xᗮ.starProjection (A x) = 0) ∧
    e 1 ∈ Xᗮ ∧ ‖e 1‖ = 1 ∧ A (e 1) = (1 / 5 : ℝ) • e 1 ∧
    ¬ WeakProfile atTop (fun _ : ℕ => e 1) 0 := by
  intro e A X
  refine ⟨top_unique ?_, fun x hx => ?_, ?_, e.orthonormal.norm_eq_one _, rfl, fun hw => ?_⟩
  · refine le_trans ?_ (le_iSup (fun b : {b : ℝ // b < 23 / 100} =>
      Module.End.eigenspace A.toLinearMap b.val) ⟨1 / 5, by norm_num⟩)
    exact fun x _ => Module.End.mem_eigenspace_iff.mpr rfl
  · change Xᗮ.starProjection ((1 / 5 : ℝ) • x) = 0
    rw [map_smul, Submodule.starProjection_orthogonal_val, X.starProjection_eq_self_iff.mpr hx,
      sub_self, smul_zero]
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (e.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1))
  · have h := tendsto_nhds_unique (hw (e 1)) tendsto_const_nhds
    rw [inner_zero_right, real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one] at h
    norm_num at h

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.InvisibleSpectrum.DiagonalExample
