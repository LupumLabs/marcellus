import Mhd.Hall.Layer.CellFilter
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Flux factorization of the dual energy bound

For a Gram operator `K = Q† ∘L Q`, the finite-energy states are exactly the
range of `Q†`. We extend the dual functional from the range of `Q` to its
closure in the flux space. This picks the unique flux of least norm even
if `Q` has a kernel or its range is neither closed nor dense.
-/

noncomputable section

namespace Mhd.HallLayer.FluxFactor

open CellFilter (HasEnergy)
open SpectralCut (energy)
open scoped InnerProduct InnerProductSpace ENNReal

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {K : H →L[ℂ] H} {Q : H →L[ℂ] Y} {x : H} {q p : Y} {e : ℝ}

/-- Any other flux for the same state differs from the representative in the
closure by a vector in the kernel of the adjoint. -/
theorem flux_norm_sq (hq : q ∈ Q.range.topologicalClosure) (hp : (Q†) p = (Q†) q) :
    ‖p‖ ^ 2 = ‖q‖ ^ 2 + ‖p - q‖ ^ 2 := by
  have h : p - q ∈ Q.range.topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure, Q.orthogonal_range, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, map_sub, hp, sub_self]
  simpa only [add_sub_cancel, pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    q (p - q) (Submodule.inner_right_of_mem_orthogonal hq h)

private theorem flux_norm_le (hq : q ∈ Q.range.topologicalClosure) (hp : (Q†) p = (Q†) q) :
    ‖q‖ ≤ ‖p‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [flux_norm_sq hq hp]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem flux_eq (hq : q ∈ Q.range.topologicalClosure) (hp : (Q†) p = (Q†) q)
    (hle : ‖p‖ ≤ ‖q‖) : p = q := by
  have le := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  rw [flux_norm_sq hq hp, add_le_iff_nonpos_right] at le
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm le (sq_nonneg _))))

/-- Density is exactly what makes every flux unique without restricting the flux space. -/
theorem adjoint_injective_iff_denseRange (Q : H →L[ℂ] Y) :
    Function.Injective (Q†) ↔ DenseRange Q := by
  change Function.Injective (Q†).toLinearMap ↔ Dense (Q.range : Set Y)
  rw [← LinearMap.ker_eq_bot, Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure, Q.orthogonal_range]

/-- The squared dual budget with value `∞` when no budget is admissible. -/
def dualEnergy (K : H →L[ℂ] H) (x : H) : ℝ≥0∞ :=
  ⨅ e : ℝ, ⨅ _ : 0 ≤ e ∧ HasEnergy K x e, ENNReal.ofReal (e ^ 2)

section Gram

variable (hK : K = Q† ∘L Q)
include hK

theorem positive : K.toLinearMap.IsPositive := by
  rw [hK]
  exact Q.isPositive_adjoint_comp_self.toLinearMap

theorem injective_iff : Function.Injective K ↔ Function.Injective Q := by
  rw [hK]
  exact Q.adjoint_comp_self_injective_iff

theorem energy_eq (f : H) : energy K.toLinearMap f = ‖Q f‖ ^ 2 := by
  rw [hK]
  exact (Q.apply_norm_sq_eq_inner_adjoint_right f).symm

/-- A finite-energy state lies in the operator domain precisely when its
minimal flux is an actual value of `Q`. -/
theorem adjoint_mem_range_iff (hq : q ∈ Q.range.topologicalClosure) :
    (Q†) q ∈ K.range ↔ q ∈ Q.range := by
  rw [hK]
  constructor
  · rintro ⟨f, hf⟩
    change (Q†) (Q f) = (Q†) q at hf
    have h := Q.range.le_topologicalClosure (LinearMap.mem_range_self Q.toLinearMap f)
    exact ⟨f, flux_eq hq hf (flux_norm_le h hf.symm)⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩

private theorem dual_bound : HasEnergy K x e ↔ ∀ f : H, ‖⟪x, f⟫_ℂ‖ ≤ e * ‖Q f‖ := by
  simp only [HasEnergy, energy_eq hK, Real.sqrt_sq (norm_nonneg _)]

/-- Every flux provides an admissible budget. -/
theorem hasEnergy_adjoint (q : Y) (he : ‖q‖ ≤ e) : HasEnergy K ((Q†) q) e := by
  apply (dual_bound hK).mpr
  intro f
  rw [Q.adjoint_inner_left]
  exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

/-- Extend the functional on the range with its original bound and apply Riesz
representation in the closure. The estimate already forces it to vanish on `ker Q`. -/
theorem hasEnergy_iff_closure (he : 0 ≤ e) :
    HasEnergy K x e ↔ ∃ q ∈ Q.range.topologicalClosure, x = (Q†) q ∧ ‖q‖ ≤ e := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let R := Q.range.topologicalClosure
    let A : H →ₗ[ℂ] R := Q.toLinearMap.codRestrict R fun f ↦
      Q.range.le_topologicalClosure (LinearMap.mem_range_self Q.toLinearMap f)
    have dense : DenseRange A := by
      change DenseRange (Set.inclusion (subset_closure (s := Set.range Q)) ∘
        Set.rangeFactorization Q)
      exact ((denseRange_inclusion_iff subset_closure).2 Set.Subset.rfl).comp
        Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
    let L := (innerSL ℂ x).toLinearMap
    have bound : ∀ f, ‖L f‖ ≤ e * ‖A f‖ := (dual_bound hK).mp hx
    let q := (InnerProductSpace.toDual ℂ R).symm (L.extendOfNorm A)
    refine ⟨q, q.property, ext_inner_right ℂ fun f ↦ ?_, ?_⟩
    · rw [Q.adjoint_inner_left]
      change L f = ⟪q, A f⟫_ℂ
      rw [InnerProductSpace.toDual_symm_apply, LinearMap.extendOfNorm_eq dense ⟨e, bound⟩]
    · change ‖q‖ ≤ e
      rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.opNorm_extendOfNorm_le dense he bound
  · rintro ⟨q, _, rfl, hq⟩
    exact hasEnergy_adjoint hK q hq

/-- The dual energy ball is exactly the adjoint image of the closed flux ball. -/
theorem hasEnergy_iff (he : 0 ≤ e) :
    HasEnergy K x e ↔ ∃ q : Y, x = (Q†) q ∧ ‖q‖ ≤ e := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨q, _, hq⟩ := (hasEnergy_iff_closure hK he).mp hx
    exact ⟨q, hq⟩
  · rintro ⟨q, rfl, hq⟩
    exact hasEnergy_adjoint hK q hq

/-- The choice in the closure attains the least norm among all fluxes,
and equality in this bound forces the flux itself to coincide. -/
theorem existsUnique_minimal_flux (he : 0 ≤ e) (hx : HasEnergy K x e) :
    ∃! q : Y, x = (Q†) q ∧ ∀ p : Y, x = (Q†) p → ‖q‖ ≤ ‖p‖ := by
  obtain ⟨q, hq, rfl, _⟩ := (hasEnergy_iff_closure hK he).mp hx
  refine ⟨q, ⟨rfl, fun _ hp ↦ flux_norm_le hq hp.symm⟩, ?_⟩
  rintro p ⟨hp, hmin⟩
  exact flux_eq hq hp.symm (hmin q rfl)

/-- For the flux in the closure the dual bound is sharp. -/
theorem hasEnergy_adjoint_iff (hq : q ∈ Q.range.topologicalClosure) (he : 0 ≤ e) :
    HasEnergy K ((Q†) q) e ↔ ‖q‖ ≤ e := by
  refine ⟨fun hx ↦ ?_, hasEnergy_adjoint hK q⟩
  obtain ⟨p, hp, hpe⟩ := (hasEnergy_iff hK he).mp hx
  exact (flux_norm_le hq hp.symm).trans hpe

/-- The minimum over squared budgets is attained at the squared flux norm. -/
theorem least_energy (hq : q ∈ Q.range.topologicalClosure) :
    IsLeast {s : ℝ | ∃ e : ℝ, 0 ≤ e ∧ HasEnergy K ((Q†) q) e ∧ s = e ^ 2} (‖q‖ ^ 2) := by
  refine ⟨⟨‖q‖, norm_nonneg _, hasEnergy_adjoint hK q le_rfl, rfl⟩, ?_⟩
  rintro _ ⟨e, he, hx, rfl⟩
  exact (sq_le_sq₀ (norm_nonneg _) he).mpr ((hasEnergy_adjoint_iff hK hq he).mp hx)

/-- In particular, when `Q` has dense range every flux realizes the exact budget. -/
theorem dualEnergy_adjoint (hq : q ∈ Q.range.topologicalClosure) :
    dualEnergy K ((Q†) q) = ENNReal.ofReal (‖q‖ ^ 2) := by
  apply le_antisymm
  · exact iInf₂_le ‖q‖ ⟨norm_nonneg _, hasEnergy_adjoint hK q le_rfl⟩
  · refine le_iInf₂ fun e he ↦ ENNReal.ofReal_le_ofReal ?_
    exact (least_energy hK hq).2 ⟨e, he.1, he.2, rfl⟩

/-- Even if the adjoint has dense range, only actual membership gives finite energy. -/
theorem dualEnergy_eq_top_iff : dualEnergy K x = ∞ ↔ x ∉ (Q†).range := by
  constructor
  · rintro hx ⟨q, rfl⟩
    have h : dualEnergy K ((Q†) q) ≤ ENNReal.ofReal (‖q‖ ^ 2) :=
      iInf₂_le ‖q‖ ⟨norm_nonneg _, hasEnergy_adjoint hK q le_rfl⟩
    exact ENNReal.ofReal_ne_top (top_unique (hx ▸ h))
  · intro hx
    refine eq_top_iff.mpr (le_iInf₂ fun e he ↦ ?_)
    obtain ⟨q, hq, _⟩ := (hasEnergy_iff hK he.1).mp he.2
    exact (hx ⟨q, hq.symm⟩).elim

end Gram

end Mhd.HallLayer.FluxFactor
