import Mhd.Hall.Layer.WeakEnergy
import Mhd.Hall.Layer.CellResidual
import Mhd.Hall.Layer.Propagator

/-!
# Exact inverse compression can miss a unit-energy mode

Observe the first coordinate of a two-dimensional identity generator. The second
coordinate stays invisible even though the observed inverse is exact.
-/

noncomputable section

namespace Mhd.HallLayer.CellObstruction

open CellLift Propagation SpectralCut
open scoped InnerProductSpace

abbrev Space := EuclideanSpace ℂ (Fin 2)

def J : ℂ →ₗᵢ[ℂ] Space where
  toFun z := EuclideanSpace.single 0 z
  map_add' _ _ := PiLp.single_add _ _
  map_smul' a z := by
    ext i
    simp [PiLp.single_apply]
  norm_map' _ := PiLp.norm_single ..

abbrev P : Space →ₗ[ℂ] ℂ := EuclideanSpace.projₗ 0

def hidden : Space := EuclideanSpace.single 1 1

theorem adjoint (z : ℂ) (f : Space) : ⟪J z, f⟫_ℂ = ⟪z, P f⟫_ℂ := by
  change ⟪EuclideanSpace.single 0 z, f⟫_ℂ = ⟪z, f 0⟫_ℂ
  rw [EuclideanSpace.inner_single_left, RCLike.inner_apply, mul_comm]

theorem average_const (z : ℂ) : P (J z) = z := by
  change (EuclideanSpace.single 0 z : Space) 0 = z
  simp

theorem unseen : P hidden = 0 := by
  change (EuclideanSpace.single 1 1 : Space) 0 = 0
  simp

theorem unit_norm : ‖hidden‖ = 1 := by simp [hidden]

private theorem energy_eq (f : Space) : energy LinearMap.id f = ‖f‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) f

theorem unit_energy : energy LinearMap.id hidden = 1 := by rw [energy_eq, unit_norm, one_pow]

/-- The best approximation constant stays at one. -/
theorem compression_iff (δ : ℝ) :
    Compression J P LinearMap.id LinearMap.id δ ↔ 1 ≤ δ := by
  constructor
  · intro h
    simpa only [LinearMap.id_apply, unseen, map_zero, sub_zero, unit_norm, unit_energy,
      Real.sqrt_one, mul_one] using h.poincare hidden
  intro hd
  refine ⟨adjoint, LinearMap.isPositive_id, LinearMap.isPositive_id, average_const,
    zero_le_one.trans hd, fun f ↦ ?_⟩
  rw [LinearMap.id_apply, energy_eq, Real.sqrt_sq (norm_nonneg _)]
  refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg f) hd)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm, adjoint, inner_self_eq_norm_sq, J.norm_map]
  linarith [sq_nonneg ‖P f‖]

/-- The compressed physical inverse equals the spectral inverse of the observed generator. -/
theorem zero_gap :
    P.comp ((LinearMap.id : Space →ₗ[ℂ] Space).comp J.toLinearMap) =
      inverse (LinearMap.isPositive_id : (LinearMap.id : ℂ →ₗ[ℂ] ℂ).IsPositive) :=
  ((compression_iff 1).mpr le_rfl).inverse_eq.symm

/-- The exact scalar trajectory starts from the correct observation at every guide strength. -/
theorem invisible_flow (g : ℝ) :
    ∃ (u : ℝ → Space) (v : ℝ → ℂ), Flow LinearMap.id g u ∧ Flow LinearMap.id g v ∧
      u 0 = hidden ∧ v 0 = P hidden ∧
      ∀ t, P (u t) = 0 ∧ v t = 0 ∧ ‖u t - J (v t)‖ = 1 := by
  obtain ⟨u, hu, h0⟩ := exists_flow LinearMap.IsSymmetric.id g hidden
  have hv : Flow LinearMap.id g (fun t ↦ P (u t)) := by
    intro t
    rw [LinearMap.id_apply, ← map_smul]
    exact (P.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hu t)
  refine ⟨u, _, hu, hv, h0, congrArg P h0, fun t ↦ ?_⟩
  have hz : P (u t) = 0 := norm_eq_zero.mp (by
    simpa only [h0, unseen, norm_zero] using hv.norm_eq LinearMap.IsSymmetric.id t)
  refine ⟨hz, hz, ?_⟩
  rw [hz, map_zero, sub_zero, hu.norm_eq LinearMap.IsSymmetric.id, h0, unit_norm]

/-- Matching midpoint steps preserve the full discrepancy for every step size. -/
theorem invisible_steps (d : ℝ) :
    ∃ (u : ℕ → Space) (v : ℕ → ℂ), Steps LinearMap.id d u ∧ Steps LinearMap.id d v ∧
      u 0 = hidden ∧ v 0 = P hidden ∧
      ∀ n, P (u n) = 0 ∧ v n = 0 ∧ ‖u n - J (v n)‖ = 1 := by
  obtain ⟨u, hu, h0⟩ := exists_steps LinearMap.IsSymmetric.id d hidden
  have hv : Steps LinearMap.id d (fun n ↦ P (u n)) := by
    intro n
    simpa only [LinearMap.id_apply, map_sub, map_smul, map_add] using congrArg P (hu n)
  refine ⟨u, _, hu, hv, h0, congrArg P h0, fun n ↦ ?_⟩
  have hz : P (u n) = 0 := norm_eq_zero.mp (by
    simpa only [h0, unseen, norm_zero] using hv.norm_eq LinearMap.IsSymmetric.id n)
  refine ⟨hz, hz, ?_⟩
  rw [hz, map_zero, sub_zero, hu.norm_eq LinearMap.IsSymmetric.id, h0, unit_norm]

/-- At zero guide the weak equation only freezes the inverse image. A
nontrivial kernel lets a continuous state leave zero at no initial cost. -/
theorem singular_inverse :
    ∃ (K : Space →L[ℂ] Space) (u : ℝ → Space),
      K.toLinearMap.IsPositive ∧ K (J 1) = J 1 ∧ Continuous u ∧
      WeakFlow K 0 u ∧ u 0 = 0 ∧ CellFilter.HasEnergy K (u 0) 0 ∧
      ∀ e, ¬CellFilter.HasEnergy K (u 1) e := by
  let K := (J.toLinearMap.comp P).toContinuousLinearMap
  let u := fun t : ℝ ↦ (t : ℂ) • hidden
  have pos : K.toLinearMap.IsPositive := by
    constructor
    · intro x y
      change inner ℂ (J (P x)) y = inner ℂ x (J (P y))
      rw [adjoint, ← inner_conj_symm x (J (P y)), adjoint, inner_conj_symm]
    · intro x
      change 0 ≤ (inner ℂ (J (P x)) x).re
      rw [adjoint]
      exact (show 0 ≤ RCLike.re (inner ℂ (P x) (P x)) by rw [inner_self_eq_norm_sq]; positivity)
  have hk : K hidden = 0 := by change J (P hidden) = 0; rw [unseen, map_zero]
  have h0 : u 0 = 0 := by simp [u]
  refine ⟨K, u, pos, congrArg J (average_const 1), by unfold u; fun_prop, ?_, h0, ?_, ?_⟩
  · intro t
    simpa only [u, map_smul, hk, smul_zero, Complex.ofReal_zero, mul_zero, zero_smul] using
      (hasDerivAt_const t (0 : Space))
  · intro f
    simp [h0]
  · intro e h
    have test := h hidden
    simp [u, energy, hk, inner_self_eq_norm_sq_to_K, unit_norm] at test
    exact one_pos.not_ge test

end Mhd.HallLayer.CellObstruction
