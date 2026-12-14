import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.FloorTransfer
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.ScalarResidual

/-! Directional residual Grams for trial responses of the exact gradient form. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell

variable {E C : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup C] [Module ℝ C]

/-- The shifted form's mixed load in the eliminated physical mass space. -/
noncomputable def shiftedProjectionLoad (U G : Submodule ℝ E)
    [U.HasOrthogonalProjection] [G.HasOrthogonalProjection] (θ : ℝ) : E →ₗ[ℝ] U :=
  (U.orthogonalProjectionOnto : E →ₗ[ℝ] U).comp (G.starProjection.toLinearMap - θ • LinearMap.id)

theorem shiftedProjectionLoad_pair (U G : Submodule ℝ E)
    [U.HasOrthogonalProjection] [G.HasOrthogonalProjection] (θ : ℝ) (v : E) (u : U) :
    inner ℝ (shiftedProjectionLoad U G θ v) u = shiftedProjectionCross G θ (u : E) v := by
  change inner ℝ (U.orthogonalProjectionOnto (G.starProjection v - θ • v)) u = _
  rw [U.inner_orthogonalProjectionOnto_eq_of_mem_right, inner_sub_left, real_inner_smul_left,
    shiftedProjectionCross, G.inner_starProjection_left_eq_right v (u : E),
    real_inner_comm (G.starProjection (u : E)) v, real_inner_comm (u : E) v]

/-- In mass-orthogonal coordinates changing the shift leaves the mixed load fixed. -/
theorem shiftedProjectionLoad_shift_eq (U G : Submodule ℝ E)
    [U.HasOrthogonalProjection] [G.HasOrthogonalProjection] (θ step : ℝ)
    {v : E} (orthogonal : v ∈ Uᗮ) :
    shiftedProjectionLoad U G (θ + step) v = shiftedProjectionLoad U G θ v := by
  apply ext_inner_right (𝕜 := ℝ)
  intro u
  have massCross : inner ℝ (u : E) v = 0 := (U.mem_orthogonal v).mp orthogonal u u.property
  simp only [shiftedProjectionLoad_pair, shiftedProjectionCross, massCross, mul_zero, sub_zero]

theorem shiftedProjectionForm_shift (G : Submodule ℝ E) [G.HasOrthogonalProjection]
    (θ step : ℝ) (v : E) :
    shiftedProjectionForm G (θ + step) v = shiftedProjectionForm G θ v - step * ‖v‖ ^ 2 := by
  unfold shiftedProjectionForm
  ring

/-- The computed and scalar-residual loads add up to the same physical mixed load. -/
theorem shiftedProjectionLoad_eq_feasible_add_residual (U G : Submodule ℝ E)
    [U.HasOrthogonalProjection] [G.HasOrthogonalProjection] (θ : ℝ) (v : E) (g : G) :
    shiftedProjectionLoad U G θ v = computedMixedProjection U θ v (g : E) +
      projectionRestriction U G (G.orthogonalProjectionOnto v - g) :=
  (computedMixedProjection_add_scalarResidual U G θ v g).symm

/-- Evaluating the mixed load after subtracting a trial response computes the
equation residual for the same operator, shift and mass. -/
theorem shiftedProjectionLoad_correctedComplement (U G : Submodule ℝ E)
    [U.HasOrthogonalProjection] [G.HasOrthogonalProjection] (θ : ℝ)
    (R : C →ₗ[ℝ] E) (Y : C →ₗ[ℝ] U) (q : C) :
    shiftedProjectionLoad U G θ (correctedComplement U R Y q) =
      shiftedProjectionLoad U G θ (R q) - shiftedProjectionBlock U G θ (Y q) := by
  change shiftedProjectionLoad U G θ (R q - (Y q : E)) = _
  rw [map_sub]
  congr 1
  change U.orthogonalProjectionOnto (G.starProjection (Y q : E) - θ • (Y q : E)) =
    U.orthogonalProjectionOnto (G.starProjection (Y q : E)) - θ • Y q
  rw [map_sub, map_smul, U.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- A coordinate mass solve recovers the physical residual norm without a matrix
inverse. The submitted raw row must be the actual mixed pairing on the registered basis. -/
theorem residualGram_eq_of_mass_solve (U G : Submodule ℝ E)
    [U.HasOrthogonalProjection] [G.HasOrthogonalProjection] (θ : ℝ) (v : E)
    (basis : C →ₗ[ℝ] U) (spans : Function.Surjective basis)
    (row : C →ₗ[ℝ] ℝ) (solution : C)
    (registered : ∀ c, row c = shiftedProjectionCross G θ (basis c : E) v)
    (solves : ∀ c, inner ℝ (basis solution) (basis c) = row c) :
    ‖shiftedProjectionLoad U G θ v‖ ^ 2 = row solution := by
  have identified : shiftedProjectionLoad U G θ v = basis solution := by
    apply ext_inner_right (𝕜 := ℝ)
    intro u
    obtain ⟨c, rfl⟩ := spans u
    rw [solves, registered, shiftedProjectionLoad_pair]
  rw [identified, ← solves solution, real_inner_self_eq_norm_sq]

/-- Bound every eliminated correction by one directional residual norm.
For linear trial responses the squared norm is the residual Gram form. -/
theorem shiftedProjectionForm_lower_of_residualGram (U G : Submodule ℝ E)
    [U.HasOrthogonalProjection] [G.HasOrthogonalProjection] {θ a : ℝ} (positive : 0 < a)
    (coercive : ∀ u : U, a * ‖(u : E)‖ ^ 2 ≤ shiftedProjectionForm G θ (u : E))
    (v : E) (u : U) :
    shiftedProjectionForm G θ v - ‖shiftedProjectionLoad U G θ v‖ ^ 2 / a ≤
      shiftedProjectionForm G θ ((u : E) + v) := by
  let residual := shiftedProjectionLoad U G θ v
  have cross : -(‖residual‖ * ‖(u : E)‖) ≤ inner ℝ residual u :=
    (neg_le_neg (abs_real_inner_le_norm residual u)).trans (neg_abs_le _)
  have completed : a * (‖(u : E)‖ - ‖residual‖ / a) ^ 2 =
      a * ‖(u : E)‖ ^ 2 - 2 * (‖residual‖ * ‖(u : E)‖) + ‖residual‖ ^ 2 / a := by
    field_simp [positive.ne']
    ring
  have square := mul_nonneg positive.le (sq_nonneg (‖(u : E)‖ - ‖residual‖ / a))
  rw [completed] at square
  rw [shiftedProjectionForm_add, ← shiftedProjectionLoad_pair U G θ]
  change shiftedProjectionForm G θ v - ‖residual‖ ^ 2 / a ≤
    shiftedProjectionForm G θ (u : E) + 2 * inner ℝ residual u + shiftedProjectionForm G θ v
  linarith only [coercive u, cross, square]

/-- The preferred-shift scalar budget bounds every correction in the same
physical form. Its exact mixed solve uses the registered load. -/
theorem preferredShift_scalarResidualLower_le_form (U G : Submodule ℝ E)
    [U.HasOrthogonalProjection] [G.HasOrthogonalProjection]
    (localFloor : ∀ u : U, (11 / 40 : ℝ) * ‖u‖ ^ 2 ≤ ‖G.starProjection (u : E)‖ ^ 2)
    (v : E) (g : G) (response u : U)
    (solves : shiftedProjectionBlock U G (27 / 100) response =
      shiftedProjectionLoad U G (27 / 100) v)
    {c η : ℝ} (hc : ‖computedMixedProjection U (27 / 100) v (g : E)‖ ≤ c)
    (hη : ‖G.orthogonalProjectionOnto v - g‖ ≤ η) :
    dualLower v (g : E) - (27 / 100 : ℝ) * ‖v‖ ^ 2 -
      (200 * c ^ 2 + 210 * c * η + 54 * η ^ 2) ≤
        shiftedProjectionForm G (27 / 100) ((u : E) + v) := by
  have splitSolve := solves.trans (shiftedProjectionLoad_eq_feasible_add_residual U G _ v g)
  refine (preferredShift_scalarResidualSchurLower_le_iInf U G localFloor v g response
    splitSolve hc hη).trans (ciInf_le ?_ u)
  have coercive (w : U) :
      (1 / 200 : ℝ) * ‖(w : E)‖ ^ 2 ≤ shiftedProjectionForm G (27 / 100) (w : E) := by
    unfold shiftedProjectionForm
    change (1 / 200 : ℝ) * ‖w‖ ^ 2 ≤ ‖G.starProjection (w : E)‖ ^ 2 - (27 / 100) * ‖w‖ ^ 2
    linarith only [localFloor w]
  refine ⟨shiftedProjectionForm G (27 / 100) v -
    ‖shiftedProjectionLoad U G (27 / 100) v‖ ^ 2 / (1 / 200 : ℝ), ?_⟩
  rintro _ ⟨w, rfl⟩
  exact shiftedProjectionForm_lower_of_residualGram U G (by norm_num) coercive v w

/-- A trial response needs no exact eliminated solve. Its retained energy and
residual Gram bound the physical floor in the mass-minimal quotient. -/
theorem floor_of_residualGram (G W : Submodule ℝ E)
    [G.HasOrthogonalProjection] [W.HasOrthogonalProjection] (hGW : G ≤ W)
    {S U : Submodule ℝ E} [U.HasOrthogonalProjection] (R : C →ₗ[ℝ] E)
    (Y : C →ₗ[ℝ] U) (cover : S ≤ U ⊔ R.range)
    {θ a deficit : ℝ} (positive : 0 < a) (nonnegative : 0 ≤ deficit)
    (coercive : ∀ u : U, a * ‖(u : E)‖ ^ 2 ≤ shiftedProjectionForm G θ (u : E)) :
    let M := massOrthogonalComplement U R
    let V := correctedComplement U M Y
    (∀ q, -deficit * ‖M q‖ ^ 2 ≤ shiftedProjectionForm G θ (V q) -
      ‖shiftedProjectionLoad U G θ (V q)‖ ^ 2 / a) →
    ∀ s ∈ S, (θ - deficit) * ‖s‖ ^ 2 ≤ ‖W.starProjection s‖ ^ 2 := by
  dsimp only
  intro certificate s member
  refine floor_of_quotient_deficit G W hGW R Y cover nonnegative ?_ member
  intro u hu q
  exact (certificate q).trans (shiftedProjectionForm_lower_of_residualGram U G positive coercive
    (correctedComplement U (massOrthogonalComplement U R) Y q) ⟨u, hu⟩)

namespace ResidualGramControls

/-- Fifteen individually unit residual columns can all reinforce in one direction. -/
theorem aligned_columns_need_full_bound :
    (∀ i : Fin 15, (∑ j : Fin 15, if j = i then (1 : ℝ) else 0) ^ 2 = 1) ∧
    (∑ _ : Fin 15, (1 : ℝ)) ^ 2 = 15 * (∑ _ : Fin 15, (1 : ℝ) ^ 2) := by
  exact ⟨by intro i; simp, by norm_num⟩

/-- A sharp scalar norm bound can reject an available positive directional bound. -/
theorem rank_one_residual_control :
    (∀ x y : ℝ, 0 < x ^ 2 + y ^ 2 → 0 < 2 * x ^ 2 + y ^ 2 / 2 - x ^ 2) ∧
    (∀ x y : ℝ, x ^ 2 ≤ x ^ 2 + y ^ 2) ∧
    2 * (0 : ℝ) ^ 2 + 1 ^ 2 / 2 - (0 ^ 2 + 1 ^ 2) = -1 / 2 := by
  exact ⟨by intro x y mass; nlinarith only [mass, sq_nonneg x],
    fun _ _ => le_add_of_nonneg_right (sq_nonneg _), by norm_num⟩

end ResidualGramControls

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell
