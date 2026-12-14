import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.FloorForms

/-! Residual-square Schur bounds for a constrained shell. The large block has a floor in
the physical norm. A feasible gradient on each corrected quotient representative supplies a
diagonal lower bound and a computed cross pairing. Its gradient residual controls the missing
part of that pairing. Completing the square charges the resulting cross bound to the large
block and transfers positivity on the quotient to the entire shell. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {C : Type*} [AddCommGroup C] [Module ℝ C]

/-- Correct each representative by an arbitrary field from the large block `U`. -/
def correctedComplement (U : Submodule ℝ E) (R : C →ₗ[ℝ] E) (X : C →ₗ[ℝ] U) :
    C →ₗ[ℝ] E := R - U.subtype.comp X

/-- Arbitrary corrections in the large block preserve the full span of the two blocks. -/
theorem sup_range_correctedComplement (U : Submodule ℝ E) (R : C →ₗ[ℝ] E) (X : C →ₗ[ℝ] U) :
    U ⊔ LinearMap.range (correctedComplement U R X) = U ⊔ LinearMap.range R := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rintro _ ⟨c, rfl⟩
    change R c - (X c : E) ∈ U ⊔ LinearMap.range R
    exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨c, rfl⟩)
      (Submodule.mem_sup_left (X c).property)
  · refine sup_le le_sup_left ?_
    rintro _ ⟨c, rfl⟩
    have heq : R c = (X c : E) + correctedComplement U R X c := by
      change R c = (X c : E) + (R c - (X c : E))
      abel
    rw [heq]
    exact Submodule.add_mem_sup (X c).property ⟨c, rfl⟩

/-- The shifted quadratic form of the projection onto the selected gradient space. -/
def shiftedProjectionForm (G : Submodule ℝ E) [G.HasOrthogonalProjection] (θ : ℝ) (v : E) : ℝ :=
  ‖G.starProjection v‖ ^ 2 - θ * ‖v‖ ^ 2

/-- The mixed pairing for the shifted form, including the physical mass pairing. -/
def shiftedProjectionCross (G : Submodule ℝ E) [G.HasOrthogonalProjection] (θ : ℝ) (u v : E) : ℝ :=
  inner ℝ (G.starProjection u) v - θ * inner ℝ u v

theorem shiftedProjectionForm_add (G : Submodule ℝ E) [G.HasOrthogonalProjection] (θ : ℝ)
    (u v : E) : shiftedProjectionForm G θ (u + v) =
      shiftedProjectionForm G θ u + 2 * shiftedProjectionCross G θ u v +
        shiftedProjectionForm G θ v := by
  unfold shiftedProjectionForm shiftedProjectionCross
  rw [norm_sq_projection_add, norm_add_sq_real]
  ring

/-- The feasible gradient leaves this residual in the selected gradient space. -/
def gradientResidual (G : Submodule ℝ E) [G.HasOrthogonalProjection] (v g : E) : E :=
  G.starProjection v - g

/-- A uniform upper bound on the residual's dual score over all gradient coefficients
bounds its squared norm. The score attains this squared norm at the true gradient residual. -/
theorem gradientResidual_sq_le_of_dualUpper (G : Submodule ℝ E) [G.HasOrthogonalProjection]
    (A : C →ₗ[ℝ] G) (hA : Function.Surjective A) {v : E} (g : G) {bound : ℝ}
    (hupper : ∀ x, dualLower (v - (g : E)) (A x : E) ≤ bound) :
    ‖gradientResidual G v (g : E)‖ ^ 2 ≤ bound := by
  have hp : G.starProjection (v - (g : E)) = gradientResidual G v (g : E) := by
    rw [map_sub, G.starProjection_eq_self_iff.mpr g.property, gradientResidual]
  obtain ⟨x, hx⟩ := hA (G.orthogonalProjectionOnto (v - (g : E)))
  have h := hupper x
  rw [hx] at h
  change dualLower (v - (g : E)) (G.starProjection (v - (g : E))) ≤ bound at h
  rwa [dualLower_projection, hp] at h

/-- The computed shifted cross pairing uses the submitted gradient in place of the projection. -/
def computedShiftedCross (θ : ℝ) (u v g : E) : ℝ :=
  inner ℝ u g - θ * inner ℝ u v

/-- The feasible completed-square score is below the shifted energy by the exact squared
gradient residual. -/
theorem shiftedProjectionForm_eq_feasible_add_residual_sq (G : Submodule ℝ E)
    [G.HasOrthogonalProjection] (θ : ℝ) {v g : E} (hg : g ∈ G) :
    shiftedProjectionForm G θ v =
      dualLower v g - θ * ‖v‖ ^ 2 + ‖gradientResidual G v g‖ ^ 2 := by
  have hpair : inner ℝ (G.starProjection v) g = inner ℝ v g := by
    rw [G.inner_starProjection_left_eq_right, G.starProjection_eq_self_iff.mpr hg]
  rw [shiftedProjectionForm, dualLower, gradientResidual, norm_sub_sq_real, hpair]
  ring

theorem shiftedProjectionCross_sub_computedShiftedCross (G : Submodule ℝ E)
    [G.HasOrthogonalProjection] (θ : ℝ) (u v g : E) :
    shiftedProjectionCross G θ u v - computedShiftedCross θ u v g =
      inner ℝ u (gradientResidual G v g) := by
  unfold shiftedProjectionCross computedShiftedCross gradientResidual
  rw [inner_sub_right, G.inner_starProjection_left_eq_right]
  ring

/-- The gradient residual bounds the cross defect with constant one in the physical dual norm. -/
theorem abs_cross_defect_le (G : Submodule ℝ E) [G.HasOrthogonalProjection] (θ : ℝ)
    (u v g : E) :
    |shiftedProjectionCross G θ u v - computedShiftedCross θ u v g| ≤
      ‖u‖ * ‖gradientResidual G v g‖ := by
  rw [shiftedProjectionCross_sub_computedShiftedCross]
  exact abs_real_inner_le_norm _ _

theorem abs_shiftedProjectionCross_le (G : Submodule ℝ E) [G.HasOrthogonalProjection]
    {θ cross defect : ℝ} {u v g : E}
    (hcross : |computedShiftedCross θ u v g| ≤ cross * ‖u‖)
    (hresidual : ‖gradientResidual G v g‖ ≤ defect) :
    |shiftedProjectionCross G θ u v| ≤ (cross + defect) * ‖u‖ := by
  calc
    |shiftedProjectionCross G θ u v| =
        |computedShiftedCross θ u v g +
          (shiftedProjectionCross G θ u v - computedShiftedCross θ u v g)| := by
      congr 1
      ring
    _ ≤ |computedShiftedCross θ u v g| +
          |shiftedProjectionCross G θ u v - computedShiftedCross θ u v g| := abs_add_le _ _
    _ ≤ cross * ‖u‖ + ‖u‖ * ‖gradientResidual G v g‖ :=
      add_le_add hcross (abs_cross_defect_le G θ u v g)
    _ ≤ (cross + defect) * ‖u‖ := by
      rw [add_mul, mul_comm defect]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hresidual (norm_nonneg u))

section Coordinates

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A lower bound on the coefficient Gram form and the norm of the residual row bound the
true gradient residual energy. The row represents the pairings against the gradient basis. -/
theorem gradientResidual_sq_le_of_gramFloor (G : Submodule ℝ E) [G.HasOrthogonalProjection]
    (A : F →ₗ[ℝ] G) (hA : Function.Surjective A) {β : ℝ} (hβ : 0 < β)
    (hgram : ∀ x, β * ‖x‖ ^ 2 ≤ ‖(A x : E)‖ ^ 2) {v : E} (g : G) (row : F)
    (hrow : ∀ x, inner ℝ (v - (g : E)) (A x : E) = inner ℝ row x) :
    ‖gradientResidual G v (g : E)‖ ^ 2 ≤ ‖row‖ ^ 2 / β := by
  apply gradientResidual_sq_le_of_dualUpper G A hA g
  intro x
  rw [dualLower, hrow x]
  have hinner := real_inner_le_norm row x
  have hcomplete : 2 * (‖row‖ * ‖x‖) - β * ‖x‖ ^ 2 ≤ ‖row‖ ^ 2 / β := by
    rw [le_div_iff₀ hβ]
    nlinarith only [sq_nonneg (β * ‖x‖ - ‖row‖)]
  linarith only [hinner, hgram x, hcomplete]

/-- Convert a bound on the coordinate cross row to the physical dual norm using the large
block's mass floor. For Euclidean coefficients the row norm is its Euclidean norm. -/
theorem computedShiftedCross_le_of_massFloor {U : Submodule ℝ E} (A : F →ₗ[ℝ] U)
    (hA : Function.Surjective A) {θ mass : ℝ} (hmass : 0 < mass)
    (hfloor : ∀ x, mass * ‖x‖ ^ 2 ≤ ‖(A x : E)‖ ^ 2) {v g : E} (row : F)
    (hrow : ∀ x, computedShiftedCross θ (A x : E) v g = inner ℝ x row)
    {bound : ℝ} (hbound : ‖row‖ ≤ bound) {u : E} (hu : u ∈ U) :
    |computedShiftedCross θ u v g| ≤ (bound / Real.sqrt mass) * ‖u‖ := by
  obtain ⟨x, hx⟩ := hA ⟨u, hu⟩
  have hAx : (A x : E) = u := congrArg Subtype.val hx
  have hnorm : Real.sqrt mass * ‖x‖ ≤ ‖(A x : E)‖ := by
    simpa only [Real.sqrt_mul hmass.le, Real.sqrt_sq (norm_nonneg x),
      Real.sqrt_sq (norm_nonneg (A x : E))] using Real.sqrt_le_sqrt (hfloor x)
  have hscaled : ‖x‖ ≤ ‖(A x : E)‖ / Real.sqrt mass :=
    (le_div_iff₀ (Real.sqrt_pos.2 hmass)).2 (by simpa only [mul_comm] using hnorm)
  rw [← hAx, hrow]
  calc
    |inner ℝ x row| ≤ ‖x‖ * ‖row‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖(A x : E)‖ / Real.sqrt mass) * bound :=
      mul_le_mul hscaled hbound (norm_nonneg row) (by positivity)
    _ = (bound / Real.sqrt mass) * ‖(A x : E)‖ := by ring

end Coordinates

/-- The feasible shifted score on the representative after charging the residual-square
Schur penalty. The cross and defect inputs refer to that same representative. -/
def residualSchurLower (θ a : ℝ) (v g : E) (cross defect : ℝ) : ℝ :=
  dualLower v g - θ * ‖v‖ ^ 2 - (cross + defect) ^ 2 / a

/-- The lower form plus a nonnegative completed square bounds the energy of every sum `u + v`.
The large-block floor `a` is measured in the physical norm of `u`. -/
theorem residualSchurLower_le_shiftedProjectionForm (G : Submodule ℝ E)
    [G.HasOrthogonalProjection] {θ a cross defect : ℝ} {u v g : E} (ha : 0 < a) (hg : g ∈ G)
    (hlocal : a * ‖u‖ ^ 2 ≤ shiftedProjectionForm G θ u)
    (hcross : |computedShiftedCross θ u v g| ≤ cross * ‖u‖)
    (hresidual : ‖gradientResidual G v g‖ ≤ defect) :
    residualSchurLower θ a v g cross defect + a * (‖u‖ - (cross + defect) / a) ^ 2 ≤
      shiftedProjectionForm G θ (u + v) := by
  have hmix : -(cross + defect) * ‖u‖ ≤ shiftedProjectionCross G θ u v := by
    rw [neg_mul]
    exact (neg_le_neg (abs_shiftedProjectionCross_le G hcross hresidual)).trans (neg_abs_le _)
  have hdiag : dualLower v g - θ * ‖v‖ ^ 2 ≤ shiftedProjectionForm G θ v := by
    rw [shiftedProjectionForm_eq_feasible_add_residual_sq G θ hg]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hcomplete :
      residualSchurLower θ a v g cross defect + a * (‖u‖ - (cross + defect) / a) ^ 2 =
        dualLower v g - θ * ‖v‖ ^ 2 + a * ‖u‖ ^ 2 + 2 * (-(cross + defect) * ‖u‖) := by
    unfold residualSchurLower
    field_simp [ha.ne']
    ring
  rw [hcomplete, shiftedProjectionForm_add]
  linarith only [hlocal, hmix, hdiag]

/-- Minimizing over the large block gives the Schur form on each quotient representative. -/
theorem residualSchurLower_le_iInf (G : Submodule ℝ E) [G.HasOrthogonalProjection]
    {U : Submodule ℝ E} {θ a cross defect : ℝ} {v g : E} (ha : 0 < a) (hg : g ∈ G)
    (hlocal : ∀ u ∈ U, a * ‖u‖ ^ 2 ≤ shiftedProjectionForm G θ u)
    (hcross : ∀ u ∈ U, |computedShiftedCross θ u v g| ≤ cross * ‖u‖)
    (hresidual : ‖gradientResidual G v g‖ ≤ defect) :
    residualSchurLower θ a v g cross defect ≤ ⨅ u : U, shiftedProjectionForm G θ ((u : E) + v) := by
  refine le_ciInf fun u => ?_
  exact (le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))).trans
    (residualSchurLower_le_shiftedProjectionForm G ha hg
      (hlocal u u.property) (hcross u u.property) hresidual)

/-- A nonnegative corrected lower form certifies the projection floor on the complete shell. -/
theorem floor_of_residualSchur (G : Submodule ℝ E) [G.HasOrthogonalProjection]
    {S U : Submodule ℝ E} (V : C →ₗ[ℝ] E) (L : C →ₗ[ℝ] G)
    (hcover : S ≤ U ⊔ LinearMap.range V) {θ a : ℝ} (ha : 0 < a)
    (hlocal : ∀ u ∈ U, a * ‖u‖ ^ 2 ≤ shiftedProjectionForm G θ u)
    (cross defect : C → ℝ)
    (hcross : ∀ u ∈ U, ∀ c, |computedShiftedCross θ u (V c) (L c : E)| ≤ cross c * ‖u‖)
    (hresidual : ∀ c, ‖gradientResidual G (V c) (L c : E)‖ ≤ defect c)
    (hlower : ∀ c, 0 ≤ residualSchurLower θ a (V c) (L c : E) (cross c) (defect c))
    {s : E} (hs : s ∈ S) : θ * ‖s‖ ^ 2 ≤ ‖G.starProjection s‖ ^ 2 := by
  obtain ⟨u, hu, _, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (hcover hs)
  have h := residualSchurLower_le_shiftedProjectionForm G ha (L c).property
    (hlocal u hu) (hcross u hu c) (hresidual c)
  exact sub_nonneg.mp ((add_nonneg (hlower c) (mul_nonneg ha.le (sq_nonneg _))).trans h)

/-- Strict positivity on nonzero quotient coefficients and the positive large-block floor
certify the strict projection floor on every nonzero field in the complete shell. -/
theorem strictFloor_of_residualSchur (G : Submodule ℝ E) [G.HasOrthogonalProjection]
    {S U : Submodule ℝ E} (V : C →ₗ[ℝ] E) (L : C →ₗ[ℝ] G)
    (hcover : S ≤ U ⊔ LinearMap.range V) {θ a : ℝ} (ha : 0 < a)
    (hlocal : ∀ u ∈ U, a * ‖u‖ ^ 2 ≤ shiftedProjectionForm G θ u)
    (cross defect : C → ℝ)
    (hcross : ∀ u ∈ U, ∀ c, |computedShiftedCross θ u (V c) (L c : E)| ≤ cross c * ‖u‖)
    (hresidual : ∀ c, ‖gradientResidual G (V c) (L c : E)‖ ≤ defect c)
    (hlower : ∀ c ≠ 0, 0 < residualSchurLower θ a (V c) (L c : E) (cross c) (defect c))
    {s : E} (hs : s ∈ S) (hs0 : s ≠ 0) : θ * ‖s‖ ^ 2 < ‖G.starProjection s‖ ^ 2 := by
  obtain ⟨u, hu, _, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (hcover hs)
  by_cases hc : c = 0
  · rw [hc, map_zero, add_zero] at hs0 ⊢
    exact sub_pos.mp ((mul_pos ha (pow_pos (norm_pos_iff.mpr hs0) 2)).trans_le (hlocal u hu))
  · have h := residualSchurLower_le_shiftedProjectionForm G ha (L c).property
      (hlocal u hu) (hcross u hu c) (hresidual c)
    exact sub_pos.mp ((add_pos_of_pos_of_nonneg (hlower c hc)
      (mul_nonneg ha.le (sq_nonneg _))).trans_le h)

/-- Inclusion of the selected gradient space in the weak space transports either floor. -/
theorem projection_sq_mono {G W : Submodule ℝ E} [G.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (hGW : G ≤ W) (s : E) :
    ‖G.starProjection s‖ ^ 2 ≤ ‖W.starProjection s‖ ^ 2 := by
  have hproj : G.starProjection (W.starProjection s) = G.starProjection s :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hGW) s
  have h := norm_sq_projection_le G (W.starProjection s)
  rwa [hproj] at h

/-- On a finite-dimensional shell, a pointwise strict floor gives a common larger floor.
The projected energy attains its minimum on the unit sphere. -/
theorem exists_uniform_floor_of_strictFloor (G : Submodule ℝ E) [G.HasOrthogonalProjection]
    {S : Submodule ℝ E} [FiniteDimensional ℝ S] {θ : ℝ}
    (hstrict : ∀ s ∈ S, s ≠ 0 → θ * ‖s‖ ^ 2 < ‖G.starProjection s‖ ^ 2) :
    ∃ δ > θ, ∀ s ∈ S, δ * ‖s‖ ^ 2 ≤ ‖G.starProjection s‖ ^ 2 := by
  classical
  let f : S → ℝ := fun z => ‖G.starProjection (z : E)‖ ^ 2
  have hnormalize {s : E} (hs : s ∈ S) (hs0 : s ≠ 0) :
      ‖s‖⁻¹ • (⟨s, hs⟩ : S) ∈ Metric.sphere (0 : S) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg s))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs0)
  by_cases hS : (Metric.sphere (0 : S) 1).Nonempty
  · have hf : Continuous f := (G.starProjection.continuous.comp continuous_subtype_val).norm.pow 2
    obtain ⟨z, hz, hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hS hf.continuousOn
    have hzn : ‖(z : E)‖ = 1 := by
      change ‖z‖ = 1
      simpa only [Metric.mem_sphere, dist_zero_right] using hz
    have hz0 : (z : E) ≠ 0 := by
      intro heq
      rw [heq, norm_zero] at hzn
      norm_num at hzn
    refine ⟨f z, ?_, ?_⟩
    · simpa only [hzn, one_pow, mul_one] using hstrict (z : E) z.property hz0
    · intro s hs
      by_cases hs0 : s = 0
      · simp [hs0]
      have h := hmin (hnormalize hs hs0)
      change f z ≤ ‖G.starProjection (‖s‖⁻¹ • s)‖ ^ 2 at h
      have hspos : 0 < ‖s‖ ^ 2 := pow_pos (norm_pos_iff.mpr hs0) 2
      rwa [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg s)),
        mul_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ hspos] at h
  · refine ⟨θ + 1, by linarith, ?_⟩
    intro s hs
    by_cases hs0 : s = 0
    · simp [hs0]
    exact (hS ⟨_, hnormalize hs hs0⟩).elim

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell
