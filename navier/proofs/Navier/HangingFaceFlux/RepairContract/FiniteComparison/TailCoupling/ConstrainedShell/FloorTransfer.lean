import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.Certificate

/-! A quotient-mass Schur deficit gives a physical floor at a weaker shift. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell

variable {E C : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup C] [Module ℝ C]

/-- The mass-minimal lift of the quotient. Subtracting the orthogonal projection
leaves its image in the same quotient class. -/
noncomputable def massOrthogonalComplement (U : Submodule ℝ E)
    [U.HasOrthogonalProjection] (R : C →ₗ[ℝ] E) : C →ₗ[ℝ] E :=
  correctedComplement U R (U.orthogonalProjectionOnto.toLinearMap.comp R)

theorem massOrthogonalComplement_mem (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    (R : C →ₗ[ℝ] E) (q : C) : massOrthogonalComplement U R q ∈ Uᗮ :=
  U.sub_starProjection_mem_orthogonal (R q)

theorem sup_range_massOrthogonalComplement (U : Submodule ℝ E)
    [U.HasOrthogonalProjection] (R : C →ₗ[ℝ] E) :
    U ⊔ (massOrthogonalComplement U R).range = U ⊔ R.range :=
  sup_range_correctedComplement U R _

/-- Faithful field synthesis and the trace splitting give positive physical mass
in every nonzero free trace direction. -/
theorem trace_quotient_mass_pos (ρ : ℝ) (trace : C →ₗ[ℝ] LocalQuotients ℝ)
    (lift : LocalQuotients ℝ →ₗ[ℝ] C) (hlift : ∀ t, trace (lift t) = t)
    (field : C →ₗ[ℝ] E) (faithful : Function.Injective field) :
    let U := trace.ker.map field
    let R := field.comp (lift.comp (liftTrace ρ))
    ∀ [U.HasOrthogonalProjection] (q : Fin 15 → ℝ), q ≠ 0 →
      0 < ‖massOrthogonalComplement U R q‖ ^ 2 := by
  dsimp only
  intro projection q nonzero
  let U := trace.ker.map field
  let R := field.comp (lift.comp (liftTrace ρ))
  refine pow_pos (norm_pos_iff.mpr ?_) 2
  intro zeroMass
  have projected : R q - U.starProjection (R q) = 0 := zeroMass
  have member : R q ∈ U := (sub_eq_zero.mp projected).symm ▸ U.starProjection_apply_mem (R q)
  obtain ⟨x, hker, equal⟩ := Submodule.mem_map.mp member
  have same := congrArg trace (faithful equal)
  change trace x = trace (lift (liftTrace ρ q)) at same
  rw [LinearMap.mem_ker.mp hker, hlift] at same
  exact nonzero (by rw [← freeTrace_liftTrace ρ q, ← same, map_zero])

/-- A corrected representative has the same quotient mass as its mass-minimal lift.
An arbitrary member of this class can only increase physical mass. -/
theorem quotient_mass_le (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    (R : C →ₗ[ℝ] E) (correction : C →ₗ[ℝ] U) {u : E} (hu : u ∈ U) (q : C) :
    ‖massOrthogonalComplement U R q‖ ^ 2 ≤
      ‖u + correctedComplement U (massOrthogonalComplement U R) correction q‖ ^ 2 := by
  let v := massOrthogonalComplement U R q
  let w := u - (correction q : E)
  have hw : w ∈ U := U.sub_mem hu (correction q).property
  have orth : inner ℝ w v = 0 :=
    (U.mem_orthogonal v).mp (massOrthogonalComplement_mem U R q) w hw
  have split : u + correctedComplement U (massOrthogonalComplement U R) correction q =
      w + v := by
    change u + (v - (correction q : E)) = w + v
    dsimp only [w]
    abel
  rw [split, norm_add_sq_real, orth]
  change ‖v‖ ^ 2 ≤ _
  linarith only [sq_nonneg ‖w‖]

/-- Charge a nonnegative Schur deficit in quotient mass units and lift it to the
original field. Orthogonalizing the reference lift does not constrain the trial correction. -/
theorem floor_of_quotient_deficit (G W : Submodule ℝ E)
    [G.HasOrthogonalProjection] [W.HasOrthogonalProjection] (hGW : G ≤ W)
    {S U : Submodule ℝ E} [U.HasOrthogonalProjection] (R : C →ₗ[ℝ] E)
    (correction : C →ₗ[ℝ] U) (cover : S ≤ U ⊔ R.range)
    {θ deficit : ℝ} (nonnegative : 0 ≤ deficit)
    (hbound : ∀ u ∈ U, ∀ q, -deficit * ‖massOrthogonalComplement U R q‖ ^ 2 ≤
      shiftedProjectionForm G θ
        (u + correctedComplement U (massOrthogonalComplement U R) correction q))
    {s : E} (member : s ∈ S) : (θ - deficit) * ‖s‖ ^ 2 ≤ ‖W.starProjection s‖ ^ 2 := by
  let V := correctedComplement U (massOrthogonalComplement U R) correction
  have hspan : U ⊔ V.range = U ⊔ R.range :=
    (sup_range_correctedComplement U (massOrthogonalComplement U R) correction).trans
      (sup_range_massOrthogonalComplement U R)
  have hs : s ∈ U ⊔ V.range := hspan ▸ cover member
  obtain ⟨u, hu, _, ⟨q, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hs
  have mass := quotient_mass_le U R correction hu q
  have lower := (mul_le_mul_of_nonpos_left mass (neg_nonpos.mpr nonnegative)).trans
    (hbound u hu q)
  have lowerG : (θ - deficit) * ‖u + V q‖ ^ 2 ≤ ‖G.starProjection (u + V q)‖ ^ 2 := by
    change -deficit * ‖u + V q‖ ^ 2 ≤ shiftedProjectionForm G θ (u + V q) at lower
    unfold shiftedProjectionForm at lower
    linarith only [lower]
  exact lowerG.trans (projection_sq_mono hGW _)

/-- A residual lower form within the deficit suffices on the full trace-constrained
field. The same lift defines every quotient mass used by the bound. -/
theorem floor_of_trace_residual_deficit
    (G W : Submodule ℝ E) [G.HasOrthogonalProjection] [W.HasOrthogonalProjection] (hGW : G ≤ W)
    (ρ : ℝ) (trace : C →ₗ[ℝ] LocalQuotients ℝ) (lift : LocalQuotients ℝ →ₗ[ℝ] C)
    (hlift : ∀ t, trace (lift t) = t) (field : C →ₗ[ℝ] E) {θ deficit : ℝ}
    (hθ : θ < 11 / 40) (nonnegative : 0 ≤ deficit) :
    let U := trace.ker.map field
    let S := ((traceLoads ρ).comp trace).ker.map field
    let R := field.comp (lift.comp (liftTrace ρ))
    ∀ [U.HasOrthogonalProjection]
      (correction : (Fin 15 → ℝ) →ₗ[ℝ] U) (g : (Fin 15 → ℝ) →ₗ[ℝ] G)
      (cross defect : (Fin 15 → ℝ) → ℝ),
      let M := massOrthogonalComplement U R
      let V := correctedComplement U M correction
      (∀ u ∈ U, (11 / 40 : ℝ) * ‖u‖ ^ 2 ≤ ‖G.starProjection u‖ ^ 2) →
      (∀ u ∈ U, ∀ q, |computedShiftedCross θ u (V q) (g q : E)| ≤ cross q * ‖u‖) →
      (∀ q, ‖gradientResidual G (V q) (g q : E)‖ ≤ defect q) →
      (∀ q, -deficit * ‖M q‖ ^ 2 ≤
        residualSchurLower θ (11 / 40 - θ) (V q) (g q : E) (cross q) (defect q)) →
      ∀ s ∈ S, (θ - deficit) * ‖s‖ ^ 2 ≤ ‖W.starProjection s‖ ^ 2 := by
  dsimp only
  intro projection correction g cross defect hlocal hcross hresidual hlower s hs
  let U := trace.ker.map field
  let R := field.comp (lift.comp (liftTrace ρ))
  refine floor_of_quotient_deficit G W hGW R correction
    (map_constrainedKernel_eq_sup_range ρ trace lift hlift field).le nonnegative ?_ hs
  intro u hu q
  have localFloor : (11 / 40 - θ) * ‖u‖ ^ 2 ≤ shiftedProjectionForm G θ u := by
    unfold shiftedProjectionForm
    linarith only [hlocal u hu]
  have score := residualSchurLower_le_shiftedProjectionForm G (sub_pos.mpr hθ)
    (g q).property localFloor (hcross u hu q) (hresidual q)
  exact (hlower q).trans ((le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hθ.le) (sq_nonneg _))).trans score)

/-- The preferred shift permits a deficit smaller than the gap to the band ceiling. -/
theorem strict_band_floor_of_deficit {S : Submodule ℝ E} (W : Submodule ℝ E)
    [W.HasOrthogonalProjection] {deficit : ℝ} (below : deficit < 401 / 10000)
    (floor : ∀ s ∈ S, (27 / 100 - deficit) * ‖s‖ ^ 2 ≤ ‖W.starProjection s‖ ^ 2)
    {s : E} (member : s ∈ S) (nonzero : s ≠ 0) :
    (2299 / 10000 : ℝ) * ‖s‖ ^ 2 < ‖W.starProjection s‖ ^ 2 :=
  (mul_lt_mul_of_pos_right (by linarith only [below]) (pow_pos (norm_pos_iff.mpr nonzero) 2)).trans_le
    (floor s member)

namespace DeficitControls

/-- Adding an eliminated component to a raw lift can make an inadequate bound pass.
At the minimizing vector this surrogate would certify a false band separation. -/
theorem inflated_lift_false_pass :
    (∀ u q : ℝ, -(3 / 100 : ℝ) * (q ^ 2 + q ^ 2) ≤ (1 / 200) * (u + q) ^ 2 - (3 / 50) * q ^ 2) ∧
    (∀ u q : ℝ,
      0 ≤ (11 / 40 : ℝ) * (u + q) ^ 2 + (21 / 100) * q ^ 2 ∧
      (11 / 40 : ℝ) * (u + q) ^ 2 + (21 / 100) * q ^ 2 ≤ (u + q) ^ 2 + q ^ 2) ∧
    (3 / 100 : ℝ) < 401 / 10000 ∧
    (11 / 40 : ℝ) * (-1 + 1) ^ 2 + (21 / 100) * 1 ^ 2 <
      (2299 / 10000) * ((-1 + 1) ^ 2 + 1 ^ 2) := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · intro u q
    linarith only [sq_nonneg (u + q)]
  · intro u q
    exact ⟨by positivity, by linarith only [sq_nonneg (u + q), sq_nonneg q]⟩

/-- A negative retained eigenvalue at the trial shift can coexist with separation
of every physical direction from the band ceiling. -/
theorem negative_schur_with_separation :
    (26 / 100 : ℝ) - 27 / 100 < 0 ∧
    ∀ u q : ℝ, 0 < u ^ 2 + q ^ 2 →
      (2299 / 10000 : ℝ) * (u ^ 2 + q ^ 2) < 11 / 40 * u ^ 2 + 26 / 100 * q ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  intro u q nonzero
  nlinarith only [nonzero, sq_nonneg u]

end DeficitControls

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell
