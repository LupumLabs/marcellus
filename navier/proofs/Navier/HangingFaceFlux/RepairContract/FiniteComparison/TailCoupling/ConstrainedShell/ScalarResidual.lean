import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.ResidualSchur

/-! Scalar-energy and mixed residuals for one direction of the shifted projection Schur form.
The same projector supplies the eliminated block and the coupling from gradient residuals.
The scalar residual adds its energy to the retained form before the full mixed residual is charged. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell

noncomputable section

section Response

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The cost of a checked mixed response after crediting the scalar residual energy.
The identity for `J.comp Jstar` uses the same mass inner product as the coercive block. -/
theorem scalarResidualPenalty_le (K : H →ₗ[ℝ] H) (J : F →ₗ[ℝ] H) (Jstar : H →ₗ[ℝ] F)
    (hadj : ∀ z u, inner ℝ (J z) u = inner ℝ z (Jstar u))
    {β θ : ℝ} (hθ : 0 ≤ θ) (hgap : θ < β)
    (hcoercive : ∀ u, (β - θ) * ‖u‖ ^ 2 ≤ inner ℝ (K u) u)
    (hprojector : J.comp Jstar = K + θ • LinearMap.id)
    {b : H} {z : F} {w : H} (hsolve : K w = b + J z)
    {c η : ℝ} (hc : ‖b‖ ≤ c) (hη : ‖z‖ ≤ η) :
    inner ℝ (b + J z) w - ‖z‖ ^ 2 ≤ (c ^ 2 + 2 * Real.sqrt β * c * η + θ * η ^ 2) / (β - θ) := by
  let a := β - θ
  let e := inner ℝ (K w) w
  let r := Real.sqrt (e / a)
  have ha : 0 < a := sub_pos.mpr hgap
  have hβ : 0 ≤ β := hθ.trans hgap.le
  have hc₀ : 0 ≤ c := (norm_nonneg b).trans hc
  have he : 0 ≤ e := (mul_nonneg ha.le (sq_nonneg _)).trans (hcoercive w)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hre : a * r ^ 2 = e := by
    dsimp only [r]
    rw [Real.sq_sqrt (div_nonneg he ha.le), mul_div_cancel₀ _ ha.ne']
  have hwsq : ‖w‖ ^ 2 ≤ r ^ 2 := by
    apply le_of_mul_le_mul_left _ ha
    rw [hre]
    exact hcoercive w
  have hw : ‖w‖ ≤ r := (sq_le_sq₀ (norm_nonneg w) hr).mp hwsq
  have hJsq : ‖Jstar w‖ ^ 2 = e + θ * ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hadj (Jstar w) w]
    change inner ℝ ((J.comp Jstar) w) w = _
    rw [hprojector]
    simp [e, inner_add_left, real_inner_smul_left]
  have hJr : ‖Jstar w‖ ≤ Real.sqrt β * r := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hr)).mp
    rw [hJsq, mul_pow, Real.sq_sqrt hβ, ← hre]
    calc
      _ ≤ a * r ^ 2 + θ * r ^ 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hwsq hθ)
      _ = _ := by dsimp only [a]; ring
  have henergy : e ≤ (c + Real.sqrt β * ‖z‖) * r := by
    dsimp only [e]
    rw [hsolve, inner_add_left, hadj]
    calc
      _ ≤ ‖b‖ * ‖w‖ + ‖z‖ * ‖Jstar w‖ :=
        add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)
      _ ≤ c * r + ‖z‖ * (Real.sqrt β * r) :=
        add_le_add (mul_le_mul hc hw (norm_nonneg _) hc₀)
          (mul_le_mul_of_nonneg_left hJr (norm_nonneg _))
      _ = _ := by ring
  have hsquare : a * e ≤ (c + Real.sqrt β * ‖z‖) ^ 2 := by
    have hscaled := mul_le_mul_of_nonneg_left henergy ha.le
    have hrscaled := congrArg (fun t : ℝ => a * t) hre
    nlinarith only [hscaled, hrscaled, sq_nonneg (a * r - (c + Real.sqrt β * ‖z‖))]
  rw [le_div_iff₀ ha, ← hsolve]
  change (e - ‖z‖ ^ 2) * a ≤ _
  have hcancel :
      (e - ‖z‖ ^ 2) * a ≤ c ^ 2 + 2 * Real.sqrt β * c * ‖z‖ + θ * ‖z‖ ^ 2 := by
    have hβsq := congrArg (fun t : ℝ => t * ‖z‖ ^ 2) (Real.sq_sqrt hβ)
    dsimp only [a] at hsquare ⊢
    nlinarith only [hsquare, hβsq]
  refine hcancel.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · exact mul_le_mul_of_nonneg_left hη (by positivity : 0 ≤ 2 * Real.sqrt β * c)
  · exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg z) ((norm_nonneg z).trans hη)).mpr hη) hθ

end Response

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Restrict the physical orthogonal projection onto `U` to fields in `G`. -/
def projectionRestriction (U G : Submodule ℝ E) [U.HasOrthogonalProjection] : G →ₗ[ℝ] U :=
  (U.orthogonalProjectionOnto : E →ₗ[ℝ] U).comp G.subtype

variable (U G : Submodule ℝ E) [U.HasOrthogonalProjection] [G.HasOrthogonalProjection]

theorem projectionRestriction_adjoint (z : G) (u : U) :
    inner ℝ (projectionRestriction U G z) u = inner ℝ z (projectionRestriction G U u) :=
  (U.inner_orthogonalProjectionOnto_eq_of_mem_right u (z : E)).trans
    (G.inner_orthogonalProjectionOnto_eq_of_mem_left z (u : E)).symm

/-- The eliminated block of the shifted physical projection form on `U`. -/
def shiftedProjectionBlock (θ : ℝ) : U →ₗ[ℝ] U :=
  (projectionRestriction U G).comp (projectionRestriction G U) - θ • LinearMap.id

theorem projectionRestriction_comp_adjoint (θ : ℝ) :
    (projectionRestriction U G).comp (projectionRestriction G U) =
      shiftedProjectionBlock U G θ + θ • LinearMap.id := by
  rw [shiftedProjectionBlock, sub_add_cancel]

theorem shiftedProjectionBlock_inner (θ : ℝ) (u w : U) :
    inner ℝ (shiftedProjectionBlock U G θ u) w = shiftedProjectionCross G θ (u : E) (w : E) := by
  change inner ℝ (U.orthogonalProjectionOnto (G.orthogonalProjectionOnto (u : E) : E) - θ • u) w = _
  rw [inner_sub_left, U.inner_orthogonalProjectionOnto_eq_of_mem_right, real_inner_smul_left]
  rfl

theorem shiftedProjectionBlock_energy (θ : ℝ) (u : U) :
    inner ℝ (shiftedProjectionBlock U G θ u) u = shiftedProjectionForm G θ (u : E) := by
  rw [shiftedProjectionBlock_inner, shiftedProjectionCross, shiftedProjectionForm,
    ← inner_projection_projection G (u : E) (u : E), real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Riesz representative of the mixed pairing computed with the feasible gradient. -/
def computedMixedProjection (θ : ℝ) (v g : E) : U :=
  U.orthogonalProjectionOnto (g - θ • v)

theorem computedMixedProjection_add_scalarResidual (θ : ℝ) (v : E) (g : G) :
    computedMixedProjection U θ v (g : E) +
      projectionRestriction U G (G.orthogonalProjectionOnto v - g) =
        U.orthogonalProjectionOnto (G.starProjection v - θ • v) := by
  change U.orthogonalProjectionOnto ((g : E) - θ • v) +
      U.orthogonalProjectionOnto (G.starProjection v - (g : E)) = _
  rw [← map_add]
  congr 1
  abel

private theorem scalarResidualMixed_inner (θ : ℝ) (v : E) (g : G) (u : U) :
    inner ℝ (computedMixedProjection U θ v (g : E) +
      projectionRestriction U G (G.orthogonalProjectionOnto v - g)) u =
        shiftedProjectionCross G θ (u : E) v := by
  rw [computedMixedProjection_add_scalarResidual, U.inner_orthogonalProjectionOnto_eq_of_mem_right,
    inner_sub_left, real_inner_smul_left, shiftedProjectionCross,
    G.inner_starProjection_left_eq_right v (u : E),
    real_inner_comm (G.starProjection (u : E)) v, real_inner_comm (u : E) v]

/-- The mixed solve subtracts its energy from the exact retained form.
The correction minimizing the eliminated square is the negative of the solved response. -/
theorem shiftedProjectionForm_eq_scalarResidualSchur_add (θ : ℝ) (v : E) (g : G) (w : U)
    (hsolve : shiftedProjectionBlock U G θ w = computedMixedProjection U θ v (g : E) +
      projectionRestriction U G (G.orthogonalProjectionOnto v - g)) (u : U) :
    shiftedProjectionForm G θ ((u : E) + v) =
      dualLower v (g : E) - θ * ‖v‖ ^ 2 + ‖G.orthogonalProjectionOnto v - g‖ ^ 2 -
        inner ℝ (shiftedProjectionBlock U G θ w) w +
        shiftedProjectionForm G θ ((u + w : U) : E) := by
  have hcross : shiftedProjectionCross G θ (u : E) (w : E) =
      inner ℝ (shiftedProjectionBlock U G θ w) u := by
    rw [shiftedProjectionBlock_inner, shiftedProjectionCross, shiftedProjectionCross,
      G.inner_starProjection_left_eq_right (w : E) (u : E),
      real_inner_comm (G.starProjection (u : E)) (w : E), real_inner_comm (u : E) (w : E)]
  have hz : ‖gradientResidual G v (g : E)‖ = ‖G.orthogonalProjectionOnto v - g‖ := rfl
  rw [shiftedProjectionForm_add G θ (u : E) v,
    shiftedProjectionForm_eq_feasible_add_residual_sq G θ (v := v) g.property, hz,
    Submodule.coe_add, shiftedProjectionForm_add G θ (u : E) (w : E),
    ← shiftedProjectionBlock_energy U G θ w, hcross, hsolve,
    scalarResidualMixed_inner U G θ v g u]
  ring

/-- A checked response evaluates the Schur form obtained by minimizing over the eliminated space. -/
theorem iInf_shiftedProjectionForm_eq_scalarResidualSchur (θ : ℝ)
    (hblock : ∀ u : U, 0 ≤ shiftedProjectionForm G θ (u : E))
    (v : E) (g : G) (w : U)
    (hsolve : shiftedProjectionBlock U G θ w = computedMixedProjection U θ v (g : E) +
      projectionRestriction U G (G.orthogonalProjectionOnto v - g)) :
    (⨅ u : U, shiftedProjectionForm G θ ((u : E) + v)) =
      dualLower v (g : E) - θ * ‖v‖ ^ 2 + ‖G.orthogonalProjectionOnto v - g‖ ^ 2 -
        inner ℝ (shiftedProjectionBlock U G θ w) w := by
  let f := dualLower v (g : E) - θ * ‖v‖ ^ 2 + ‖G.orthogonalProjectionOnto v - g‖ ^ 2 -
    inner ℝ (shiftedProjectionBlock U G θ w) w
  have hmin (u : U) : f ≤ shiftedProjectionForm G θ ((u : E) + v) := by
    rw [shiftedProjectionForm_eq_scalarResidualSchur_add U G θ v g w hsolve u]
    exact le_add_of_nonneg_right (hblock (u + w))
  change (⨅ u : U, shiftedProjectionForm G θ ((u : E) + v)) = f
  refine le_antisymm ((ciInf_le ⟨f, ?_⟩ (-w)).trans_eq ?_) (le_ciInf hmin)
  · rintro _ ⟨u, rfl⟩
    exact hmin u
  · rw [shiftedProjectionForm_eq_scalarResidualSchur_add U G θ v g w hsolve (-w)]
    simp [f, shiftedProjectionForm]

/-- Bounds on the computed mixed norm and the scalar-energy norm yield a directional lower
bound on the physical Schur form at the same representative. -/
theorem scalarResidualSchurLower_le_iInf {β θ : ℝ} (hθ : 0 ≤ θ) (hgap : θ < β)
    (hlocal : ∀ u : U, β * ‖u‖ ^ 2 ≤ ‖G.starProjection (u : E)‖ ^ 2)
    (v : E) (g : G) (w : U)
    (hsolve : shiftedProjectionBlock U G θ w = computedMixedProjection U θ v (g : E) +
      projectionRestriction U G (G.orthogonalProjectionOnto v - g))
    {c η : ℝ} (hc : ‖computedMixedProjection U θ v (g : E)‖ ≤ c)
    (hη : ‖G.orthogonalProjectionOnto v - g‖ ≤ η) :
    dualLower v (g : E) - θ * ‖v‖ ^ 2 - (c ^ 2 + 2 * Real.sqrt β * c * η + θ * η ^ 2) / (β - θ) ≤
      ⨅ u : U, shiftedProjectionForm G θ ((u : E) + v) := by
  have hcoercive (u : U) :
      (β - θ) * ‖u‖ ^ 2 ≤ inner ℝ (shiftedProjectionBlock U G θ u) u := by
    rw [shiftedProjectionBlock_energy, shiftedProjectionForm]
    change (β - θ) * ‖u‖ ^ 2 ≤ ‖G.starProjection (u : E)‖ ^ 2 - θ * ‖u‖ ^ 2
    linarith only [hlocal u]
  have hblock (u : U) : 0 ≤ shiftedProjectionForm G θ (u : E) := by
    rw [← shiftedProjectionBlock_energy U G θ u]
    exact (mul_nonneg (sub_nonneg.mpr hgap.le) (sq_nonneg _)).trans (hcoercive u)
  have hpenalty := scalarResidualPenalty_le (shiftedProjectionBlock U G θ)
    (projectionRestriction U G) (projectionRestriction G U) (projectionRestriction_adjoint U G)
    hθ hgap hcoercive (projectionRestriction_comp_adjoint U G θ) hsolve hc hη
  rw [iInf_shiftedProjectionForm_eq_scalarResidualSchur U G θ hblock v g w hsolve, hsolve]
  linarith only [hpenalty]

/-- At the preferred shift, a rational upper budget suffices for the mixed and scalar residuals. -/
theorem preferredShift_scalarResidualSchurLower_le_iInf
    (hlocal : ∀ u : U, (11 / 40 : ℝ) * ‖u‖ ^ 2 ≤ ‖G.starProjection (u : E)‖ ^ 2)
    (v : E) (g : G) (w : U)
    (hsolve : shiftedProjectionBlock U G (27 / 100) w =
      computedMixedProjection U (27 / 100) v (g : E) +
        projectionRestriction U G (G.orthogonalProjectionOnto v - g))
    {c η : ℝ} (hc : ‖computedMixedProjection U (27 / 100) v (g : E)‖ ≤ c)
    (hη : ‖G.orthogonalProjectionOnto v - g‖ ≤ η) :
    dualLower v (g : E) - (27 / 100 : ℝ) * ‖v‖ ^ 2 -
      (200 * c ^ 2 + 210 * c * η + 54 * η ^ 2) ≤
        ⨅ u : U, shiftedProjectionForm G (27 / 100) ((u : E) + v) := by
  have hc₀ : 0 ≤ c := (norm_nonneg _).trans hc
  have hη₀ : 0 ≤ η := (norm_nonneg _).trans hη
  have hsqrt : Real.sqrt (11 / 40 : ℝ) ≤ 21 / 40 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hmix : 2 * Real.sqrt (11 / 40 : ℝ) * c * η ≤ (21 / 20) * c * η :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hsqrt]) hc₀) hη₀
  have hpenalty :
      (c ^ 2 + 2 * Real.sqrt (11 / 40 : ℝ) * c * η + (27 / 100) * η ^ 2) /
        (11 / 40 - 27 / 100) ≤ 200 * c ^ 2 + 210 * c * η + 54 * η ^ 2 := by
    calc
      _ ≤ (c ^ 2 + (21 / 20 : ℝ) * c * η + (27 / 100) * η ^ 2) / (11 / 40 - 27 / 100) := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        linarith only [hmix]
      _ = _ := by ring
  refine le_trans ?_ (scalarResidualSchurLower_le_iInf U G
    (by norm_num : 0 ≤ (27 / 100 : ℝ)) (by norm_num) hlocal v g w hsolve hc hη)
  linarith only [hpenalty]

end Projection

/-- A scalar block at the registered floor attains the preferred-shift budget with the exact
mixed coefficient. In particular, setting the computed residual `c` to zero costs `54 * η ^ 2`. -/
theorem preferredShift_scalarResidual_sharp (c η : ℝ) :
    let a : ℝ := 11 / 40 - 27 / 100
    let j := Real.sqrt (11 / 40 : ℝ)
    let w := (c + j * η) / a
    j ^ 2 = a + 27 / 100 ∧ a * w = c + j * η ∧
      (c + j * η) * w - η ^ 2 = 200 * c ^ 2 + 400 * j * c * η + 54 * η ^ 2 := by
  let j := Real.sqrt (11 / 40 : ℝ)
  have hsq : j ^ 2 = (11 / 40 : ℝ) := Real.sq_sqrt (by norm_num)
  refine ⟨?_, by ring, ?_⟩
  · change j ^ 2 = (11 / 40 : ℝ) - 27 / 100 + 27 / 100
    rw [hsq, sub_add_cancel]
  · change (c + j * η) * ((c + j * η) / (11 / 40 - 27 / 100)) - η ^ 2 =
      200 * c ^ 2 + 400 * j * c * η + 54 * η ^ 2
    calc
      _ = 200 * (c + j * η) ^ 2 - η ^ 2 := by ring
      _ = _ := by nlinarith only [congrArg (fun t : ℝ => t * η ^ 2) hsq]

/-- A contractive scalar multiplier can incur a penalty of `199` at the same coercive floor.
The coupling and the eliminated block fail the same-projector identity. -/
theorem contraction_only_scalarResidual_control :
    let a : ℝ := 11 / 40 - 27 / 100
    let j : ℝ := 1
    let w : ℝ := 200
    (∀ x : ℝ, |j * x| ≤ |x|) ∧ a * w = j * 1 ∧ j ^ 2 ≠ a + 27 / 100 ∧
      (j * 1) * w - (1 : ℝ) ^ 2 = 199 ∧ 54 < (j * 1) * w - (1 : ℝ) ^ 2 := by
  norm_num

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell
