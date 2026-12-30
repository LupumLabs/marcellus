import Max.Hypotheses.PolyMax.Offplane.Three.Triangle
import Max.Hypotheses.PolyMax.Offplane.Three.Frontier

/-! # A local minimum in the parameters of the triangle

Three sites s of space, parameters x and y with positive weights whose
points are not sites. Fix the point of y and let the parameter w vary:
the potential of the charges of w at the point of y. If it has a local
minimum at x, and the second derivative of the potential of the charges
of x at the point of x is nondegenerate on the directions of the plane
(`Triangle.dir`), then the points of x and y are equal
(`Triangle.minimum`).

This instantiates `Frontier.critical_of_min` with the charges and the
inverse distances of the point as vectors of the Euclidean space of
dimension 3. Their pairing is the potential. It is 1 at the own point,
its derivative in the second argument there is minus the field of the
own charges on the direction, which vanishes, and its second derivative
there is that of the potential. The conclusion makes the distances from
y proportional to those from x, and `Frontier.eq_of_proportional` ends
the proof.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {x y : ℝ × ℝ}

/-- The direction of the plane of the sites with parameters α: the derivative of `point s`. -/
def dir (s : Fin 3 → Space) (α : ℝ × ℝ) : Space :=
  α.1 • (s 1 - s 0) + α.2 • (s 2 - s 0)

/-- `dir s` as a continuous linear map. -/
private def dirL (s : Fin 3 → Space) : ℝ × ℝ →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (s 1 - s 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (s 2 - s 0)

private theorem dirL_apply (α : ℝ × ℝ) : dirL s α = dir s α := rfl

/-- The point is the first site plus the direction. -/
private theorem point_eq (w : ℝ × ℝ) : point s w = s 0 + dir s w := by
  simp only [point,dir,weights,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,sub_smul,smul_sub,one_smul]
  abel

private theorem hasFDerivAt_point (w : ℝ × ℝ) : HasFDerivAt (point s) (dirL s) w := by
  have h : point s = fun w => s 0 + dirL s w := funext fun w => point_eq w
  rw [h]
  exact (dirL s).hasFDerivAt.const_add (s 0)

private theorem smooth_point : ContDiff ℝ 2 (point s) := by
  have h : point s = fun w => s 0 + dirL s w := funext fun w => point_eq w
  rw [h]
  exact contDiff_const.add (dirL s).contDiff

private theorem smooth_weights (i : Fin 3) : ContDiff ℝ 2 fun w : ℝ × ℝ => weights w i := by
  fin_cases i <;> simp [weights] <;> fun_prop

/-- The inverse distances of the point from the sites. -/
private def inv (s : Fin 3 → Space) (w : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => (dist (point s w) (s i))⁻¹

/-- The pairing of charges with the inverse distances is the potential. -/
private theorem bridge (c : Fin 3 → ℝ) (w : ℝ × ℝ) :
    ⟪WithLp.toLp 2 c, inv s w⟫ = Kelvin.potential s c (point s w) := by
  rw [inv,EuclideanSpace.inner_toLp_toLp,Kelvin.potential,dotProduct]
  exact Finset.sum_congr rfl fun i _ => by simp [div_eq_mul_inv,mul_comm]

private theorem smooth_inv {w : ℝ × ℝ} (aw : ∀ i, point s w ≠ s i) :
    ContDiffAt ℝ 2 (inv s) w :=
  contDiffAt_piLp' 2 fun i =>
    (smooth_point.contDiffAt.dist ℝ contDiffAt_const (aw i)).inv (dist_ne_zero.mpr (aw i))

private theorem smooth_potential (c : Fin 3 → ℝ) {z : Space} (az : ∀ i, z ≠ s i) :
    ContDiffAt ℝ 2 (Kelvin.potential s c) z :=
  ContDiffAt.sum fun i _ =>
    contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (az i)) (dist_ne_zero.mpr (az i))

private theorem power_pos {w : ℝ × ℝ} (hw : ∀ i, 0 < weights w i)
    (aw : ∀ i, point s w ≠ s i) : 0 < power s w :=
  Finset.sum_pos (fun i _ => mul_pos (hw i) (pow_pos (dist_pos.mpr (aw i)) 2))
    Finset.univ_nonempty

private theorem smooth_charge (hx : ∀ i, 0 < weights x i) (ax : ∀ i, point s x ≠ s i) :
    ContDiffAt ℝ 2 (fun w => WithLp.toLp 2 (charge s w)) x := by
  have hP : ContDiffAt ℝ 2 (power s) x :=
    ContDiffAt.sum fun i _ => (smooth_weights i).contDiffAt.mul
      ((smooth_point.contDiffAt.dist ℝ contDiffAt_const (ax i)).pow 2)
  exact contDiffAt_piLp' 2 fun i => ((smooth_weights i).contDiffAt.mul
    ((smooth_point.contDiffAt.dist ℝ contDiffAt_const (ax i)).pow 3)).div hP
      (power_pos hx ax).ne'

/-- The potential of the charges of w at the point of w is 1. -/
private theorem inner_one {w : ℝ × ℝ} (hw : ∀ i, 0 < weights w i)
    (aw : ∀ i, point s w ≠ s i) : ⟪WithLp.toLp 2 (charge s w), inv s w⟫ = 1 := by
  rw [bridge]
  have hP := (power_pos hw aw).ne'
  calc Kelvin.potential s (charge s w) (point s w)
      = (∑ i, weights w i * dist (point s w) (s i) ^ 2) / power s w := by
        rw [Kelvin.potential,Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := dist_ne_zero.mpr (aw i)
        rw [charge]
        field_simp
    _ = 1 := div_self hP

/-- The field of the charges of w vanishes at the point of w. -/
private theorem field_zero {w : ℝ × ℝ} (hP : power s w ≠ 0) (aw : ∀ i, point s w ≠ s i) :
    field s (charge s w) (point s w) = 0 := by
  have h (i : Fin 3) : weight s (charge s w) (point s w) i = (power s w)⁻¹ * weights w i := by
    have := dist_ne_zero.mpr (aw i)
    rw [weight,charge]
    field_simp
  simp only [field,h,← smul_smul,← Finset.smul_sum,point_sub,smul_zero]

/-- Pairing charges with the derivative of the inverse distances differentiates the potential
along the direction. -/
private theorem deriv_inner (c : Fin 3 → ℝ) {w : ℝ × ℝ} (aw : ∀ i, point s w ≠ s i)
    (b : ℝ × ℝ) : ⟪WithLp.toLp 2 c, fderiv ℝ (inv s) w b⟫ =
      fderiv ℝ (Kelvin.potential s c) (point s w) (dir s b) := by
  have h1 : HasFDerivAt (fun w' => ⟪WithLp.toLp 2 c, inv s w'⟫)
      ((innerSL ℝ (WithLp.toLp 2 c)).comp (fderiv ℝ (inv s) w)) w :=
    (innerSL ℝ _).hasFDerivAt.comp w ((smooth_inv aw).differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fun w' => Kelvin.potential s c (point s w'))
      ((fderiv ℝ (Kelvin.potential s c) (point s w)).comp (dirL s)) w :=
    ((smooth_potential c aw).differentiableAt (by norm_num)).hasFDerivAt.comp w
      (hasFDerivAt_point w)
  simp only [bridge] at h1
  have h := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L b) (h1.unique h2)
  simpa [dirL_apply] using h

/-- The charges of w are orthogonal to the derivative of the inverse distances at w. -/
private theorem flat {w : ℝ × ℝ} (hw : ∀ i, 0 < weights w i) (aw : ∀ i, point s w ≠ s i)
    (a : ℝ × ℝ) : ⟪WithLp.toLp 2 (charge s w), fderiv ℝ (inv s) w a⟫ = 0 := by
  rw [deriv_inner _ aw,fderiv_kelvin_potential aw,field_zero (power_pos hw aw).ne' aw]
  simp

/-- Pairing the charges of x with the second derivative of the inverse distances gives the
second derivative of their potential on the directions. -/
private theorem second (ax : ∀ i, point s x ≠ s i) (a b : ℝ × ℝ) :
    ⟪WithLp.toLp 2 (charge s x), fderiv ℝ (fderiv ℝ (inv s)) x a b⟫ =
      iteratedFDeriv ℝ 2 (Kelvin.potential s (charge s x)) (point s x) ![dir s a, dir s b] := by
  set K := Kelvin.potential s (charge s x)
  set v := WithLp.toLp 2 (charge s x)
  have near : ∀ᶠ w in 𝓝 x, ∀ i, point s w ≠ s i :=
    eventually_all.mpr fun i => (hasFDerivAt_point x).continuousAt.eventually_ne (ax i)
  have hU : HasFDerivAt (fderiv ℝ (inv s)) (fderiv ℝ (fderiv ℝ (inv s)) x) x :=
    (((smooth_inv ax).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hb : HasFDerivAt (fun w => fderiv ℝ (inv s) w b)
      ((fderiv ℝ (fderiv ℝ (inv s)) x).flip b) x := by
    simpa using hU.clm_apply (hasFDerivAt_const b x)
  have h1 : HasFDerivAt (fun w => ⟪v, fderiv ℝ (inv s) w b⟫)
      ((innerSL ℝ v).comp ((fderiv ℝ (fderiv ℝ (inv s)) x).flip b)) x :=
    (innerSL ℝ v).hasFDerivAt.comp x hb
  have hK : HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) (point s x)) (point s x) :=
    (((smooth_potential _ ax).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fun w => fderiv ℝ K (point s w) (dir s b))
      (((fderiv ℝ (fderiv ℝ K) (point s x)).comp (dirL s)).flip (dir s b)) x := by
    simpa using (hK.comp x (hasFDerivAt_point x)).clm_apply (hasFDerivAt_const (dir s b) x)
  have h := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L a)
    (h1.unique (h2.congr_of_eventuallyEq (near.mono fun w hw => deriv_inner _ hw b)))
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    innerSL_apply_apply,dirL_apply] at h
  rw [h,iteratedFDeriv_two_apply]
  rfl

/-- Let x and y have positive weights and points that are not sites, and let the second
derivative of the potential of the charges of x at the point of x be nondegenerate on the
directions of the plane. If w ↦ U_{charge w}(point y) has a local minimum at x, then the
points of x and y are equal. -/
theorem minimum (hx : ∀ i, 0 < weights x i) (hy : ∀ i, 0 < weights y i)
    (ax : ∀ i, point s x ≠ s i) (ay : ∀ i, point s y ≠ s i)
    (regular : ∀ α : ℝ × ℝ, (∀ β : ℝ × ℝ, iteratedFDeriv ℝ 2
      (Kelvin.potential s (charge s x)) (point s x) ![dir s α, dir s β] = 0) → α = 0)
    (loc : IsLocalMin (fun w => Kelvin.potential s (charge s w) (point s y)) x) :
    point s x = point s y := by
  have near : ∀ᶠ w in 𝓝 x, (∀ i, 0 < weights w i) ∧ ∀ i, point s w ≠ s i :=
    (eventually_all.mpr fun i => (smooth_weights i).continuous.continuousAt.eventually
      (lt_mem_nhds (hx i))).and
    (eventually_all.mpr fun i => (hasFDerivAt_point x).continuousAt.eventually_ne (ax i))
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ (ℝ × ℝ) + 1 := by
    simp
  obtain ⟨k,hk⟩ := Frontier.critical_of_min (q := fun w => WithLp.toLp 2 (charge s w))
    (u := inv s) (U := fderiv ℝ (inv s)) (w := inv s y) dim
    ((smooth_charge hx ax).differentiableAt (by norm_num)).hasFDerivAt
    (near.mono fun w hw => ((smooth_inv hw.2).differentiableAt (by norm_num)).hasFDerivAt)
    (((smooth_inv ax).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
    (near.mono fun w hw => inner_one hw.1 hw.2) (near.mono fun w hw => flat hw.1 hw.2)
    (fun a ha => regular a fun b => by rw [← second ax]; exact ha b)
    (by simp only [bridge]; exact loc)
  have prop (i : Fin 3) : dist (point s y) (s i) = k⁻¹ * dist (point s x) (s i) := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) hk
    simp only [inv,PiLp.smul_apply,smul_eq_mul] at h
    rw [← inv_inv (dist (point s y) (s i)),h,mul_inv,inv_inv]
  exact (Frontier.eq_of_proportional (weights_sum x) rfl (power_pos hx ax) (weights_sum y) rfl
    (power_pos hy ay) prop).symm

/-- At parameters with positive weights whose point is no site, the vector of the charges of
the point is twice continuously differentiable in the parameters. -/
theorem charge_smooth (hx : ∀ i, 0 < weights x i) (ax : ∀ i, point s x ≠ s i) :
    ContDiffAt ℝ 2 (fun w => WithLp.toLp 2 (charge s w)) x :=
  smooth_charge hx ax

/-- Let x have positive weights and a point that is no site, and let the second derivative of
the potential of the charges of x at the point of x be nondegenerate on the directions of the
plane. If the derivative at x along a of the vector of the charges is a multiple of the
vector of the charges of x, then a = 0. -/
theorem charge_radial (hx : ∀ i, 0 < weights x i) (ax : ∀ i, point s x ≠ s i)
    (regular : ∀ α : ℝ × ℝ, (∀ β : ℝ × ℝ, iteratedFDeriv ℝ 2
      (Kelvin.potential s (charge s x)) (point s x) ![dir s α, dir s β] = 0) → α = 0)
    {a : ℝ × ℝ} {μ : ℝ}
    (h : fderiv ℝ (fun w => WithLp.toLp 2 (charge s w)) x a = μ • WithLp.toLp 2 (charge s x)) :
    a = 0 := by
  have near : ∀ᶠ w in 𝓝 x, (∀ i, 0 < weights w i) ∧ ∀ i, point s w ≠ s i :=
    (eventually_all.mpr fun i => (smooth_weights i).continuous.continuousAt.eventually
      (lt_mem_nhds (hx i))).and
    (eventually_all.mpr fun i => (hasFDerivAt_point x).continuousAt.eventually_ne (ax i))
  exact Frontier.radial (q := fun w => WithLp.toLp 2 (charge s w)) (u := inv s)
    (U := fderiv ℝ (inv s))
    ((smooth_charge hx ax).differentiableAt (by norm_num)).hasFDerivAt
    (near.mono fun w hw => ((smooth_inv hw.2).differentiableAt (by norm_num)).hasFDerivAt)
    (((smooth_inv ax).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
    (near.mono fun w hw => inner_one hw.1 hw.2) (near.mono fun w hw => flat hw.1 hw.2)
    (fun a ha => regular a fun b => by rw [← second ax]; exact ha b) h

end

end Max.Hypotheses.PolyMax.Offplane.Triangle
