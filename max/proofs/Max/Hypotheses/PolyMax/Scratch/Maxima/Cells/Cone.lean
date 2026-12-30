import Max.Hypotheses.PolyMax.Local
import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Chart

/-! # The first and second derivatives of the three-atom cone

On the positive domain, the Hessian of the sum minus a linear function really is
`TwoSided.hessForm`. Thus the algebraic certificate excludes another stationary point
with seminegative Hessian in the presence of a nondegenerate local maximum. The domain
need not be connected.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Cone

open Filter Topology TwoSided Chart

set_option autoImplicit false
noncomputable section

variable {κ : Type} [Fintype κ]

/-- The potential with signed coefficients and a fixed linear term. -/
def value (q a b c : κ → ℝ) (α β : ℝ) (z : Param) : ℝ :=
  (∑ i, q i * Wall.phi (a i) (b i) (c i) z.1 z.2) - α * z.1 - β * z.2

/-- Positive inverse distances and positive squared source distances. -/
def Regular (a b c : κ → ℝ) (z : Param) : Prop :=
  0 < z.1 ∧ 0 < z.2 ∧ ∀ i, 0 < Wall.L (a i) (b i) (c i) z.1 z.2

/-- The slope of one atom in a direction v. -/
def atomSlope (a b c : ℝ) (z v : Param) : ℝ :=
  a * (z.1⁻¹) ^ 3 * Wall.phi a b c z.1 z.2 ^ 3 * v.1 +
  b * (z.2⁻¹) ^ 3 * Wall.phi a b c z.1 z.2 ^ 3 * v.2

/-- The directional derivative of the whole potential. -/
def slope (q a b c : κ → ℝ) (α β : ℝ) (z v : Param) : ℝ :=
  (∑ i, q i * atomSlope (a i) (b i) (c i) z v) - α * v.1 - β * v.2

/-- Stationarity and negative semidefiniteness use genuine Fréchet derivatives. -/
def Weak (f : Param → ℝ) (z : Param) : Prop :=
  fderiv ℝ f z = 0 ∧ ∀ v, Local.hess f z v v ≤ 0

variable {z z' v : Param} {g : ℝ → Param} {t : ℝ} {q a b c : κ → ℝ} {α β : ℝ}

theorem smooth_L (a b c : ℝ) (hu : 0 < z.1) (hv : 0 < z.2) :
    ContDiffAt ℝ 2 (fun w : Param => Wall.L a b c w.1 w.2) z :=
  ((contDiffAt_const.mul ((contDiffAt_fst.inv hu.ne').pow 2)).add
    (contDiffAt_const.mul ((contDiffAt_snd.inv hv.ne').pow 2))).add contDiffAt_const

theorem regular_near (hz : Regular a b c z) : ∀ᶠ w in 𝓝 z, Regular a b c w := by
  have ha := continuous_fst.continuousAt.eventually (lt_mem_nhds hz.1)
  have hb := continuous_snd.continuousAt.eventually (lt_mem_nhds hz.2.1)
  have hc : ∀ᶠ w in 𝓝 z, ∀ i, 0 < Wall.L (a i) (b i) (c i) w.1 w.2 :=
    eventually_all.mpr fun i =>
      (smooth_L _ _ _ hz.1 hz.2.1).continuousAt.eventually (lt_mem_nhds (hz.2.2 i))
  filter_upwards [ha, hb, hc] with w h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

theorem smooth (q : κ → ℝ) (α β : ℝ) (hz : Regular a b c z) :
    ContDiffAt ℝ 2 (value q a b c α β) z := by
  refine ((ContDiffAt.sum fun i _ => contDiffAt_const.mul ?_).sub
    (contDiffAt_const.mul contDiffAt_fst)).sub (contDiffAt_const.mul contDiffAt_snd)
  exact ((smooth_L (a i) (b i) (c i) hz.1 hz.2.1).sqrt (hz.2.2 i).ne').inv
    (Real.sqrt_pos.mpr (hz.2.2 i)).ne'

private theorem d1 (d : HasDerivAt g v t) :
    HasDerivAt (fun s => (g s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t d

private theorem d2 (d : HasDerivAt g v t) :
    HasDerivAt (fun s => (g s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t d

theorem atom_deriv (a b c : ℝ) (d : HasDerivAt g v t) (ha : 0 < (g t).1)
    (hb : 0 < (g t).2) (hL : 0 < Wall.L a b c (g t).1 (g t).2) :
    HasDerivAt (fun s => Wall.phi a b c (g s).1 (g s).2) (atomSlope a b c (g t) v) t := by
  have dL := (((((d1 d).inv ha.ne').fun_pow 2).const_mul a).add
    ((((d2 d).inv hb.ne').fun_pow 2).const_mul b)).add_const c
  have ds := (dL.sqrt hL.ne').inv (Real.sqrt_pos.mpr hL).ne'
  refine ds.congr_deriv ?_
  unfold atomSlope Wall.phi Wall.L
  simp only [Pi.inv_apply, Pi.add_apply, div_eq_mul_inv, inv_pow]
  ring

theorem value_deriv (q : κ → ℝ) (α β : ℝ) (d : HasDerivAt g v t) (hz : Regular a b c (g t)) :
    HasDerivAt (value q a b c α β ∘ g) (slope q a b c α β (g t) v) t :=
  ((HasDerivAt.fun_sum fun i _ =>
    (atom_deriv _ _ _ d hz.1 hz.2.1 (hz.2.2 i)).const_mul (q i)).sub
      ((d1 d).const_mul α)).sub ((d2 d).const_mul β)

theorem fderiv_value (q : κ → ℝ) (α β : ℝ) (hz : Regular a b c z) (v : Param) :
    fderiv ℝ (value q a b c α β) z v = slope q a b c α β z v := by
  have hz' : Regular a b c (z + (0 : ℝ) • v) := by simpa
  have d := ((smooth q α β hz').differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
    (f := fun t : ℝ => z + t • v) 0 (Local.along z v 0)
  simpa using d.unique (value_deriv q α β (Local.along z v 0) hz')

theorem slope_deriv (q : κ → ℝ) (α β : ℝ) (d : HasDerivAt g v t) (hz : Regular a b c (g t)) :
    HasDerivAt (fun s => slope q a b c α β (g s) v)
      (hessForm q a b c (g t).1 (g t).2 v.1 v.2) t := by
  refine ((HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul (q i) ?_).sub_const
    (α * v.1)).sub_const (β * v.2)
  have dp := (atom_deriv _ _ _ d hz.1 hz.2.1 (hz.2.2 i)).fun_pow 3
  have da := ((((d1 d).inv hz.1.ne').fun_pow 3).const_mul (a i)).mul dp
  have db := ((((d2 d).inv hz.2.1.ne').fun_pow 3).const_mul (b i)).mul dp
  refine ((da.mul_const v.1).add (db.mul_const v.2)).congr_deriv ?_
  unfold atomSlope
  simp only [Pi.inv_apply, div_eq_mul_inv, inv_pow]
  ring

/-- The quadratic form in the kernel certificate is the actual second derivative. -/
theorem hess_value (q : κ → ℝ) (α β : ℝ) (hz : Regular a b c z) (v : Param) :
    Local.hess (value q a b c α β) z v v = hessForm q a b c z.1 z.2 v.1 v.2 := by
  have hz' : Regular a b c (z + (0 : ℝ) • v) := by simpa
  have D := Local.slope_deriv (x := z) (v := v) (t := 0) (smooth q α β hz') v
  have ne : ∀ᶠ t in 𝓝 (0 : ℝ), Regular a b c (z + t • v) :=
    (Local.along z v 0).continuousAt.eventually (regular_near hz')
  have eq : (fun t : ℝ => fderiv ℝ (value q a b c α β) (z + t • v) v) =ᶠ[𝓝 0]
      fun t => slope q a b c α β (z + t • v) v := by
    filter_upwards [ne] with t ht using fderiv_value q α β ht v
  have h := eq.deriv_eq
  rw [D.deriv, (slope_deriv q α β (Local.along z v 0) hz').deriv] at h
  simpa using h

theorem weak_of_localMax {f : Param → ℝ} (hs : ContDiffAt ℝ 2 f z) (hx : IsLocalMax f z) :
    Weak f z :=
  ⟨hx.fderiv_eq_zero, Local.hess_nonpos hs hx⟩

theorem weak_congr {f h : Param → ℝ} (hx : Weak f z) (e : f =ᶠ[𝓝 z] h) : Weak h z := by
  unfold Weak Local.hess
  rw [← e.fderiv_eq, ← (e.fderiv (𝕜 := ℝ)).fderiv_eq]
  exact hx

theorem nondegenerate_congr {f h : Param → ℝ} (hx : Local.NondegenerateLocalMax f z)
    (e : f =ᶠ[𝓝 z] h) : Local.NondegenerateLocalMax h z := by
  refine ⟨hx.1.congr e, fun v hv => ?_⟩
  obtain ⟨w, hw⟩ := hx.2 v hv
  refine ⟨w, ?_⟩
  rw [iteratedFDeriv_two_apply, ← (e.fderiv (𝕜 := ℝ)).fderiv_eq]
  rwa [iteratedFDeriv_two_apply] at hw

theorem critical_a (hz : Regular a b c z) (crit : fderiv ℝ (value q a b c α β) z = 0) :
    ∑ i, q i * (a i * (z.1⁻¹) ^ 3 * Wall.phi (a i) (b i) (c i) z.1 z.2 ^ 3) = α := by
  have h := fderiv_value q α β hz (1, 0)
  rw [crit] at h
  simpa only [slope, atomSlope, mul_zero, mul_one, add_zero, sub_zero,
    zero_apply, eq_comm (a := (0 : ℝ)), sub_eq_zero] using h

theorem critical_b (hz : Regular a b c z) (crit : fderiv ℝ (value q a b c α β) z = 0) :
    ∑ i, q i * (b i * (z.2⁻¹) ^ 3 * Wall.phi (a i) (b i) (c i) z.1 z.2 ^ 3) = β := by
  have h := fderiv_value q α β hz (0, 1)
  rw [crit] at h
  simpa only [slope, atomSlope, mul_zero, mul_one, zero_add, sub_zero,
    zero_apply, eq_comm (a := (0 : ℝ)), sub_eq_zero] using h

/-- No other regular point with zero derivative and seminegative Hessian exists. -/
theorem unique_weak (hq : ∀ i, 0 ≤ q i) (hz : Regular a b c z) (hz' : Regular a b c z')
    (mx : Local.NondegenerateLocalMax (value q a b c α β) z)
    (weak : Weak (value q a b c α β) z') : z = z' := by
  by_contra h
  have d := mx.1.fderiv_eq_zero
  apply no_second_maximum q a b c hq hz.1 hz.2.1 hz'.1 hz'.2.1 h hz.2.2 hz'.2.2
    ((critical_a hz d).trans (critical_a hz' weak.1).symm)
    ((critical_b hz d).trans (critical_b hz' weak.1).symm)
  · intro x y hxy
    have hv := Local.hess_neg (smooth q α β hz) mx (x, y) hxy
    rwa [hess_value q α β hz] at hv
  · intro x y
    have hv := weak.2 (x, y)
    rwa [hess_value q α β hz'] at hv

/-- One nondegenerate local maximum excludes all other regular local maxima. -/
theorem unique (hq : ∀ i, 0 ≤ q i) (hz : Regular a b c z) (hz' : Regular a b c z')
    (mx : Local.NondegenerateLocalMax (value q a b c α β) z)
    (mx' : IsLocalMax (value q a b c α β) z') : z = z' :=
  unique_weak hq hz hz' mx (weak_of_localMax (smooth q α β hz') mx')

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Cone
