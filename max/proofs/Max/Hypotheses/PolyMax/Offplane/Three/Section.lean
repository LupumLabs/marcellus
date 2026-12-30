import Max.Hypotheses.PolyMax.Lone.Dual.Chord
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Own
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-! # Sections of the triangle: the minimum along a path

A chord of a chart is a path of points of the plane of three sites whose
inverse distances from the sites lie in a plane of a fixed kind. The
comparison of the two ends of a chord asks one thing of each point of
the path: the potential of the charges of the point, which is 1 at the
point, is at least 1 along the path near the point. This file derives
that from the second derivative.

The sites are not on one line. Let a be the velocity of a path at a time
t at which it is at the point of the parameter x. Write λᵢ for the
weights of x, rᵢ for the distances of the point from the sites, nᵢ for
the unit vectors from the sites to the point and Π for the power. The
field is minus the gradient of the potential. Minus the derivative at
the point of the field of the own charges, paired twice with a, is
(3 Σ λᵢ ⟪nᵢ, a⟫² − ‖a‖²) / Π (`Section.hessian`). If
‖a‖² < 3 Σ λᵢ ⟪nᵢ, a⟫², the potential of the own charges is at least 1
along the path near t (`Section.own`). The path need only be
differentiable at t, and x need only have positive weights: x may lie
outside the region, where `Triangle.own` applies, since the inequality
is asked of the velocity alone.

The general statements are the expansion of order two of a function
whose derivative is differentiable at a point (`Section.taylor`) and the
test of the second derivative along a path through a critical point
(`Section.min_along`).

So the chords of `Triangle.central` and `Triangle.parallel` need not
stay in the region. Call a time of a path of parameters fit when the
parameter is in the region, or has positive weights and the inequality
on the velocity of the point holds (`Section.Fit`). Let a continuous
path join two points of the closure of the region, fit at every time
between, and let the inverse distances of its points be
O + σ t (A + t B) with σ positive and continuous and no coordinate of O
positive, or A + t B + φ t D with φ continuous, no coordinate of D
negative and one positive. Then
the inequality of `Triangle.Edge` holds for the ends (`Section.central`,
`Section.parallel`).

The library does not prove the inequality on the velocity for the chords
of any chart, and it exhibits such a chord for no pair of parameters.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Section

open Electrostatics Filter Topology Asymptotics Finset Triangle
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

section Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
  {f' : E → E →L[ℝ] ℝ} {f'' : E →L[ℝ] E →L[ℝ] ℝ} {x a : E}

/-- Let f have derivative f' near x and f' have derivative f'' at x. Then f (x + d) is
f x + f' x d + f'' d d / 2 up to a term negligible against the square of the norm of d. -/
theorem taylor (hf : ∀ᶠ z in 𝓝 x, HasFDerivAt f (f' z) z) (hf' : HasFDerivAt f' f'' x) :
    (fun d => f (x + d) - f x - f' x d - 1 / 2 * f'' d d) =o[𝓝 0] fun d : E => ‖d‖ ^ 2 := by
  have symm (v w : E) : f'' v w = f'' w v :=
    second_derivative_symmetric_of_eventually hf hf' v w
  rw [isLittleO_iff]
  intro ε hε
  have lo := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf').def hε
  have near : ∀ᶠ d in 𝓝 (0 : E), HasFDerivAt f (f' (x + d)) (x + d) :=
    ((continuous_const.add continuous_id).tendsto' (0 : E) x (add_zero x)).eventually hf
  obtain ⟨δ,δpos,hδ⟩ := Metric.eventually_nhds_iff_ball.mp (lo.and near)
  filter_upwards [Metric.ball_mem_nhds (0 : E) δpos] with d hd
  have sub : Metric.closedBall (0 : E) ‖d‖ ⊆ Metric.ball 0 δ := fun e he =>
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp he).trans_lt (mem_ball_zero_iff.mp hd))
  have der (e : E) (he : e ∈ Metric.closedBall (0 : E) ‖d‖) :
      HasFDerivWithinAt (fun e => f (x + e) - f x - f' x e - 1 / 2 * f'' e e)
        (f' (x + e) - f' x - f'' e) (Metric.closedBall 0 ‖d‖) e := by
    have h1 : HasFDerivAt (fun e => f (x + e)) (f' (x + e)) e :=
      (hasFDerivAt_comp_add_left x).mpr (hδ e (sub he)).2
    have h3 : HasFDerivAt (fun e => f'' e e)
        ((f'' e).comp (ContinuousLinearMap.id ℝ E) + f''.flip e) e :=
      f''.hasFDerivAt.clm_apply (hasFDerivAt_id e)
    refine ((((h1.sub_const (f x)).sub (f' x).hasFDerivAt).sub
      (h3.const_mul (1 / 2))).congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp only [sub_apply,smul_apply,add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.flip_apply,smul_eq_mul,symm v e]
    ring
  have bound (e : E) (he : e ∈ Metric.closedBall (0 : E) ‖d‖) :
      ‖f' (x + e) - f' x - f'' e‖ ≤ ε * ‖d‖ :=
    (hδ e (sub he)).1.trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp he) hε.le)
  have h := (convex_closedBall (0 : E) ‖d‖).norm_image_sub_le_of_norm_hasFDerivWithin_le der
    bound (Metric.mem_closedBall_self (norm_nonneg d))
    (mem_closedBall_zero_iff.mpr le_rfl)
  simp only [add_zero,sub_self,map_zero,mul_zero,sub_zero] at h
  rw [Real.norm_eq_abs (‖d‖ ^ 2),abs_of_nonneg (sq_nonneg _)]
  calc _ ≤ ε * ‖d‖ * ‖d‖ := h
    _ = ε * ‖d‖ ^ 2 := by ring

/-- Let f have derivative f' near x and f' have derivative f'' at x, with f' x = 0 and
f'' a a positive. Along a path that is at x at time t with velocity a there, f is at least
f x near t. -/
theorem min_along (hf : ∀ᶠ z in 𝓝 x, HasFDerivAt f (f' z) z) (hf' : HasFDerivAt f' f'' x)
    (crit : f' x = 0) (pos : 0 < f'' a a) {y : ℝ → E} {t : ℝ} (hy : HasDerivAt y a t)
    (hx : y t = x) : ∀ᶠ r in 𝓝 t, f (y t) ≤ f (y r) := by
  have big : (fun r => y r - x) =O[𝓝 t] fun r => r - t := hx ▸ hy.isBigO_sub
  have small : (fun r => y r - x - (r - t) • a) =o[𝓝 t] fun r => r - t :=
    hx ▸ hasDerivAt_iff_isLittleO.mp hy
  have tend : Tendsto (fun r => y r - x) (𝓝 t) (𝓝 0) := by
    have h := hy.continuousAt.tendsto.sub_const x
    rwa [hx,sub_self] at h
  have quad : (fun r => ‖y r - x‖ ^ 2) =O[𝓝 t] fun r => (r - t) ^ 2 := big.norm_left.pow 2
  have rest := ((taylor hf hf').comp_tendsto tend).trans_isBigO quad
  have line : (fun r => (r - t) • a) =O[𝓝 t] fun r => r - t :=
    IsBigO.of_bound ‖a‖ (Eventually.of_forall fun r => by rw [norm_smul,mul_comm])
  have two (u v : ℝ → E) : (fun r => f'' (u r) (v r)) =O[𝓝 t] fun r => ‖u r‖ * ‖v r‖ :=
    IsBigO.of_bound ‖f''‖ (Eventually.of_forall fun r => by
      rw [norm_mul,norm_norm,norm_norm,← mul_assoc]
      exact f''.le_opNorm₂ _ _)
  have e1 := (two (fun r => y r - x - (r - t) • a) fun r => y r - x).trans_isLittleO
    (small.norm_left.mul_isBigO big.norm_left)
  have e2 := (two (fun r => (r - t) • a) fun r => y r - x - (r - t) • a).trans_isLittleO
    (line.norm_left.mul_isLittleO small.norm_left)
  have form : (fun r => f'' (y r - x) (y r - x) - (r - t) ^ 2 * f'' a a) =o[𝓝 t]
      fun r => (r - t) * (r - t) := by
    refine (e1.add e2).congr_left fun r => ?_
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
    ring
  have total : (fun r => f (y r) - f x - 1 / 2 * (r - t) ^ 2 * f'' a a) =o[𝓝 t]
      fun r => (r - t) ^ 2 := by
    have h := rest.add ((form.const_mul_left (1 / 2)).congr_right fun r => (sq (r - t)).symm)
    refine h.congr_left fun r => ?_
    simp only [Function.comp_apply,add_sub_cancel,crit,zero_apply]
    ring
  filter_upwards [total.def (show 0 < f'' a a / 4 by positivity)] with r hr
  rw [hx]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (r - t))] at hr
  have low := (abs_le.mp hr).1
  nlinarith [mul_nonneg pos.le (sq_nonneg (r - t))]

end Path

variable {s : Fin 3 → Space} {x : ℝ × ℝ} {a : Space}

/-- The derivative of the field of the own charges at the point, paired with a direction
twice and negated, is three times the sum of the weights times the squared components of the
direction along the unit vectors from the sites, minus the squared norm of the direction, all
divided by the power. -/
theorem hessian (hP : power s x ≠ 0) (ax : ∀ i, point s x ≠ s i) (a : Space) :
    -⟪jacobian s (charge s x) (point s x) a, a⟫ =
      (3 * ∑ i, weights x i * ⟪point s x - s i, a⟫ ^ 2 / dist (point s x) (s i) ^ 2 -
        ‖a‖ ^ 2) / power s x := by
  have term (i : Fin 3) : charge s x i / dist (point s x) (s i) ^ 3 * ‖a‖ ^ 2 -
      3 * charge s x i / dist (point s x) (s i) ^ 5 * ⟪point s x - s i, a⟫ *
        ⟪point s x - s i, a⟫ = (weights x i * ‖a‖ ^ 2 -
          3 * (weights x i * ⟪point s x - s i, a⟫ ^ 2 / dist (point s x) (s i) ^ 2)) /
            power s x := by
    have h := dist_ne_zero.mpr (ax i)
    rw [charge]
    field_simp
  rw [jacobian_apply,sum_inner]
  simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  simp only [← inner_sub_left,term]
  rw [← sum_div,sum_sub_distrib,← sum_mul,weights_sum,← mul_sum]
  ring

/-- Let the sites be not on one line and x have positive weights, and let a path be at the
point of x at time t with velocity a there. If the squared norm of a is less than three times
the sum of the weights times the squared components of a along the unit vectors from the
sites, the potential of the charges of x is at least 1 along the path near t. -/
theorem own (line : ¬Collinear ℝ (Set.range s)) (hx : ∀ i, 0 < weights x i)
    (pos : ‖a‖ ^ 2 <
      3 * ∑ i, weights x i * ⟪point s x - s i, a⟫ ^ 2 / dist (point s x) (s i) ^ 2)
    {y : ℝ → Space} {t : ℝ} (hy : HasDerivAt y a t) (ht : y t = point s x) :
    ∀ᶠ r in 𝓝 t, 1 ≤ Kelvin.potential s (charge s x) (y r) := by
  have ax := away line hx
  have hP := power_pos_of_pos line hx
  have near : ∀ᶠ w in 𝓝 (point s x), ∀ i, w ≠ s i :=
    eventually_all.mpr fun i => isOpen_ne.mem_nhds (ax i)
  have hf : ∀ᶠ w in 𝓝 (point s x), HasFDerivAt (Kelvin.potential s (charge s x))
      (-innerSL ℝ (field s (charge s x) w)) w := near.mono fun w hw => by
    have smooth : ContDiffAt ℝ 2 (Kelvin.potential s (charge s x)) w :=
      ContDiffAt.sum fun i _ => contDiffAt_const.div
        (contDiffAt_id.dist ℝ contDiffAt_const (hw i)) (dist_ne_zero.mpr (hw i))
    rw [← fderiv_kelvin_potential hw]
    exact (smooth.differentiableAt (by norm_num)).hasFDerivAt
  have hf' : HasFDerivAt (fun w => -innerSL ℝ (field s (charge s x) w))
      ((-innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).comp
        (jacobian s (charge s x) (point s x))) (point s x) :=
    (-innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).hasFDerivAt.comp (point s x)
      (hasStrictFDerivAt_field ax).hasFDerivAt
  have crit : -innerSL ℝ (field s (charge s x) (point s x)) = 0 := by
    rw [(equilibrium line hx).2,map_zero,neg_zero]
  have h := min_along hf hf' crit
    (show 0 < -⟪jacobian s (charge s x) (point s x) a, a⟫ by
      rw [hessian hP.ne' ax]
      exact div_pos (by linarith) hP) hy ht
  rwa [ht,Triangle.unit hP.ne'] at h

variable {γ : ℝ → ℝ × ℝ} {A B : Fin 3 → ℝ} {v : Space} {b : ℝ}

/-- The power is positive along a path that joins two points of the closure of the region
with positive weights in between. -/
private theorem live (line : ¬Collinear ℝ (Set.range s)) (start : γ 0 ∈ closure (region s))
    (stop : γ 1 ∈ closure (region s))
    (inside : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i, 0 < weights (γ t) i) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < power s (γ t) := by
  rcases eq_or_lt_of_le ht.1 with e | l
  · rw [← e]
    exact power_pos line start
  rcases eq_or_lt_of_le ht.2 with e | r
  · rw [e]
    exact power_pos line stop
  exact power_pos_of_pos line (inside t ⟨l,r⟩)

/-- The charges are continuous along such a path. -/
private theorem charges (line : ¬Collinear ℝ (Set.range s))
    (path : ContinuousOn γ (Set.Icc 0 1)) (start : γ 0 ∈ closure (region s))
    (stop : γ 1 ∈ closure (region s))
    (inside : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i, 0 < weights (γ t) i) (i : Fin 3) :
    ContinuousOn (fun t => charge s (γ t) i) (Set.Icc 0 1) :=
  (cont_charge (S := γ '' Set.Icc 0 1) (fun x hx => by
    obtain ⟨t,ht,rfl⟩ := hx
    exact (live line start stop inside ht).ne') i).comp path
      fun t ht => Set.mem_image_of_mem γ ht

/-- With positive weights the charges are positive. -/
private theorem charge_pos (line : ¬Collinear ℝ (Set.range s)) (hx : ∀ i, 0 < weights x i)
    (i : Fin 3) : 0 < charge s x i :=
  div_pos (mul_pos (hx i) (pow_pos (dist_pos.mpr (away line hx i)) 3))
    (power_pos_of_pos line hx)

/-- A parameter is fit on a path at time t when it is in the region, or when its weights are
positive and the point of the path has at t a velocity whose squared norm is less than three
times the sum of the weights times its squared components along the unit vectors from the
sites. -/
def Fit (s : Fin 3 → Space) (γ : ℝ → ℝ × ℝ) (t : ℝ) : Prop :=
  γ t ∈ region s ∨ (∀ i, 0 < weights (γ t) i) ∧
    ∃ a : Space, HasDerivAt (fun r => point s (γ r)) a t ∧ ‖a‖ ^ 2 <
      3 * ∑ i, weights (γ t) i * ⟪point s (γ t) - s i, a⟫ ^ 2 /
        dist (point s (γ t)) (s i) ^ 2

/-- A fit parameter has positive weights. -/
private theorem Fit.pos {t : ℝ} (h : Fit s γ t) (i : Fin 3) : 0 < weights (γ t) i :=
  h.elim (fun r => r.1 i) fun r => r.1 i

/-- At a fit time of a path continuous there, the potential of the charges of the parameter
is at least 1 along the path nearby. -/
private theorem Fit.own {t : ℝ} (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, s i⟫ = b)
    (line : ¬Collinear ℝ (Set.range s)) (cont : ContinuousAt γ t) (h : Fit s γ t) :
    ∀ᶠ r in 𝓝 t, 1 ≤ Kelvin.potential s (charge s (γ t)) (point s (γ r)) := by
  rcases h with r | ⟨w,a,ha,lt⟩
  · exact cont.eventually (Triangle.own hv level line r)
  · exact Section.own line w lt ha rfl

/-- Let γ be a continuous path of parameters on [0, 1] between two points of the closure of
the region, fit at every time 0 < t < 1, along which the inverse distances of the point from
the sites are of the form O + σ t (A + t B), with σ positive and continuous and no coordinate
of O positive. Then the power of γ 0 is at most the sum of the weights of γ 0 times the
cubed distances of its point from the sites, divided by the distances of the point of γ 1. -/
theorem central {σ : ℝ → ℝ} {O : Fin 3 → ℝ} (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, s i⟫ = b)
    (line : ¬Collinear ℝ (Set.range s)) (path : ContinuousOn γ (Set.Icc 0 1))
    (start : γ 0 ∈ closure (region s)) (stop : γ 1 ∈ closure (region s))
    (fit : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Fit s γ t)
    (scale : ContinuousOn σ (Set.Icc 0 1)) (pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < σ t)
    (centre : ∀ i, O i ≤ 0)
    (chart : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      (dist (point s (γ t)) (s i))⁻¹ = O i + σ t * (A i + t * B i)) :
    power s (γ 0) ≤
      ∑ i, weights (γ 0) i * dist (point s (γ 0)) (s i) ^ 3 / dist (point s (γ 1)) (s i) := by
  have inside (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 3) := (fit t ht).pos i
  have h := Lone.Dual.Chord.central (y := fun t => point s (γ t))
    (q := fun t => charge s (γ t))
    (fun t ht => Triangle.unit (power_pos_of_pos line (inside t ht)).ne')
    (fun t ht => (fit t ht).own hv level line
      (path.continuousAt (Icc_mem_nhds ht.1 ht.2)))
    (charges line path start stop inside) scale pos
    (fun t ht => lt_of_le_of_lt (sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (charge_pos line (inside t ht) i).le (centre i))
      zero_lt_one) chart
  rwa [potential_charge,
    le_div_iff₀ (live line start stop inside (Set.left_mem_Icc.mpr zero_le_one)),
    one_mul] at h

/-- Let γ be a continuous path of parameters on [0, 1] between two points of the closure of
the region, fit at every time 0 < t < 1, along which the inverse distances of the point from
the sites are of the form A + t B + φ t D, with φ continuous, no coordinate of D negative and
one positive. Then the power of γ 0 is at most the sum of the weights of γ 0 times the cubed
distances of its point from the sites, divided by the distances of the point of γ 1. -/
theorem parallel {φ : ℝ → ℝ} {D : Fin 3 → ℝ} (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, s i⟫ = b)
    (line : ¬Collinear ℝ (Set.range s)) (path : ContinuousOn γ (Set.Icc 0 1))
    (start : γ 0 ∈ closure (region s)) (stop : γ 1 ∈ closure (region s))
    (fit : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Fit s γ t)
    (height : ContinuousOn φ (Set.Icc 0 1)) (direction : ∀ i, 0 ≤ D i)
    (some : ∃ i, 0 < D i)
    (chart : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      (dist (point s (γ t)) (s i))⁻¹ = A i + t * B i + φ t * D i) :
    power s (γ 0) ≤
      ∑ i, weights (γ 0) i * dist (point s (γ 0)) (s i) ^ 3 / dist (point s (γ 1)) (s i) := by
  obtain ⟨j,hj⟩ := some
  have inside (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 3) := (fit t ht).pos i
  have h := Lone.Dual.Chord.parallel (y := fun t => point s (γ t))
    (q := fun t => charge s (γ t))
    (fun t ht => Triangle.unit (power_pos_of_pos line (inside t ht)).ne')
    (fun t ht => (fit t ht).own hv level line
      (path.continuousAt (Icc_mem_nhds ht.1 ht.2)))
    (charges line path start stop inside) height
    (fun t ht => sum_pos' (fun i _ =>
      mul_nonneg (charge_pos line (inside t ht) i).le (direction i))
      ⟨j,mem_univ j,mul_pos (charge_pos line (inside t ht) j) hj⟩) chart
  rwa [potential_charge,
    le_div_iff₀ (live line start stop inside (Set.left_mem_Icc.mpr zero_le_one)),
    one_mul] at h

end

end Max.Hypotheses.PolyMax.Offplane.Section
