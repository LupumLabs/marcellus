import Navier.Analysis.ShearColumnLadder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# A real signed adjoint ladder for arbitrary roll strength

The unknown in the fixed point space is
(1 + j²)² exp(-M t) qⱼ(t) for every signed integer j. The weight ratio
is at most 9 on each edge. Taking M = 1 + 36 k exp T makes both neighbours
together cost at most one half in the uniform norm. No Fourier cut or
smallness condition on k or T enters the construction.
-/

namespace Navier.Shear.Nonlinear.Column

open Real Set
open scoped BoundedContinuousFunction NNReal

set_option autoImplicit false
noncomputable section

namespace RollHeat

variable {k T t : ℝ}

private abbrev Space (T : ℝ) := ℤ →ᵇ Icc (0 : ℝ) T →ᵇ ℝ

private def weight (j : ℤ) : ℝ := (1 + (j:ℝ)^2)^2
private def boost (k T : ℝ) : ℝ := 1 + 36 * k * exp T
private def rate (k T : ℝ) (j : ℤ) := boost k T + (j:ℝ)^2

private theorem pos (j : ℤ) : 0 < weight j := by unfold weight; positivity

private theorem shift (j : ℤ) :
    weight j / weight (j+1) ≤ 9 ∧ weight j / weight (j-1) ≤ 9 := by
  rw [div_le_iff₀ (pos _), div_le_iff₀ (pos _)]
  unfold weight
  push_cast
  constructor
  · have h : 1 + (j:ℝ)^2 ≤ 3 * (1 + ((j:ℝ)+1)^2) := by
      linarith only [sq_nonneg (2*(j:ℝ)+3)]
    linarith only [pow_le_pow_left₀ (by positivity) h 2]
  have h : 1 + (j:ℝ)^2 ≤ 3 * (1 + ((j:ℝ)-1)^2) := by
    linarith only [sq_nonneg (2*(j:ℝ)-3)]
  linarith only [pow_le_pow_left₀ (by positivity) h 2]

private def eval (ht : 0 ≤ T) (f : Space T) (j : ℤ) (s : ℝ) :=
  f j (projIcc 0 T ht s)

private def src (ht : 0 ≤ T) (k : ℝ) (f : Space T) (j : ℤ) (s : ℝ) :=
  k * exp s * (weight j / weight (j+1) * eval ht f (j+1) s -
    weight j / weight (j-1) * eval ht f (j-1) s)

private theorem src_cont (ht : 0 ≤ T) (k : ℝ) (f : Space T) (j : ℤ) :
    Continuous (src ht k f j) := by
  have h (i : ℤ) : Continuous (eval ht f i) := (f i).continuous.comp continuous_projIcc
  unfold src
  fun_prop

private theorem src_norm (ht : 0 ≤ T) (hk : 0 ≤ k) (f : Space T) (j : ℤ)
    (h : t ∈ Icc 0 T) : |src ht k f j t| ≤ 18*k*exp T*‖f‖ := by
  have e (i : ℤ) : |eval ht f i t| ≤ ‖f‖ :=
    ((f i).norm_coe_le_norm _).trans (f.norm_coe_le_norm i)
  have a (i : ℤ) (b : weight j / weight i ≤ 9) :
      |weight j / weight i * eval ht f i t| ≤ 9 * ‖f‖ := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (pos j).le (pos i).le)]
    exact mul_le_mul b (e i) (abs_nonneg _) (by norm_num)
  unfold src
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ k*exp t)]
  have d := (abs_sub _ _).trans (add_le_add (a _ (shift j).1) (a _ (shift j).2))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h.2) hk) d
    (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

private theorem src_sub (ht : 0 ≤ T) (k : ℝ) (f g : Space T) (j : ℤ) (s : ℝ) :
    src ht k f j s - src ht k g j s = src ht k (f-g) j s := by
  simp only [src, eval, BoundedContinuousFunction.sub_apply]
  ring

/-- Closed scalar heat formula, with frozen neighbours beyond the two endpoints.
The formula defines differentiable functions on the whole real line. -/
private def step (ht : 0 ≤ T) (k : ℝ) (f : Space T) (j : ℤ) (s : ℝ) :=
  exp (-(rate k T j * s)) * ((if j = 1 then 4 else 0) +
    ∫ u in (0 : ℝ)..s, exp (rate k T j * u) * src ht k f j u)

private theorem step_d (ht : 0 ≤ T) (k : ℝ) (f : Space T) (j : ℤ) (s : ℝ) :
    HasDerivAt (step ht k f j)
      (-rate k T j * step ht k f j s + src ht k f j s) s := by
  have hc : Continuous fun u => exp (rate k T j * u) * src ht k f j u :=
    (by fun_prop : Continuous fun u => exp (rate k T j * u)).mul (src_cont ht k f j)
  have di := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ((((hasDerivAt_id' s).const_mul (rate k T j)).neg.exp).mul
    (di.const_add (if j = 1 then 4 else 0))).congr_deriv ?_
  unfold step
  have h : exp (-(rate k T j * s)) * exp (rate k T j * s) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  simp only [Pi.neg_apply]
  linarith only [congrArg (fun z => z * src ht k f j s) h]

private theorem barrier {x g : ℝ → ℝ} {B D : ℝ}
    (dx : ∀ s ∈ Icc 0 T, HasDerivAt x (-D * x s + g s) s)
    (hg : ∀ s ∈ Icc 0 T, g s ≤ D*B) (hi : x 0 ≤ B) (h : t ∈ Icc 0 T) : x t ≤ B := by
  let F := fun s => exp (D*s) * (x s - B)
  have cap : F t ≤ F 0 := by
    apply LadderPath.dec h.1
    intro s hs
    have hm : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans h.2⟩
    refine ⟨_, (((hasDerivAt_id' s).const_mul D).exp).mul ((dx s hm).sub_const B), ?_⟩
    linarith only [mul_le_mul_of_nonneg_left (hg s hm) (exp_pos (D*s)).le]
  have endpt : F t ≤ 0 := cap.trans (by simpa [F] using hi)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right endpt (exp_pos _))

private theorem abs_barrier {x g : ℝ → ℝ} {B D : ℝ}
    (dx : ∀ s ∈ Icc 0 T, HasDerivAt x (-D * x s + g s) s)
    (hg : ∀ s ∈ Icc 0 T, |g s| ≤ D*B) (hi : |x 0| ≤ B) (h : t ∈ Icc 0 T) :
    |x t| ≤ B := by
  rw [abs_le, neg_le]
  refine ⟨barrier (x := fun s => -x s) (g := fun s => -g s) (D := D) ?_
    (fun s hs => (neg_le_abs _).trans (hg s hs)) ((neg_le_abs _).trans hi) h,
    barrier dx (fun s hs => (le_abs_self _).trans (hg s hs)) ((le_abs_self _).trans hi) h⟩
  exact fun s hs => (dx s hs).neg.congr_deriv (by ring)

private theorem step_le (ht : 0 ≤ T) (hk : 0 ≤ k) (f : Space T) (j : ℤ) (h : t ∈ Icc 0 T) :
    |step ht k f j t| ≤ 4 + ‖f‖ := by
  apply abs_barrier (g := src ht k f j) (D := rate k T j) (fun s _ => step_d ht k f j s) _ _ h
  · intro s hs
    refine (src_norm ht hk f j hs).trans ?_
    unfold rate boost
    linarith only [norm_nonneg f, sq_nonneg (j:ℝ), mul_nonneg (sq_nonneg (j:ℝ)) (norm_nonneg f),
      mul_nonneg hk (exp_pos T).le, show 0 ≤ k * exp T * ‖f‖ by positivity]
  · simp only [step, mul_zero, neg_zero, exp_zero, intervalIntegral.integral_same, add_zero,
      one_mul]
    split <;> norm_num ; linarith only [norm_nonneg f]

private theorem step_dist (ht : 0 ≤ T) (hk : 0 ≤ k) (f g : Space T) (j : ℤ)
    (h : t ∈ Icc 0 T) : |step ht k f j t - step ht k g j t| ≤ 1/2 * ‖f-g‖ := by
  apply abs_barrier (x := fun s => step ht k f j s - step ht k g j s)
    (g := src ht k (f-g) j) (D := rate k T j) _ _ _ h
  · intro s _
    refine ((step_d ht k f j s).sub (step_d ht k g j s)).congr_deriv ?_
    rw [← src_sub]
    ring
  · intro s hs
    refine (src_norm ht hk (f-g) j hs).trans ?_
    unfold rate boost
    linarith only [norm_nonneg (f-g), mul_nonneg (sq_nonneg (j:ℝ)) (norm_nonneg (f-g))]
  · simp [step]

private def update (ht : 0 ≤ T) (hk : 0 ≤ k) (f : Space T) : Space T :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun j => BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : Icc (0 : ℝ) T => step ht k f j t)
      ((continuous_iff_continuousAt.mpr fun t =>
        (step_d ht k f j t).continuousAt).comp continuous_subtype_val)
      (4 + ‖f‖) (fun t => step_le ht hk f j t.property))
    (4 + ‖f‖) (fun j => (BoundedContinuousFunction.norm_le (by positivity)).mpr
      fun t => step_le ht hk f j t.property)

private theorem contraction (ht : 0 ≤ T) (hk : 0 ≤ k) :
    ContractingWith (⟨1/2, by norm_num⟩ : ℝ≥0) (update ht hk) := by
  refine ⟨show (1:ℝ)/2 < 1 by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖update ht hk f - update ht hk g‖ ≤ (1:ℝ)/2 * ‖f-g‖
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun j =>
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t => ?_
  exact step_dist ht hk f g j t.property

private def recover (ht : 0 ≤ T) (k : ℝ) (f : Space T) (j : ℤ) (s : ℝ) :=
  exp (boost k T * s) * step ht k f j s / weight j

private theorem recover_seed (ht : 0 ≤ T) (k : ℝ) (f : Space T) (j : ℤ) :
    recover ht k f j 0 = if j = 1 then 1 else 0 := by
  by_cases h : j = 1
  · subst j
    norm_num [recover, boost, step, weight]
  simp [recover, step, h]

private theorem recover_d (ht : 0 ≤ T) (k : ℝ) (f : Space T) (j : ℤ) (s : ℝ) :
    HasDerivAt (recover ht k f j) (-(j:ℝ)^2 * recover ht k f j s +
      exp (boost k T * s) * src ht k f j s / weight j) s := by
  refine (((((hasDerivAt_id' s).const_mul (boost k T)).exp).mul
    (step_d ht k f j s)).div_const (weight j)).congr_deriv ?_
  unfold recover rate
  ring

private theorem eval_fixed (ht : 0 ≤ T) (hk : 0 ≤ k) {f : Space T}
    (fixed : update ht hk f = f) (h : t ∈ Icc 0 T) (j : ℤ) :
    eval ht f j t = step ht k f j t := by
  rw [eval, projIcc_of_mem _ h]
  exact (congrArg (fun g : Space T => g j ⟨t,h⟩) fixed).symm

private theorem row (ht : 0 ≤ T) (k : ℝ) {f : Space T} {v : ℤ → ℝ → ℝ}
    (trace : ∀ i, v i t = exp (boost k T * t) * eval ht f i t / weight i)
    {j : ℤ} (inside : v j = recover ht k f j) :
    HasDerivAt (v j) (-(j:ℝ)^2 * v j t + k * exp t * (v (j+1) t - v (j-1) t)) t := by
  rw [inside]
  refine (recover_d ht k f j t).congr_deriv ?_
  rw [trace (j+1), trace (j-1)]
  unfold src
  have a := pos j
  have b := pos (j+1)
  have c := pos (j-1)
  field_simp

private def cap (k T : ℝ) (f : Space T) := exp (boost k T * T) * ‖f‖

private theorem boost_le (hk : 0 ≤ k) (h : t ∈ Icc 0 T) :
    exp (boost k T * t) ≤ exp (boost k T * T) :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 (by unfold boost; positivity))

private theorem value (ht : 0 ≤ T) (hk : 0 ≤ k) {f : Space T}
    (fixed : update ht hk f = f) (h : t ∈ Icc 0 T) (j : ℤ) :
    |recover ht k f j t| ≤ cap k T f / weight j := by
  have hf : |eval ht f j t| ≤ ‖f‖ := ((f j).norm_coe_le_norm _).trans (f.norm_coe_le_norm j)
  rw [recover, ← eval_fixed ht hk fixed h, abs_div, abs_mul,
    abs_of_pos (pos j), abs_of_pos (exp_pos _)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (boost_le hk h) hf (abs_nonneg _) (exp_pos _).le) (pos _).le

private theorem derivative (ht : 0 ≤ T) (hk : 0 ≤ k) {f : Space T}
    (fixed : update ht hk f = f) (h : t ∈ Icc 0 T) (j : ℤ) :
    |deriv (recover ht k f j) t| ≤ (1 + 18*k*exp T) * cap k T f / (1 + (j:ℝ)^2) := by
  have hsrc : |exp (boost k T * t) * src ht k f j t / weight j| ≤
      18*k*exp T * cap k T f / weight j := by
    rw [abs_div, abs_mul, abs_of_pos (pos j), abs_of_pos (exp_pos _)]
    apply div_le_div_of_nonneg_right _ (pos j).le
    refine (mul_le_mul (boost_le hk h) (src_norm ht hk f j h) (abs_nonneg _)
      (exp_pos _).le).trans ?_
    unfold cap
    exact le_of_eq (by ring)
  rw [(recover_d ht k f j t).deriv]
  have hd : |-(j:ℝ)^2 * recover ht k f j t| ≤ (j:ℝ)^2 * (cap k T f / weight j) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (j:ℝ))]
    exact mul_le_mul_of_nonneg_left (value ht hk fixed h j) (sq_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add hd hsrc).trans ?_)
  unfold weight
  have hc : 0 ≤ cap k T f := by unfold cap; positivity
  field_simp
  linarith only [hc, show 0 ≤ (j:ℝ)^2 * k * exp T * cap k T f by positivity]

/-- Orthogonal coordinate projection is also nonexpansive in the weighted
supremum norm used by the heat iteration. -/
private def keepInterior (n : ℕ) (f : Space T) : Space T :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun j : ℤ => if |j| < (n:ℤ) then f j else 0) ‖f‖ (by
      intro j
      split
      · exact f.norm_coe_le_norm j
      · simp)

private theorem cut_contraction (ht : 0 ≤ T) (hk : 0 ≤ k) (n : ℕ) :
    ContractingWith (⟨1/2, by norm_num⟩ : ℝ≥0) (keepInterior n ∘ update ht hk) := by
  refine ⟨(contraction ht hk).1, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  refine le_trans ?_ ((contraction ht hk).2.dist_le_mul f g)
  rw [dist_eq_norm, dist_eq_norm]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun j => ?_
  have bound := (update ht hk f - update ht hk g).norm_coe_le_norm j
  change ‖(if |j| < (n:ℤ) then update ht hk f j else 0) -
    (if |j| < (n:ℤ) then update ht hk g j else 0)‖ ≤ _
  split
  · exact bound
  · simp

end RollHeat

open RollHeat

/-- Exact Galerkin evolution, padded by zero at and beyond the boundary. -/
theorem roll_cut_exists {T k : ℝ} (ht : 0 ≤ T) (hk : 0 ≤ k) (n : ℕ) :
    ∃ v : ℤ → ℝ → ℝ, (∀ i, Continuous (v i)) ∧
      (∀ i, ¬ |i| < (n:ℤ) → ∀ t, v i t = 0) ∧
      (∀ i, |i| < (n:ℤ) → v i 0 = if i = 1 then 1 else 0) ∧
      (∀ i, |i| < (n:ℤ) → ∀ s ∈ Icc 0 T, HasDerivAt (v i)
        (-(i:ℝ)^2 * v i s + k*exp s*(v (i+1) s - v (i-1) s)) s) := by
  let f := (cut_contraction ht hk n).fixedPoint (keepInterior n ∘ update ht hk)
  have fixed : keepInterior n (update ht hk f) = f := (cut_contraction ht hk n).fixedPoint_isFixedPt
  let v := fun i : ℤ => if |i| < (n:ℤ) then recover ht k f i else fun _ => 0
  refine ⟨v, ?_, fun i hi t => by simp [v, hi], fun i hi => by
    simpa only [v, if_pos hi] using recover_seed ht k f i, ?_⟩
  · intro i
    unfold v
    split
    · exact continuous_iff_continuousAt.mpr fun t => (recover_d ht k f i t).continuousAt
    · exact continuous_const
  intro j hj t h
  refine row ht k (f := f) (fun i => ?_) (if_pos hj)
  have atRow := (congrArg (fun g : Space T => g i ⟨t,h⟩) fixed).symm
  change f i ⟨t,h⟩ = (if |i| < (n:ℤ) then update ht hk f i else 0) ⟨t,h⟩ at atRow
  rw [eval, projIcc_of_mem _ h, atRow]
  unfold v
  split
  · rfl
  · simp

/-- Existence at every nonnegative coupling, with uniform spatial decay of both
the coefficients and their derivatives on the entire closed observation slab. -/
theorem roll_exists {T k : ℝ} (hT : 0 ≤ T) (hk : 0 ≤ k) :
    ∃ (q : ℤ → ℝ → ℝ) (A : ℝ), 0 ≤ A ∧
      (∀ j, q j 0 = if j = 1 then 1 else 0) ∧
      (∀ j t, t ∈ Icc 0 T → HasDerivAt (q j)
        (-(j:ℝ)^2 * q j t + k*exp t*(q (j+1) t - q (j-1) t)) t) ∧
      (∀ j t, t ∈ Icc 0 T → |q j t| ≤ A / (1 + (j:ℝ)^2)^2) ∧
      (∀ j t, t ∈ Icc 0 T → |deriv (q j) t| ≤ A / (1 + (j:ℝ)^2)) := by
  let f := (contraction hT hk).fixedPoint (update hT hk)
  have fix : update hT hk f = f := (contraction hT hk).fixedPoint_isFixedPt
  have hc : 0 ≤ cap k T f := by unfold cap; positivity
  refine ⟨recover hT k f, (1 + 18*k*exp T) * cap k T f, by positivity,
    recover_seed hT k f, fun j _ h => row hT k
      (fun i => by rw [eval_fixed hT hk fix h]; rfl) rfl, ?_,
    fun j _ h => derivative hT hk fix h j⟩
  intro j t h
  refine (value hT hk fix h j).trans (div_le_div_of_nonneg_right ?_ (pos j).le)
  exact le_mul_of_one_le_left hc (le_add_of_nonneg_right (by positivity))

end
end Navier.Shear.Nonlinear.Column

/-- info: 'Navier.Shear.Nonlinear.Column.roll_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.roll_exists

/-- info: 'Navier.Shear.Nonlinear.Column.roll_cut_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.roll_cut_exists
