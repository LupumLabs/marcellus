import Navier.Analysis.PeakFrontier
import Navier.Analysis.TrialSelection
import Navier.Analysis.PeakCell
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Bounded operator derivatives do not control the acceleration of a peak

Use the polynomial map with rows (1 - 3t²/4, a t) and (0, b + t), where
a² + b² = 1. Its Gramian has gap a² at zero. The moving direction keeps
the log curvature exactly -1/2 as a tends to zero, while the third derivative
is 6b/a². The maximizing time has velocity 2 and acceleration 48b/a².
-/

namespace Navier.Analysis.PeakFrontier

open Filter Topology Set ReducedCurvature PeakCell InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def e (i : Fin 2) : Plane := EuclideanSpace.single i 1

private theorem unit (i : Fin 2) : ‖e i‖ = 1 := by simp [e]

private theorem coord (i : Fin 2) (x : Plane) : ⟪e i, x⟫_ℝ = x i := by
  simp [e, EuclideanSpace.inner_single_left]

private def P := rankOne ℝ (e 0) (e 0)
private def Q := rankOne ℝ (e 1) (e 1)
private def R := rankOne ℝ (e 0) (e 1) + rankOne ℝ (e 1) (e 0)

private def G (a b t : ℝ) :=
  (1 - 3 / 4 * t ^ 2) • P + (a * t) • rankOne ℝ (e 0) (e 1) + (b + t) • Q

private def D (a b : ℝ) := (2 * b) • Q + a • R
private def B (a : ℝ) := (-3 / 2 : ℝ) • P + (1 + a ^ 2) • Q
private def C (a : ℝ) := (-3 / 4 * a) • R

private def gram (a b t : ℝ) := P + b ^ 2 • Q + t • D a b + t ^ 2 • B a +
  t ^ 3 • C a + t ^ 4 • ((9 / 16 : ℝ) • P)

private def gain (a b t : ℝ) := ‖G a b t‖ ^ 2

private theorem gram_eq (a b t : ℝ) : gram a b t = (G a b t).adjoint * G a b t := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  fin_cases i <;> simp [gram, G, D, B, C, P, Q, R, e, EuclideanSpace.inner_single_left] <;> ring

private theorem form (a b t : ℝ) (x : Plane) :
    ⟪x, gram a b t x⟫_ℝ = ‖G a b t x‖ ^ 2 := by
  rw [gram_eq, mul_apply_eq_comp, adjoint_inner_right, real_inner_self_eq_norm_sq]

private theorem least (a b t : ℝ) :
    IsLeast {r : ℝ | ∀ x : Plane, ⟪x, gram a b t x⟫_ℝ ≤ r * ‖x‖ ^ 2} (gain a b t) := by
  constructor
  · intro x
    rw [form, gain, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((G a b t).le_opNorm x) 2
  intro r bound
  have pos : 0 ≤ r := by
    have h := bound (e 0)
    rw [form, unit, one_pow, mul_one] at h
    exact (sq_nonneg _).trans h
  apply (Real.le_sqrt (norm_nonneg _) pos).mp
  refine opNorm_le_of_unit_norm (Real.sqrt_nonneg _) fun x hx => ?_
  apply (Real.le_sqrt (norm_nonneg _) pos).mpr
  simpa only [form, hx, one_pow, mul_one] using bound x

private theorem analytic (a b t : ℝ) : AnalyticAt ℝ (gram a b) t :=
  (((analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)).fun_add
    ((analyticAt_id.fun_pow 2).fun_smul analyticAt_const)).fun_add
      ((analyticAt_id.fun_pow 3).fun_smul analyticAt_const)).fun_add
        ((analyticAt_id.fun_pow 4).fun_smul analyticAt_const)

private theorem jets (a b : ℝ) :
    deriv (gram a b) 0 = D a b ∧ deriv (deriv (gram a b)) 0 = (2 : ℝ) • B a ∧
    deriv (deriv (deriv (gram a b))) 0 = (6 : ℝ) • C a := by
  let W := (9 / 16 : ℝ) • P
  have d₁ : deriv (gram a b) = fun t => D a b + (2 * t) • B a +
      (3 * t ^ 2) • C a + (4 * t ^ 3) • W := by
    funext t
    have d := hasDerivAt_id' t
    have h := ((((d.smul_const (D a b)).const_add (P + b ^ 2 • Q)).add
      ((d.pow 2).smul_const (B a))).add ((d.pow 3).smul_const (C a))).add
        ((d.pow 4).smul_const W)
    exact h.deriv.trans (by norm_num)
  have d₂ : deriv (deriv (gram a b)) = fun t => (2 : ℝ) • B a +
      (6 * t) • C a + (12 * t ^ 2) • W := by
    rw [d₁]
    funext t
    have d := hasDerivAt_id' t
    have h := ((((d.const_mul 2).smul_const (B a)).const_add (D a b)).add
      (((d.pow 2).const_mul 3).smul_const (C a))).add (((d.pow 3).const_mul 4).smul_const W)
    exact h.deriv.trans (by norm_num; module)
  have d := hasDerivAt_id' (0 : ℝ)
  have h := (((d.const_mul 6).smul_const (C a)).const_add ((2 : ℝ) • B a)).add
    (((d.pow 2).const_mul 12).smul_const W)
  rw [d₂, d₁]
  exact ⟨by simp, by simp, h.deriv.trans (by norm_num)⟩

variable {a b : ℝ}

private theorem cap (x : Plane) (hx : ⟪e 0, x⟫_ℝ = 0) :
    ⟪x, gram a b 0 x⟫_ℝ = b ^ 2 * ‖x‖ ^ 2 := by
  rw [coord] at hx
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [gram, P, Q, real_inner_smul_right, real_inner_comm (e 1) x,
    coord, hx, sq]

private theorem near_branch (ha : 0 < a) (circle : a ^ 2 + b ^ 2 = 1) :
    ∃ v : ℝ → Plane, (∀ᶠ t in 𝓝 0, EigenpairAt (gram a b) v (gain a b) t) ∧
      v 0 = e 0 ∧ gain a b 0 = 1 := by
  have small : b ^ 2 < 1 := by linarith only [circle, sq_pos_of_pos ha]
  have base : gram a b 0 (e 0) = e 0 := by
    simp [gram, P, Q, e, EuclideanSpace.inner_single_left]
  let c := (1 + b ^ 2) / 2
  have near : ∀ᶠ s in 𝓝 (0 : ℝ), ‖gram a b s - gram a b 0‖ < (1 - b ^ 2) / 2 :=
    ((analytic a b 0).continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (by simp [small]))
  obtain ⟨v, hv⟩ := trial_selection (M := gram a b) (μ := gain a b) (w := e 0)
    (c := c) (J := {0}) (unit _) (fun s _ hs => (least a b s).2 hs)
    (fun s => (least a b s).1) (by
      rintro t (rfl : t = 0)
      filter_upwards [near] with s hs
      have bound (x : Plane) : |⟪x, gram a b s x⟫_ℝ - ⟪x, gram a b 0 x⟫_ℝ| ≤
          (1 - b ^ 2) / 2 * ‖x‖ ^ 2 := by
        rw [← inner_sub_right, ← sub_apply]
        exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
          ((gram a b s - gram a b 0).le_of_opNorm_le hs.le x) (norm_nonneg _)).trans_eq
          (by ring))
      refine ⟨(analytic a b s).differentiableAt, ?_, ?_, ?_⟩
      · rw [gram_eq]
        intro x y
        change ⟪(G a b s).adjoint (G a b s x), y⟫_ℝ =
          ⟪x, (G a b s).adjoint (G a b s y)⟫_ℝ
        rw [adjoint_inner_left, adjoint_inner_right]
      · intro x hx
        unfold c
        linarith only [cap (a := a) (b := b) x hx, (abs_le.mp (bound x)).2]
      · have ub := real_inner_le_norm (e 0) ((gram a b 0 - gram a b s) (e 0))
        have bd := (gram a b 0 - gram a b s).le_opNorm (e 0)
        rw [norm_sub_rev, unit, mul_one, sub_apply, base] at bd
        rw [sub_apply, base, inner_sub_right, real_inner_self_eq_norm_sq, unit] at ub
        unfold c
        linarith only [ub, bd, hs])
  obtain ⟨h, sign⟩ := hv 0 rfl
  have p := h.self_of_nhds
  have same := trial_eigenvector_unique (M := gram a b 0) (u := e 0) (v := e 0)
    (μ := 1) (d := b ^ 2) p.sym (fun x hx => (cap (a := a) (b := b) x hx).le) (unit _)
    (by simpa only [one_smul] using base) small (ν := gain a b 0)
    (small.trans_le (by
      have h0 := (least a b 0).1 (e 0)
      simpa only [base, real_inner_self_eq_norm_sq, unit, one_pow, mul_one] using h0))
    (v 0) p.eigen
  have norm := p.unit
  rw [same, norm_smul, Real.norm_of_nonneg sign.le, unit, mul_one] at norm
  rw [norm, one_smul] at same
  have eq := p.eigen
  rw [same, base] at eq
  refine ⟨v, h, same, ?_⟩
  have h0 := congrArg (fun x => ⟪e 0, x⟫_ℝ) eq
  simpa [real_inner_smul_right, unit] using h0.symm

private def profile (a b t : ℝ) := Real.log (gain a b t) / 2

private theorem profile_jet (ha : 0 < a) (circle : a ^ 2 + b ^ 2 = 1) :
    (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (profile a b) t ∧
      DifferentiableAt ℝ (deriv (profile a b)) t) ∧ deriv (profile a b) 0 = 0 ∧
      deriv (deriv (profile a b)) 0 = -1 / 2 ∧
      HasDerivAt (deriv (deriv (profile a b))) (6 * b / a ^ 2) 0 := by
  obtain ⟨v, h, base, value⟩ := near_branch ha circle
  obtain ⟨one, two, three⟩ := jets a b
  have dd (t : ℝ) := (analytic a b t).deriv.differentiableAt
  have pos : 0 < gain a b 0 := by rw [value]; norm_num
  have gap (x : Plane) (hx : ⟪v 0, x⟫_ℝ = 0) :
      a ^ 2 * ‖x‖ ^ 2 ≤ ⟪x, shift (gain a b 0) (gram a b 0) x⟫_ℝ := by
    rw [base] at hx
    rw [shift_apply, value, one_smul, inner_sub_right, real_inner_self_eq_norm_sq,
      cap x hx]
    linarith only [congrArg (fun r : ℝ => r * ‖x‖ ^ 2) circle]
  have rhs : forcing (deriv (gram a b) 0) (v 0) = a • e 1 := by
    simp [forcing, one, base, D, R, Q, e, EuclideanSpace.inner_single_left]
  have exactSolve : shift (gain a b 0) (gram a b 0) (a⁻¹ • e 1) = a • e 1 := by
    have act : gram a b 0 (e 1) = b ^ 2 • e 1 := by
      simp [gram, P, Q, e, EuclideanSpace.inner_single_left]
    rw [shift_apply, value, one_smul, map_smul, act, smul_smul, ← sub_smul]
    congr 1
    field_simp
    linarith only [circle]
  have vel : deriv v 0 = a⁻¹ • e 1 := by
    have perp : ⟪v 0, deriv v 0 - a⁻¹ • e 1⟫_ℝ = 0 := by
      rw [inner_sub_right, tangent h, base]
      simp [e, EuclideanSpace.inner_single_left]
    have g := gap _ perp
    rw [map_sub, motion_solve h, rhs, exactSolve, sub_self, inner_zero_right] at g
    exact sub_eq_zero.mp (by
      by_contra ne
      exact (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos (norm_pos_iff.mpr ne))).not_ge g)
  have slope := (eigenvalue_deriv h).deriv
  rw [one, base] at slope
  have flat : deriv (gain a b) 0 = 0 := slope.trans (by
    simp [D, Q, R, e, EuclideanSpace.inner_single_left])
  have curve : deriv (deriv (gain a b)) 0 = -1 := by
    rw [(eigenvalue_second h (dd 0)).deriv, rhs, two, base, vel]
    simp [B, P, Q, e, EuclideanSpace.inner_single_left, real_inner_smul_right,
      real_inner_smul_left, ha.ne']
    field_simp
    ring
  have third := eigenvalue_third h (Eventually.of_forall dd)
    (analytic a b 0).deriv.deriv.differentiableAt (sq_pos_of_pos ha) gap
  rw [one, two, three, base, vel, flat] at third
  refine ⟨?_, ?_, ?_, (log_third h (Eventually.of_forall dd) third pos).congr_deriv ?_⟩
  · filter_upwards [h.eventually_nhds, (eigenvalue_deriv h).continuousAt.eventually
      (lt_mem_nhds pos)] with t ht hp
    exact ⟨(((eigenvalue_deriv ht).log hp.ne').div_const 2).differentiableAt,
      (log_second ht (dd t) hp).differentiableAt⟩
  · exact (((eigenvalue_deriv h).differentiableAt.hasDerivAt.log pos.ne').div_const 2).deriv.trans
      (by rw [flat]; simp)
  · exact (log_second h (dd 0) pos).deriv.trans (by rw [flat, value, curve]; norm_num)
  · rw [value, flat]
    simp [C, B, D, P, Q, R, e, real_inner_smul_left, real_inner_smul_right,
      inner_add_right, EuclideanSpace.inner_single_left]
    field_simp

private theorem ceilings (circle : a ^ 2 + b ^ 2 = 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ‖deriv (gram a b) t‖ ≤ 4.213 ∧
      ‖deriv (deriv (gram a b)) t‖ ≤ 8 ∧ ‖deriv (deriv (deriv (gram a b))) t‖ ≤ 10 := by
  have ha : |a| ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [circle, sq_nonneg b]
  have hb : |b| ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [circle, sq_nonneg a]
  have p : ‖P‖ = 1 := by simp [P, unit]
  have q : ‖Q‖ = 1 := by simp [Q, unit]
  have r : ‖R‖ ≤ 2 := (norm_add_le _ _).trans (by simp [unit]; norm_num)
  obtain ⟨one, two, three⟩ := jets a b
  have d₁ : ‖deriv (gram a b) 0‖ < 4.213 := by
    rw [one, D]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, q, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    norm_num
    linarith only [hb, mul_le_mul ha r (norm_nonneg _) (by norm_num)]
  have d₂ : ‖deriv (deriv (gram a b)) 0‖ < 8 := by
    rw [two, norm_smul, Real.norm_eq_abs, B]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans_lt ?_
    rw [norm_smul, norm_smul, p, q, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ 1 + a ^ 2 by positivity)]
    norm_num
    linarith only [circle, sq_nonneg b]
  have d₃ : ‖deriv (deriv (deriv (gram a b))) 0‖ < 10 := by
    rw [three, C, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    norm_num
    linarith only [mul_le_mul ha r (norm_nonneg _) (by norm_num)]
  have an := analytic a b 0
  filter_upwards [an.deriv.continuousAt.norm.eventually (gt_mem_nhds d₁),
    an.deriv.deriv.continuousAt.norm.eventually (gt_mem_nhds d₂),
    an.deriv.deriv.deriv.continuousAt.norm.eventually (gt_mem_nhds d₃)]
    with t h₁ h₂ h₃ using ⟨h₁.le, h₂.le, h₃.le⟩

/-- Matching inverse-gap order under the normalization of the example.
Fixed curvature controls the solve energy. This saves one power of the gap
over estimating the velocity by the forcing norm divided by the gap. -/
theorem acceleration_upper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℝ → E →L[ℝ] E} {v : ℝ → E} {μ T : ℝ → ℝ} {Δ : ℝ}
    (h : ∀ᶠ s in 𝓝 0, EigenpairAt M v μ s)
    (dd : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (deriv M) s)
    (ddd : DifferentiableAt ℝ (deriv (deriv M)) 0)
    (pos : 0 < Δ) (small : Δ ≤ 1)
    (gap : ∀ x, ⟪v 0, x⟫_ℝ = 0 → Δ * ‖x‖ ^ 2 ≤ ⟪x, shift (μ 0) (M 0) x⟫_ℝ)
    (first : ‖deriv M 0‖ ≤ 4.213) (second : ‖deriv (deriv M) 0‖ ≤ 8)
    (third : ‖deriv (deriv (deriv M)) 0‖ ≤ 10)
    (value : μ 0 = 1) (flat : deriv (fun t => Real.log (μ t) / 2) 0 = 0)
    (curve : deriv (deriv (fun t => Real.log (μ t) / 2)) 0 = -1 / 2)
    (base : T 0 = 0) (speed : ∀ᶠ r in 𝓝 0, HasDerivAt T
      (-deriv (deriv (fun t => Real.log (μ t) / 2)) (T r))⁻¹ r) :
    DifferentiableAt ℝ (deriv T) 0 ∧ |deriv (deriv T) 0| ≤ 754 / Δ := by
  have positive : 0 < μ 0 := by rw [value]; norm_num
  have slope : deriv μ 0 = 0 := by
    rw [(((eigenvalue_deriv h).differentiableAt.hasDerivAt.log positive.ne').div_const 2).deriv,
      value] at flat
    linarith only [flat]
  have curv := curve
  rw [(log_second h dd.self_of_nhds positive).deriv, value, slope,
    (eigenvalue_second h dd.self_of_nhds).deriv] at curve
  have op {A : E →L[ℝ] E} {c : ℝ} (b : ‖A‖ ≤ c) (x y : E) :
      |⟪x, A y⟫_ℝ| ≤ ‖x‖ * (c * ‖y‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (A.le_of_opNorm_le b y) (norm_nonneg _))
  have norm := h.self_of_nhds.unit
  have fixed := op second (v 0) (v 0)
  rw [norm, abs_le] at fixed
  have solve := gap (deriv v 0) (tangent h)
  rw [motion_solve h, real_inner_comm (forcing (deriv M 0) (v 0)) (deriv v 0)] at solve
  have energy : ‖deriv v 0‖ ^ 2 ≤ 3.5 / Δ := by
    rw [le_div_iff₀ pos]
    linarith only [solve, curve, fixed.1]
  have jerk := op third (v 0) (v 0)
  have cross := op second (deriv v 0) (v 0)
  have quad := op first (deriv v 0) (deriv v 0)
  rw [norm, abs_le] at jerk cross
  have d₃ := eigenvalue_third h dd ddd pos gap
  have df := log_third h dd d₃ positive
  have acc := peak_acceleration (T := T) (δ := 0)
    (f := fun t => Real.log (μ t) / 2)
    (by rw [base, curv]; norm_num) (base.symm ▸ df) speed
  have vel := speed.self_of_nhds.deriv
  rw [base, curv] at vel
  refine ⟨acc.differentiableAt, ?_⟩
  rw [acc.deriv, vel, base, value, slope, abs_le]
  have inv : 1 ≤ 1 / Δ := (le_div_iff₀ pos).mpr (by simpa using small)
  norm_num [div_eq_mul_inv] at energy inv ⊢
  constructor <;> linarith only [energy, inv, jerk.1, jerk.2, cross.1, cross.2,
    abs_le.mp quad, sq_nonneg (‖deriv v 0‖ - 2)]

/-- A polynomial Gram family with prescribed exact gap and a genuine moving
interior maximum. Both signs of b are allowed, with identical gap, peak
height, curvature, velocity and operator derivative ceilings. The local
intervals may shrink with the gap. -/
theorem acceleration_example {Δ : ℝ} (pos : 0 < Δ) (eq : b ^ 2 = 1 - Δ) :
    ∃ (F M : ℝ → Plane →L[ℝ] Plane) (T : ℝ → ℝ) (l r : ℝ) (w : Plane),
      let f := fun t => Real.log (‖F t‖ ^ 2) / 2
      AnalyticOnNhd ℝ F univ ∧ AnalyticOnNhd ℝ M univ ∧
      (∀ t, M t = (F t).adjoint * F t) ∧
      ‖w‖ = 1 ∧ M 0 w = w ∧ ‖F 0‖ ^ 2 = 1 ∧
      (∀ x, ⟪w, x⟫_ℝ = 0 → ⟪x, M 0 x⟫_ℝ = (1 - Δ) * ‖x‖ ^ 2) ∧
      (∃ v : ℝ → Plane, v 0 = w ∧ ∀ᶠ t in 𝓝 0, EigenpairAt M v (fun s => ‖F s‖ ^ 2) t) ∧
      0 ∈ Ioo l r ∧ (∀ t ∈ Icc l r, ‖deriv M t‖ ≤ 4.213 ∧
        ‖deriv (deriv M) t‖ ≤ 8 ∧ ‖deriv (deriv (deriv M)) t‖ ≤ 10 ∧
        deriv (deriv f) t ∈ Icc (-1) (-1 / 4)) ∧
      (∀ᶠ δ in 𝓝 0, T δ ∈ Ioo l r ∧ IsMaxOn (tilt f δ) (Icc l r) (T δ) ∧
        HasDerivAt T (-deriv (deriv f) (T δ))⁻¹ δ ∧
        ∀ t ∈ Icc l r, t ≠ T δ → tilt f δ t < tilt f δ (T δ)) ∧
      deriv f 0 = 0 ∧ deriv (deriv f) 0 = -1 / 2 ∧
      HasDerivAt (deriv (deriv f)) (6 * b / Δ) 0 ∧
      T 0 = 0 ∧ HasDerivAt T 2 0 ∧ HasDerivAt (deriv T) (48 * b / Δ) 0 := by
  let a := Real.sqrt Δ
  have ha : 0 < a := Real.sqrt_pos.mpr pos
  have sq : a ^ 2 = Δ := Real.sq_sqrt pos.le
  have circle : a ^ 2 + b ^ 2 = 1 := by linarith
  obtain ⟨smooth, flat, curve, third⟩ := profile_jet ha circle
  rw [sq] at third
  have range : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (deriv (profile a b)) t ∈ Icc (-1) (-1 / 4) :=
    third.continuousAt.eventually (Icc_mem_nhds (by rw [curve]; norm_num)
      (by rw [curve]; norm_num))
  obtain ⟨l, r, _, inside, good⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((smooth.and (range.and (ceilings circle))) : ∀ᶠ _ in 𝓝 (0 : ℝ), _)
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at inside
  have cert : Certificate (profile a b) l r 0 0 (1 / 4) := {
    center := inside
    positive := by norm_num
    smooth t ht := (good ht).1.1
    smooth' t ht := (good ht).1.2
    curvature t ht := by simpa only [neg_div] using (good ht).2.1.2
    slope := by simp [flat]
    margin := mul_pos (by norm_num) (lt_min (sub_pos.mpr inside.1) (sub_pos.mpr inside.2)) }
  obtain ⟨T, spec⟩ := cert.continuation (fun _ ht => (good ht).2.1.1)
  have radius : ∀ᶠ δ in 𝓝 (0 : ℝ), |δ| < 1 / 4 * min (0 - l) (r - 0) - 0 :=
    continuous_abs.continuousAt.eventually_lt_const (by simpa only [abs_zero, sub_zero]
      using cert.margin)
  have speed := radius.mono fun δ hd => (spec δ hd).2.2.1
  obtain ⟨ht, win, d, _⟩ := spec 0 radius.self_of_nhds
  have dec : StrictAntiOn (deriv (profile a b)) (Icc l r) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t h => (cert.smooth' t h).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    exact fun t h => (cert.curvature t (Ioo_subset_Icc_self h)).trans_lt (by norm_num)
  have zero : T 0 = 0 := by
    apply dec.injOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self inside)
    simpa only [flat, add_zero] using
      (cert.stationary radius.self_of_nhds (Ioo_subset_Icc_self ht) win).2
  rw [zero, curve] at d
  have vel : HasDerivAt T 2 0 := d.congr_deriv (by norm_num)
  have acc := peak_acceleration (T := T) (δ := 0) (f := profile a b) (j := 6 * b / Δ)
    (by rw [zero, curve]; norm_num) (by rw [zero]; exact third) speed
  obtain ⟨v, branch, atZero, value⟩ := near_branch ha circle
  refine ⟨G a b, gram a b, T, l, r, e 0, ?_, fun t _ => analytic a b t, gram_eq a b, unit _,
    ?_, value, ?_, ⟨v, atZero, branch⟩, inside, ?_, ?_, flat, curve,
    third, zero, vel, acc.congr_deriv (by rw [vel.deriv]; ring)⟩
  · intro t _
    exact ((analyticAt_const.fun_sub (analyticAt_const.fun_mul
      (analyticAt_id.fun_pow 2))).fun_smul analyticAt_const).fun_add
      ((analyticAt_const.fun_mul analyticAt_id).fun_smul analyticAt_const) |>.fun_add
        ((analyticAt_const.fun_add analyticAt_id).fun_smul analyticAt_const)
  · simp [gram, P, Q, e, EuclideanSpace.inner_single_left]
  · intro x hx
    rw [cap x hx, eq]
  · intro t ht
    obtain ⟨_, curv, d₁, d₂, d₃⟩ := good ht
    exact ⟨d₁, d₂, d₃, curv⟩
  filter_upwards [radius] with δ hd
  obtain ⟨mem, mx, _⟩ := spec δ hd
  obtain ⟨s, hs, _, _, strict⟩ := cert.winner hd
  have same : s = T δ := by
    by_contra ne
    exact (strict _ (Ioo_subset_Icc_self mem) (Ne.symm ne)).not_ge (mx (Ioo_subset_Icc_self hs))
  exact ⟨mem, mx, (spec δ hd).2.2.1, same ▸ strict⟩

end
end Navier.Analysis.PeakFrontier

/-- info: 'Navier.Analysis.PeakFrontier.acceleration_example' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakFrontier.acceleration_example

/-- info: 'Navier.Analysis.PeakFrontier.acceleration_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakFrontier.acceleration_upper
