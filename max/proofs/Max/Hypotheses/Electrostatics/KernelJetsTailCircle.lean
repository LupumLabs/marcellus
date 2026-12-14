import Max.Hypotheses.Electrostatics.KernelJetsThreshold
import Max.Hypotheses.Electrostatics.KernelCircleBasic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Weighted circles about the first coordinate axis

The great circle detects the quartic deficit. The small circle controls
the correction using only its mass and the upper bound on the belt.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail

set_option autoImplicit false
noncomputable section

open JetControl Cubic Latitude.Circle

def circle (x θ : ℝ) : Ambient :=
  WithLp.toLp 2 ![x, Real.sqrt (1-x^2)*Real.cos θ, Real.sqrt (1-x^2)*Real.sin θ]

@[fun_prop] theorem circle_cont (x : ℝ) : Continuous (circle x) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem circle_unit {x : ℝ} (hx : 0 ≤ 1-x^2) (θ : ℝ) : ‖circle x θ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [circle, mul_pow, Real.sq_sqrt hx]
  linear_combination (1-x^2) * Real.sin_sq_add_cos_sq θ

def weight (θ : ℝ) := (1 - Real.cos (4*θ))/8

def density (ε θ : ℝ) := 1 + ε * Real.cos (4*θ)

theorem weight_nonneg (θ : ℝ) : 0 ≤ weight θ :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by norm_num)

theorem density_nonneg {ε : ℝ} (hε : |ε| ≤ 1) (θ : ℝ) : 0 ≤ density ε θ := by
  have h : |ε * Real.cos (4*θ)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hε (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  unfold density
  linarith only [(abs_le.mp h).1]

private theorem avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    average (fun θ => f θ + g θ) = average f + average g := by
  unfold average
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    add_div]

private theorem avg_mul (c : ℝ) (f : ℝ → ℝ) :
    average (fun θ => c * f θ) = c * average f := by
  unfold average
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

private theorem avg_one : average (fun _ => 1) = 1 := by
  simp [average, Real.pi_ne_zero]

private theorem avg_sin_step (n : ℕ) :
    average (fun θ => Real.sin θ ^ (n+2)) =
      ((n:ℝ)+1)/(n+2) * average (fun θ => Real.sin θ ^ n) := by
  unfold average
  rw [integral_sin_pow n, Real.sin_zero, Real.sin_two_pi, zero_pow (by omega : n+1 ≠ 0)]
  ring

private theorem avg_sin :
    average (fun θ => Real.sin θ ^ 2) = 1/2 ∧
    average (fun θ => Real.sin θ ^ 4) = 3/8 ∧
    average (fun θ => Real.sin θ ^ 6) = 5/16 ∧
    average (fun θ => Real.sin θ ^ 8) = 35/128 := by
  rw [avg_sin_step 6, avg_sin_step 4, avg_sin_step 2, avg_sin_step 0]
  norm_num [avg_one]

theorem weight_eq (θ : ℝ) : weight θ = Real.sin θ ^ 2 - Real.sin θ ^ 4 := by
  unfold weight
  rw [show 4*θ = 2*(2*θ) by ring, Real.cos_two_mul, Real.cos_two_mul, Real.cos_sq']
  ring

theorem weight_mass : average weight = 1/8 := by
  have eq : weight = fun θ => Real.sin θ ^ 2 + (-1) * Real.sin θ ^ 4 := by
    funext θ
    rw [weight_eq]
    ring
  rw [eq, avg_add (by fun_prop) (by fun_prop), avg_mul, avg_sin.1, avg_sin.2.1]
  norm_num

theorem density_mass (ε : ℝ) : average (density ε) = 1 := by
  have eq : density ε = fun θ => (1+ε) * 1 + (-8*ε) * weight θ := by
    funext θ
    unfold density weight
    ring
  rw [eq, avg_add (by fun_prop) (by unfold weight; fun_prop), avg_mul, avg_mul,
    avg_one, weight_mass]
  ring

def quartic (B : ℝ) (u : Ambient) := P₄ (u 2) + B * R u

@[fun_prop] theorem quartic_cont (B : ℝ) : Continuous (quartic B) := by
  unfold quartic P₄ R
  fun_prop

theorem quartic_moment (B : ℝ) :
    average (fun θ => weight θ * quartic B (circle 0 θ)) = -17/1024 + 5/128 * B := by
  have eq : (fun θ => weight θ * quartic B (circle 0 θ)) = fun θ =>
      (3/8 + B) * Real.sin θ ^ 2 + (-33/8 - 3*B) * Real.sin θ ^ 4 +
      (65/8 + 3*B) * Real.sin θ ^ 6 + (-35/8 - B) * Real.sin θ ^ 8 := by
    funext θ
    rw [weight_eq]
    simp [quartic, P₄, R, circle]
    ring
  rw [eq, avg_add (by fun_prop) (by fun_prop), avg_add (by fun_prop) (by fun_prop),
    avg_add (by fun_prop) (by fun_prop), avg_mul, avg_mul, avg_mul, avg_mul,
    avg_sin.1, avg_sin.2.1, avg_sin.2.2.1, avg_sin.2.2.2]
  ring

theorem quartic_deficit {B : ℝ} (hb : |B| ≤ 19/500) :
    average (fun θ => weight θ * quartic B (circle 0 θ)) ≤ -387/25600 := by
  rw [quartic_moment]
  linarith only [(abs_le.mp hb).2]

theorem quartic_cap {B : ℝ} (hb : |B| ≤ 19/500) (u : UnitNode Ambient)
    (belt : u.val 2 ^ 2 ≤ 1/10) : quartic B u.val ≤ 413/1000 := by
  have hR : |R u.val| ≤ 1 := by
    apply (abs_le.mpr (horizontal_bounds u)).trans
    nlinarith [sq_nonneg (u.val 2), mul_nonneg (sq_nonneg (u.val 2))
      (show 0 ≤ 1-u.val 2 ^ 2 by linarith)]
  have h : B * R u.val ≤ 19/500 := calc
    _ ≤ |B * R u.val| := le_abs_self _
    _ = |B| * |R u.val| := abs_mul _ _
    _ ≤ 19/500 * 1 := mul_le_mul hb hR (abs_nonneg _) (by norm_num)
    _ = _ := mul_one _
  unfold quartic P₄
  nlinarith only [h, mul_nonneg (sq_nonneg (u.val 2))
    (show 0 ≤ 30 - 35 * u.val 2 ^ 2 by linarith)]

/-- Only the angular mean and the cosine coefficient of order four are used. -/
def TwoModes (P Q : ℝ → ℝ) (h : Ambient → ℝ) : Prop :=
  ∃ A C : ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1,
    average (fun θ => h (circle x θ)) = A * P x ∧
    average (fun θ => Real.cos (4*θ) * h (circle x θ)) = C * Q x

def great (h : Ambient → ℝ) := average fun θ => weight θ * h (circle 0 θ)

def small (ε x : ℝ) (h : Ambient → ℝ) := average fun θ => density ε θ * h (circle x θ)

variable {h : Ambient → ℝ} {P Q : ℝ → ℝ} {B ε x : ℝ}

theorem TwoModes.moments (trace : TwoModes P Q h) (hc : Continuous h)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (ε : ℝ) :
    ∃ A C : ℝ, great h = (A * P 0 - C * Q 0)/8 ∧
      small ε x h = A * P x + ε * (C * Q x) := by
  obtain ⟨A, C, modes⟩ := trace
  have h₀ := modes 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨A, C, ?_, ?_⟩
  · have eq : (fun θ => weight θ * h (circle 0 θ)) = fun θ =>
        (1/8) * h (circle 0 θ) + (-1/8) * (Real.cos (4*θ) * h (circle 0 θ)) := by
      funext θ
      unfold weight
      ring
    unfold great
    rw [eq, avg_add (by fun_prop) (by fun_prop),
      avg_mul, avg_mul, h₀.1, h₀.2]
    ring
  · have eq : (fun θ => density ε θ * h (circle x θ)) = fun θ =>
        h (circle x θ) + ε * (Real.cos (4*θ) * h (circle x θ)) := by
      funext θ
      unfold density
      ring
    unfold small
    rw [eq, avg_add (by fun_prop) (by fun_prop),
      avg_mul, (modes x hx).1, (modes x hx).2]

private theorem avg_nonneg {f : ℝ → ℝ} (hf : ∀ θ, 0 ≤ f θ) : 0 ≤ average f :=
  div_nonneg (intervalIntegral.integral_nonneg (by positivity) fun θ _ => hf θ) (by positivity)

theorem great_lower (hb : |B| ≤ 19/500) (hc : Continuous h)
    (pos : ∀ u : UnitNode Ambient, u.val 0 = 0 → 0 ≤ quartic B u.val + h u.val) :
    387/25600 ≤ great h := by
  have h₀ : 0 ≤ average (fun θ => weight θ * quartic B (circle 0 θ) +
      weight θ * h (circle 0 θ)) := by
    apply avg_nonneg
    intro θ
    rw [← mul_add]
    exact mul_nonneg (weight_nonneg θ)
      (pos ⟨circle 0 θ, circle_unit (by norm_num) θ⟩ rfl)
  have hw : Continuous weight := by unfold weight; fun_prop
  rw [avg_add (by fun_prop) (by fun_prop)] at h₀
  unfold great
  linarith only [h₀, quartic_deficit hb]

theorem small_lower (hb : |B| ≤ 19/500) (hc : Continuous h)
    (hε : |ε| ≤ 1) (hx : 0 ≤ 1-x^2) (cap : 1-x^2 ≤ 1/10)
    (pos : ∀ u : UnitNode Ambient, u.val 2 ^ 2 ≤ 1/10 → 0 ≤ quartic B u.val + h u.val) :
    -(413/1000) ≤ small ε x h := by
  have h₀ : 0 ≤ average (fun θ => (413/1000) * density ε θ +
      density ε θ * h (circle x θ)) := by
    apply avg_nonneg
    intro θ
    rw [mul_comm (413/1000), ← mul_add]
    apply mul_nonneg (density_nonneg hε _)
    let u : UnitNode Ambient := ⟨circle x θ, circle_unit hx θ⟩
    have belt : u.val 2 ^ 2 ≤ 1/10 := by
      linarith only [sphere_eq u, sq_nonneg (u.val 1),
        show 1-u.val 0^2 ≤ 1/10 from cap]
    exact (pos u belt).trans (add_le_add_left (quartic_cap hb u belt) _)
  have hd : Continuous (density ε) := by unfold density; fun_prop
  rw [avg_add (by fun_prop) (by fun_prop),
    avg_mul, density_mass] at h₀
  unfold small
  linarith only [h₀]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail
