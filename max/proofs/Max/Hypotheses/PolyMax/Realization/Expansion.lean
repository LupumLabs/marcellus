import Max.Hypotheses.PolyMax.Realization.Latitude
import Max.Hypotheses.Electrostatics.Kelvin
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Radial blow-up at a spherical rule

The polynomial part vanishes for a signed mode. For an area rule it
contributes the mass and a smooth endpoint correction. Both identities
hold jointly in scale and observation point.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics SpherePolynomial RepresentedKernel Filter Topology
open Polynomial Finset Kernel
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {w : Fin n → ℝ}

private def shift (u : Space) (z : ℝ × Space) := z.1 * ‖z.2‖^2 - 2 * ⟪z.2,u⟫

private theorem shift_smooth {u : ℝ → Space} (hu : ContDiffAt ℝ 2 u 0) (x : Space) :
    ContDiffAt ℝ 2 (fun z : ℝ × Space => shift (u z.1) z) (0,x) :=
  (contDiffAt_fst.mul (contDiffAt_snd.norm_sq ℝ)).sub
    (contDiffAt_const.mul (contDiffAt_snd.inner ℝ (hu.comp (0,x) contDiffAt_fst)))

private theorem shifted_dist {u : Space} (unit : ‖u‖ = 1) (z : ℝ × Space) :
    dist (z.1 • z.2) u = Real.sqrt (1 + z.1 * shift u z) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := z.1 • z.2) (y := u))]
  congr 1
  rw [dist_eq_norm, norm_sub_sq_real, norm_smul, real_inner_smul_left, unit,
    Real.norm_eq_abs, mul_pow, sq_abs, shift]
  ring

def remainder (p : Fin n → Space) (w : Fin n → ℝ) (d : ℕ) (z : ℝ × Space) :=
  ∑ i, w i * (shift (p i) z ^ d * residual d (z.1 * shift (p i) z))

/-- The exact remainder stays smooth when both sites and strengths move. -/
theorem remainder_moving_smooth {p : ℝ → Fin n → Space} {w : ℝ → Fin n → ℝ}
    (hp : ContDiffAt ℝ 2 p 0) (hw : ContDiffAt ℝ 2 w 0) (d : ℕ) (x : Space) :
    ContDiffAt ℝ 2 (fun z : ℝ × Space => remainder (p z.1) (w z.1) d z) (0,x) := by
  apply ContDiffAt.sum
  intro i _
  have h := shift_smooth (contDiffAt_pi.mp hp i) x
  refine ((contDiffAt_pi.mp hw i).comp (0,x) contDiffAt_fst).mul
    ((h.pow d).mul (ContDiffAt.comp _ (g := residual d)
      (f := fun z => z.1 * shift (p z.1 i) z) ?_ (contDiffAt_fst.mul h)))
  simpa using (analytic_residual d).contDiffAt (n := 2)

theorem remainder_smooth (p : Fin n → Space) (w : Fin n → ℝ) (d : ℕ) (x : Space) :
    ContDiffAt ℝ 2 (remainder p w d) (0,x) :=
  remainder_moving_smooth (p := fun _ => p) (w := fun _ => w) contDiffAt_const contDiffAt_const d x

private theorem expand {p : ℝ → Fin n → Space} (hp : ContDiffAt ℝ 2 p 0)
    (unit : ∀ᶠ s in 𝓝 0, ∀ i, ‖p s i‖ = 1) (w : ℝ → Fin n → ℝ) (d : ℕ) (x : Space) :
    ∀ᶠ z : ℝ × Space in 𝓝 (0,x),
      Kelvin.potential (p z.1) (w z.1) (z.1 • z.2) =
        (∑ i, w z.1 i * (2 * (derivative (primitive d)).eval (z.1 * shift (p z.1 i) z))) +
          z.1^d * remainder (p z.1) (w z.1) d z := by
  have h (i : Fin n) :
      Tendsto (fun z : ℝ × Space => z.1 * shift (p z.1 i) z) (𝓝 (0,x)) (𝓝 0) := by
    simpa using (contDiffAt_fst.mul (shift_smooth (contDiffAt_pi.mp hp i) x)).continuousAt.tendsto
  filter_upwards [continuous_fst.continuousAt.eventually unit,
    eventually_all.mpr fun i => (h i).eventually (reciprocal d)] with z hu hz
  rw [Kelvin.potential, remainder, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [shifted_dist (hu i), div_eq_mul_inv, hz i, mul_pow]
  ring

/-- The polynomial part depends on a site only through its height. -/
def heightApprox (d : ℕ) (z : ℝ × Space) :=
  translate (derivative (primitive d)) (z.1^2 * ‖z.2‖^2) (2*z.1)

theorem heightApprox_degree (hd : 0 < d) (z : ℝ × Space) : (heightApprox d z).natDegree < d :=
  (translate_degree _ _ _).trans_lt
    (((natDegree_derivative_le _).trans (Nat.sub_le_sub_right (degree d) 1)).trans_lt (by omega))

theorem expand_moving {p : ℝ → Fin n → Space} (hp : ContDiffAt ℝ 2 p 0)
    (unit : ∀ᶠ s in 𝓝 0, ∀ i, ‖p s i‖ = 1) (w : ℝ → Fin n → ℝ) (d : ℕ) (x : Space) :
    ∀ᶠ z : ℝ × Space in 𝓝 (0,x),
      Kelvin.potential (p z.1) (w z.1) (z.1 • z.2) =
        2 * (∑ i, w z.1 i * (heightApprox d z).eval ⟪z.2,p z.1 i⟫) +
          z.1^d * remainder (p z.1) (w z.1) d z := by
  filter_upwards [expand hp unit w d x] with z hz
  have he (u : Space) : z.1 * shift u z = z.1^2 * ‖z.2‖^2 - 2*z.1*⟪z.2,u⟫ := by
    unfold shift
    ring
  simpa only [he, heightApprox, translate_eval, mul_left_comm (w _ _) (2 : ℝ), ← mul_sum] using hz

def factor (d : ℕ) := (-2 : ℝ)^d * residual d 0

theorem factor_ne (d : ℕ) : factor d ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (residual_ne _)

theorem remainder_zero (p : Fin n → Space) (w : Fin n → ℝ) (d : ℕ) (x : Space) :
    remainder p w d (0,x) = factor d * ∑ i, w i * ⟪x,p i⟫^d := by
  rw [factor, remainder, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [shift, zero_mul, zero_sub, ← neg_mul, mul_pow]
  ring

def Cancels (p : Fin n → Space) (w : Fin n → ℝ) (d : ℕ) : Prop :=
  ∀ x : Space, ∀ k < d, ∑ i, w i * ⟪x,p i⟫^k = 0

private theorem Cancels.test (zero : Cancels p w d) (x : Space) (P : ℝ[X])
    (deg : P.natDegree < d) : ∑ i, w i * P.eval ⟪x,p i⟫ = 0 := by
  simp_rw [eval_eq_sum_range, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  simp only [mul_left_comm (w _) (P.coeff k), ← mul_sum,
    zero x k (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hk)) deg), mul_zero]

theorem Cancels.expand (zero : Cancels p w d) (unit : ∀ i, ‖p i‖ = 1) (hd : 0 < d)
    (x : Space) : ∀ᶠ z : ℝ × Space in 𝓝 (0,x),
      Kelvin.potential p w (z.1 • z.2) = z.1^d * remainder p w d z := by
  filter_upwards [expand_moving (p := fun _ => p) contDiffAt_const
    (Eventually.of_forall fun _ => unit) (fun _ => w) d x] with z hz
  rw [hz, zero.test z.2 _ (heightApprox_degree hd z), mul_zero, zero_add]

def areaRemainder (p : Fin n → Space) (w : Fin n → ℝ) (d : ℕ) (z : ℝ × Space) :=
  ‖z.2‖^(d+1) * correction (d+1) (z.1 * ‖z.2‖) + remainder p w (d+1) z

theorem areaRemainder_smooth (p : Fin n → Space) (w : Fin n → ℝ) (d : ℕ)
    {x : Space} (hx : x ≠ 0) : ContDiffAt ℝ 2 (areaRemainder p w d) (0,x) := by
  have h : ContDiffAt ℝ 2 (fun z : ℝ × Space => ‖z.2‖) (0,x) := contDiffAt_snd.norm ℝ hx
  have a : ContDiffAt ℝ 2 (fun z : ℝ × Space => z.1 * ‖z.2‖) (0,x) :=
    contDiffAt_fst.mul h
  have b : ContDiffAt ℝ 2 (correction (d+1)) (0 * ‖x‖) := by
    rw [zero_mul]
    exact (analytic_correction (d+1)).contDiffAt
  exact ((h.pow (d+1)).mul (b.comp (0,x) a)).add (remainder_smooth p w (d+1) x)

theorem Area.expand (rule : Area p w d) (unit : ∀ i, ‖p i‖ = 1)
    {x : Space} (hx : x ≠ 0) :
    ∀ᶠ z : ℝ × Space in 𝓝 (0,x), z.1 ≠ 0 →
      Kelvin.potential p w (z.1 • z.2) = 1 + z.1^(d+1) * areaRemainder p w d z := by
  have small : ∀ᶠ z : ℝ × Space in 𝓝 (0,x), |z.1 * ‖z.2‖| < 1 :=
    (continuous_fst.mul continuous_snd.norm).abs.continuousAt.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [Realization.expand (p := fun _ => p) contDiffAt_const
    (Eventually.of_forall fun _ => unit) (fun _ => w) (d+1) x, small,
    continuous_snd.continuousAt.eventually_ne hx] with z hz hsz hne ht
  have ne := norm_ne_zero_iff.mpr hne
  let a : UnitNode Space := ⟨‖z.2‖⁻¹ • z.2, by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ ne]⟩
  have he (i : Fin n) : z.1 * shift (p i) z = (z.1 * ‖z.2‖)^2 - 2*(z.1 * ‖z.2‖)*⟪a.val,p i⟫ := by
    simp only [a, shift, real_inner_smul_left]
    field_simp
  simp only [he] at hz
  rw [hz, rule.average a (mul_ne_zero ht ne) hsz, areaRemainder, mul_pow]
  ring

end
end Max.Hypotheses.PolyMax.Realization
