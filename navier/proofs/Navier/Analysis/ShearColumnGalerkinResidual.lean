import Navier.Analysis.ShearColumnGalerkinPrice
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A posteriori price without an exact detector solve

The physical scalar, rescaled and read backwards, is a dual path Y.
Add t ‖Y-p‖² to the pairing with a trial detector x. This vanishes
at the observation and is absorbed by the scalar launch penalty at T.
Completing the square leaves only computable trial defects.
-/

namespace Navier.Shear.Nonlinear.Column

open SignedReturn Set MeasureTheory Real
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

namespace SignedReturn

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : ℝ → H →ₗ[ℝ] H} {b Y x p r s q : ℝ → H} {f : ℝ → ℝ} {T t : ℝ}

def lower (p r s : ℝ → H) (t : ℝ) :=
  ⟪p t, r t⟫_ℝ - ‖r t - (2*t) • s t‖^2 / 4

def potential (Y x p : ℝ → H) (t : ℝ) :=
  ⟪Y t, x t⟫_ℝ + t * ‖Y t - p t‖^2

private def rate (G : ℝ → H →ₗ[ℝ] H) (Y p r s : ℝ → H) (t : ℝ) :=
  let z := Y t - p t
  ⟪p t, r t⟫_ℝ + ⟪r t - (2*t) • s t, z⟫_ℝ + ‖z‖^2 - 2*t*⟪z, G t z⟫_ℝ

private theorem test_rate (actual : Dual G b T Y q) (ht : t ∈ Ioo 0 T)
    (hx : HasDerivAt x (G t (x t) + r t) t)
    (hp : ∃ w, HasDerivAt p w t ∧ ∀ z,
      ⟪w,z⟫_ℝ + ⟪p t,G t z⟫_ℝ + ⟪b t,z⟫_ℝ = ⟪s t,z⟫_ℝ) :
    HasDerivAt (potential Y x p) (rate G Y p r s t - ⟪b t,x t⟫_ℝ +
      ⟪q t,x t⟫_ℝ + 2*t*⟪q t,Y t - p t⟫_ℝ) t := by
  obtain ⟨v,hv,ev⟩ := actual.row t ht
  obtain ⟨w,hw,ew⟩ := hp
  have h := ev (x t)
  have hy := ev (Y t - p t)
  have hp := ew (Y t - p t)
  have norm := HasDerivAt.inner ℝ (hv.sub hw) (hv.sub hw)
  simp_rw [real_inner_self_eq_norm_sq] at norm
  refine ((HasDerivAt.inner ℝ hv hx).add
    ((hasDerivAt_id' t).mul norm)).congr_deriv ?_
  simp only [rate, Pi.sub_apply, inner_add_right]
  rw [real_inner_comm (v-w) (Y t-p t), inner_sub_left v w, inner_sub_left (r t),
    real_inner_smul_left, real_inner_comm (Y t-p t) (r t), inner_sub_left (Y t) (p t) (r t),
    inner_sub_left (Y t) (p t) (G t (Y t - p t))]
  linarith only [h, congrArg (fun a => 2*t*a) hy, congrArg (fun a => 2*t*a) hp]

theorem potential_rate (actual : Dual G b T Y q) (ht : t ∈ Ioo 0 T)
    (hx : HasDerivAt x (G t (x t) + r t) t)
    (hp : ∃ w, HasDerivAt p w t ∧ ∀ z,
      ⟪w,z⟫_ℝ + ⟪p t,G t z⟫_ℝ + ⟪b t,z⟫_ℝ = ⟪s t,z⟫_ℝ)
    (diss : ∀ z, ⟪z,G t z⟫_ℝ ≤ 0) :
    ∃ a, HasDerivAt (potential Y x p) a t ∧
      lower p r s t - ⟪b t,x t⟫_ℝ + ⟪q t,x t⟫_ℝ + 2*t*⟪q t,Y t-p t⟫_ℝ ≤ a := by
  refine ⟨_, test_rate (r := r) (s := s) actual ht hx hp, ?_⟩
  have sq := defect_le (r t - (2*t) • s t) (Y t - p t) (d := 1) zero_le_one (by norm_num)
  have down := mul_nonpos_of_nonneg_of_nonpos ht.1.le (diss (Y t-p t))
  unfold lower rate
  dsimp
  linarith only [sq, down]

theorem potential_cont (a : ContinuousOn Y (Icc 0 T)) (b : ContinuousOn x (Icc 0 T))
    (c : ContinuousOn p (Icc 0 T)) : ContinuousOn (potential Y x p) (Icc 0 T) :=
  (a.inner b).add (continuousOn_id.mul (((a.sub c).norm).pow 2))

/-- Any integrable minorant works, including discontinuous step functions.
The residual tests use one generator. No regularity of its derivative enters. -/
theorem dual_gain (hT : 0 ≤ T) (actual : Dual G b T Y 0) (trial : Path G b T x r f)
    (dual : Dual G b T p s) (diss : ∀ t ∈ Ioo 0 T, ∀ z, ⟪z,G t z⟫_ℝ ≤ 0)
    {g : ℝ → ℝ} (hi : IntegrableOn g (Icc 0 T))
    (bound : ∀ t ∈ Ioo 0 T, g t ≤ lower p r s t) :
    (∫ t in (0:ℝ)..T, g t) ≤ ⟪Y T,x T⟫_ℝ + f T + T * ‖Y T-p T‖^2 -
      (⟪Y 0,x 0⟫_ℝ + f 0) := by
  let U := fun t => potential Y x p t + f t
  have d (t : ℝ) (ht : t ∈ Ioo 0 T) : ∃ a, HasDerivAt U a t ∧ g t ≤ a := by
    obtain ⟨a,ha,cap⟩ := potential_rate (r := r) (s := s) actual ht
      (trial.row t ht) (dual.row t ht) (diss t ht)
    simp only [Pi.zero_apply, inner_zero_left, mul_zero, add_zero] at cap
    exact ⟨_, ha.add (trial.read _ ht), by linarith only [cap, bound t ht]⟩
  choose v hv h using d
  suffices (∫ t in (0:ℝ)..T, g t) ≤ U T - U 0 by
    simpa only [U, potential, zero_mul, add_zero, add_right_comm] using this
  exact intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hT
    ((potential_cont actual.state trial.state dual.state).add trial.source)
    (g' := fun t => deriv U t)
    (fun t ht => (hv t ht).differentiableAt.hasDerivAt.hasDerivWithinAt) hi
    (fun t ht => by rw [(hv t ht).deriv]; exact h t ht)

end SignedReturn

namespace Galerkin.Band

variable {S : Band} {V : ℝ → Velocity} {T : ℝ} {u x p r s : ℝ → S.Field} {f : ℝ → ℝ}

private theorem clock (ht : 0 ≤ T) : 8 * T * massPrice 0.192 T ≤ 1 := by
  have h : T ≤ 0.192 * exp (2*T) := by
    rw [show 2*T = 2*T-1 + 1 by ring, exp_add]
    linarith only [ht, mul_le_mul (show 2*T ≤ exp (2*T-1) by linarith [add_one_le_exp (2*T-1)])
      exp_one_gt_d9.le (by norm_num) (exp_pos _).le]
  rw [massPrice, ← exp_nat_mul, show (2:ℕ) * (-T) = -(2*T) by push_cast; ring, exp_neg]
  field_simp
  rw [mul_comm T (2:ℝ)]
  linarith only [h]

/-- Exterior mass of the rescaled total scalar is exp(−2T)/2 times
the exterior launch energy in the physical half-average convention. -/
theorem exterior_price {e d : ℝ} (ht : 0 ≤ T) (hd : 0 ≤ d)
    (cap : e ≤ exp (-T)^2 / 2 * d) : T * e ≤ 0.192 * d := by
  have h := clock ht
  unfold massPrice at h
  field_simp at h
  linarith only [mul_le_mul_of_nonneg_left cap ht, mul_le_mul_of_nonneg_right h hd, hd]

theorem terminal (ht : 0 ≤ T) (a u x p : S.Field) :
    let c := massPrice 0.192 T
    let y := a + (exp (-T) / 2) • u
    ⟪y,x⟫_ℝ + T * ‖y-p‖^2 ≤ 0.192 * (‖u‖^2 / 2) + ⟪a,x⟫_ℝ + c * ‖x‖^2 +
      2*T * ‖a + (2*c) • x - p‖^2 := by
  intro c y
  let z := (exp (-T) / 2) • u - (2*c) • x
  let e := a + (2*c) • x - p
  have tri : ‖y-p‖^2 ≤ 2 * ‖z‖^2 + 2 * ‖e‖^2 := by
    rw [show y-p = z+e by unfold y z e; abel, norm_add_sq_real]
    have := sq_nonneg ‖z-e‖
    rw [norm_sub_sq_real] at this
    linarith
  have cost : 2*T * ‖z‖^2 ≤ 0.192 * (‖u‖^2 / 2) + ⟪a,x⟫_ℝ + c * ‖x‖^2 - ⟪y,x⟫_ℝ := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*c by unfold c massPrice; positivity)
    calc
      _ ≤ ‖z‖^2 := by
        have cap : 8 * T * c ≤ 1 := clock ht
        linarith only [mul_le_mul_of_nonneg_right cap (sq_nonneg ‖z‖)]
      _ = _ := by
        unfold z y
        rw [norm_sub_sq_real, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs]
        unfold c massPrice
        ring
  unfold e at tri
  linarith only [cost, mul_le_mul_of_nonneg_left tri ht]

/-- Upper price for any forward scalar on the common velocity history.
The two numerical paths need not match the true solution at T. -/
theorem certified (ht : 0 ≤ T) (flow : S.Forward V T u)
    (trial : Path (S.reverseOp V T) S.sourceTest T x r f)
    (dual : Dual (S.reverseOp V T) S.sourceTest T p s) (seed : x 0 = S.detector)
    {g : ℝ → ℝ} (hi : IntegrableOn g (Icc 0 T))
    (bound : ∀ t ∈ Ioo 0 T, g t ≤ lower p r s t) :
    ⟪S.detector,u T⟫_ℝ / 2 - 0.192 * (‖u 0‖^2 / 2) ≤
      value T (massPrice 0.192 T) (S.sourceTest T) x f +
      2*T * ‖S.sourceTest T + (2 * massPrice 0.192 T) • x T - p T‖^2 -
      ∫ t in (0:ℝ)..T, g t := by
  have gain := dual_gain ht flow.dual trial dual (fun _ _ => S.dissipative _) hi bound
  rw [seed, rescaled_start, rescaled_end] at gain
  unfold value
  linarith only [gain, terminal ht (S.sourceTest T) (u 0) (x T) (p T)]

end Galerkin.Band
end
end Navier.Shear.Nonlinear.Column

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.certified' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.certified
