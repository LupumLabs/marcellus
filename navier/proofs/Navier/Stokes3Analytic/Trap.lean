import Navier.Stokes3Analytic.Global

/-! The cubic scalar comparison for the energy trap.

The slope polynomial is `cubic a c r x = -a x + c x² + r`: damping `a`, a cubic coefficient `c`
from the nonlinearity and a constant forcing `r`. `trap_cubic` is the constant barrier `δ` for a
radius `e` with `D⁺ e ≤ cubic (e)` below a threshold `δ' > δ`, under the gate
`r + c δ² ≤ a δ`; it is `Global.trap_of_slope` with the one-sided Lipschitz constant
`max 0 (2 c δ' - a)`. `trap_cubic_sq` is the same barrier for the squared radius `E = e²` with
`D⁺ E ≤ 2 √E cubic (√E)`, the form an energy identity delivers: its slope hypothesis needs no
Dini derivative of `√E` at `E = 0`. `decay_sq` is the exponential comparison of the linear case
`c = 0`: `√E t ≤ r/a + (√E t₀ - r/a) e^(-a (t - t₀))`, by Mathlib's strict fencing theorem
against `(b + η)²` and `η → 0`. Theorem G's energy leg is the case `c = 0`; a metric trap with a
cubic term enters through `c > 0` and the same gate. The convergence bound for `r = 0` and
`c > 0` (the Bernoulli barrier) is not proved here. -/

namespace Navier.Stokes3Analytic.Trap

open Set Filter Topology

/-- The cubic slope polynomial `-a x + c x² + r`. -/
def cubic (a c r x : ℝ) : ℝ := -a * x + c * x ^ 2 + r

/-- With `c = 0` the cubic is the linear slope `r - a x` of `Global.trap_linear`. -/
theorem cubic_zero (a r x : ℝ) : cubic a 0 r x = r - a * x := by
  unfold cubic
  ring

theorem continuous_cubic (a c r : ℝ) : Continuous (cubic a c r) := by
  unfold cubic
  fun_prop

/-- The squared form `2 √y cubic (√y)` of the slope polynomial is continuous. -/
theorem continuous_cubic_sq (a c r : ℝ) :
    Continuous fun y => 2 * Real.sqrt y * cubic a c r (Real.sqrt y) :=
  (continuous_const.mul Real.continuous_sqrt).mul
    ((continuous_cubic a c r).comp Real.continuous_sqrt)

/-- The cubic constant barrier: `D⁺ e ≤ -a e + c e² + r` below `δ' > δ`, `c ≥ 0`, the gate
`r + c δ² ≤ a δ` and `e t₀ ≤ δ` give `e ≤ δ` on `[t₀, t₀ + h]`. -/
theorem trap_cubic {a c r δ δ' t₀ h : ℝ} {e : ℝ → ℝ} (below : δ < δ') (cubic_nonneg : 0 ≤ c)
    (gate : r + c * δ ^ 2 ≤ a * δ) (continuous : ContinuousOn e (Icc t₀ (t₀ + h)))
    (initial : e t₀ ≤ δ)
    (slope_bound : ∀ x ∈ Ico t₀ (t₀ + h), e x < δ' → ∀ q, cubic a c r (e x) < q →
      ∃ᶠ z in 𝓝[>] x, slope e x z < q) :
    ∀ x ∈ Icc t₀ (t₀ + h), e x ≤ δ :=
  Global.trap_of_slope (P := cubic a c r) (Lip := max 0 (c * (2 * δ') - a)) below
    (le_max_left _ _) continuous initial slope_bound
    (by unfold cubic; linarith)
    (fun y inside => by
      unfold cubic
      have gap : 0 ≤ y - δ := sub_nonneg.mpr inside.1
      have expand : -a * y + c * y ^ 2 + r - (-a * δ + c * δ ^ 2 + r) =
          (y - δ) * (c * (y + δ) - a) := by ring
      have first : (y - δ) * (c * (y + δ) - a) ≤ (y - δ) * (c * (2 * δ') - a) :=
        mul_le_mul_of_nonneg_left (by nlinarith [inside.2]) gap
      have second : (y - δ) * (c * (2 * δ') - a) ≤ max 0 (c * (2 * δ') - a) * (y - δ) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) gap
      linarith)

/-- The cubic constant barrier for the squared radius: `D⁺ E ≤ 2 √E cubic (√E)` below `δ'²`,
`0 < δ < δ'`, `a, c, r ≥ 0`, the gate `r + c δ² ≤ a δ` and `E t₀ ≤ δ²` give `E ≤ δ²` on
`[t₀, t₀ + h]`. The one-sided Lipschitz constant on `[δ², δ'²]` is `2 (3 c δ'² + r) / δ`. -/
theorem trap_cubic_sq {a c r δ δ' t₀ h : ℝ} {E : ℝ → ℝ} (positive : 0 < δ) (below : δ < δ')
    (damping : 0 ≤ a) (cubic_nonneg : 0 ≤ c) (forcing : 0 ≤ r) (gate : r + c * δ ^ 2 ≤ a * δ)
    (continuous : ContinuousOn E (Icc t₀ (t₀ + h))) (initial : E t₀ ≤ δ ^ 2)
    (slope_bound : ∀ x ∈ Ico t₀ (t₀ + h), E x < δ' ^ 2 → ∀ q,
      2 * Real.sqrt (E x) * cubic a c r (Real.sqrt (E x)) < q →
        ∃ᶠ z in 𝓝[>] x, slope E x z < q) :
    ∀ x ∈ Icc t₀ (t₀ + h), E x ≤ δ ^ 2 := by
  have squares : δ ^ 2 < δ' ^ 2 := by nlinarith
  have root : Real.sqrt (δ ^ 2) = δ := Real.sqrt_sq positive.le
  refine Global.trap_of_slope (P := fun y => 2 * Real.sqrt y * cubic a c r (Real.sqrt y))
    (Lip := 2 * (3 * c * δ' ^ 2 + r) / δ) squares (by positivity) continuous initial slope_bound
    ?_ ?_
  · show 2 * Real.sqrt (δ ^ 2) * cubic a c r (Real.sqrt (δ ^ 2)) ≤ 0
    rw [root]
    unfold cubic
    nlinarith
  · intro y inside
    show 2 * Real.sqrt y * cubic a c r (Real.sqrt y) ≤
      2 * Real.sqrt (δ ^ 2) * cubic a c r (Real.sqrt (δ ^ 2)) +
        2 * (3 * c * δ' ^ 2 + r) / δ * (y - δ ^ 2)
    rw [root]
    have y0 : 0 ≤ y := (sq_nonneg δ).trans inside.1
    set s := Real.sqrt y with s_def
    have hs : s ^ 2 = y := Real.sq_sqrt y0
    have low : δ ≤ s := by
      rw [← root]
      exact Real.sqrt_le_sqrt inside.1
    have high : s ≤ δ' := by
      rw [s_def, ← Real.sqrt_sq (positive.trans below).le]
      exact Real.sqrt_le_sqrt inside.2
    have gap : 0 ≤ s - δ := sub_nonneg.mpr low
    have K0 : 0 ≤ 3 * c * δ' ^ 2 + r := by positivity
    have key : s * cubic a c r s - δ * cubic a c r δ ≤ (3 * c * δ' ^ 2 + r) * (s - δ) := by
      unfold cubic
      have expand : s * (-a * s + c * s ^ 2 + r) - δ * (-a * δ + c * δ ^ 2 + r) =
          -a * (s - δ) * (s + δ) + c * (s - δ) * (s ^ 2 + s * δ + δ ^ 2) + r * (s - δ) := by
        ring
      have damp : -a * (s - δ) * (s + δ) ≤ 0 := by
        have := mul_nonneg (mul_nonneg damping gap) (by linarith : (0 : ℝ) ≤ s + δ)
        linarith
      have quad : s ^ 2 + s * δ + δ ^ 2 ≤ 3 * δ' ^ 2 := by nlinarith
      have cub : c * (s - δ) * (s ^ 2 + s * δ + δ ^ 2) ≤ c * (s - δ) * (3 * δ' ^ 2) :=
        mul_le_mul_of_nonneg_left quad (mul_nonneg cubic_nonneg gap)
      nlinarith
    have widen : (3 * c * δ' ^ 2 + r) * (s - δ) ≤
        (3 * c * δ' ^ 2 + r) / δ * (y - δ ^ 2) := by
      rw [← hs, show s ^ 2 - δ ^ 2 = (s - δ) * (s + δ) by ring, div_mul_eq_mul_div,
        le_div_iff₀ positive]
      have := mul_nonneg K0 gap
      nlinarith
    have : 2 * (3 * c * δ' ^ 2 + r) / δ * (y - δ ^ 2) =
        2 * ((3 * c * δ' ^ 2 + r) / δ * (y - δ ^ 2)) := by ring
    rw [this]
    linarith

/-- The exponential comparison of the linear case `c = 0` for the squared radius: a continuous
`E` with `D⁺ E ≤ 2 √E (r - a √E)` everywhere, `a > 0`, `r ≥ 0`, satisfies
`√E t ≤ r/a + (√E t₀ - r/a) e^(-a (t - t₀))` on `[t₀, t₀ + h]`. -/
theorem decay_sq {a r t₀ h : ℝ} {E : ℝ → ℝ} (rate : 0 < a) (forcing : 0 ≤ r)
    (continuous : ContinuousOn E (Icc t₀ (t₀ + h)))
    (slope_bound : ∀ x ∈ Ico t₀ (t₀ + h), ∀ q,
      2 * Real.sqrt (E x) * cubic a 0 r (Real.sqrt (E x)) < q →
        ∃ᶠ z in 𝓝[>] x, slope E x z < q) :
    ∀ x ∈ Icc t₀ (t₀ + h),
      Real.sqrt (E x) ≤ r / a + (Real.sqrt (E t₀) - r / a) * Real.exp (-(a * (x - t₀))) := by
  set e0 := Real.sqrt (E t₀) with e0_def
  set b : ℝ → ℝ := fun x => r / a + (e0 - r / a) * Real.exp (-(a * (x - t₀))) with b_def
  have e00 : 0 ≤ e0 := Real.sqrt_nonneg _
  have ra : 0 ≤ r / a := div_nonneg forcing rate.le
  have b0 : ∀ x, t₀ ≤ x → 0 ≤ b x := fun x hx => by
    have one : Real.exp (-(a * (x - t₀))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have pos := (Real.exp_pos (-(a * (x - t₀)))).le
    show 0 ≤ r / a + (e0 - r / a) * Real.exp (-(a * (x - t₀)))
    nlinarith
  have hb : ∀ x, HasDerivAt b (r - a * b x) x := fun x => by
    have inner : HasDerivAt (fun y => -(a * (y - t₀))) (-(a * 1)) x :=
      (((hasDerivAt_id x).sub_const t₀).const_mul a).neg
    refine ((inner.exp.const_mul (e0 - r / a)).const_add (r / a)).congr_deriv ?_
    show (e0 - r / a) * (Real.exp (-(a * (x - t₀))) * -(a * 1)) =
      r - a * (r / a + (e0 - r / a) * Real.exp (-(a * (x - t₀))))
    field_simp
    ring
  have perturbed : ∀ η, 0 < η → ∀ x ∈ Icc t₀ (t₀ + h), E x ≤ (b x + η) ^ 2 := by
    intro η hη
    refine image_le_of_liminf_slope_right_lt_deriv_boundary continuous slope_bound
      (B := fun x => (b x + η) ^ 2) (B' := fun x => 2 * (b x + η) * (r - a * b x)) ?_
      (fun x => (((hb x).add_const η).pow 2).congr_deriv (by simp)) ?_
    · show E t₀ ≤ (b t₀ + η) ^ 2
      have bt : b t₀ = e0 := by simp [b_def]
      rw [bt]
      have : E t₀ ≤ e0 ^ 2 := by
        rcases le_or_gt 0 (E t₀) with h0 | h0
        · rw [e0_def, Real.sq_sqrt h0]
        · nlinarith [sq_nonneg e0]
      nlinarith
    · intro x hx touch
      have bx := b0 x hx.1
      have root : Real.sqrt (E x) = b x + η := by
        rw [touch]
        exact Real.sqrt_sq (by linarith)
      show 2 * Real.sqrt (E x) * cubic a 0 r (Real.sqrt (E x)) < 2 * (b x + η) * (r - a * b x)
      rw [root, cubic_zero]
      have : 0 < 2 * a * η * (b x + η) := by
        have : 0 < b x + η := by linarith
        positivity
      nlinarith
  intro x hx
  have bx := b0 x hx.1
  refine le_of_forall_pos_le_add fun η hη => ?_
  have := perturbed η hη x hx
  calc Real.sqrt (E x) ≤ Real.sqrt ((b x + η) ^ 2) := Real.sqrt_le_sqrt this
    _ = b x + η := Real.sqrt_sq (by linarith)

end Navier.Stokes3Analytic.Trap

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.Trap.cubic_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trap.cubic_zero

/-- info: 'Navier.Stokes3Analytic.Trap.continuous_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trap.continuous_cubic

/-- info: 'Navier.Stokes3Analytic.Trap.continuous_cubic_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trap.continuous_cubic_sq

/-- info: 'Navier.Stokes3Analytic.Trap.trap_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trap.trap_cubic

/-- info: 'Navier.Stokes3Analytic.Trap.trap_cubic_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trap.trap_cubic_sq

/-- info: 'Navier.Stokes3Analytic.Trap.decay_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trap.decay_sq
