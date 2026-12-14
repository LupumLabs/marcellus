import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The complementary error function from the Gaussian integral, with the facts the drift layer
needs.

`A (x) = ∫_0^x exp (-s²)` and `erfc x = 1 - (2 / √π) A (x)`. The fundamental theorem of calculus
gives `erfc' = -(2 / √π) exp (-x²)`. The half-line Gaussian integral `∫_0^∞ exp (-s²) = √π / 2`
gives `erfc x = (2 / √π) ∫_x^∞ exp (-s²)`, so `erfc ≥ 0`; `s / x ≥ 1` on `(x, ∞)` gives the Mills
bound `erfc x ≤ exp (-x²) / (√π x)` for `x > 0`, and with the monotone difference below `1 / √π`
it gives `erfc x ≤ exp (-x²)` for `x ≥ 0`. Signed Taylor remainders: for `z ≥ 0` and every `n`,
`(-1)^n (exp (-z) - ∑_{j < n} (-z)^j / j!) ≥ 0` by induction (each remainder is zero at `0` and has
the previous one as derivative), and for `u ≥ 0`,
`(-1)^n (A (u) - ∑_{j < n} (-1)^j u^(2j+1) / (j! (2j+1))) ≥ 0`, whose derivative is the
exponential remainder at `u²`. -/

namespace Navier.Semantics.Erfc

open Real Set Filter MeasureTheory Finset
open scoped Topology

set_option autoImplicit false

noncomputable section

/-! ### Definition and derivative -/

/-- `A (x) = ∫_0^x exp (-s²)`. -/
def gaussPart (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, exp (-s ^ 2)

/-- `erfc x = 1 - (2 / √π) A (x)`. -/
def erfc (x : ℝ) : ℝ := 1 - 2 / Real.sqrt π * gaussPart x

/-- The Gaussian is continuous. -/
theorem continuous_gauss : Continuous fun s : ℝ => exp (-s ^ 2) := by fun_prop

/-- `A' = exp (-x²)`. -/
theorem hasDerivAt_gaussPart (x : ℝ) : HasDerivAt gaussPart (exp (-x ^ 2)) x :=
  (continuous_gauss.integral_hasStrictDerivAt 0 x).hasDerivAt

/-- **E1.** `erfc' = -(2 / √π) exp (-x²)`. -/
theorem hasDerivAt_erfc (x : ℝ) : HasDerivAt erfc (-(2 / Real.sqrt π * exp (-x ^ 2))) x :=
  ((hasDerivAt_gaussPart x).const_mul (2 / Real.sqrt π)).const_sub 1

/-- `erfc` is continuous. -/
theorem continuous_erfc : Continuous erfc :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_erfc x).continuousAt

/-- `A (0) = 0`. -/
theorem gaussPart_zero : gaussPart 0 = 0 := intervalIntegral.integral_same

/-- `erfc 0 = 1`. -/
theorem erfc_zero : erfc 0 = 1 := by simp [erfc, gaussPart_zero]

/-! ### The half line -/

/-- The Gaussian is integrable. -/
theorem integrable_gauss : Integrable fun s : ℝ => exp (-s ^ 2) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) one_pos

/-- `A (x) + ∫_x^∞ exp (-s²) = √π / 2`. -/
theorem gaussPart_add_Ioi (x : ℝ) :
    gaussPart x + ∫ s in Ioi x, exp (-s ^ 2) = Real.sqrt π / 2 := by
  rw [gaussPart, intervalIntegral.integral_interval_add_Ioi integrable_gauss.integrableOn
    integrable_gauss.integrableOn]
  simpa using integral_gaussian_Ioi 1

/-- **E3.** `erfc x = (2 / √π) ∫_x^∞ exp (-s²)`. -/
theorem erfc_eq_Ioi (x : ℝ) : erfc x = 2 / Real.sqrt π * ∫ s in Ioi x, exp (-s ^ 2) := by
  have hπ : 0 < Real.sqrt π := Real.sqrt_pos.2 pi_pos
  have h : gaussPart x = Real.sqrt π / 2 - ∫ s in Ioi x, exp (-s ^ 2) := by
    linarith [gaussPart_add_Ioi x]
  rw [erfc, h]
  field_simp
  ring

/-- `erfc ≥ 0`. -/
theorem erfc_nonneg (x : ℝ) : 0 ≤ erfc x := by
  rw [erfc_eq_Ioi]
  exact mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioi fun s _ => (exp_pos _).le)

/-- `exp (-s²) → 0`. -/
theorem tendsto_gauss : Tendsto (fun s : ℝ => exp (-s ^ 2)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))

/-- `∫_x^∞ s exp (-s²) = exp (-x²) / 2`, for `x ≥ 0`, with integrability. -/
theorem moment_Ioi {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun s => s * exp (-s ^ 2)) (Ioi x) ∧
      ∫ s in Ioi x, s * exp (-s ^ 2) = exp (-x ^ 2) / 2 := by
  have deriv : ∀ s ∈ Ici x, HasDerivAt (fun s => -(exp (-s ^ 2) / 2)) (s * exp (-s ^ 2)) s := by
    intro s _
    have := (((hasDerivAt_pow 2 s).neg.exp).div_const 2).neg
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply]
    norm_num
    ring
  have lim : Tendsto (fun s : ℝ => -(exp (-s ^ 2) / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_gauss.div_const 2).neg
  have int : IntegrableOn (fun s => s * exp (-s ^ 2)) (Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg' deriv
      (fun s hs => mul_nonneg (hx.trans hs.out.le) (exp_pos _).le) lim
  refine ⟨int, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' deriv int lim]
  ring

/-- **E5, Mills.** `erfc x ≤ exp (-x²) / (√π x)` for `x > 0`. -/
theorem erfc_le_mills {x : ℝ} (hx : 0 < x) : erfc x ≤ exp (-x ^ 2) / (Real.sqrt π * x) := by
  have hπ : 0 < Real.sqrt π := Real.sqrt_pos.2 pi_pos
  obtain ⟨int, value⟩ := moment_Ioi hx.le
  have mono : ∫ s in Ioi x, exp (-s ^ 2) ≤ ∫ s in Ioi x, s * exp (-s ^ 2) / x := by
    refine setIntegral_mono_on integrable_gauss.integrableOn (int.div_const x) measurableSet_Ioi
      fun s hs => ?_
    rw [le_div_iff₀ hx]
    have := exp_pos (-s ^ 2)
    nlinarith [hs.out]
  rw [integral_div, value] at mono
  rw [erfc_eq_Ioi]
  calc 2 / Real.sqrt π * ∫ s in Ioi x, exp (-s ^ 2)
      ≤ 2 / Real.sqrt π * (exp (-x ^ 2) / 2 / x) :=
        mul_le_mul_of_nonneg_left mono (by positivity)
    _ = exp (-x ^ 2) / (Real.sqrt π * x) := by field_simp

/-- A function continuous on `[a, b]` with nonnegative derivative inside grows from `a`. -/
theorem grows_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 ≤ f' x) {x : ℝ} (hx : x ∈ Icc a b) : f a ≤ f x := by
  have mono : MonotoneOn f (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [interior_Icc] at hy
        rw [(hd y).deriv]
        exact hpos y hy)
  exact mono ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1

/-- A function with nonnegative derivative on `(a, ∞)` grows from `a`. -/
theorem grows_of_deriv_Ici {f f' : ℝ → ℝ} {a : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hpos : ∀ x, a < x → 0 ≤ f' x) {x : ℝ} (hx : a ≤ x) : f a ≤ f x :=
  grows_of_deriv (b := x) hd (fun y hy => hpos y hy.1) ⟨hx, le_rfl⟩

/-- **E4.** `erfc x ≤ exp (-x²)` for `x ≥ 0`: Mills where `√π x ≥ 1`, and below the difference
`exp (-y²) - erfc y` grows from `0` with derivative `2 exp (-y²) (1 / √π - y)`. -/
theorem erfc_le_exp {x : ℝ} (hx : 0 ≤ x) : erfc x ≤ exp (-x ^ 2) := by
  have hπ : 0 < Real.sqrt π := Real.sqrt_pos.2 pi_pos
  rcases le_or_gt 1 (Real.sqrt π * x) with large | small
  · have hx' : 0 < x := by
      rcases hx.eq_or_lt with h | h
      · rw [← h, mul_zero] at large; linarith
      · exact h
    refine (erfc_le_mills hx').trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [exp_pos (-x ^ 2)]
  · have hd : ∀ y, HasDerivAt (fun y => exp (-y ^ 2) - erfc y)
        (exp (-y ^ 2) * (-(2 * y)) + 2 / Real.sqrt π * exp (-y ^ 2)) y := by
      intro y
      have := ((hasDerivAt_pow 2 y).neg.exp).sub (hasDerivAt_erfc y)
      refine this.congr_deriv ?_
      simp only [Pi.neg_apply]
      norm_num
    have grow := grows_of_deriv hd (a := 0) (b := 1 / Real.sqrt π) (x := x) (fun y hy => by
      have : y * Real.sqrt π ≤ 1 := by
        have := hy.2
        rw [lt_div_iff₀ hπ] at this
        linarith
      have e := exp_pos (-y ^ 2)
      have : 2 / Real.sqrt π * exp (-y ^ 2) = 2 * exp (-y ^ 2) * (1 / Real.sqrt π) := by ring
      rw [this]
      have : y ≤ 1 / Real.sqrt π := hy.2.le
      nlinarith) ⟨hx, by rw [le_div_iff₀ hπ]; linarith⟩
    simp only [erfc_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      exp_zero, sub_self] at grow
    linarith

/-- `erfc` is antitone: its derivative `-(2 / √π) exp (-x²)` is negative. -/
theorem erfc_antitone : Antitone erfc := by
  intro x y hxy
  have hd : ∀ t, HasDerivAt (fun t => -erfc t) (2 / Real.sqrt π * exp (-t ^ 2)) t := fun t => by
    have := (hasDerivAt_erfc t).neg
    rwa [neg_neg] at this
  have := grows_of_deriv_Ici hd (fun t _ => by positivity) hxy
  linarith

/-- `erfc → 0` at `∞`. -/
theorem tendsto_erfc : Tendsto erfc atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_gauss
    (Eventually.of_forall erfc_nonneg)
    ((eventually_ge_atTop 0).mono fun _ hx => erfc_le_exp hx)

/-! ### Signed Taylor remainders -/

/-- The exponential remainder `(-1)^n (exp (-z) - ∑_{j < n} (-z)^j / j!)`. -/
def expRemainder (n : ℕ) (z : ℝ) : ℝ :=
  (-1) ^ n * (exp (-z) - ∑ j ∈ range n, (-z) ^ j / (j.factorial : ℝ))

private theorem hasDerivAt_expSum (n : ℕ) (z : ℝ) :
    HasDerivAt (fun z => ∑ j ∈ range (n + 1), (-z) ^ j / (j.factorial : ℝ))
      (-∑ j ∈ range n, (-z) ^ j / (j.factorial : ℝ)) z := by
  induction n with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, range_zero, sum_empty, neg_zero]
    exact hasDerivAt_const z 1
  | succ n ih =>
    have e : (fun z => ∑ j ∈ range (n + 1 + 1), (-z) ^ j / (j.factorial : ℝ)) =
        fun z => ∑ j ∈ range (n + 1), (-z) ^ j / (j.factorial : ℝ) +
          (-z) ^ (n + 1) / ((n + 1).factorial : ℝ) := funext fun z => sum_range_succ _ _
    rw [e, sum_range_succ, neg_add]
    refine ih.add ?_
    have := ((hasDerivAt_neg z).pow (n + 1)).div_const ((n + 1).factorial : ℝ)
    refine this.congr_deriv ?_
    rw [Nat.factorial_succ]
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp

/-- The remainder of order `n + 1` has the remainder of order `n` as derivative. -/
theorem hasDerivAt_expRemainder (n : ℕ) (z : ℝ) :
    HasDerivAt (expRemainder (n + 1)) (expRemainder n z) z := by
  have := (((hasDerivAt_neg z).exp).sub (hasDerivAt_expSum n z)).const_mul ((-1 : ℝ) ^ (n + 1))
  unfold expRemainder
  refine this.congr_deriv ?_
  rw [pow_succ]
  ring

/-- **E7.** `(-1)^n (exp (-z) - ∑_{j < n} (-z)^j / j!) ≥ 0` for `z ≥ 0` and every `n`. -/
theorem expRemainder_nonneg (n : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ expRemainder n z := by
  induction n generalizing z with
  | zero => simp [expRemainder, (exp_pos _).le]
  | succ n ih =>
    have zero : expRemainder (n + 1) 0 = 0 := by
      simp [expRemainder, sum_range_succ']
    have := grows_of_deriv_Ici (hasDerivAt_expRemainder n) (fun y hy => ih hy.le) hz
    rwa [zero] at this

/-- The partial Taylor sum of `A`, `∑_{j < n} (-1)^j u^(2j+1) / (j! (2j+1))`. -/
def gaussTaylor (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ range n, (-1) ^ j * u ^ (2 * j + 1) / ((j.factorial : ℝ) * (2 * j + 1))

/-- The remainder `(-1)^n (A (u) - ∑_{j < n} (-1)^j u^(2j+1) / (j! (2j+1)))`. -/
def gaussRemainder (n : ℕ) (u : ℝ) : ℝ := (-1) ^ n * (gaussPart u - gaussTaylor n u)

private theorem hasDerivAt_gaussTaylor (n : ℕ) (u : ℝ) :
    HasDerivAt (gaussTaylor n) (∑ j ∈ range n, (-(u ^ 2)) ^ j / (j.factorial : ℝ)) u := by
  unfold gaussTaylor
  have := HasDerivAt.fun_sum (u := range n) (x := u)
    (A := fun j (u : ℝ) => (-1) ^ j * u ^ (2 * j + 1) / ((j.factorial : ℝ) * (2 * j + 1)))
    (fun j _ => ((hasDerivAt_pow (2 * j + 1) u).const_mul ((-1 : ℝ) ^ j)).div_const _)
  refine this.congr_deriv (sum_congr rfl fun j _ => ?_)
  have : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  have : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [show (-(u ^ 2)) ^ j = (-1) ^ j * u ^ (2 * j) by rw [neg_pow, ← pow_mul], Nat.add_sub_cancel]
  push_cast
  field_simp

/-- The derivative of the Gaussian remainder is the exponential remainder at `u²`. -/
theorem hasDerivAt_gaussRemainder (n : ℕ) (u : ℝ) :
    HasDerivAt (gaussRemainder n) (expRemainder n (u ^ 2)) u := by
  have := ((hasDerivAt_gaussPart u).sub (hasDerivAt_gaussTaylor n u)).const_mul ((-1 : ℝ) ^ n)
  unfold gaussRemainder expRemainder
  exact this

/-- **E8.** `(-1)^n (A (u) - ∑_{j < n} (-1)^j u^(2j+1) / (j! (2j+1))) ≥ 0` for `u ≥ 0`. -/
theorem gaussRemainder_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ gaussRemainder n u := by
  have zero : gaussRemainder n 0 = 0 := by
    simp [gaussRemainder, gaussTaylor, gaussPart_zero]
  have := grows_of_deriv_Ici (hasDerivAt_gaussRemainder n)
    (fun y _ => expRemainder_nonneg n (sq_nonneg y)) hu
  rwa [zero] at this

end

end Navier.Semantics.Erfc

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.Erfc.gaussPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.gaussPart

/-- info: 'Navier.Semantics.Erfc.erfc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.erfc

/-- info: 'Navier.Semantics.Erfc.continuous_gauss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.continuous_gauss

/-- info: 'Navier.Semantics.Erfc.hasDerivAt_gaussPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.hasDerivAt_gaussPart

/-- info: 'Navier.Semantics.Erfc.hasDerivAt_erfc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.hasDerivAt_erfc

/-- info: 'Navier.Semantics.Erfc.continuous_erfc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.continuous_erfc

/-- info: 'Navier.Semantics.Erfc.gaussPart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.gaussPart_zero

/-- info: 'Navier.Semantics.Erfc.erfc_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.erfc_zero

/-- info: 'Navier.Semantics.Erfc.integrable_gauss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.integrable_gauss

/-- info: 'Navier.Semantics.Erfc.gaussPart_add_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.gaussPart_add_Ioi

/-- info: 'Navier.Semantics.Erfc.erfc_eq_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.erfc_eq_Ioi

/-- info: 'Navier.Semantics.Erfc.erfc_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.erfc_nonneg

/-- info: 'Navier.Semantics.Erfc.tendsto_gauss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.tendsto_gauss

/-- info: 'Navier.Semantics.Erfc.moment_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.moment_Ioi

/-- info: 'Navier.Semantics.Erfc.erfc_le_mills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.erfc_le_mills

/-- info: 'Navier.Semantics.Erfc.grows_of_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.grows_of_deriv

/-- info: 'Navier.Semantics.Erfc.grows_of_deriv_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.grows_of_deriv_Ici

/-- info: 'Navier.Semantics.Erfc.erfc_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.erfc_le_exp

/-- info: 'Navier.Semantics.Erfc.erfc_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.erfc_antitone

/-- info: 'Navier.Semantics.Erfc.tendsto_erfc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.tendsto_erfc

/-- info: 'Navier.Semantics.Erfc.expRemainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.expRemainder

/-- info: 'Navier.Semantics.Erfc.hasDerivAt_expRemainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.hasDerivAt_expRemainder

/-- info: 'Navier.Semantics.Erfc.expRemainder_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.expRemainder_nonneg

/-- info: 'Navier.Semantics.Erfc.gaussTaylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.gaussTaylor

/-- info: 'Navier.Semantics.Erfc.gaussRemainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.gaussRemainder

/-- info: 'Navier.Semantics.Erfc.hasDerivAt_gaussRemainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.hasDerivAt_gaussRemainder

/-- info: 'Navier.Semantics.Erfc.gaussRemainder_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.Erfc.gaussRemainder_nonneg
