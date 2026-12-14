import Navier.Semantics.Erfc
import Navier.Semantics.DriftSharpMeaning

/-! The shape `γ = erfc (· / 2)` of the laminar step layer: its moments, its near and far
profile moments, and the moment words of the kernel checked once against a fixed table.

With `r = erfc (x / 2)`, `e = exp (-x² / 4)` and `c = 1 / √π`, the moments
`F_m (x) = ∫_0^x y^m γ` are `F_0 = x r + 2 c (1 - e)`, `F_1 = x² r / 2 - c x e + 1 - r`,
`F_2 = x³ r / 3 + c (8 - (2 x² + 8) e) / 3` (each side has derivative `x^m γ` and vanishes at `0`),
and `1 - F_1 = r (1 - x² / 2) + c x e ≥ 0` by Mills at `x / 2`. With
`T (a) = (1 - 2 a²) erfc (a)² + 4 c a exp (-a²) erfc (a) - 2 c² exp (-a²)²`, `T' = -4 a erfc²`,
so `∫_0^X x γ² = T (0) - T (X / 2) = 1 - 2 / π - T (X / 2)`; `-T (b) ≤ (2 b² + 2 c²) exp (-b²)²`
tends to `0`, so `∫_0^16 x γ² ≤ 1 - 2 / π`. Mills at `x / 2` and `1 / x ≤ x / 256` give
`x γ² ≤ x exp (-x² / 2) / (64 π)` on `[16, ∞)`, so `∫_16^X x γ² ≤ exp (-128) / (64 π)`.

The nodal moments `F_m (k / 5)` are `P_m + c Q_m (A, E)`, `A = A (k / 10)`,
`E = exp (-k² / 100)`, linear in `A` and `E`. `momentWords` is the table of the 243 binary64
words of the test-side proposer (`definite.rs`: the 300-term series at `2^-160`, Machin pi,
rounded outward by `below`, `above`), `(n_lo, e_lo, n_hi, e_hi)` at index `3 k + m`, each word
`n / 2^e`. `momentTableOk` encloses `A` and `E` by 240 signed Taylor terms in units of `2^-110`
(floor and ceiling per term, the first omitted term on the side of the remainder, E7 and E8),
`c` by 96-bit words with `c_lo² π_hi ≤ 1 ≤ c_hi² π_lo` at the Mathlib 20-digit pi decimals, and
checks every word against the corners of `P_m + c Q_m`; the upper word `1` of `F_1` is left to
`F_1 ≤ 1`. It is evaluated once by the Lean kernel (`decide +kernel`). A kernel whose words are
no tighter than the table (`MomentTableRows`) then satisfies the moment premise, and with the
near and far moments `ErfcProfile` (`erfcProfile_of_rows`). -/

namespace Navier.Semantics.ErfcShape

open Real Set Filter MeasureTheory Finset
open scoped Topology
open Erfc DriftAssembly DriftRelaxation DriftSharpMeaning

set_option autoImplicit false

noncomputable section

/-! ### The shape and its derivative -/

/-- The step shape `γ (x) = erfc (x / 2)`. -/
def shape (x : ℝ) : ℝ := erfc (x / 2)

/-- `c = 1 / √π`. -/
def rootPi : ℝ := (Real.sqrt π)⁻¹

/-- `c > 0`. -/
theorem rootPi_pos : 0 < rootPi := inv_pos.2 (Real.sqrt_pos.2 pi_pos)

/-- `c² = 1 / π`. -/
theorem rootPi_sq : rootPi ^ 2 = π⁻¹ := by
  rw [rootPi, inv_pow, Real.sq_sqrt pi_pos.le]

/-- `γ' = -c exp (-x² / 4)`. -/
theorem hasDerivAt_shape (x : ℝ) : HasDerivAt shape (-(rootPi * exp (-x ^ 2 / 4))) x := by
  have := (hasDerivAt_erfc (x / 2)).comp x ((hasDerivAt_id' x).div_const 2)
  refine this.congr_deriv ?_
  rw [rootPi, show (x / 2) ^ 2 = x ^ 2 / 4 by ring, neg_div]
  field_simp

/-- `(exp (-x² / 4))' = -(x / 2) exp (-x² / 4)`. -/
theorem hasDerivAt_quarter (x : ℝ) :
    HasDerivAt (fun x => exp (-x ^ 2 / 4)) (-(x / 2) * exp (-x ^ 2 / 4)) x := by
  have := ((hasDerivAt_pow 2 x).neg.div_const 4).exp
  refine this.congr_deriv ?_
  simp only [Pi.neg_apply]
  norm_num
  ring

/-- `γ` is continuous. -/
theorem continuous_shape : Continuous shape :=
  continuous_erfc.comp (continuous_id.div_const 2)

/-- `γ ≥ 0`. -/
theorem shape_nonneg (x : ℝ) : 0 ≤ shape x := erfc_nonneg _

/-! ### The moments in closed form (E9) -/

/-- `F_0 = x r + 2 c (1 - e)`. -/
def closed0 (x : ℝ) : ℝ := x * shape x + 2 * rootPi * (1 - exp (-x ^ 2 / 4))

/-- `F_1 = x² r / 2 - c x e + 1 - r`. -/
def closed1 (x : ℝ) : ℝ :=
  x ^ 2 * shape x / 2 - rootPi * x * exp (-x ^ 2 / 4) + 1 - shape x

/-- `F_2 = x³ r / 3 + c (8 - (2 x² + 8) e) / 3`. -/
def closed2 (x : ℝ) : ℝ :=
  x ^ 3 * shape x / 3 + rootPi * (8 - (2 * x ^ 2 + 8) * exp (-x ^ 2 / 4)) / 3

/-- The closed forms of the three moments. -/
def closed : ℕ → ℝ → ℝ
  | 0 => closed0
  | 1 => closed1
  | _ => closed2

private theorem hasDerivAt_closed0 (x : ℝ) : HasDerivAt closed0 (x ^ 0 * shape x) x := by
  have := ((hasDerivAt_id' x).mul (hasDerivAt_shape x)).add
    (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_quarter x)).const_mul (2 * rootPi))
  refine this.congr_deriv ?_
  ring

private theorem hasDerivAt_closed1 (x : ℝ) : HasDerivAt closed1 (x ^ 1 * shape x) x := by
  have := (((((hasDerivAt_pow 2 x).mul (hasDerivAt_shape x)).div_const 2).sub
    (((hasDerivAt_id' x).const_mul rootPi).mul (hasDerivAt_quarter x))).add_const 1).sub
    (hasDerivAt_shape x)
  refine this.congr_deriv ?_
  push_cast
  ring

private theorem hasDerivAt_closed2 (x : ℝ) : HasDerivAt closed2 (x ^ 2 * shape x) x := by
  have := (((hasDerivAt_pow 3 x).mul (hasDerivAt_shape x)).div_const 3).add
    ((((hasDerivAt_const x (8 : ℝ)).sub ((((hasDerivAt_pow 2 x).const_mul 2).add_const 8).mul
      (hasDerivAt_quarter x))).const_mul rootPi).div_const 3)
  refine this.congr_deriv ?_
  push_cast
  ring

/-- Each closed form has derivative `x^m γ`. -/
theorem hasDerivAt_closed (m : ℕ) (x : ℝ) (hm : m < 3) :
    HasDerivAt (closed m) (x ^ m * shape x) x := by
  interval_cases m
  · exact hasDerivAt_closed0 x
  · exact hasDerivAt_closed1 x
  · exact hasDerivAt_closed2 x

/-- Each closed form vanishes at `0`. -/
theorem closed_zero (m : ℕ) (hm : m < 3) : closed m 0 = 0 := by
  interval_cases m <;> simp [closed, closed0, closed1, closed2, shape, erfc_zero]

/-- **E9.** `F_m (x) = ∫_0^x y^m γ` in closed form, `m < 3`. -/
theorem moment_eq_closed (m : ℕ) (hm : m < 3) (x : ℝ) : moment shape m x = closed m x := by
  rw [moment, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hasDerivAt_closed m y hm)
    ((continuous_pow m |>.mul continuous_shape).intervalIntegrable 0 x), closed_zero m hm,
    sub_zero]

/-- **E10.** `F_1 (x) ≤ 1` for `x ≥ 0`: `1 - F_1 = r (1 - x² / 2) + c x e`, and where `x² > 2`
Mills at `x / 2` gives `r (x² / 2 - 1) ≤ c e (x - 2 / x) ≤ c x e`. -/
theorem moment_one_le (x : ℝ) (hx : 0 ≤ x) : moment shape 1 x ≤ 1 := by
  rw [moment_eq_closed 1 (by norm_num)]
  show closed1 x ≤ 1
  unfold closed1
  have r := shape_nonneg x
  have e := exp_pos (-x ^ 2 / 4)
  have c := rootPi_pos
  rcases le_or_gt (x ^ 2) 2 with small | large
  · nlinarith [mul_nonneg (mul_nonneg c.le hx) e.le]
  · have hx' : 0 < x := by nlinarith
    have mills := erfc_le_mills (half_pos hx')
    rw [show -(x / 2) ^ 2 = -x ^ 2 / 4 by ring] at mills
    have hπ : 0 < Real.sqrt π := Real.sqrt_pos.2 pi_pos
    have bound : shape x * (Real.sqrt π * x) ≤ 2 * exp (-x ^ 2 / 4) := by
      have := (le_div_iff₀ (by positivity)).mp mills
      unfold shape
      linarith
    have cr : rootPi * Real.sqrt π = 1 := inv_mul_cancel₀ hπ.ne'
    -- r (x² / 2 - 1) x √π ≤ 2 e (x² / 2 - 1) ≤ x² e, so r (x² / 2 - 1) ≤ c x e
    have key : shape x * (x ^ 2 / 2 - 1) * (Real.sqrt π * x) ≤ x ^ 2 * exp (-x ^ 2 / 4) := by
      have := mul_le_mul_of_nonneg_right bound (by linarith : (0 : ℝ) ≤ x ^ 2 / 2 - 1)
      nlinarith
    have key' : shape x * (x ^ 2 / 2 - 1) ≤ rootPi * x * exp (-x ^ 2 / 4) := by
      have scaled := mul_le_mul_of_nonneg_left key (mul_nonneg c.le (inv_nonneg.2 hx'.le))
      have l : rootPi * x⁻¹ * (shape x * (x ^ 2 / 2 - 1) * (Real.sqrt π * x)) =
          shape x * (x ^ 2 / 2 - 1) * (rootPi * Real.sqrt π) * (x⁻¹ * x) := by ring
      have r' : rootPi * x⁻¹ * (x ^ 2 * exp (-x ^ 2 / 4)) =
          rootPi * x * exp (-x ^ 2 / 4) * (x⁻¹ * x) := by ring
      rw [l, r', cr, inv_mul_cancel₀ hx'.ne', mul_one, mul_one, mul_one] at scaled
      exact scaled
    nlinarith

/-! ### The near and far profile moments (E11, E12) -/

/-- `T (a) = (1 - 2 a²) erfc (a)² + 4 c a exp (-a²) erfc (a) - 2 c² exp (-a²)²`. -/
def nearTail (a : ℝ) : ℝ :=
  (1 - 2 * a ^ 2) * erfc a ^ 2 + 4 * rootPi * a * exp (-a ^ 2) * erfc a -
    2 * rootPi ^ 2 * exp (-a ^ 2) ^ 2

private theorem hasDerivAt_erfc' (a : ℝ) :
    HasDerivAt erfc (-(2 * rootPi * exp (-a ^ 2))) a := by
  refine (hasDerivAt_erfc a).congr_deriv ?_
  rw [rootPi, div_eq_mul_inv]

private theorem hasDerivAt_gauss' (a : ℝ) :
    HasDerivAt (fun a => exp (-a ^ 2)) (-(2 * a) * exp (-a ^ 2)) a := by
  have := (hasDerivAt_pow 2 a).neg.exp
  refine this.congr_deriv ?_
  simp only [Pi.neg_apply]
  norm_num
  ring

/-- `T' = -4 a erfc (a)²`. -/
theorem hasDerivAt_nearTail (a : ℝ) :
    HasDerivAt nearTail (-(4 * a * erfc a ^ 2)) a := by
  have e := hasDerivAt_gauss' a
  have r := hasDerivAt_erfc' a
  have := ((((hasDerivAt_const a (1 : ℝ)).sub ((hasDerivAt_pow 2 a).const_mul 2)).mul
    (r.pow 2)).add ((((hasDerivAt_id' a).const_mul (4 * rootPi)).mul e).mul r)).sub
    ((e.pow 2).const_mul (2 * rootPi ^ 2))
  refine this.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  norm_num
  ring

/-- `T (0) = 1 - 2 / π`. -/
theorem nearTail_zero : nearTail 0 = 1 - 2 / π := by
  simp [nearTail, erfc_zero, rootPi_sq, div_eq_mul_inv]

/-- **E11.** `∫_0^X x γ² = 1 - 2 / π - T (X / 2)`. -/
theorem near_eq (X : ℝ) : ∫ x in (0 : ℝ)..X, x * shape x ^ 2 = 1 - 2 / π - nearTail (X / 2) := by
  have hd : ∀ x ∈ uIcc 0 X, HasDerivAt (fun x => -nearTail (x / 2)) (x * shape x ^ 2) x := by
    intro x _
    have := ((hasDerivAt_nearTail (x / 2)).comp x ((hasDerivAt_id' x).div_const 2)).neg
    refine this.congr_deriv ?_
    simp only [shape]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.mul (continuous_shape.pow 2)).intervalIntegrable 0 X)]
  simp only [zero_div, nearTail_zero]
  ring

/-- `-T (b) ≤ (2 b² + 2 c²) exp (-b²)²` for `b ≥ 0`. -/
theorem neg_nearTail_le {b : ℝ} (hb : 0 ≤ b) :
    -nearTail b ≤ (2 * b ^ 2 + 2 * rootPi ^ 2) * exp (-b ^ 2) ^ 2 := by
  have r0 := erfc_nonneg b
  have r1 := erfc_le_exp hb
  have e := exp_pos (-b ^ 2)
  have c := rootPi_pos
  unfold nearTail
  have cross : 0 ≤ 4 * rootPi * b * exp (-b ^ 2) * erfc b := by positivity
  have square : erfc b ^ 2 ≤ exp (-b ^ 2) ^ 2 := pow_le_pow_left₀ r0 r1 2
  nlinarith [mul_le_mul_of_nonneg_left square (by positivity : (0 : ℝ) ≤ 2 * b ^ 2),
    sq_nonneg (erfc b)]

/-- `(2 b² + 2 c²) exp (-b²)² → 0`. -/
theorem tendsto_nearBound :
    Tendsto (fun b : ℝ => (2 * b ^ 2 + 2 * rootPi ^ 2) * exp (-b ^ 2) ^ 2) atTop (𝓝 0) := by
  have poly : Tendsto (fun b : ℝ => b ^ 2 * exp (-b ^ 2)) atTop (𝓝 0) := by
    have := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_pow_atTop (n := 2) two_ne_zero)
    refine this.congr fun b => ?_
    simp only [Function.comp, pow_one]
  have total := ((poly.mul tendsto_gauss).const_mul 2).add
    ((tendsto_gauss.pow 2).const_mul (2 * rootPi ^ 2))
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at total
  refine total.congr fun b => ?_
  ring

/-- **The near moment.** `∫_0^16 x γ² ≤ 1 - 2 / π`: for every `b ≥ 8` it is at most
`∫_0^(2b) x γ² = 1 - 2 / π - T (b)`, and `-T (b) → 0`. -/
theorem near_le : ∫ x in (0 : ℝ)..16, x * shape x ^ 2 ≤ 1 - 2 / π := by
  have int : ∀ X, IntervalIntegrable (fun x => x * shape x ^ 2) volume 0 X := fun X =>
    (continuous_id.mul (continuous_shape.pow 2)).intervalIntegrable 0 X
  have lim : Tendsto (fun b : ℝ => 1 - 2 / π + (2 * b ^ 2 + 2 * rootPi ^ 2) * exp (-b ^ 2) ^ 2)
      atTop (𝓝 (1 - 2 / π)) := by
    simpa using tendsto_nearBound.const_add (1 - 2 / π)
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop (8 : ℝ)] with b hb
  have mono : ∫ x in (0 : ℝ)..16, x * shape x ^ 2 ≤ ∫ x in (0 : ℝ)..(2 * b), x * shape x ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by linarith)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx =>
        mul_nonneg (by linarith [hx.1]) (sq_nonneg _))) (int (2 * b))
  rw [near_eq (2 * b), show 2 * b / 2 = b by ring] at mono
  linarith [neg_nearTail_le (by linarith : (0 : ℝ) ≤ b)]

/-- **E12, the far moment.** `∫_16^X x γ² ≤ exp (-128) / (64 π)` for `X ≥ 16`. -/
theorem far_le {X : ℝ} (hX : 16 ≤ X) :
    ∫ x in (16 : ℝ)..X, x * shape x ^ 2 ≤ exp (-128) / (64 * π) := by
  have hπ : 0 < Real.sqrt π := Real.sqrt_pos.2 pi_pos
  have point : ∀ x ∈ Icc (16 : ℝ) X, x * shape x ^ 2 ≤ x * exp (-x ^ 2 / 2) / (64 * π) := by
    intro x hx
    have x16 : 16 ≤ x := hx.1
    have mills := erfc_le_mills (show 0 < x / 2 by linarith)
    have r0 := shape_nonneg x
    have bound : shape x ≤ exp (-x ^ 2 / 4) / (Real.sqrt π * (x / 2)) := by
      unfold shape
      rw [show -x ^ 2 / 4 = -(x / 2) ^ 2 by ring]
      exact mills
    have square : shape x ^ 2 ≤ exp (-x ^ 2 / 2) * 4 / (π * x ^ 2) := by
      have := pow_le_pow_left₀ r0 bound 2
      have e : exp (-x ^ 2 / 2) = exp (-x ^ 2 / 4) ^ 2 := by
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
      have same : (exp (-x ^ 2 / 4) / (Real.sqrt π * (x / 2))) ^ 2 =
          exp (-x ^ 2 / 2) * 4 / (π * x ^ 2) := by
        rw [e, div_pow, mul_pow, Real.sq_sqrt pi_pos.le]
        field_simp
        ring
      rw [← same]
      exact this
    have pos : 0 < π * x ^ 2 := by positivity
    calc x * shape x ^ 2 ≤ x * (exp (-x ^ 2 / 2) * 4 / (π * x ^ 2)) :=
          mul_le_mul_of_nonneg_left square (by linarith)
      _ = exp (-x ^ 2 / 2) * 4 / (π * x) := by field_simp
      _ ≤ x * exp (-x ^ 2 / 2) / (64 * π) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have e := exp_pos (-x ^ 2 / 2)
          have : 256 ≤ x * x := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left this
            (by positivity : (0 : ℝ) ≤ exp (-x ^ 2 / 2) * π)]
  have cont : Continuous fun x : ℝ => x * exp (-x ^ 2 / 2) / (64 * π) := by fun_prop
  have mono := intervalIntegral.integral_mono_on hX
    ((continuous_id.mul (continuous_shape.pow 2)).intervalIntegrable (μ := volume) 16 X)
    (cont.intervalIntegrable (μ := volume) 16 X) point
  have hd : ∀ x ∈ uIcc 16 X, HasDerivAt (fun x => -exp (-x ^ 2 / 2) / (64 * π))
      (x * exp (-x ^ 2 / 2) / (64 * π)) x := by
    intro x _
    have := (((hasDerivAt_pow 2 x).neg.div_const 2).exp.neg).div_const (64 * π)
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cont.intervalIntegrable 16 X)] at mono
  have := exp_pos (-X ^ 2 / 2)
  have h128 : -(16 : ℝ) ^ 2 / 2 = -128 := by norm_num
  rw [h128] at mono
  have : 0 ≤ exp (-X ^ 2 / 2) / (64 * π) := by positivity
  have key : -exp (-X ^ 2 / 2) / (64 * π) - -exp (-128) / (64 * π) ≤ exp (-128) / (64 * π) := by
    have e : -exp (-X ^ 2 / 2) / (64 * π) - -exp (-128) / (64 * π) =
        exp (-128) / (64 * π) - exp (-X ^ 2 / 2) / (64 * π) := by ring
    rw [e]
    linarith
  exact mono.trans key

/-! ### The moment table -/

/-- The 243 binary64 moment words of the test-side proposer, `(n_lo, e_lo, n_hi, e_hi)` at
index `3 k + m`, each word `n / 2^e` (generated, see the module documentation). -/
def momentWords : List (ℤ × ℕ × ℤ × ℕ) := [
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (1699973545104967, 53, 6799894180419869, 55),
  (2665914377017519, 57, 5331828754035039, 58),
  (5629695436020945, 61, 2814847718010473, 60),
  (3199027010148447, 53, 6398054020296895, 54),
  (4904198392076863, 56, 76628099876201, 50),
  (5117337052461841, 58, 2558668526230921, 57),
  (9006158054952391, 54, 1125769756869049, 51),
  (5047478453010679, 55, 630934806626335, 52),
  (7793543882109049, 57, 3896771941054525, 56),
  (702701135690273, 50, 5621609085522185, 53),
  (4083689076301559, 54, 8167378152603119, 55),
  (8277691919306017, 56, 4138845959653009, 55),
  (3283559673035899, 52, 6567119346071799, 53),
  (90313680878199, 48, 5780075576204737, 54),
  (7194997552785151, 55, 28105459190567, 47),
  (3677227044716493, 52, 7354454089432987, 53),
  (7507205978718523, 54, 1876801494679631, 52),
  (5497088149954937, 54, 2748544074977469, 53),
  (4000018985430717, 52, 8000037970861435, 53),
  (1147660448137095, 51, 4590641792548381, 53),
  (958990518201459, 51, 7671924145611673, 54),
  (4260548629970967, 52, 8521097259941935, 53),
  (1342575067467147, 51, 5370300269868589, 53),
  (5004292897676195, 53, 1251073224419049, 51),
  (8934923781003117, 53, 4467461890501559, 52),
  (6072160066299549, 53, 3036080033149775, 52),
  (3098019422311763, 52, 6196038844623527, 53),
  (578639415784571, 49, 4629115326276569, 52),
  (3342534306925745, 52, 6685068613851491, 53),
  (7359032948198611, 53, 1839758237049653, 51),
  (594164636760505, 49, 4753317094084041, 52),
  (3602795230725521, 52, 7205590461451043, 53),
  (8450594702252865, 53, 4225297351126433, 52),
  (605892492132511, 49, 4847139937060089, 52),
  (7636272043720937, 53, 3818136021860469, 52),
  (2359927792918419, 51, 4719855585836839, 52),
  (1229201812651959, 50, 4916807250607837, 52),
  (7983897726365635, 53, 1995974431591409, 51),
  (5153731898955675, 52, 1288432974738919, 50),
  (4967646588194457, 52, 2483823294097229, 51),
  (516117617367025, 49, 8257881877872401, 53),
  (5523040294382261, 52, 2761520147191131, 51),
  (2502050069672041, 51, 5004100139344083, 52),
  (8468897983974161, 53, 4234448991987081, 52),
  (5828534548951477, 52, 2914267274475739, 51),
  (5029778958762733, 52, 2514889479381367, 51),
  (539237469386591, 49, 8627799510185457, 53),
  (3037220869326047, 51, 6074441738652095, 52),
  (5047546945661745, 52, 2523773472830873, 51),
  (8744845112712521, 53, 4372422556356261, 52),
  (3133629160687871, 51, 6267258321375743, 52),
  (5059621413698315, 52, 1264905353424579, 50),
  (275912735351511, 48, 8829207531248353, 53),
  (6414654986096427, 52, 1603663746524107, 50),
  (1266919765902445, 50, 5067679063609781, 52),
  (8888723269475839, 53, 17360787635695, 44),
  (6524580985612871, 52, 815572623201609, 49),
  (2536479375497375, 51, 5072958750994751, 52),
  (8929828981828903, 53, 1116228622728613, 50),
  (6604606916063329, 52, 3302303458031665, 51),
  (5076355164913247, 52, 158636098903539, 47),
  (1119703589047683, 50, 8957628712381465, 53),
  (6661503484129297, 52, 3330751742064649, 51),
  (5078500043369417, 52, 2539250021684709, 51),
  (8976041233338033, 53, 4488020616669017, 52),
  (6701025719014127, 52, 418814107438383, 48),
  (1269957406285165, 50, 5079829625140661, 52),
  (561749120453623, 49, 8987985927257969, 53),
  (3363928637486715, 51, 6727857274973431, 52),
  (635079821855737, 49, 5080638574845897, 52),
  (8995576449117445, 53, 4497788224558723, 52),
  (105401027288949, 46, 6745665746492737, 52),
  (5081121621186471, 52, 635140202648309, 49),
  (4500150940222599, 52, 9000301880445199, 53),
  (6757224041241897, 52, 3378612020620949, 51),
  (5081404686201171, 52, 1270351171550293, 50),
  (140674750505527, 47, 9003184032353729, 53),
  (6764561447161167, 52, 422785090447573, 48),
  (5081567460341109, 52, 2540783730170555, 51),
  (9004906397922403, 53, 2251226599480601, 51),
  (6769118207022209, 52, 3384559103511105, 51),
  (5081659306347023, 52, 317603706646689, 48),
  (9005914931294943, 53, 281434841602967, 48),
  (846485888535839, 49, 6771887108286713, 52),
  (5081710155835301, 52, 2540855077917651, 51),
  (9006493602317659, 53, 2251623400579415, 51),
  (6773533604659779, 52, 1693383401164945, 50),
  (5081737776995431, 52, 635217222124429, 49),
  (9006818964421589, 53, 4503409482210795, 52),
  (3387245920836115, 51, 6774491841672231, 52),
  (5081752496915495, 52, 635219062114437, 49),
  (9006998235762427, 53, 2251749558940607, 51),
  (3387518859161925, 51, 6775037718323851, 52),
  (2540880096393973, 51, 5081760192787947, 52),
  (4503547517991509, 52, 9007095035983019, 53),
  (6775342136540027, 52, 1693835534135007, 50),
  (5081764139915485, 52, 2540882069957743, 51),
  (9007146260119521, 53, 4503573130059761, 52),
  (3387754170318499, 51, 6775508340636999, 52),
  (39701297857977, 45, 5081766125821057, 52),
  (4503586412735809, 52, 9007172825471619, 53),
  (1693899296979133, 50, 6775597187916533, 52),
  (5081767105930427, 52, 1270441776482607, 50),
  (9007186327771013, 53, 4503593163885507, 52),
  (6775643694095375, 52, 423477730880961, 48),
  (5081767580406607, 52, 317610473775413, 48),
  (9007193053799019, 53, 2251798263449755, 51),
  (6775667532158751, 52, 211739610379961, 47),
  (2540883902854181, 51, 5081767805708363, 52),
  (281474885549579, 48, 9007196337586529, 53),
  (1693919874560423, 50, 6775679498241693, 52),
  (2540883955320701, 51, 5081767910641403, 52),
  (9007197908899673, 53, 4503598954449837, 52),
  (6775685380963243, 52, 1693921345240811, 50),
  (5081767958575603, 52, 1270441989643901, 50),
  (562949915364433, 49, 9007198645830929, 53),
  (211740256671191, 47, 6775688213478113, 52),
  (5081767980051587, 52, 1270441995012897, 50),
  (9007198984575527, 53, 1125899873071941, 50),
  (1693922387329343, 50, 6775689549317373, 52),
  (1270441997372095, 50, 5081767989488381, 52),
  (1125899892149073, 50, 9007199137192585, 53),
  (3387845083199835, 51, 6775690166399671, 52),
  (5081767993555151, 52, 317610499597197, 48),
  (9007199204586819, 53, 2251799801146705, 51),
  (6775690445625839, 52, 423480652851615, 48),
  (635220999409241, 49, 5081767995273929, 52),
  (9007199233756703, 53, 281474976054897, 48),
  (6775690569394075, 52, 1693922642348519, 50),
  (2540883997993165, 51, 5081767995986331, 52),
  (9007199246131609, 53, 4503599623065805, 52),
  (846961327892059, 49, 6775690623136473, 52),
  (5081767996275903, 52, 79402624941811, 46),
  (4503599625638669, 52, 9007199251277339, 53),
  (6775690645997365, 52, 3387845322998683, 51),
  (5081767996391331, 52, 1270441999097833, 50),
  (4503599626687299, 52, 9007199253374599, 53),
  (6775690655524235, 52, 1693922663881059, 50),
  (1270441999109113, 50, 5081767996436453, 52),
  (2251799813553109, 51, 9007199254212437, 53),
  (3387845329706895, 51, 6775690659413791, 52),
  (1270441999113437, 50, 5081767996453749, 52),
  (4503599627270255, 52, 9007199254540511, 53),
  (1693922665242397, 50, 6775690660969589, 52),
  (2540883998230125, 51, 5081767996460251, 52),
  (9007199254666429, 53, 4503599627333215, 52),
  (6775690661579293, 52, 3387845330789647, 51),
  (2540883998231323, 51, 5081767996462647, 52),
  (9007199254713801, 53, 4503599627356901, 52),
  (3387845330906699, 51, 6775690661813399, 52),
  (5081767996463513, 52, 2540883998231757, 51),
  (9007199254731269, 53, 4503599627365635, 52),
  (6775690661901469, 52, 3387845330950735, 51),
  (1270441999115955, 50, 5081767996463821, 52),
  (9007199254737583, 53, 562949953421099, 49),
  (1693922665483483, 50, 6775690661933933, 52),
  (2540883998231963, 51, 5081767996463927, 52),
  (2251799813684955, 51, 9007199254739821, 53),
  (6775690661945657, 52, 3387845330972829, 51),
  (5081767996463963, 52, 1270441999115991, 50),
  (9007199254740597, 53, 4503599627370299, 52),
  (3387845330974903, 51, 6775690661949807, 52),
  (5081767996463975, 52, 635220999557997, 49),
  (9007199254740861, 53, 4503599627370431, 52),
  (6775690661951245, 52, 3387845330975623, 51),
  (5081767996463979, 52, 1270441999115995, 50),
  (9007199254740949, 53, 4503599627370475, 52),
  (3387845330975867, 51, 6775690661951735, 52),
  (1270441999115995, 50, 5081767996463981, 52),
  (4503599627370489, 52, 9007199254740979, 53),
  (6775690661951897, 52, 3387845330975949, 51),
  (1270441999115995, 50, 5081767996463981, 52),
  (9007199254740987, 53, 2251799813685247, 51),
  (3387845330975975, 51, 6775690661951951, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (4503599627370495, 52, 9007199254740991, 53),
  (6775690661951967, 52, 211740333185999, 47),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (1693922665487993, 50, 6775690661951973, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52),
  (5081767996463981, 52, 2540883998231991, 51),
  (9007199254740991, 53, 1, 0),
  (3387845330975987, 51, 6775690661951975, 52)]

/-! ### The fixed-point checker -/

/-- Fixed-point bits of the checker. -/
def bits : ℕ := 110

/-- Taylor terms per enclosure. -/
def terms : ℕ := 240

/-- `⌈a / b⌉` on naturals. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- The weight of term `j`: `2 j + 1` for `A`, `1` for the exponential. -/
def weight (odd : Bool) (j : ℕ) : ℕ := if odd then 2 * j + 1 else 1

/-- The signed fixed-point sum of `∑_j (-1)^j num0 a^j / (den0 b^j j! w_j)` in units of
`2^-bits`, carried from term `j` with `num = num0 a^j`, `den = den0 b^j j!`: `n` terms floored
on the low side and ceiled on the high side, then term `j + n` added to the side of the
alternating remainder. -/
def series (odd : Bool) (a b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → ℤ × ℤ
  | 0, j, num, den, lo, hi =>
    if j % 2 = 0 then (lo, hi + ((ceilDiv (num * 2 ^ bits) (den * weight odd j) : ℕ) : ℤ))
    else (lo - ((ceilDiv (num * 2 ^ bits) (den * weight odd j) : ℕ) : ℤ), hi)
  | n + 1, j, num, den, lo, hi =>
    if j % 2 = 0 then
      series odd a b n (j + 1) (num * a) (den * b * (j + 1))
        (lo + ((num * 2 ^ bits / (den * weight odd j) : ℕ) : ℤ))
        (hi + ((ceilDiv (num * 2 ^ bits) (den * weight odd j) : ℕ) : ℤ))
    else
      series odd a b n (j + 1) (num * a) (den * b * (j + 1))
        (lo - ((ceilDiv (num * 2 ^ bits) (den * weight odd j) : ℕ) : ℤ))
        (hi - ((num * 2 ^ bits / (den * weight odd j) : ℕ) : ℤ))

/-- `2^bits A (k / 10)` enclosed: `num0 = k`, `a = k²`, `den0 = 10`, `b = 100`. -/
def encA (k : ℕ) : ℤ × ℤ := series true (k * k) 100 terms 0 k 10 0 0

/-- `2^bits exp (-k² / 100)` enclosed: `num0 = 1`, `a = k²`, `den0 = 1`, `b = 100`. -/
def encE (k : ℕ) : ℤ × ℤ := series false (k * k) 100 terms 0 1 1 0 0

/-- The 96-bit words of `c = 1 / √π`: `c_lo / 2^96 ≤ c ≤ c_hi / 2^96`. -/
def rootLo : ℕ := 44699704014176752299152896992

/-- See `rootLo`. -/
def rootHi : ℕ := 44699704014176752299224038781

/-- `2^96`. -/
def rootDen : ℕ := 2 ^ 96

/-- `c_lo² π_hi ≤ 1 ≤ c_hi² π_lo` at the Mathlib decimals `π_lo = 3.14159265358979323846`,
`π_hi = 3.14159265358979323847`. -/
def rootOk : Bool :=
  decide (rootLo * rootLo * 314159265358979323847 ≤ rootDen * rootDen * 10 ^ 20) &&
    decide (rootDen * rootDen * 10 ^ 20 ≤ rootHi * rootHi * 314159265358979323846)

/-- `750 P_m (k / 5)`: `150 k`, `15 k²`, `2 k³`. -/
def lead (k m : ℕ) : ℤ :=
  match m with
  | 0 => 150 * k
  | 1 => 15 * k * k
  | _ => 2 * k * k * k

/-- Bounds of `375 · 2^bits · Q_m (k / 5)` from bounds of `2^bits A` and `2^bits E`:
`375 Q_0 = 750 - 750 E - 150 k A`, `375 Q_1 = (750 - 15 k²) A - 75 k E`,
`375 Q_2 = -2 k³ A + 1000 - (10 k² + 1000) E`. -/
def qBounds (k m : ℕ) (A E : ℤ × ℤ) : ℤ × ℤ :=
  let one : ℤ := ((2 ^ bits : ℕ) : ℤ)
  match m with
  | 0 => (750 * one - 750 * E.2 - 150 * k * A.2, 750 * one - 750 * E.1 - 150 * k * A.1)
  | 1 =>
    if 0 ≤ (750 - 15 * k * k : ℤ) then
      ((750 - 15 * k * k) * A.1 - 75 * k * E.2, (750 - 15 * k * k) * A.2 - 75 * k * E.1)
    else ((750 - 15 * k * k) * A.2 - 75 * k * E.2, (750 - 15 * k * k) * A.1 - 75 * k * E.1)
  | _ => (-2 * k * k * k * A.2 + 1000 * one - (10 * k * k + 1000) * E.2,
      -2 * k * k * k * A.1 + 1000 * one - (10 * k * k + 1000) * E.1)

/-- The low corner of `(2^96 c) q`. -/
def cLow (q : ℤ) : ℤ := if 0 ≤ q then (rootLo : ℤ) * q else (rootHi : ℤ) * q

/-- The high corner of `(2^96 c) q`. -/
def cHigh (q : ℤ) : ℤ := if 0 ≤ q then (rootHi : ℤ) * q else (rootLo : ℤ) * q

/-- The scale `750 · 2^bits · 2^96` of the checked moment. -/
def scale : ℤ := 750 * ((2 ^ bits : ℕ) : ℤ) * (rootDen : ℤ)

/-- The check of the words `w = (n_lo, e_lo, n_hi, e_hi)` of `F_m (k / 5)` from the enclosures
`A`, `E`: `n_lo / 2^e_lo` below the low corner of `P_m + c Q_m`, and `n_hi / 2^e_hi` above the
high corner, or the upper word `1` of `F_1`. -/
def entryOk (k m : ℕ) (A E : ℤ × ℤ) (w : ℤ × ℕ × ℤ × ℕ) : Bool :=
  let q := qBounds k m A E
  let base := lead k m * ((2 ^ bits : ℕ) : ℤ) * (rootDen : ℤ)
  decide (w.1 * scale ≤ (base + 2 * cLow q.1) * ((2 ^ w.2.1 : ℕ) : ℤ)) &&
    ((m == 1 && w.2.2.1 == 1 && w.2.2.2 == 0) ||
      decide ((base + 2 * cHigh q.2) * ((2 ^ w.2.2.2 : ℕ) : ℤ) ≤ w.2.2.1 * scale))

/-- The table entry of `F_m (k / 5)`. -/
def tableWord (k m : ℕ) : ℤ × ℕ × ℤ × ℕ := momentWords.getD (3 * k + m) (0, 0, 0, 0)

/-- The table's lower word of `F_m (k / 5)`. -/
def tableLo (k m : ℕ) : ℝ := ((tableWord k m).1 : ℝ) / 2 ^ (tableWord k m).2.1

/-- The table's upper word of `F_m (k / 5)`. -/
def tableHi (k m : ℕ) : ℝ := ((tableWord k m).2.2.1 : ℝ) / 2 ^ (tableWord k m).2.2.2

/-- The three entries of node `k`, on one enclosure of `A (k / 10)` and of `E`. -/
def nodeOk (k : ℕ) : Bool :=
  let A := encA k
  let E := encE k
  entryOk k 0 A E (tableWord k 0) && entryOk k 1 A E (tableWord k 1) &&
    entryOk k 2 A E (tableWord k 2)

/-- The whole check: the root words and every node `k ≤ 80`. -/
def momentTableOk : Bool := rootOk && (List.range 81).all nodeOk

/-! ### Soundness of the checker -/

/-- Term `j` of the series as a real number. -/
def seriesTerm (odd : Bool) (a b num0 den0 j : ℕ) : ℝ :=
  ((num0 * a ^ j : ℕ) : ℝ) / ((den0 * b ^ j * j.factorial * weight odd j : ℕ) : ℝ)

/-- The partial sum `∑_{i < n} (-1)^i t_i`. -/
def seriesSum (odd : Bool) (a b num0 den0 n : ℕ) : ℝ :=
  ∑ i ∈ range n, (-1) ^ i * seriesTerm odd a b num0 den0 i

private theorem le_ceilDiv (n d : ℕ) (hd : 0 < d) : (n : ℝ) / d ≤ (ceilDiv n d : ℕ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  have key : n ≤ ceilDiv n d * d := by
    unfold ceilDiv
    have := Nat.lt_div_mul_add (a := n + d - 1) hd
    generalize (n + d - 1) / d * d = t at *
    omega
  exact_mod_cast key

private theorem weight_pos (odd : Bool) (j : ℕ) : 0 < weight odd j := by
  unfold weight; split_ifs <;> omega

private theorem term_floor (odd : Bool) (a b num0 den0 j : ℕ) :
    (((num0 * a ^ j) * 2 ^ bits / (den0 * b ^ j * j.factorial * weight odd j) : ℕ) : ℝ) ≤
      2 ^ bits * seriesTerm odd a b num0 den0 j := by
  have := Nat.cast_div_le (α := ℝ) (m := num0 * a ^ j * 2 ^ bits)
    (n := den0 * b ^ j * j.factorial * weight odd j)
  refine this.trans (le_of_eq ?_)
  unfold seriesTerm
  push_cast
  ring

private theorem term_ceil (odd : Bool) (a b num0 den0 j : ℕ) (hb : 0 < b) (hd : 0 < den0) :
    2 ^ bits * seriesTerm odd a b num0 den0 j ≤
      ((ceilDiv ((num0 * a ^ j) * 2 ^ bits) (den0 * b ^ j * j.factorial * weight odd j) : ℕ) :
        ℝ) := by
  have pos : 0 < den0 * b ^ j * j.factorial * weight odd j :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd (pow_pos hb j)) (Nat.factorial_pos j))
      (weight_pos odd j)
  refine le_trans (le_of_eq ?_) (le_ceilDiv (num0 * a ^ j * 2 ^ bits) _ pos)
  unfold seriesTerm
  push_cast
  ring

/-- **The series is sound.** If `V` lies on the alternating side of every partial sum,
`(-1)^n (V - S_n) ≥ 0`, and `lo ≤ 2^bits S_j ≤ hi`, the carried series encloses `2^bits V`. -/
theorem series_sound (odd : Bool) (a b num0 den0 : ℕ) (hb : 0 < b) (hd : 0 < den0) (V : ℝ)
    (alt : ∀ n, 0 ≤ (-1) ^ n * (V - seriesSum odd a b num0 den0 n)) :
    ∀ fuel j (lo hi : ℤ), (lo : ℝ) ≤ 2 ^ bits * seriesSum odd a b num0 den0 j →
      2 ^ bits * seriesSum odd a b num0 den0 j ≤ hi →
      ((series odd a b fuel j (num0 * a ^ j) (den0 * b ^ j * j.factorial) lo hi).1 : ℝ) ≤
          2 ^ bits * V ∧
        2 ^ bits * V ≤ (series odd a b fuel j (num0 * a ^ j) (den0 * b ^ j * j.factorial) lo hi).2
    := by
  have two : (0 : ℝ) < 2 ^ bits := by positivity
  have succ (j : ℕ) : seriesSum odd a b num0 den0 (j + 1) =
      seriesSum odd a b num0 den0 j + (-1) ^ j * seriesTerm odd a b num0 den0 j := by
    unfold seriesSum
    rw [sum_range_succ]
  intro fuel
  induction fuel with
  | zero =>
    intro j lo hi hlo hhi
    have ce := term_ceil odd a b num0 den0 j hb hd
    have now := alt j
    have next := alt (j + 1)
    rw [succ] at next
    simp only [series]
    rcases Nat.even_or_odd j with ev | od
    · rw [if_pos (Nat.even_iff.mp ev)]
      rw [ev.neg_one_pow] at now next
      rw [ev.add_one.neg_one_pow] at next
      have l1 := mul_le_mul_of_nonneg_left (by linarith : seriesSum odd a b num0 den0 j ≤ V) two.le
      have l2 := mul_le_mul_of_nonneg_left
        (by linarith : V ≤ seriesSum odd a b num0 den0 j + seriesTerm odd a b num0 den0 j) two.le
      simp only [Int.cast_add, Int.cast_natCast]
      constructor <;> linarith
    · have hj : ¬ j % 2 = 0 := by have := Nat.odd_iff.mp od; omega
      rw [if_neg hj]
      rw [od.neg_one_pow] at now next
      rw [od.add_one.neg_one_pow] at next
      have l1 := mul_le_mul_of_nonneg_left (by linarith : V ≤ seriesSum odd a b num0 den0 j) two.le
      have l2 := mul_le_mul_of_nonneg_left
        (by linarith : seriesSum odd a b num0 den0 j - seriesTerm odd a b num0 den0 j ≤ V) two.le
      simp only [Int.cast_sub, Int.cast_natCast]
      constructor <;> linarith
  | succ n ih =>
    intro j lo hi hlo hhi
    have fl := term_floor odd a b num0 den0 j
    have ce := term_ceil odd a b num0 den0 j hb hd
    have e1 : num0 * a ^ j * a = num0 * a ^ (j + 1) := by ring
    have e2 : den0 * b ^ j * j.factorial * b * (j + 1) =
        den0 * b ^ (j + 1) * (j + 1).factorial := by
      rw [Nat.factorial_succ]; ring
    have step := succ j
    simp only [series]
    rcases Nat.even_or_odd j with ev | od
    · rw [if_pos (Nat.even_iff.mp ev), e1, e2]
      rw [ev.neg_one_pow, one_mul] at step
      refine ih (j + 1) _ _ ?_ ?_
      · simp only [Int.cast_add, Int.cast_natCast]; rw [step, mul_add]; linarith
      · simp only [Int.cast_add, Int.cast_natCast]; rw [step, mul_add]; linarith
    · have hj : ¬ j % 2 = 0 := by have := Nat.odd_iff.mp od; omega
      rw [if_neg hj, e1, e2]
      rw [od.neg_one_pow, neg_one_mul, ← sub_eq_add_neg] at step
      refine ih (j + 1) _ _ ?_ ?_
      · simp only [Int.cast_sub, Int.cast_natCast]; rw [step, mul_sub]; linarith
      · simp only [Int.cast_sub, Int.cast_natCast]; rw [step, mul_sub]; linarith

/-- The checker encloses `2^bits A (k / 10)`. -/
theorem encA_sound (k : ℕ) :
    ((encA k).1 : ℝ) ≤ 2 ^ bits * gaussPart (k / 10) ∧
      2 ^ bits * gaussPart (k / 10) ≤ (encA k).2 := by
  have same : ∀ n, seriesSum true (k * k) 100 k 10 n = gaussTaylor n (k / 10) := by
    intro n
    unfold seriesSum gaussTaylor
    refine sum_congr rfl fun i _ => ?_
    have ten : (10 : ℝ) ^ (2 * i + 1) = 10 * 100 ^ i := by
      rw [pow_succ, pow_mul]; norm_num; ring
    simp only [seriesTerm, weight, if_true]
    push_cast
    rw [div_pow, ten]
    have : (i.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have alt : ∀ n, 0 ≤ (-1) ^ n * (gaussPart (k / 10) - seriesSum true (k * k) 100 k 10 n) := by
    intro n
    rw [same]
    exact gaussRemainder_nonneg n (by positivity)
  have h := series_sound true (k * k) 100 k 10 (by norm_num) (by norm_num) _ alt terms 0 0 0
    (by simp [seriesSum]) (by simp [seriesSum])
  simpa [encA] using h

/-- The checker encloses `2^bits exp (-(k / 10)²)`. -/
theorem encE_sound (k : ℕ) :
    ((encE k).1 : ℝ) ≤ 2 ^ bits * exp (-((k : ℝ) / 10) ^ 2) ∧
      2 ^ bits * exp (-((k : ℝ) / 10) ^ 2) ≤ (encE k).2 := by
  have same : ∀ n, seriesSum false (k * k) 100 1 1 n =
      ∑ j ∈ range n, (-(((k : ℝ) / 10) ^ 2)) ^ j / (j.factorial : ℝ) := by
    intro n
    unfold seriesSum
    refine sum_congr rfl fun i _ => ?_
    have e : (-(((k : ℝ) / 10) ^ 2)) ^ i = (-1) ^ i * (((k : ℝ) * k) ^ i / 100 ^ i) := by
      rw [neg_pow, show ((k : ℝ) / 10) ^ 2 = k * k / 100 by ring, div_pow]
    rw [e]
    simp only [seriesTerm, weight, Bool.false_eq_true, if_false]
    push_cast
    have : (i.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have alt : ∀ n,
      0 ≤ (-1) ^ n * (exp (-((k : ℝ) / 10) ^ 2) - seriesSum false (k * k) 100 1 1 n) := by
    intro n
    rw [same]
    exact expRemainder_nonneg n (sq_nonneg _)
  have h := series_sound false (k * k) 100 1 1 (by norm_num) (by norm_num) _ alt terms 0 0 0
    (by simp [seriesSum]) (by simp [seriesSum])
  simpa [encE] using h

/-- The root words enclose `c = 1 / √π`: `c_lo ≤ 2^96 c ≤ c_hi`. -/
theorem root_sound (ok : rootOk = true) :
    (rootLo : ℝ) ≤ rootDen * rootPi ∧ rootDen * rootPi ≤ rootHi := by
  simp only [rootOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨lo, hi⟩ := ok
  have plo : (314159265358979323846 : ℝ) / 10 ^ 20 < π := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have phi : π < (314159265358979323847 : ℝ) / 10 ^ 20 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have lo' : ((rootLo : ℝ) * rootLo * 314159265358979323847 ≤ rootDen * rootDen * 10 ^ 20) := by
    exact_mod_cast lo
  have hi' : ((rootDen : ℝ) * rootDen * 10 ^ 20 ≤ rootHi * rootHi * 314159265358979323846) := by
    exact_mod_cast hi
  have hπ : 0 < Real.sqrt π := Real.sqrt_pos.2 pi_pos
  have sq := Real.sq_sqrt pi_pos.le
  have d : (0 : ℝ) < rootDen := by unfold rootDen; positivity
  have c := rootPi_pos
  have cs : rootPi * Real.sqrt π = 1 := inv_mul_cancel₀ hπ.ne'
  constructor
  · -- `(c_lo / 2^96)² π ≤ 1`, so `c_lo / 2^96 · √π ≤ 1`
    have l0 : (0 : ℝ) ≤ rootLo := by positivity
    have key : ((rootLo : ℝ) * Real.sqrt π) ^ 2 ≤ (rootDen : ℝ) ^ 2 := by
      rw [mul_pow, sq]
      nlinarith [mul_le_mul_of_nonneg_left phi.le (mul_self_nonneg (rootLo : ℝ))]
    have key' : (rootLo : ℝ) * Real.sqrt π ≤ rootDen :=
      (pow_le_pow_iff_left₀ (mul_nonneg l0 hπ.le) d.le two_ne_zero).mp key
    calc (rootLo : ℝ) = rootLo * (Real.sqrt π * rootPi) := by rw [mul_comm (Real.sqrt π), cs,
          mul_one]
      _ = rootLo * Real.sqrt π * rootPi := by ring
      _ ≤ rootDen * rootPi := mul_le_mul_of_nonneg_right key' c.le
  · have h0 : (0 : ℝ) ≤ rootHi := by positivity
    have key : (rootDen : ℝ) ^ 2 ≤ ((rootHi : ℝ) * Real.sqrt π) ^ 2 := by
      rw [mul_pow, sq]
      nlinarith [mul_le_mul_of_nonneg_left plo.le (mul_self_nonneg (rootHi : ℝ))]
    have key' : (rootDen : ℝ) ≤ rootHi * Real.sqrt π :=
      (pow_le_pow_iff_left₀ d.le (mul_nonneg h0 hπ.le) two_ne_zero).mp key
    calc (rootDen : ℝ) * rootPi ≤ rootHi * Real.sqrt π * rootPi :=
          mul_le_mul_of_nonneg_right key' c.le
      _ = rootHi := by rw [mul_assoc, mul_comm (Real.sqrt π), cs, mul_one]

/-- `375 Q_m` at `x = k / 5` in terms of `A` and `E`. -/
def qReal (k A E : ℝ) : ℕ → ℝ
  | 0 => 750 - 750 * E - 150 * k * A
  | 1 => (750 - 15 * k ^ 2) * A - 75 * k * E
  | _ => -2 * k ^ 3 * A + 1000 - (10 * k ^ 2 + 1000) * E

/-- `750 P_m` at `x = k / 5`. -/
def leadReal (k : ℝ) : ℕ → ℝ
  | 0 => 150 * k
  | 1 => 15 * k ^ 2
  | _ => 2 * k ^ 3

/-- The integer lead is `750 P_m`. -/
theorem lead_cast (k m : ℕ) (hm : m < 3) : ((lead k m : ℤ) : ℝ) = leadReal k m := by
  interval_cases m <;> simp [lead, leadReal] <;> ring

/-- At the node `x = k / 5`: `750 F_m = 750 P_m + 2 c (375 Q_m)` with `A = A (k / 10)` and
`E = exp (-(k / 10)²)`. -/
theorem closed_node (k m : ℕ) (hm : m < 3) :
    750 * closed m ((k : ℝ) / 5) = leadReal k m +
      2 * rootPi * qReal k (gaussPart ((k : ℝ) / 10)) (exp (-((k : ℝ) / 10) ^ 2)) m := by
  have r : shape ((k : ℝ) / 5) = 1 - 2 * rootPi * gaussPart ((k : ℝ) / 10) := by
    unfold shape erfc rootPi
    rw [show (k : ℝ) / 5 / 2 = k / 10 by ring, div_eq_mul_inv]
  have e : exp (-((k : ℝ) / 5) ^ 2 / 4) = exp (-((k : ℝ) / 10) ^ 2) := by
    congr 1; ring
  interval_cases m <;> simp only [closed, closed0, closed1, closed2, leadReal, qReal, r, e] <;>
    ring

/-- The checked bounds of `375 · 2^bits · Q_m`. -/
theorem qBounds_sound (k m : ℕ) (hm : m < 3) {A E : ℝ} {a e : ℤ × ℤ}
    (hA : (a.1 : ℝ) ≤ 2 ^ bits * A ∧ 2 ^ bits * A ≤ a.2)
    (hE : (e.1 : ℝ) ≤ 2 ^ bits * E ∧ 2 ^ bits * E ≤ e.2) :
    ((qBounds k m a e).1 : ℝ) ≤ 2 ^ bits * qReal k A E m ∧
      2 ^ bits * qReal k A E m ≤ (qBounds k m a e).2 := by
  have k0 : (0 : ℝ) ≤ k := by positivity
  have kA1 := mul_le_mul_of_nonneg_left hA.1 k0
  have kA2 := mul_le_mul_of_nonneg_left hA.2 k0
  have kE1 := mul_le_mul_of_nonneg_left hE.1 k0
  have kE2 := mul_le_mul_of_nonneg_left hE.2 k0
  have k2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have k3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := pow_nonneg k0 3
  have k2A1 := mul_le_mul_of_nonneg_left hA.1 k2
  have k2A2 := mul_le_mul_of_nonneg_left hA.2 k2
  have k3A1 := mul_le_mul_of_nonneg_left hA.1 k3
  have k3A2 := mul_le_mul_of_nonneg_left hA.2 k3
  have k2E1 := mul_le_mul_of_nonneg_left hE.1 k2
  have k2E2 := mul_le_mul_of_nonneg_left hE.2 k2
  interval_cases m
  · simp only [qBounds, qReal]
    push_cast
    constructor <;> nlinarith
  · simp only [qBounds, qReal]
    split_ifs with hc
    · have hc' : (0 : ℝ) ≤ 750 - 15 * (k : ℝ) ^ 2 := by
        have : ((0 : ℤ) : ℝ) ≤ ((750 - 15 * k * k : ℤ) : ℝ) := Int.cast_le.mpr hc
        push_cast at this
        nlinarith
      have l := mul_le_mul_of_nonneg_left hA.1 hc'
      have u := mul_le_mul_of_nonneg_left hA.2 hc'
      push_cast
      constructor <;> nlinarith
    · have hc' : 750 - 15 * (k : ℝ) ^ 2 ≤ 0 := by
        have : ((750 - 15 * k * k : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
        push_cast at this
        nlinarith
      have l := mul_le_mul_of_nonpos_left hA.1 hc'
      have u := mul_le_mul_of_nonpos_left hA.2 hc'
      push_cast
      constructor <;> nlinarith
  · simp only [qBounds, qReal]
    push_cast
    constructor <;> nlinarith

/-- The corners of `(2^96 c) q` bound it on the side of the bound of `q`. -/
theorem corners_sound (root : rootOk = true) {Y : ℝ} {q : ℤ × ℤ}
    (hY : (q.1 : ℝ) ≤ Y ∧ Y ≤ q.2) :
    ((cLow q.1 : ℤ) : ℝ) ≤ rootDen * rootPi * Y ∧ rootDen * rootPi * Y ≤ ((cHigh q.2 : ℤ) : ℝ) := by
  obtain ⟨cl, ch⟩ := root_sound root
  have c0 : 0 ≤ (rootDen : ℝ) * rootPi := by positivity [rootPi_pos.le]
  have low := mul_le_mul_of_nonneg_left hY.1 c0
  have high := mul_le_mul_of_nonneg_left hY.2 c0
  constructor
  · unfold cLow
    split_ifs with h
    · have h' : (0 : ℝ) ≤ q.1 := by exact_mod_cast h
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right cl h']
    · have h' : (q.1 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
      push_cast
      nlinarith [mul_le_mul_of_nonpos_right ch h']
  · unfold cHigh
    split_ifs with h
    · have h' : (0 : ℝ) ≤ q.2 := by exact_mod_cast h
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right ch h']
    · have h' : (q.2 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
      push_cast
      nlinarith [mul_le_mul_of_nonpos_right cl h']

/-- **One checked entry.** An entry that passes `entryOk` (with the root words checked) has
its words around `F_m (k / 5)`. -/
theorem entry_sound (root : rootOk = true) (k m : ℕ) (hm : m < 3) {a e : ℤ × ℤ}
    (hA : (a.1 : ℝ) ≤ 2 ^ bits * gaussPart ((k : ℝ) / 10) ∧
      2 ^ bits * gaussPart ((k : ℝ) / 10) ≤ a.2)
    (hE : (e.1 : ℝ) ≤ 2 ^ bits * exp (-((k : ℝ) / 10) ^ 2) ∧
      2 ^ bits * exp (-((k : ℝ) / 10) ^ 2) ≤ e.2)
    (w : ℤ × ℕ × ℤ × ℕ) (ok : entryOk k m a e w = true) :
    (w.1 : ℝ) / 2 ^ w.2.1 ≤ moment shape m ((k : ℝ) / 5) ∧
      moment shape m ((k : ℝ) / 5) ≤ (w.2.2.1 : ℝ) / 2 ^ w.2.2.2 := by
  obtain ⟨n1, e1, n2, e2⟩ := w
  simp only [entryOk, scale, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at ok
  obtain ⟨low, high⟩ := ok
  set A := gaussPart ((k : ℝ) / 10)
  set E := exp (-((k : ℝ) / 10) ^ 2)
  set q := qBounds k m a e
  have hq : (q.1 : ℝ) ≤ 2 ^ bits * qReal k A E m ∧ 2 ^ bits * qReal k A E m ≤ q.2 :=
    qBounds_sound k m hm hA hE
  obtain ⟨cl, ch⟩ := corners_sound root hq
  have two : (0 : ℝ) < 2 ^ bits := by positivity
  have d : (0 : ℝ) < rootDen := by unfold rootDen; positivity
  have sc : (0 : ℝ) < 750 * 2 ^ bits * rootDen := by positivity
  -- `750 · 2^bits · 2^96 · F = 750 P_m 2^bits 2^96 + 2 (2^96 c) (2^bits 375 Q_m)`
  have key : 750 * 2 ^ bits * rootDen * moment shape m ((k : ℝ) / 5) =
      (lead k m : ℝ) * 2 ^ bits * rootDen +
        2 * (rootDen * rootPi * (2 ^ bits * qReal k A E m)) := by
    rw [moment_eq_closed m hm, lead_cast k m hm]
    have := closed_node k m hm
    linear_combination 2 ^ bits * (rootDen : ℝ) * this
  constructor
  · have low' : (n1 : ℝ) * (750 * 2 ^ bits * rootDen) ≤
        ((lead k m : ℝ) * 2 ^ bits * rootDen + 2 * (cLow q.1 : ℝ)) * 2 ^ e1 := by
      have := Int.cast_le (R := ℝ) |>.mpr low
      push_cast at this
      linarith
    have pe : (0 : ℝ) < 2 ^ e1 := by positivity
    rw [div_le_iff₀ pe]
    have : (n1 : ℝ) * (750 * 2 ^ bits * rootDen) ≤
        750 * 2 ^ bits * rootDen * moment shape m ((k : ℝ) / 5) * 2 ^ e1 := by
      rw [key]
      exact low'.trans (mul_le_mul_of_nonneg_right (by linarith) pe.le)
    nlinarith
  · rcases high with ⟨⟨rfl, rfl⟩, rfl⟩ | high
    · simp only [Int.cast_one, pow_zero, div_one]
      exact moment_one_le _ (by positivity)
    · have high' : ((lead k m : ℝ) * 2 ^ bits * rootDen + 2 * (cHigh q.2 : ℝ)) * 2 ^ e2 ≤
          (n2 : ℝ) * (750 * 2 ^ bits * rootDen) := by
        have := Int.cast_le (R := ℝ) |>.mpr high
        push_cast at this
        linarith
      have pe : (0 : ℝ) < 2 ^ e2 := by positivity
      rw [le_div_iff₀ pe]
      have : 750 * 2 ^ bits * rootDen * moment shape m ((k : ℝ) / 5) * 2 ^ e2 ≤
          (n2 : ℝ) * (750 * 2 ^ bits * rootDen) := by
        rw [key]
        exact (mul_le_mul_of_nonneg_right (by linarith) pe.le).trans high'
      nlinarith

/-! ### The table, checked once -/

/-- **The kernel check of the table**, by kernel evaluation of `momentTableOk` (no native
code). -/
theorem momentTableOk_eq : momentTableOk = true := by decide +kernel

/-- The node `x_k = k / 5` of the kernel mesh. -/
theorem node_kernel (k : ℕ) : node 80 16 k = (k : ℝ) / 5 := by
  rw [node, width_kernel]; ring

/-- **The table encloses the nodal moments**: `tableLo k m ≤ F_m (k / 5) ≤ tableHi k m` for
`k ≤ 80`, `m < 3`. -/
theorem table_sound {k : ℕ} (hk : k ≤ 80) {m : ℕ} (hm : m < 3) :
    tableLo k m ≤ moment shape m (node 80 16 k) ∧ moment shape m (node 80 16 k) ≤ tableHi k m := by
  have ok := momentTableOk_eq
  simp only [momentTableOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
  have node := ok.2 k (by omega)
  simp only [nodeOk, Bool.and_eq_true] at node
  rw [node_kernel]
  have sound := fun m hm => entry_sound ok.1 k m hm (encA_sound k) (encE_sound k) (tableWord k m)
  interval_cases m
  · exact sound 0 (by norm_num) node.1.1
  · exact sound 1 (by norm_num) node.1.2
  · exact sound 2 (by norm_num) node.2

/-- The containment rows a kernel checks against the table: its words are no tighter than the
table's, `lo k m ≤ tableLo k m` and `tableHi k m ≤ hi k m` for `k ≤ 80`, `m < 3`. -/
def MomentTableRows (lo hi : ℕ → ℕ → ℝ) : Prop :=
  ∀ k ≤ 80, ∀ m < 3, lo k m ≤ tableLo k m ∧ tableHi k m ≤ hi k m

/-- **The moment premise from the containment rows.** -/
theorem momentPremise_of_rows {lo hi : ℕ → ℕ → ℝ} (rows : MomentTableRows lo hi) :
    MomentPremise shape 80 16 lo hi := by
  intro k hk m hm
  obtain ⟨below, above⟩ := table_sound hk hm
  exact ⟨(rows k hk m hm).1.trans below, above.trans (rows k hk m hm).2⟩

/-- **The step shape from the containment rows**: `γ = erfc (· / 2)` is continuous, has the
near moment `≤ 1 - 2 / π`, every far moment `≤ exp (-128) / (64 π)`, and kernel words no
tighter than the table enclose its nodal moments. -/
theorem erfcProfile_of_rows {lo hi : ℕ → ℕ → ℝ} (rows : MomentTableRows lo hi) :
    ErfcProfile shape lo hi where
  continuous := continuous_shape.continuousOn
  near := near_le
  far _ hX := far_le hX
  moments := momentPremise_of_rows rows

/-- With the pi words, the containment rows give `SharpProfile` at the basis words. -/
theorem sharpProfile_of_rows {b : SharpBasis} (basis : SharpBasisRows b)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper) (rows : MomentTableRows b.lower b.upper) :
    DriftSharpPort.SharpProfile shape 16 b.normConstant b.tailConstant :=
  sharpProfile_of_erfc basis pi (erfcProfile_of_rows rows)

end

end Navier.Semantics.ErfcShape

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.ErfcShape.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.shape

/-- info: 'Navier.Semantics.ErfcShape.rootPi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.rootPi

/-- info: 'Navier.Semantics.ErfcShape.rootPi_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.rootPi_pos

/-- info: 'Navier.Semantics.ErfcShape.rootPi_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.rootPi_sq

/-- info: 'Navier.Semantics.ErfcShape.hasDerivAt_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.hasDerivAt_shape

/-- info: 'Navier.Semantics.ErfcShape.hasDerivAt_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.hasDerivAt_quarter

/-- info: 'Navier.Semantics.ErfcShape.continuous_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.continuous_shape

/-- info: 'Navier.Semantics.ErfcShape.shape_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.shape_nonneg

/-- info: 'Navier.Semantics.ErfcShape.closed0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.closed0

/-- info: 'Navier.Semantics.ErfcShape.closed1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.closed1

/-- info: 'Navier.Semantics.ErfcShape.closed2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.closed2

/-- info: 'Navier.Semantics.ErfcShape.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.closed

/-- info: 'Navier.Semantics.ErfcShape.hasDerivAt_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.hasDerivAt_closed

/-- info: 'Navier.Semantics.ErfcShape.closed_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.closed_zero

/-- info: 'Navier.Semantics.ErfcShape.moment_eq_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.moment_eq_closed

/-- info: 'Navier.Semantics.ErfcShape.moment_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.moment_one_le

/-- info: 'Navier.Semantics.ErfcShape.nearTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.nearTail

/-- info: 'Navier.Semantics.ErfcShape.hasDerivAt_nearTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.hasDerivAt_nearTail

/-- info: 'Navier.Semantics.ErfcShape.nearTail_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.nearTail_zero

/-- info: 'Navier.Semantics.ErfcShape.near_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.near_eq

/-- info: 'Navier.Semantics.ErfcShape.neg_nearTail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.neg_nearTail_le

/-- info: 'Navier.Semantics.ErfcShape.tendsto_nearBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.tendsto_nearBound

/-- info: 'Navier.Semantics.ErfcShape.near_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.near_le

/-- info: 'Navier.Semantics.ErfcShape.far_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.far_le

/-- info: 'Navier.Semantics.ErfcShape.momentWords' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.momentWords

/-- info: 'Navier.Semantics.ErfcShape.bits' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.bits

/-- info: 'Navier.Semantics.ErfcShape.terms' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.terms

/-- info: 'Navier.Semantics.ErfcShape.ceilDiv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.ceilDiv

/-- info: 'Navier.Semantics.ErfcShape.weight' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.weight

/-- info: 'Navier.Semantics.ErfcShape.series' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.series

/-- info: 'Navier.Semantics.ErfcShape.encA' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.encA

/-- info: 'Navier.Semantics.ErfcShape.encE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.encE

/-- info: 'Navier.Semantics.ErfcShape.rootLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.rootLo

/-- info: 'Navier.Semantics.ErfcShape.rootHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.rootHi

/-- info: 'Navier.Semantics.ErfcShape.rootDen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.rootDen

/-- info: 'Navier.Semantics.ErfcShape.rootOk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.rootOk

/-- info: 'Navier.Semantics.ErfcShape.lead' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.lead

/-- info: 'Navier.Semantics.ErfcShape.qBounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.qBounds

/-- info: 'Navier.Semantics.ErfcShape.cLow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.cLow

/-- info: 'Navier.Semantics.ErfcShape.cHigh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.cHigh

/-- info: 'Navier.Semantics.ErfcShape.scale' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.scale

/-- info: 'Navier.Semantics.ErfcShape.entryOk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.entryOk

/-- info: 'Navier.Semantics.ErfcShape.tableWord' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.tableWord

/-- info: 'Navier.Semantics.ErfcShape.tableLo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.tableLo

/-- info: 'Navier.Semantics.ErfcShape.tableHi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.tableHi

/-- info: 'Navier.Semantics.ErfcShape.nodeOk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.nodeOk

/-- info: 'Navier.Semantics.ErfcShape.momentTableOk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.momentTableOk

/-- info: 'Navier.Semantics.ErfcShape.seriesTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.seriesTerm

/-- info: 'Navier.Semantics.ErfcShape.seriesSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.seriesSum

/-- info: 'Navier.Semantics.ErfcShape.series_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.series_sound

/-- info: 'Navier.Semantics.ErfcShape.encA_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.encA_sound

/-- info: 'Navier.Semantics.ErfcShape.encE_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.encE_sound

/-- info: 'Navier.Semantics.ErfcShape.root_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.root_sound

/-- info: 'Navier.Semantics.ErfcShape.qReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.qReal

/-- info: 'Navier.Semantics.ErfcShape.leadReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.leadReal

/-- info: 'Navier.Semantics.ErfcShape.lead_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.lead_cast

/-- info: 'Navier.Semantics.ErfcShape.closed_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.closed_node

/-- info: 'Navier.Semantics.ErfcShape.qBounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.qBounds_sound

/-- info: 'Navier.Semantics.ErfcShape.corners_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.corners_sound

/-- info: 'Navier.Semantics.ErfcShape.entry_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.entry_sound

/-- info: 'Navier.Semantics.ErfcShape.momentTableOk_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.momentTableOk_eq

/-- info: 'Navier.Semantics.ErfcShape.node_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.node_kernel

/-- info: 'Navier.Semantics.ErfcShape.table_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.table_sound

/-- info: 'Navier.Semantics.ErfcShape.MomentTableRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.MomentTableRows

/-- info: 'Navier.Semantics.ErfcShape.momentPremise_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.momentPremise_of_rows

/-- info: 'Navier.Semantics.ErfcShape.erfcProfile_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.erfcProfile_of_rows

/-- info: 'Navier.Semantics.ErfcShape.sharpProfile_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcShape.sharpProfile_of_rows
