import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Square averages and oriented normal fluxes at a static 2:1 face. -/

namespace Navier.HangingFaceFlux

/-- The coarse square, the lower and upper fine squares, and their next-layer neighbours. -/
structure FiveMeans (α : Type) where
  coarse : α
  lower : α
  upper : α
  nextLower : α
  nextUpper : α

def lowerNumerator {α : Type} [Ring α] (m : FiveMeans α) : α :=
  4 * m.coarse + 3 * m.lower - 5 * m.upper - 5 * m.nextLower + 3 * m.nextUpper

def upperNumerator {α : Type} [Ring α] (m : FiveMeans α) : α :=
  4 * m.coarse - 5 * m.lower + 3 * m.upper + 3 * m.nextLower - 5 * m.nextUpper

noncomputable section

/-- Coefficients through degree three, including the degree-two class and its next
polynomial counterexamples. -/
structure Pressure where
  constant : ℝ := 0
  x : ℝ := 0
  y : ℝ := 0
  xx : ℝ := 0
  xy : ℝ := 0
  yy : ℝ := 0
  xxx : ℝ := 0
  xxy : ℝ := 0
  xyy : ℝ := 0
  yyy : ℝ := 0

def Pressure.degreeLETwo (p : Pressure) : Prop :=
  p.xxx = 0 ∧ p.xxy = 0 ∧ p.xyy = 0 ∧ p.yyy = 0

def Pressure.value (p : Pressure) (x y : ℝ) : ℝ :=
  (p.constant + p.y * y + p.yy * y ^ 2 + p.yyy * y ^ 3) +
    (p.x + p.xy * y + p.xyy * y ^ 2) * x + (p.xx + p.xxy * y) * x ^ 2 + p.xxx * x ^ 3

theorem Pressure.hasDerivAt_x (p : Pressure) (x y : ℝ) :
    HasDerivAt (fun t => p.value t y)
      (p.x + p.xy * y + p.xyy * y ^ 2 + 2 * (p.xx + p.xxy * y) * x + 3 * p.xxx * x ^ 2)
      x := by
  have hid := hasDerivAt_id x
  convert (((hasDerivAt_const x (p.constant + p.y * y + p.yy * y ^ 2 + p.yyy * y ^ 3)).add
    (hid.const_mul (p.x + p.xy * y + p.xyy * y ^ 2))).add
    ((hid.pow 2).const_mul (p.xx + p.xxy * y))).add ((hid.pow 3).const_mul p.xxx) using 1
  all_goals first | rfl | (norm_num [id]; ring)

def momentOne (a b : ℝ) : ℝ := (a + b) / 2

def momentTwo (a b : ℝ) : ℝ := (a ^ 2 + a * b + b ^ 2) / 3

def momentThree (a b : ℝ) : ℝ := (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) / 4

private theorem integral_cubic (c₀ c₁ c₂ c₃ a b : ℝ) :
    (∫ x in a..b, c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) =
      (b - a) * (c₀ + c₁ * momentOne a b + c₂ * momentTwo a b + c₃ * momentThree a b) := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow,
    intervalIntegral.integral_const]
  norm_num [momentOne, momentTwo, momentThree]
  ring

/-- Moment formula for the area average over the coordinate intervals. -/
def Pressure.boxMoment (p : Pressure) (a b c d : ℝ) : ℝ :=
  p.constant + p.x * momentOne a b + p.y * momentOne c d +
    p.xx * momentTwo a b + p.xy * momentOne a b * momentOne c d + p.yy * momentTwo c d +
    p.xxx * momentThree a b + p.xxy * momentTwo a b * momentOne c d +
    p.xyy * momentOne a b * momentTwo c d + p.yyy * momentThree c d

/-- The exact area mean, expressed by integration in the two coordinate directions. -/
noncomputable def Pressure.boxMean (p : Pressure) (a b c d : ℝ) : ℝ :=
  (∫ y in c..d, ∫ x in a..b, p.value x y) / ((b - a) * (d - c))

theorem Pressure.boxMean_eq_boxMoment (p : Pressure) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) : p.boxMean a b c d = p.boxMoment a b c d := by
  have inner (y : ℝ) : (∫ x in a..b, p.value x y) =
      (b - a) * ((p.constant + p.x * momentOne a b + p.xx * momentTwo a b +
        p.xxx * momentThree a b) +
        (p.y + p.xy * momentOne a b + p.xxy * momentTwo a b) * y +
        (p.yy + p.xyy * momentOne a b) * y ^ 2 + p.yyy * y ^ 3) := by
    simp only [Pressure.value, integral_cubic]
    ring
  simp only [Pressure.boxMean, inner, intervalIntegral.integral_const_mul, integral_cubic]
  field_simp [ne_of_gt (sub_pos.mpr hab), ne_of_gt (sub_pos.mpr hcd)]
  unfold Pressure.boxMoment
  ring

/-- Mean of the negative normal derivative on the interface, oriented towards positive x. -/
def Pressure.normalMoment (p : Pressure) (a b : ℝ) : ℝ :=
  -(p.x + p.xy * momentOne a b + p.xyy * momentTwo a b)

/-- The oriented physical face average on the interval from a to b at x = 0. -/
noncomputable def Pressure.faceMean (p : Pressure) (κ a b : ℝ) : ℝ :=
  (∫ y in a..b, -κ * deriv (fun x => p.value x y) 0) / (b - a)

theorem Pressure.faceMean_eq_normalMoment (p : Pressure) (κ : ℝ) {a b : ℝ} (hab : a < b) :
    p.faceMean κ a b = κ * p.normalMoment a b := by
  have hx (y : ℝ) : deriv (fun x => p.value x y) 0 = p.x + p.xy * y + p.xyy * y ^ 2 := by
    simpa using (p.hasDerivAt_x 0 y).deriv
  have integral_quadratic :
      (∫ y in a..b, p.x + p.xy * y + p.xyy * y ^ 2) =
        (b - a) * (p.x + p.xy * momentOne a b + p.xyy * momentTwo a b) := by
    simpa using integral_cubic p.x p.xy p.xyy 0 a b
  simp only [Pressure.faceMean, hx, intervalIntegral.integral_const_mul,
    integral_quadratic, Pressure.normalMoment]
  field_simp [ne_of_gt (sub_pos.mpr hab)]

/-- The five squares of the readout at fine spacing h. -/
def onFiveSquares (h : ℝ) (box : ℝ → ℝ → ℝ → ℝ → ℝ) : FiveMeans ℝ :=
  ⟨box (-2*h) 0 (-h) h, box 0 h (-h) 0, box 0 h 0 h,
    box h (2*h) (-h) 0, box h (2*h) 0 h⟩

def squareMeansAt (p : Pressure) (h : ℝ) : FiveMeans ℝ :=
  onFiveSquares h p.boxMoment

def squareMeans (p : Pressure) : FiveMeans ℝ := squareMeansAt p 1

noncomputable def trueSquareMeans (p : Pressure) (h : ℝ) : FiveMeans ℝ :=
  onFiveSquares h p.boxMean

theorem trueSquareMeans_eq (p : Pressure) {h : ℝ} (hh : 0 < h) :
    trueSquareMeans p h = squareMeansAt p h := by
  have a : -2*h < 0 := by linarith
  have b : -h < h := by linarith
  have c : -h < 0 := by linarith
  have d : h < 2*h := by linarith
  simp only [trueSquareMeans, squareMeansAt, onFiveSquares, p.boxMean_eq_boxMoment a b,
    p.boxMean_eq_boxMoment hh c, p.boxMean_eq_boxMoment hh hh, p.boxMean_eq_boxMoment d c,
    p.boxMean_eq_boxMoment d hh]

theorem lowerNumerator_squareMeansAt (p : Pressure) (hp : p.degreeLETwo) (h : ℝ) :
    lowerNumerator (squareMeansAt p h) = 8 * h * p.normalMoment (-h) 0 := by
  rcases hp with ⟨hx, hxy, hyx, hy⟩
  simp [lowerNumerator, squareMeansAt, onFiveSquares, Pressure.boxMoment, Pressure.normalMoment,
    momentOne, momentTwo, momentThree, hx, hxy, hyx, hy]
  ring

theorem upperNumerator_squareMeansAt (p : Pressure) (hp : p.degreeLETwo) (h : ℝ) :
    upperNumerator (squareMeansAt p h) = 8 * h * p.normalMoment 0 h := by
  rcases hp with ⟨hx, hxy, hyx, hy⟩
  simp [upperNumerator, squareMeansAt, onFiveSquares, Pressure.boxMoment, Pressure.normalMoment,
    momentOne, momentTwo, momentThree, hx, hxy, hyx, hy]
  ring

theorem lowerNumerator_squareMeans (p : Pressure) (hp : p.degreeLETwo) :
    lowerNumerator (squareMeans p) = 8 * p.normalMoment (-1) 0 := by
  simpa [squareMeans] using lowerNumerator_squareMeansAt p hp 1

theorem upperNumerator_squareMeans (p : Pressure) (hp : p.degreeLETwo) :
    upperNumerator (squareMeans p) = 8 * p.normalMoment 0 1 := by
  simpa [squareMeans] using upperNumerator_squareMeansAt p hp 1

theorem lower_readout_eq_faceMean (p : Pressure) (hp : p.degreeLETwo) {h : ℝ} (hh : 0 < h)
    (κ : ℝ) :
    κ / (8*h) * lowerNumerator (trueSquareMeans p h) = p.faceMean κ (-h) 0 := by
  rw [trueSquareMeans_eq p hh, lowerNumerator_squareMeansAt p hp, p.faceMean_eq_normalMoment κ]
  · field_simp [ne_of_gt hh]
  · linarith

theorem upper_readout_eq_faceMean (p : Pressure) (hp : p.degreeLETwo) {h : ℝ} (hh : 0 < h)
    (κ : ℝ) :
    κ / (8*h) * upperNumerator (trueSquareMeans p h) = p.faceMean κ 0 h := by
  rw [trueSquareMeans_eq p hh, upperNumerator_squareMeansAt p hp, p.faceMean_eq_normalMoment κ hh]
  field_simp [ne_of_gt hh]

theorem positive_readout_scale {h κ : ℝ} (hh : 0 < h) (hκ : 0 < κ) : 0 < κ / (8*h) :=
  div_pos hκ (mul_pos (by norm_num) hh)

end

end Navier.HangingFaceFlux
