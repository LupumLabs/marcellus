import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Plain

/-! # One positive denominator

Evidence with one common denominator: rational polynomials `p₀, p₁, p₂, q` and numerators
`w_i` in the slab parameter `s = (t - a)/duration`, with offset `p₀/q`, slope `(p₁, p₂)/q` and
cell tests `w_i/q`, `q > 0` on `[0, 1]`. Multiplying the rate test by `q` and the state test by
`duration·q²` gives polynomial nonnegativity claims on `[0, 1]` (`rateResidual`,
`stateResidual`) with the numerators `p'q - pq'`; they imply the landed rule.

Instance I has exact evidence in this class with rational coefficients: `q = 1 + s`,
`p₀ = 16/9`, `p₁ = p₂ = 8/3`, `w = (1, 1)`; both cleared residuals are identically zero and the
potential is the one read off the optimizer. Instance I' has none: the price of rational
evidence of this kind is rational, and the minimum `48 - 32√2` is not.
-/

open MeasureTheory Set
open scoped Polynomial

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained

open PotentialLower (Coord dot Cell action Potential Verified rate AC)
open ChordTiming (value)

noncomputable section

/-- Rational evidence with one common denominator, in the slab parameter. -/
structure FractionalPotential where
  offset : ℚ[X]
  first : ℚ[X]
  second : ℚ[X]
  denominator : ℚ[X]

namespace FractionalPotential

/-- Numerator of the derivative of `p/q`. -/
def cleared (p q : ℚ[X]) : ℚ[X] := p.derivative * q - p * q.derivative

private def coefficient (p q : ℚ[X]) (a duration t : ℝ) : ℝ :=
  value p ((t - a) / duration) / value q ((t - a) / duration)

def onSlab (F : FractionalPotential) (a duration : ℝ) : Potential :=
  ⟨coefficient F.offset F.denominator a duration, coefficient F.first F.denominator a duration,
    coefficient F.second F.denominator a duration⟩

/-- Numerator vector of a cell test at slab parameter `s`. -/
def numerator {ι : Type*} (w : ι → ℚ[X] × ℚ[X]) (s : ℝ) (i : ι) : Coord :=
  (value (w i).1 s, value (w i).2 s)

/-- Cell tests `w_i/q`. -/
def test {ι : Type*} (w : ι → ℚ[X] × ℚ[X]) (q : ℚ[X]) (s : ℝ) (i : ι) : Coord :=
  (value q s)⁻¹ • numerator w s i

variable {ι : Type*} [Fintype ι]

/-- The rate test multiplied by `q`. -/
def rateResidual (cells : ι → Cell) (F : FractionalPotential) (w : ι → ℚ[X] × ℚ[X]) (s : ℝ)
    (g : Coord) : ℝ :=
  ∑ i, dot ((cells i).tangent (numerator w s i)) g - dot (value F.first s, value F.second s) g

/-- The state test multiplied by `duration·q²`. -/
def stateResidual (cells : ι → Cell) (F : FractionalPotential) (w : ι → ℚ[X] × ℚ[X])
    (duration s : ℝ) (x : Coord) : ℝ :=
  -(duration * ∑ i, (cells i).mass x * (cells i).quadratic (numerator w s i)) -
    (value (cleared F.offset F.denominator) s +
      dot (value (cleared F.first F.denominator) s, value (cleared F.second F.denominator) s) x)

private theorem value_cleared (p q : ℚ[X]) (s : ℝ) :
    value (cleared p q) s =
      value p.derivative s * value q s - value p s * value q.derivative s := by
  simp [cleared, value]

private theorem coefficient_hasDerivAt (p q : ℚ[X]) (a : ℝ) {duration : ℝ} (t : ℝ)
    (hq : value q ((t - a) / duration) ≠ 0) :
    HasDerivAt (coefficient p q a duration)
      (value (cleared p q) ((t - a) / duration) / value q ((t - a) / duration) ^ 2 / duration)
      t := by
  have hs : HasDerivAt (fun u : ℝ => (u - a) / duration) (1 / duration) t := by
    simpa using ((hasDerivAt_id' t).sub_const a).div_const duration
  have hp := (ActiveControls.value_hasDerivAt p ((t - a) / duration)).comp t hs
  have hq' := (ActiveControls.value_hasDerivAt q ((t - a) / duration)).comp t hs
  refine (hp.div hq' hq).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [value_cleared]
  ring

private theorem coefficient_ac (p q : ℚ[X]) (a : ℝ) {duration : ℝ} (hd : 0 < duration)
    (positive : ∀ s ∈ Icc (0 : ℝ) 1, 0 < value q s) :
    AbsolutelyContinuousOnInterval (coefficient p q a duration) a (a + duration) := by
  have unit (t : ℝ) (ht : t ∈ uIcc a (a + duration)) : (t - a) / duration ∈ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le (by linarith)] at ht
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩
  have affine : ContDiff ℝ 1 (fun u : ℝ => (u - a) / duration) := by fun_prop
  have smooth : ContDiffOn ℝ 1 (coefficient p q a duration) (uIcc a (a + duration)) :=
    ((ActiveControls.value_contDiff p).comp affine).contDiffOn.div
      ((ActiveControls.value_contDiff q).comp affine).contDiffOn
      fun t ht => (positive _ (unit t ht)).ne'
  obtain ⟨_, hl⟩ := smooth.exists_lipschitzOnWith one_ne_zero (convex_uIcc _ _) isCompact_uIcc
  exact hl.absolutelyContinuousOnInterval

/-- The cleared obligations imply the landed rule on the slab. -/
theorem verified (cells : ι → Cell) (vertices generators : Set Coord) (F : FractionalPotential)
    (w : ι → ℚ[X] × ℚ[X]) (a : ℝ) {duration floor : ℝ} (hd : 0 < duration) (hf : 0 < floor)
    (wet : ∀ x ∈ vertices, ∀ i, floor ≤ (cells i).mass x)
    (positive : ∀ s ∈ Icc (0 : ℝ) 1, 0 < value F.denominator s)
    (rates : ∀ s ∈ Icc (0 : ℝ) 1, ∀ g ∈ generators, 0 ≤ rateResidual cells F w s g)
    (states : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ vertices, 0 ≤ stateResidual cells F w duration s x) :
    Verified cells (convexHull ℝ vertices) (Submodule.span NNReal generators : Set Coord)
      (F.onSlab a duration) (fun t => test w F.denominator ((t - a) / duration)) a
      (a + duration) := by
  have unit (t : ℝ) (ht : t ∈ Icc a (a + duration)) : (t - a) / duration ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩
  refine Verified.of_vertices_generators vertices generators
    ⟨coefficient_ac _ _ a hd positive, coefficient_ac _ _ a hd positive,
      coefficient_ac _ _ a hd positive⟩ hf wet (fun t ht g hg => ?_) (fun t ht x hx => ?_)
  · set s := (t - a) / duration with hs
    have hq := positive _ (unit t ht)
    have h := rates _ (unit t ht) g hg
    simp only [rateResidual] at h
    have e1 : (F.onSlab a duration).slope t =
        (value F.denominator s)⁻¹ • (value F.first s, value F.second s) := by
      show (value F.first s / value F.denominator s, value F.second s / value F.denominator s) = _
      rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, div_eq_inv_mul, div_eq_inv_mul]
    have e2 : ∑ i, dot ((cells i).tangent (test w F.denominator s i)) g =
        (value F.denominator s)⁻¹ * ∑ i, dot ((cells i).tangent (numerator w s i)) g := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [test, tangent_smul, dot_smul_left]
    rw [e1, e2, dot_smul_left]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hq.le)
  · set s := (t - a) / duration with hs
    have hq := positive _ (unit t ht)
    have h := states _ (unit t ht) x hx
    have d0 := (coefficient_hasDerivAt F.offset F.denominator a t hq.ne').deriv
    have d1 := (coefficient_hasDerivAt F.first F.denominator a t hq.ne').deriv
    have d2 := (coefficient_hasDerivAt F.second F.denominator a t hq.ne').deriv
    rw [← hs] at d0 d1 d2
    have key : ∑ i, (cells i).mass x * (cells i).quadratic (test w F.denominator s i) =
        (value F.denominator s)⁻¹ ^ 2 *
          ∑ i, (cells i).mass x * (cells i).quadratic (numerator w s i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [test, quadratic_smul]; ring
    have e : -(∑ i, (cells i).mass x * (cells i).quadratic (test w F.denominator s i)) -
        (F.onSlab a duration).timePart t x =
        stateResidual cells F w duration s x / (value F.denominator s ^ 2 * duration) := by
      rw [key]
      simp only [Potential.timePart, onSlab, d0, d1, d2, stateResidual, dot]
      field_simp
    have := div_nonneg h (by positivity : 0 ≤ value F.denominator s ^ 2 * duration)
    linarith

/-- The price of rational one-denominator evidence on the slab `[0, 1/2]` from `(0, 0)` to
`(1, 1)` is a rational number. -/
theorem price_rational (F : FractionalPotential) :
    ∃ r : ℚ, (F.onSlab 0 (1 / 2)).eval (1 / 2) (1, 1) - (F.onSlab 0 (1 / 2)).eval 0 (0, 0) = r := by
  refine ⟨(F.offset.eval 1 + F.first.eval 1 + F.second.eval 1) / F.denominator.eval 1 -
    F.offset.eval 0 / F.denominator.eval 0, ?_⟩
  have h1 : ((1 / 2 : ℝ) - 0) / (1 / 2) = 1 := by norm_num
  have h0 : ((0 : ℝ) - 0) / (1 / 2) = 0 := by norm_num
  simp only [Potential.eval, onSlab, coefficient, Potential.slope, dot, h1, h0, value,
    Polynomial.eval_one_map, Polynomial.eval_zero_map, Rat.coe_castHom]
  push_cast
  ring

end FractionalPotential

namespace Diagonal

open FractionalPotential

/-- The exact evidence of instance I with one denominator `1 + s`. -/
def instanceI_fraction : FractionalPotential :=
  ⟨Polynomial.C (16 / 9), Polynomial.C (8 / 3), Polynomial.C (8 / 3), 1 + Polynomial.X⟩

/-- Both cell-test numerators are `1`. -/
def instanceI_numerator : Fin 1 → ℚ[X] × ℚ[X] := fun _ => (1, 1)

/-- E6, instance I: rational one-denominator evidence with identically zero cleared residuals,
positive denominator, whose potential and tests are the evidence read off the optimizer on the
first slab. With the zero potential on the second slab it prices `16/9`, the minimum. -/
theorem instanceI_fraction_exact :
    (∀ s ∈ Icc (0 : ℝ) 1, 0 < value instanceI_fraction.denominator s) ∧
    (∀ s g, rateResidual (cells (3 / 2)) instanceI_fraction instanceI_numerator s g = 0) ∧
    (∀ s x, stateResidual (cells (3 / 2)) instanceI_fraction instanceI_numerator (1 / 2) s x = 0) ∧
    instanceI_fraction.onSlab 0 (1 / 2) = evidence (3 / 2) 1 ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ i, test instanceI_numerator instanceI_fraction.denominator
      ((t - 0) / (1 / 2)) i = readTest (cells (3 / 2)) (route (3 / 2) 1) (velocity (3 / 2) 1) t i) ∧
    (instanceI_fraction.onSlab 0 (1 / 2)).eval (1 / 2) (1, 1) -
      (instanceI_fraction.onSlab 0 (1 / 2)).eval 0 (0, 0) = 16 / 9 := by
  have same : instanceI_fraction.onSlab 0 (1 / 2) = evidence (3 / 2) 1 := by
    simp only [onSlab, evidence, instanceI_fraction, Potential.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> funext t <;>
      simp [FractionalPotential.coefficient, value, costate] <;> ring_nf
  refine ⟨fun s hs => ?_, fun s g => ?_, fun s x => ?_, same, fun t ht i => ?_, ?_⟩
  · simp only [instanceI_fraction, value]
    simp
    linarith [hs.1]
  · simp only [rateResidual, instanceI_fraction, instanceI_numerator, numerator,
      Fin.sum_univ_one, cells, tangent_eq, dot, value]
    simp
    ring
  · simp only [stateResidual, instanceI_fraction, instanceI_numerator, numerator, cleared,
      Fin.sum_univ_one, cells, mass_eq, quadratic_eq, dot, value]
    simp
    ring
  · rw [test_eq (by norm_num) zero_le_one ht]
    have hd := denominator_pos (h := 1) zero_le_one ht.1
    simp only [test, numerator, instanceI_numerator, instanceI_fraction, value]
    simp only [Polynomial.map_one, Polynomial.eval_one, Polynomial.map_add, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_X, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq]
    constructor <;> field_simp <;> ring
  · rw [same]
    have := price (c := 3 / 2) (h := 1) (by norm_num) one_pos (by norm_num)
    norm_num at this ⊢
    exact this

/-- E6, instance I': rational one-denominator evidence (the polynomial class is `q = 1`) is never
exact. Any such first-slab certificate passing the landed rule with the diagonal route allowed
prices strictly below the minimum `48 - 32√2`. -/
theorem instancePrime_fraction_gap (F : FractionalPotential) {states rates : Set Coord}
    {z : ℝ → Fin 1 → Coord}
    (V : Verified (cells (1 / 2)) states rates (F.onSlab 0 (1 / 2)) z 0 (1 / 2))
    (hs : ∀ t ∈ Icc (0 : ℝ) (1 / 2), route (1 / 2) (Real.sqrt 2 - 1) t ∈ states)
    (hv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), velocity (1 / 2) (Real.sqrt 2 - 1) t ∈ rates) :
    (F.onSlab 0 (1 / 2)).eval (1 / 2) (1, 1) - (F.onSlab 0 (1 / 2)).eval 0 (0, 0) <
      48 - 32 * Real.sqrt 2 := by
  obtain ⟨hc, hh, hch⟩ := instancePrime_data
  obtain ⟨fin, value⟩ := first_slab hc hh hch
  have low := V.lower (by norm_num) (route_ac _ _ 0 (1 / 2)) (route_allowed hs hv) fin
  rw [route_right hc hch le_rfl, route_left (by norm_num), progress_zero, value,
    instancePrime_minimum_eq] at low
  refine lt_of_le_of_ne low fun heq => ?_
  obtain ⟨r, hr⟩ := price_rational F
  have irr : Irrational (48 - 32 * Real.sqrt 2) := by
    have := irrational_sqrt_two.ratCast_mul (q := 32) (by norm_num)
    have := this.ratCast_sub (q := 48)
    simpa using this
  exact irr ⟨r, by rw [← hr, heq]⟩

end Diagonal

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained
