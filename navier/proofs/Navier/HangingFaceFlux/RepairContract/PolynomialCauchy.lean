import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

/-! Polynomial continuation across an internal edge of a split rectangle. -/

namespace Navier.HangingFaceFlux.RepairContract.PolynomialCauchy

open Polynomial
open scoped Polynomial.Bivariate

noncomputable section

/-- All pieces use the same physical axes, centered at the split. -/
structure Flux where
  x : ℝ[X][Y]
  y : ℝ[X][Y]

/-- Differentiate in the inner variable, coefficient by coefficient. -/
abbrev derivativeX (p : ℝ[X][Y]) : ℝ[X][Y] :=
  PolynomialModule.equivPolynomialSelf (derivative'.mapCoeffs p)

theorem coeff_derivativeX (p : ℝ[X][Y]) (j : ℕ) :
    (derivativeX p).coeff j = derivative (p.coeff j) :=
  rfl

def Flux.divergence (p : Flux) : ℝ[X][Y] :=
  derivativeX p.x + derivative p.y

def Flux.curl (p : Flux) : ℝ[X][Y] :=
  derivativeX p.y - derivative p.x

/-- The two component traces, in the same axes on both sides of the horizontal edge. -/
def Flux.horizontalTrace (p : Flux) : ℝ[X] × ℝ[X] :=
  (p.x.coeff 0, p.y.coeff 0)

private def Flux.transpose (p : Flux) : Flux :=
  ⟨Bivariate.swap p.y, Bivariate.swap p.x⟩

/-- The two component traces on the vertical edge, ordered by normal then tangent. -/
def Flux.verticalTrace (p : Flux) : ℝ[X] × ℝ[X] :=
  (Bivariate.swap p.x |>.coeff 0, Bivariate.swap p.y |>.coeff 0)

private theorem coeff_swap (p : ℝ[X][Y]) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial m p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial n a =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : i = n <;> by_cases hj : j = m <;> simp [coeff_monomial, hi, hj, eq_comm]

private theorem swap_derivativeX (p : ℝ[X][Y]) :
    Bivariate.swap (derivativeX p) = derivative (Bivariate.swap p) := by
  ext i j
  simp only [coeff_swap, coeff_derivativeX, coeff_derivative]
  simp only [← Nat.cast_succ, coeff_mul_natCast, coeff_swap]

private theorem swap_derivativeY (p : ℝ[X][Y]) :
    Bivariate.swap (derivative p) = derivativeX (Bivariate.swap p) := by
  have h := swap_derivativeX (Bivariate.swap p)
  rw [Bivariate.swap_swap_apply] at h
  rw [← h, Bivariate.swap_swap_apply]

private theorem Flux.divergence_transpose (p : Flux) :
    p.transpose.divergence = Bivariate.swap p.divergence := by
  simp only [Flux.transpose, Flux.divergence, map_add, swap_derivativeX, swap_derivativeY, add_comm]

private theorem Flux.curl_transpose (p : Flux) :
    p.transpose.curl = -(Bivariate.swap p.curl) := by
  simp only [Flux.transpose, Flux.curl, map_sub, swap_derivativeX, swap_derivativeY, neg_sub]

/-- Matching both full traces and the two differential polynomials determines the
entire neighboring piece. The coefficient recurrence uses the shared face as its base. -/
theorem eq_of_horizontalTrace {p q : Flux} (hd : p.divergence = q.divergence)
    (hc : p.curl = q.curl) (ht : p.horizontalTrace = q.horizontalTrace) : p = q := by
  have agree : ∀ j : ℕ, p.x.coeff j = q.x.coeff j ∧ p.y.coeff j = q.y.coeff j := by
    intro j
    induction j with
    | zero => exact Prod.mk.inj ht
    | succ j previous =>
      have hdiv := congrArg (fun z : ℝ[X][Y] => z.coeff j) hd
      have hcurl := congrArg (fun z : ℝ[X][Y] => z.coeff j) hc
      simp only [Flux.divergence, Flux.curl, coeff_add, coeff_sub, coeff_derivativeX, coeff_derivative,
        previous.1, previous.2] at hdiv hcurl
      have hpos : (j : ℝ[X]) + 1 ≠ 0 := by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      exact ⟨mul_right_cancel₀ hpos (sub_right_inj.mp hcurl),
        mul_right_cancel₀ hpos (add_left_cancel hdiv)⟩
  cases p
  cases q
  congr
  · exact Polynomial.ext fun j => (agree j).1
  · exact Polynomial.ext fun j => (agree j).2

/-- The same continuation across a vertical edge, with the common axes swapped. -/
theorem eq_of_verticalTrace {p q : Flux} (hd : p.divergence = q.divergence)
    (hc : p.curl = q.curl) (ht : p.verticalTrace = q.verticalTrace) : p = q := by
  have h : p.transpose = q.transpose := eq_of_horizontalTrace
    (by rw [Flux.divergence_transpose, Flux.divergence_transpose, hd])
    (by rw [Flux.curl_transpose, Flux.curl_transpose, hc])
    (by exact Prod.ext (congrArg Prod.snd ht) (congrArg Prod.fst ht))
  have hx := Bivariate.swap.injective (congrArg Flux.y h)
  have hy := Bivariate.swap.injective (congrArg Flux.x h)
  cases p
  cases q
  cases hx
  cases hy
  rfl

theorem eval_horizontal (p : ℝ[X][Y]) (t : ℝ) :
    (p.coeff 0).eval t = p.evalEval t 0 := by
  change (p.coeff 0).eval t = (p.eval (C (0 : ℝ))).eval t
  rw [map_zero, coeff_zero_eq_eval_zero]

theorem eval_vertical (p : ℝ[X][Y]) (t : ℝ) :
    ((Bivariate.swap p).coeff 0).eval t = p.evalEval 0 t := by
  rw [eval_horizontal, ← coe_aevalAeval_eq_evalEval, Bivariate.aevalAeval_swap,
    coe_aevalAeval_eq_evalEval]

private theorem polynomial_eq_of_agreesOn_Ioo {p q : ℝ[X]} {lo hi : ℝ} (h : lo < hi)
    (agree : ∀ t ∈ Set.Ioo lo hi, p.eval t = q.eval t) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q ((Set.Ioo_infinite h).mono agree)

/-- Whole-edge equality follows from equality on any nonempty open part of that edge. -/
theorem horizontalTrace_of_agreesOn {p q : Flux} {lo hi : ℝ} (h : lo < hi)
    (agree : ∀ t ∈ Set.Ioo lo hi,
      p.x.evalEval t 0 = q.x.evalEval t 0 ∧ p.y.evalEval t 0 = q.y.evalEval t 0) :
    p.horizontalTrace = q.horizontalTrace :=
  Prod.ext (polynomial_eq_of_agreesOn_Ioo h fun t ht => by
    simpa only [Flux.horizontalTrace, eval_horizontal] using (agree t ht).1)
    (polynomial_eq_of_agreesOn_Ioo h fun t ht => by
      simpa only [Flux.horizontalTrace, eval_horizontal] using (agree t ht).2)

/-- The subface span may be shorter than the containing vertical edge. -/
theorem verticalTrace_of_agreesOn {p q : Flux} {lo hi : ℝ} (h : lo < hi)
    (agree : ∀ t ∈ Set.Ioo lo hi,
      p.x.evalEval 0 t = q.x.evalEval 0 t ∧ p.y.evalEval 0 t = q.y.evalEval 0 t) :
    p.verticalTrace = q.verticalTrace :=
  Prod.ext (polynomial_eq_of_agreesOn_Ioo h fun t ht => by
    simpa only [Flux.verticalTrace, eval_vertical] using (agree t ht).1)
    (polynomial_eq_of_agreesOn_Ioo h fun t ht => by
      simpa only [Flux.verticalTrace, eval_vertical] using (agree t ht).2)

/-- Coordinate degree bounds in the physical axes. -/
def separateDegreeLE (p : ℝ[X][Y]) (xDegree yDegree : ℕ) : Prop :=
  ∀ i j : ℕ, xDegree < i ∨ yDegree < j → (p.coeff j).coeff i = 0

def Flux.IsRT (p : Flux) (k : ℕ) : Prop :=
  separateDegreeLE p.x (k + 1) k ∧ separateDegreeLE p.y k (k + 1)

/-- Three connected interior edges suffice to recover the old polynomial on the parent.
A gradient detector must establish cell curl and tangential matching in addition to
the admitted common divergence and normal matching. -/
theorem parent_representation {ll lr ul ur : Flux} {k : ℕ} {f : ℝ[X][Y]}
    (hRT : ll.IsRT k)
    (hdiv : ll.divergence = f ∧ lr.divergence = f ∧ ul.divergence = f ∧ ur.divergence = f)
    (hcurl : ll.curl = 0 ∧ lr.curl = 0 ∧ ul.curl = 0 ∧ ur.curl = 0)
    (bottom : ll.verticalTrace = lr.verticalTrace) (left : ll.horizontalTrace = ul.horizontalTrace)
    (right : lr.horizontalTrace = ur.horizontalTrace) :
    ∃ parent : Flux, parent.IsRT k ∧ ll = parent ∧ lr = parent ∧ ul = parent ∧ ur = parent := by
  have hlr := eq_of_verticalTrace (hdiv.2.1.trans hdiv.1.symm)
    (hcurl.2.1.trans hcurl.1.symm) bottom.symm
  have hul := eq_of_horizontalTrace (hdiv.2.2.1.trans hdiv.1.symm)
    (hcurl.2.2.1.trans hcurl.1.symm) left.symm
  have hur := eq_of_horizontalTrace (hdiv.2.2.2.trans hdiv.2.1.symm)
    (hcurl.2.2.2.trans hcurl.2.1.symm) right.symm
  exact ⟨ll, hRT, rfl, hlr, hul, hur.trans hlr⟩

end
end Navier.HangingFaceFlux.RepairContract.PolynomialCauchy
