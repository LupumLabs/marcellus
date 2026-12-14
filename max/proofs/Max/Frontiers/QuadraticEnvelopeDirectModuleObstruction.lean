import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # No direct SOS certificate at zero contact for the four-guard family

The four variables are ordered `(x,y,w,t)`. The generators are `t²−x²`, `t²−y²`,
and the two signs of `wt−xy`. The direct module allows unrestricted multiples
of that equality and of the unit sphere equation. Its three remaining
coefficients are finite sums of real polynomial squares, of arbitrary degree.

An explicit rational chart on the two equalities exhibits the indefinite
quadratic contact. On one coordinate axis, the linear coefficient forces both
guarded SOS to vanish at the contact. On the other axis, the objective has
quadratic coefficient −4 and the surviving SOS has nonnegative quadratic
coefficient. Clearing the rational denominators verifies both substitutions
through order two for every candidate polynomial.
-/

namespace Max.QuadraticEnvelopeDirectModuleObstruction

set_option autoImplicit false

open Polynomial
open scoped Polynomial

abbrev Form := MvPolynomial (Fin 4) ℝ

def guardX {R : Type*} [Ring R] (z : Fin 4 → R) : R := z 3 ^ 2 - z 0 ^ 2

def guardY {R : Type*} [Ring R] (z : Fin 4 → R) : R := z 3 ^ 2 - z 1 ^ 2

def determinant {R : Type*} [Ring R] (z : Fin 4 → R) : R := z 2 * z 3 - z 0 * z 1

def sphere {R : Type*} [Ring R] (z : Fin 4 → R) : R :=
  z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 - 1

def zeroContact {R : Type*} [Ring R] (z : Fin 4 → R) : R :=
  z 3 ^ 2 - z 0 ^ 2 - z 1 ^ 2 + z 2 ^ 2

/-- The direct quadratic module on the sphere, with the determinant equality
granted as a full ideal. -/
def InDirectSphereModule (q : Form) : Prop :=
  ∃ σ₀ σ₁ σ₂ U V : Form, IsSumSq σ₀ ∧ IsSumSq σ₁ ∧ IsSumSq σ₂ ∧
    q = σ₀ + σ₁ * guardX MvPolynomial.X + σ₂ * guardY MvPolynomial.X +
      U * determinant MvPolynomial.X + V * sphere MvPolynomial.X

noncomputable section

private def circleC (s : ℝ) := (1 - s ^ 2) / (1 + s ^ 2)
private def circleS (s : ℝ) := 2 * s / (1 + s ^ 2)

private theorem unit_circle (s : ℝ) : circleC s ^ 2 + circleS s ^ 2 = 1 := by
  unfold circleC circleS
  field_simp [show 1 + s ^ 2 ≠ 0 by positivity]
  ring

/-- Two rational circle parametrizations in the coordinates
`(x+y,w−t)` and `(w+t,x−y)`. -/
def surfaceChart (u v : ℝ) : Fin 4 → ℝ :=
  ![(circleC u - circleS v) / 2, (circleC u + circleS v) / 2,
    (circleC v - circleS u) / 2, (circleC v + circleS u) / 2]

theorem surfaceChart_contact : surfaceChart 0 0 = fun _ => 1 / 2 := by
  funext i
  fin_cases i <;> norm_num [surfaceChart, circleC, circleS]

theorem surfaceChart_equalities (u v : ℝ) :
    determinant (surfaceChart u v) = 0 ∧ sphere (surfaceChart u v) = 0 := by
  constructor <;> dsimp [determinant, sphere, surfaceChart] <;>
    nlinarith only [unit_circle u, unit_circle v]

theorem zeroContact_surfaceChart (u v : ℝ) :
    zeroContact (surfaceChart u v) =
      (2 * u / (1 + u ^ 2)) ^ 2 - (2 * v / (1 + v ^ 2)) ^ 2 := by
  change zeroContact (surfaceChart u v) = circleS u ^ 2 - circleS v ^ 2
  dsimp [zeroContact, surfaceChart]
  nlinarith only [unit_circle u, unit_circle v]

private theorem mul_coeff_two (p q : ℝ[X]) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 +
      p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.antidiagonal_eq_map]
  simp [Finset.sum_range_succ]

/-- At a zero of a sum of squares the linear coefficient vanishes and the
quadratic coefficient is nonnegative. -/
private theorem sos_coefficients {p : ℝ[X]} (h : IsSumSq p) :
    0 ≤ p.coeff 0 ∧ (p.coeff 0 = 0 → p.coeff 1 = 0 ∧ 0 ≤ p.coeff 2) := by
  induction h with
  | zero => simp
  | @sq_add a p _ ih =>
    refine ⟨by simpa using add_nonneg (mul_self_nonneg (a.coeff 0)) ih.1, ?_⟩
    intro hz
    simp only [coeff_add, mul_coeff_zero] at hz
    have hp : p.coeff 0 = 0 := by nlinarith only [hz, ih.1, sq_nonneg (a.coeff 0)]
    have ha : a.coeff 0 = 0 := by simpa [hp] using hz
    obtain ⟨h₁, h₂⟩ := ih.2 hp
    simp only [coeff_add, mul_coeff_one, mul_coeff_two, ha, h₁,
      zero_mul, mul_zero, zero_add, add_zero, true_and]
    exact add_nonneg (mul_self_nonneg _) h₂

private def pull (z : Fin 4 → ℝ[X]) : Form →+* ℝ[X] := MvPolynomial.eval₂Hom C z

private theorem pull_sos (z : Fin 4 → ℝ[X]) {p : Form} (h : IsSumSq p) :
    IsSumSq (pull z p) := by
  induction h with
  | zero => simpa only [map_zero] using (IsSumSq.zero : IsSumSq (0 : ℝ[X]))
  | sq_add a _ ih => simpa only [map_add, map_mul] using IsSumSq.sq_add (pull z a) ih

private theorem pull_var (z : Fin 4 → ℝ[X]) (i : Fin 4) : pull z (MvPolynomial.X i) = z i :=
  MvPolynomial.eval₂Hom_X' _ _ _

private def half : ℝ[X] := C (1 / 2)

/-- The degree-two Taylor polynomial of the chart on its first coordinate axis. -/
private def positiveJet : Fin 4 → ℝ[X] := ![half - X * X, half - X * X, half - X, half + X]

/-- The degree-two Taylor polynomial of the chart on its second coordinate axis. -/
private def negativeJet : Fin 4 → ℝ[X] := ![half - X, half + X, half - X * X, half - X * X]

private theorem common_contact (p : Form) :
    (pull positiveJet p).coeff 0 = (pull negativeJet p).coeff 0 := by
  change constantCoeff (MvPolynomial.eval₂Hom C positiveJet p) =
    constantCoeff (MvPolynomial.eval₂Hom C negativeJet p)
  rw [MvPolynomial.map_eval₂Hom, MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext i
  fin_cases i <;> simp [positiveJet, negativeJet]

open Lean.Parser.Tactic in
/-- Extract the first three coefficients of the two fixed substitutions. -/
local macro "read_jet" loc:location : tactic =>
  `(tactic| norm_num [zeroContact, guardX, guardY, positiveJet,
    negativeJet, half, pow_two, mul_coeff_one, mul_coeff_two, coeff_C, coeff_X, coeff_one,
    Matrix.cons_val_two, Matrix.cons_val_three] $loc:location)

/-- Along an exact rational curve, the error in this polynomial substitution
has a factor of `s³` after clearing a denominator whose constant term is one. -/
private def MatchesJet (p : ℝ[X]) (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ[X], b.coeff 0 = 1 ∧ ∀ s, b.eval s * (f s - p.eval s) = s ^ 3 * a.eval s

private theorem matches_add {p q : ℝ[X]} {f g : ℝ → ℝ}
    (hp : MatchesJet p f) (hq : MatchesJet q g) :
    MatchesJet (p + q) (fun s => f s + g s) := by
  obtain ⟨a, b, b₀, H⟩ := hp
  obtain ⟨c, d, d₀, K⟩ := hq
  refine ⟨d * a + b * c, b * d, by simp [b₀, d₀], ?_⟩
  intro s
  calc
    _ = d.eval s * (b.eval s * (f s - p.eval s)) +
          b.eval s * (d.eval s * (g s - q.eval s)) := by simp; ring
    _ = _ := by rw [H s, K s]; simp; ring

private theorem matches_mul {p q : ℝ[X]} {f g : ℝ → ℝ}
    (hp : MatchesJet p f) (hq : MatchesJet q g) :
    MatchesJet (p * q) (fun s => f s * g s) := by
  obtain ⟨a, b, b₀, H⟩ := hp
  obtain ⟨c, d, d₀, K⟩ := hq
  refine ⟨d * q * a + b * p * c + X ^ 3 * a * c, b * d, by simp [b₀, d₀], ?_⟩
  intro s
  calc
    _ = d.eval s * q.eval s * (b.eval s * (f s - p.eval s)) +
          b.eval s * p.eval s * (d.eval s * (g s - q.eval s)) +
          (b.eval s * (f s - p.eval s)) * (d.eval s * (g s - q.eval s)) := by simp; ring
    _ = _ := by rw [H s, K s]; simp; ring

private theorem chart_axes_match (i : Fin 4) :
    MatchesJet (positiveJet i) (fun s => surfaceChart s 0 i) ∧
    MatchesJet (negativeJet i) (fun s => surfaceChart 0 s i) := by
  constructor
  · refine ⟨(![X, X, 1, -1] : Fin 4 → ℝ[X]) i, 1 + X ^ 2, by simp [pow_two], ?_⟩
    intro s
    fin_cases i <;> simp [surfaceChart, circleC, circleS, positiveJet, half] <;>
      field_simp <;> ring
  · refine ⟨(![1, -1, X, X] : Fin 4 → ℝ[X]) i, 1 + X ^ 2, by simp [pow_two], ?_⟩
    intro s
    fin_cases i <;> simp [surfaceChart, circleC, circleS, negativeJet, half] <;>
      field_simp <;> ring

private theorem matches_polynomial {z : Fin 4 → ℝ[X]} {f : ℝ → Fin 4 → ℝ}
    (h : ∀ i, MatchesJet (z i) (fun s => f s i)) (p : Form) :
    MatchesJet (pull z p) (fun s => MvPolynomial.eval (f s) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, 1, by simp, ?_⟩
    intro s
    simp [pull]
  | add p q hp hq => simpa only [map_add] using matches_add hp hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X, pull_var] using matches_mul hp (h i)

private theorem zero_jet {p : ℝ[X]} {f : ℝ → ℝ}
    (hm : MatchesJet p f) (hz : ∀ s, f s = 0) :
    p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = 0 := by
  obtain ⟨a, b, b₀, h⟩ := hm
  have eq : b * p = X ^ 3 * (-a) := by
    apply Polynomial.funext
    intro s
    have hs := h s
    rw [hz, zero_sub, mul_neg] at hs
    simp only [eval_mul, eval_pow, eval_X, eval_neg, mul_neg]
    linarith only [hs]
  have coef (n : ℕ) (hn : n < 3) : (b * p).coeff n = 0 := by
    rw [eq, coeff_X_pow_mul', if_neg hn.not_ge]
  have h₀ : p.coeff 0 = 0 := by simpa [b₀] using coef 0 (by decide)
  have h₁ : p.coeff 1 = 0 := by simpa [mul_coeff_one, b₀, h₀] using coef 1 (by decide)
  exact ⟨h₀, h₁, by simpa [mul_coeff_two, b₀, h₀, h₁] using coef 2 (by decide)⟩

private def residual (σ₀ σ₁ σ₂ : Form) : Form :=
  zeroContact MvPolynomial.X -
    (σ₀ + σ₁ * guardX MvPolynomial.X + σ₂ * guardY MvPolynomial.X)

private theorem pull_residual (z : Fin 4 → ℝ[X]) (σ₀ σ₁ σ₂ : Form) :
    pull z (residual σ₀ σ₁ σ₂) =
      zeroContact z - (pull z σ₀ + pull z σ₁ * guardX z + pull z σ₂ * guardY z) := by
  simp only [residual, zeroContact, guardX, guardY, map_sub, map_add, map_mul, map_pow, pull_var]

/-- No three polynomial sums of squares give the direct identity even when it
is required only as an equality of functions on the determinant-zero sphere. -/
theorem zeroContact_no_direct_on_surface (σ₀ σ₁ σ₂ : Form)
    (s₀ : IsSumSq σ₀) (s₁ : IsSumSq σ₁) (s₂ : IsSumSq σ₂) :
    ¬ ∀ z : Fin 4 → ℝ, determinant z = 0 → sphere z = 0 →
      zeroContact z = MvPolynomial.eval z σ₀ +
        MvPolynomial.eval z σ₁ * guardX z + MvPolynomial.eval z σ₂ * guardY z := by
  intro identity
  have hz (u v : ℝ) : MvPolynomial.eval (surfaceChart u v) (residual σ₀ σ₁ σ₂) = 0 := by
    obtain ⟨he, hh⟩ := surfaceChart_equalities u v
    have h := identity _ he hh
    simpa only [residual, zeroContact, guardX, guardY, map_sub, map_add, map_mul, map_pow,
      MvPolynomial.eval_X, sub_eq_zero] using h
  have pos := zero_jet
    (matches_polynomial (fun i => (chart_axes_match i).1) (residual σ₀ σ₁ σ₂)) (fun s => hz s 0)
  have neg := zero_jet
    (matches_polynomial (fun i => (chart_axes_match i).2) (residual σ₀ σ₁ σ₂)) (fun s => hz 0 s)
  rw [pull_residual] at pos neg
  have hz₀ : (pull positiveJet σ₀).coeff 0 = 0 := by
    have c := pos.1
    read_jet at c
    exact c
  have first : 0 = (pull positiveJet σ₀).coeff 1 + (pull positiveJet σ₁).coeff 0 +
      (pull positiveJet σ₂).coeff 0 := by
    have c := pos.2.1
    read_jet at c
    simp only [positiveJet, half]
    linarith only [c]
  have atZero (p : Form) (s : IsSumSq p) := sos_coefficients (pull_sos positiveJet s)
  have linear₀ := ((atZero σ₀ s₀).2 hz₀).1
  have hz₁ : (pull positiveJet σ₁).coeff 0 = 0 := by
    linarith only [first, linear₀, (atZero σ₁ s₁).1, (atZero σ₂ s₂).1]
  have hz₂ : (pull positiveJet σ₂).coeff 0 = 0 := by
    linarith only [first, linear₀, hz₁]
  rw [common_contact] at hz₀ hz₁ hz₂
  have quadratic₀ := ((sos_coefficients (pull_sos negativeJet s₀)).2 hz₀).2
  have linear₁ := ((sos_coefficients (pull_sos negativeJet s₁)).2 hz₁).1
  have linear₂ := ((sos_coefficients (pull_sos negativeJet s₂)).2 hz₂).1
  have negativeCoeff : (pull negativeJet σ₀).coeff 2 = -4 := by
    have second := neg.2.2
    read_jet at second
    simp only [negativeJet, half] at hz₁ hz₂ linear₁ linear₂ ⊢
    linarith only [second, hz₁, hz₂, linear₁, linear₂]
  linarith only [negativeCoeff, quadratic₀]

/-- At zero contact no finite real polynomial SOS identity exists in the
direct quadratic module, even with both unrestricted equality multipliers. -/
theorem zeroContact_not_mem_directSphereModule :
    ¬ InDirectSphereModule (zeroContact MvPolynomial.X) := by
  rintro ⟨σ₀, σ₁, σ₂, U, V, s₀, s₁, s₂, h⟩
  apply zeroContact_no_direct_on_surface σ₀ σ₁ σ₂ s₀ s₁ s₂
  intro z he hh
  have evaluated : zeroContact z = MvPolynomial.eval z σ₀ +
      MvPolynomial.eval z σ₁ * guardX z + MvPolynomial.eval z σ₂ * guardY z +
      MvPolynomial.eval z U * determinant z + MvPolynomial.eval z V * sphere z := by
    simpa only [zeroContact, guardX, guardY, determinant, sphere, map_sub, map_add, map_pow,
      map_mul, map_one, MvPolynomial.eval_X] using congrArg (MvPolynomial.eval z) h
  simpa only [he, hh, mul_zero, add_zero] using evaluated

/-- info: 'Max.QuadraticEnvelopeDirectModuleObstruction.zeroContact_no_direct_on_surface' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroContact_no_direct_on_surface

/-- info: 'Max.QuadraticEnvelopeDirectModuleObstruction.zeroContact_not_mem_directSphereModule' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroContact_not_mem_directSphereModule

end

end Max.QuadraticEnvelopeDirectModuleObstruction
