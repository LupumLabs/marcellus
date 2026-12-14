import Max.Frontiers.SixthMomentSeparator
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A strict global cubic sum of squares on two overlapping three-variable cliques. -/

namespace Max.SixthMomentSeparatorRegressions

open Polynomial
open scoped BigOperators

set_option autoImplicit false

noncomputable section

/-- Each summand uses the common variables `s,t` and just one private variable. -/
def leftPatch (x s t : ℝ) : ℝ :=
  s ^ 2 * (s ^ 2 + t ^ 2) * x ^ 2 - 2 * s ^ 5 * x + x ^ 6 / 10000

def rightPatch (y s t : ℝ) : ℝ :=
  s ^ 2 * (s ^ 2 + t ^ 2) * y ^ 2 - 2 * s ^ 4 * t * y + s ^ 6 +
    (y ^ 6 + s ^ 6 + t ^ 6) / 10000

/-- The two private variables occur together in the cubic factors. Their mixed
monomials cancel in the sextic, which is the sum of two clique polynomials. -/
theorem global_cubic_sos (x y s t : ℝ) :
    leftPatch x s t + rightPatch y s t =
      (s * (s * x + t * y - s ^ 2)) ^ 2 + (s * (t * x - s * y)) ^ 2 +
      (x ^ 3 / 100) ^ 2 + (y ^ 3 / 100) ^ 2 + (s ^ 3 / 100) ^ 2 + (t ^ 3 / 100) ^ 2 := by
  unfold leftPatch rightPatch
  ring

/-- The slack is uniform relative to the sum of the four coordinate sixth powers. -/
theorem global_slack (x y s t : ℝ) :
    (x ^ 6 + y ^ 6 + s ^ 6 + t ^ 6) / 10000 ≤ leftPatch x s t + rightPatch y s t := by
  rw [global_cubic_sos]
  nlinarith only [sq_nonneg (s * (s * x + t * y - s ^ 2)), sq_nonneg (s * (t * x - s * y))]

private theorem sum_cube_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith only [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

/-- The global margin is at least the cube of Euclidean energy divided by
160000, including every private and shared direction. -/
theorem global_energy_margin (x y s t : ℝ) :
    (x ^ 2 + y ^ 2 + s ^ 2 + t ^ 2) ^ 3 / 160000 ≤ leftPatch x s t + rightPatch y s t := by
  have xy := sum_cube_bound (sq_nonneg x) (sq_nonneg y)
  have st := sum_cube_bound (sq_nonneg s) (sq_nonneg t)
  have all := sum_cube_bound (add_nonneg (sq_nonneg x) (sq_nonneg y))
    (add_nonneg (sq_nonneg s) (sq_nonneg t))
  nlinarith only [xy, st, all, global_slack x y s t]

/-- The rational homogeneous transfer has value zero at the shared origin.
Away from that origin it completes one square on each clique. -/
theorem rational_transfer (x y s t : ℝ) :
    0 ≤ leftPatch x s t + s ^ 8 / (s ^ 2 + t ^ 2) ∧
    0 ≤ rightPatch y s t - s ^ 8 / (s ^ 2 + t ^ 2) := by
  by_cases zero : s ^ 2 + t ^ 2 = 0
  · have hs : s = 0 := by nlinarith only [sq_nonneg t, sq_nonneg s, zero]
    have ht : t = 0 := by nlinarith only [sq_nonneg t, sq_nonneg s, zero]
    constructor <;> simp [hs, ht, leftPatch, rightPatch] <;> positivity
  · have positive : 0 < s ^ 2 + t ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm zero)
    have left :
        leftPatch x s t + s ^ 8 / (s ^ 2 + t ^ 2) =
          s ^ 2 / (s ^ 2 + t ^ 2) * ((s ^ 2 + t ^ 2) * x - s ^ 3) ^ 2 + x ^ 6 / 10000 := by
      unfold leftPatch
      field_simp
      ring
    have right :
        rightPatch y s t - s ^ 8 / (s ^ 2 + t ^ 2) =
          s ^ 2 / (s ^ 2 + t ^ 2) * ((s ^ 2 + t ^ 2) * y - s ^ 2 * t) ^ 2 +
          (y ^ 6 + s ^ 6 + t ^ 6) / 10000 := by
      unfold rightPatch
      field_simp
      ring
    rw [left, right]
    constructor <;> positivity

private theorem seventh_difference (p : ℝ[X]) (degree : p.natDegree ≤ 6) :
    -p.eval (-3) + 7 * p.eval (-2) - 21 * p.eval (-1) + 35 * p.eval 0 -
      35 * p.eval 1 + 21 * p.eval 2 - 7 * p.eval 3 + p.eval 4 = 0 := by
  have expansion (t : ℝ) := Polynomial.eval_eq_sum_range' (p := p) (n := 7) (by omega) t
  simp only [expansion, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- The private zero states bound the degree of any polynomial transfer, even
when no degree or homogeneity bound is assumed on the candidate. -/
private theorem slice_degree (p : ℝ[X]) (left : ∀ x t, 0 ≤ leftPatch x 1 t + p.eval t)
    (right : ∀ y t, 0 ≤ rightPatch y 1 t - p.eval t) : p.natDegree ≤ 6 := by
  have nonnegative (t : ℝ) : 0 ≤ p.eval t := by simpa [leftPatch] using left 0 t
  have upper (t : ℝ) : p.eval t ≤ t ^ 6 + 2 := by
    have h := right 0 t
    simp [rightPatch] at h
    calc
      _ ≤ 1 + (1 + t ^ 6) / 10000 := h
      _ ≤ 1 + (1 + t ^ 6) := by gcongr; exact div_le_self (by positivity) (by norm_num)
      _ = _ := by ring
  by_contra! large
  let q : ℝ[X] := X ^ 6 + C 2
  have lowerDegree : q.degree < p.degree :=
    degree_lt_degree (by simpa only [q, natDegree_X_pow_add_C] using large)
  obtain ⟨t, ht⟩ := ((q.isLittleO_atTop_of_degree_lt p lowerDegree).def
    (by norm_num : (0 : ℝ) < 1 / 2)).exists
  have positive : 0 < t ^ 6 + 2 := by positivity
  simp only [q, eval_add, eval_pow, eval_X, eval_C, Real.norm_eq_abs,
    abs_of_pos positive, abs_of_nonneg (nonnegative t)] at ht
  linarith only [ht, upper t, positive]

/-- At eight consecutive integer nodes, testing the two private states
`1/(1+t²)` and `t/(1+t²)` contradicts the seventh difference identity.
These states minimize the two unperturbed univariate quadratics. -/
theorem no_polynomial_slice_transfer (p : ℝ[X]) :
    ¬ ((∀ x t, 0 ≤ leftPatch x 1 t + p.eval t) ∧
      (∀ y t, 0 ≤ rightPatch y 1 t - p.eval t)) := by
  rintro ⟨left, right⟩
  have diff := seventh_difference p (slice_degree p left right)
  have lower (t : ℝ) := left (1 / (1 + t ^ 2)) t
  have upper (t : ℝ) := right (t / (1 + t ^ 2)) t
  have a := upper (-3)
  have b := lower (-2)
  have c := upper (-1)
  have d := lower 0
  have e := upper 1
  have f := lower 2
  have g := upper 3
  have h := lower 4
  norm_num [leftPatch, rightPatch] at a b c d e f g h
  linarith only [a, b, c, d, e, f, g, h, diff]

private theorem eval_on_line {σ : Type*} (q : MvPolynomial σ ℝ) (line : σ → ℝ[X]) (t : ℝ) :
    (MvPolynomial.aeval line q).eval t = MvPolynomial.eval (fun i => (line i).eval t) q := by
  exact MvPolynomial.comp_aeval_apply line (Polynomial.aeval t) q

/-- Restricting a separator polynomial to `s=1` gives a univariate polynomial.
Therefore even a transfer of unrestricted degree cannot make both cliques nonnegative. -/
theorem no_polynomial_transfer (q : MvPolynomial (Fin 2) ℝ) :
    ¬ ((∀ x s t, 0 ≤ leftPatch x s t + MvPolynomial.eval ![s, t] q) ∧
      (∀ y s t, 0 ≤ rightPatch y s t - MvPolynomial.eval ![s, t] q)) := by
  rintro ⟨left, right⟩
  let line : Fin 2 → ℝ[X] := ![1, X]
  have restrict (t : ℝ) : (MvPolynomial.aeval line q).eval t = MvPolynomial.eval ![1, t] q := by
    rw [eval_on_line]
    apply congrArg (fun z : Fin 2 → ℝ => MvPolynomial.eval z q)
    funext i
    fin_cases i <;> simp [line]
  apply no_polynomial_slice_transfer (MvPolynomial.aeval line q)
  exact ⟨fun x t => restrict t ▸ left x 1 t, fun y t => restrict t ▸ right y 1 t⟩

/-- There is no nonnegative clique decomposition by polynomials of any degree.
It suffices that the left summand is polynomial, since its restriction at
`x=0,s=1` is the only possible transfer on this slice. -/
theorem no_nonnegative_clique_split (q : MvPolynomial (Fin 3) ℝ) (r : ℝ → ℝ → ℝ → ℝ)
    (left : ∀ x s t, 0 ≤ MvPolynomial.eval ![x, s, t] q) (right : ∀ y s t, 0 ≤ r y s t) :
    ¬ ∀ x y s t, leftPatch x s t + rightPatch y s t = MvPolynomial.eval ![x, s, t] q + r y s t := by
  intro joint
  let line : Fin 3 → ℝ[X] := ![0, 1, X]
  let p := MvPolynomial.aeval line q
  have restrict (t : ℝ) : p.eval t = MvPolynomial.eval ![0, 1, t] q := by
    rw [show p.eval t = _ from eval_on_line q line t]
    apply congrArg (fun z : Fin 3 → ℝ => MvPolynomial.eval z q)
    funext i
    fin_cases i <;> simp [line]
  have zero (t : ℝ) : leftPatch 0 1 t = 0 := by simp [leftPatch]
  apply no_polynomial_slice_transfer p
  constructor
  · intro x t
    rw [restrict]
    linarith only [joint x 0 1 t, joint 0 0 1 t, zero t, left x 1 t]
  · intro y t
    rw [restrict]
    linarith only [joint 0 y 1 t, zero t, right y 1 t]

/-- No finite family of clique-local squares replays the strict global certificate. -/
theorem no_clique_local_sos {I J : Type*} [Fintype I] [Fintype J]
    (a : I → MvPolynomial (Fin 3) ℝ) (b : J → MvPolynomial (Fin 3) ℝ) :
    ¬ ∀ x y s t, leftPatch x s t + rightPatch y s t =
      (∑ i, (MvPolynomial.eval ![x, s, t] (a i)) ^ 2) +
      ∑ j, (MvPolynomial.eval ![y, s, t] (b j)) ^ 2 := by
  let q := ∑ i, (a i) ^ 2
  have evalSum (x s t : ℝ) : MvPolynomial.eval ![x, s, t] q =
      ∑ i, (MvPolynomial.eval ![x, s, t] (a i)) ^ 2 := by simp [q]
  intro joint
  apply no_nonnegative_clique_split q (fun y s t => ∑ j, (MvPolynomial.eval ![y, s, t] (b j)) ^ 2)
  · intro x s t
    rw [evalSum]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro y s t
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · simpa only [evalSum] using joint

/-- A diagonal admitted fiber projects onto both private coordinates but cannot
test their independent values. Its identically zero sum admits no shared transfer. -/
theorem diagonal_admission_hides_failure :
    (∀ x : ℝ, 0 ≤ -(x ^ 6) + x ^ 6) ∧
      ¬ ∃ c : ℝ, (∀ x : ℝ, 0 ≤ -(x ^ 6) + c) ∧ (∀ y : ℝ, 0 ≤ y ^ 6 - c) := by
  refine ⟨fun x => by simp, ?_⟩
  rintro ⟨c, left, right⟩
  have lo := left 1
  have hi := right 0
  norm_num at lo hi
  linarith

/-- Opposite shared linear terms disappear from a homogeneous total. They
prevent a scalar sextic transfer between the original, unnormalized terms. -/
theorem homogeneous_total_with_lower_degree_traces :
    (∀ x y s : ℝ, (x ^ 6 - s) + (y ^ 6 + s) = x ^ 6 + y ^ 6) ∧
      ¬ ∃ c : ℝ, (∀ x s : ℝ, 0 ≤ x ^ 6 - s + c * s ^ 6) ∧
        (∀ y s : ℝ, 0 ≤ y ^ 6 + s - c * s ^ 6) := by
  refine ⟨fun x y s => by ring, ?_⟩
  rintro ⟨c, left, right⟩
  have lo := left 0 1
  have hi := right 0 (-1)
  norm_num at lo hi
  linarith only [lo, hi]

end

end Max.SixthMomentSeparatorRegressions

/-- info: 'Max.SixthMomentSeparatorRegressions.no_polynomial_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SixthMomentSeparatorRegressions.no_polynomial_transfer

/-- info: 'Max.SixthMomentSeparatorRegressions.no_clique_local_sos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SixthMomentSeparatorRegressions.no_clique_local_sos
