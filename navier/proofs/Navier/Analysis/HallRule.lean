import Navier.Analysis.HallObstruction
import Mathlib.LinearAlgebra.Lagrange

/-!
# Signed extrapolation for the weak Hall obstruction

Use the coordinate h = s², so the missing frequency is at zero. The finite
index set can consist of just the support of the rule. Only the degree of
the same-polarization entry u is needed from the physical radius reduction.
-/

namespace Navier.Analysis.Hall

open Polynomial

set_option autoImplicit false
noncomputable section

variable {ι : Type*}

/-- Signed evaluation at zero through degree d, in the coordinate h. -/
def Reproduces (I : Finset ι) (h w : ι → ℝ) (d : ℕ) : Prop :=
  ∀ p : ℝ[X], p.natDegree ≤ d → ∑ i ∈ I, w i * p.eval (h i) = p.eval 0

def variation (I : Finset ι) (w : ι → ℝ) : ℝ := ∑ i ∈ I, |w i|

/-- Only the positive part of the signed rule pays the weighted penalty. -/
def positiveMoment (I : Finset ι) (s w : ι → ℝ) : ℝ :=
  ∑ i ∈ I, max (w i) 0 * weight (s i)

variable {I : Finset ι} {h w s : ι → ℝ} {d : ℕ}

/-- The exact support formula (3.2) after the change from x to h = (1-x)/2. -/
theorem lagrange_reproduces [DecidableEq ι] (inj : Set.InjOn h I) (size : d < I.card) :
    Reproduces I h (fun i => ∏ j ∈ I.erase i, (-h j) / (h i - h j)) d := by
  intro p hp
  have deg : p.degree < ↑I.card :=
    p.degree_le_natDegree.trans_lt (by exact_mod_cast hp.trans_lt size)
  have eq := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate inj deg)
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, Lagrange.basis,
    eval_prod, Lagrange.basisDivisor, eval_sub, eval_X, zero_sub, div_eq_mul_inv,
    mul_comm] using eq.symm

theorem Reproduces.mass (rule : Reproduces I h w d) : ∑ i ∈ I, w i = 1 := by
  simpa using rule 1 (by simp)

/-- The direct bound in (3.1) holds for every signed reproducing rule. -/
theorem Reproduces.eval_le (rule : Reproduces I h w d) {p : ℝ[X]}
    (deg : p.natDegree ≤ d) (bounded : ∀ i ∈ I, |p.eval (h i)| ≤ 1) :
    |p.eval 0| ≤ variation I w := by
  rw [← rule p deg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (bounded i hi)

/-- The upper gain cap handles negative weights, leaving a margin for
the excess above one at the positive weights. -/
theorem Reproduces.gain_margin (rule : Reproduces I h w d) {g : ℝ[X]}
    (deg : g.natDegree ≤ d) (zero : g.eval 0 = 0)
    (cap : ∀ i ∈ I, g.eval (h i) ≤ 7 / 5) :
    5 * (∑ i ∈ I, max (w i) 0 * (g.eval (h i) - 1)) ≤ variation I w - 6 := by
  have point (i : ι) (hi : i ∈ I) :
      5 * (max (w i) 0 * (g.eval (h i) - 1)) ≤
        |w i| - 6 * w i + 5 * (w i * g.eval (h i)) := by
    rcases le_total 0 (w i) with pos | neg
    · rw [max_eq_left pos, abs_of_nonneg pos]
      exact le_of_eq (by ring)
    rw [max_eq_right neg, abs_of_nonpos neg]
    linarith only [mul_le_mul_of_nonpos_left (cap i hi) neg]
  have sum := Finset.sum_le_sum point
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, rule.mass, rule g deg, zero,
    mul_one, mul_zero, add_zero] at sum
  exact sum

private theorem moment_pos (mass : ∑ i ∈ I, w i = 1) (hs : ∀ i ∈ I, 0 < s i) :
    0 < positiveMoment I s w := by
  have good (i : ι) (hi : i ∈ I) : 0 < weight (s i) := by
    have := hs i hi
    unfold weight
    positivity
  have some : ∃ i ∈ I, 0 < w i := by
    by_contra! bad
    exact one_pos.not_ge (mass ▸ Finset.sum_nonpos bad)
  obtain ⟨i, hi, pos⟩ := some
  exact Finset.sum_pos' (fun j hj => mul_nonneg (le_max_right _ _) (good j hj).le)
    ⟨i, hi, mul_pos (pos.trans_le (le_max_left _ _)) (good i hi)⟩

/-- Weak modal feasibility at one positive rate forces a strict surplus
and the weighted obstruction (7.9). The factor h in the gain raises the
degree allowed by a physical radius R by one. -/
theorem weak_rule_bound {c z f : ι → ℝ} {u : ℝ[X]} {R : ℕ} {l : ℝ}
    (hl : 0 < l) (hs : ∀ i ∈ I, 0 < s i) (degree : u.natDegree ≤ R / 2)
    (rule : Reproduces I (fun i => s i ^ 2) w (R / 2 + 1))
    (weak : ∀ i ∈ I, Nonneg (residual l (s i) (c i) (u.eval (s i ^ 2)) (z i) (f i))) :
    6 < variation I w ∧ 75 / 32 * positiveMoment I s w / (variation I w - 6) ≤ l ^ 2 := by
  let g := C (2 * l) * u * X
  have deg : g.natDegree ≤ R / 2 + 1 :=
    natDegree_mul_le.trans (Nat.add_le_add ((natDegree_C_mul_le _ _).trans degree) natDegree_X_le)
  have bounds (i : ι) (hi : i ∈ I) :=
    weak_bounds (g := g.eval (s i ^ 2)) hl (hs i hi) (by simp [g]) (weak i hi)
  have margin := rule.gain_margin deg (by simp [g]) (fun i hi => (bounds i hi).2.1)
  have sum : 15 / (32 * l ^ 2) * positiveMoment I s w ≤
      ∑ i ∈ I, max (w i) 0 * (g.eval (s i ^ 2) - 1) := by
    rw [positiveMoment, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bounds i hi).2.2 (le_max_right _ _)
  have budget := (mul_le_mul_of_nonneg_left sum (show (0 : ℝ) ≤ 5 by norm_num)).trans margin
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at budget
  have strict : 0 < variation I w - 6 := by
    have pos := moment_pos rule.mass hs
    exact pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) budget) (by positivity)
  refine ⟨sub_pos.mp strict, (div_le_iff₀ strict).mpr ?_⟩
  linarith only [budget]

end
end Navier.Analysis.Hall

/-- info: 'Navier.Analysis.Hall.lagrange_reproduces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.lagrange_reproduces

/-- info: 'Navier.Analysis.Hall.Reproduces.mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Reproduces.mass

/-- info: 'Navier.Analysis.Hall.Reproduces.eval_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Reproduces.eval_le

/-- info: 'Navier.Analysis.Hall.Reproduces.gain_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Reproduces.gain_margin

/-- info: 'Navier.Analysis.Hall.weak_rule_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.weak_rule_bound
