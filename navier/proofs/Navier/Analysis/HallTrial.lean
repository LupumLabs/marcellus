import Navier.Analysis.HallModal
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Inductions

/-!
# One polynomial trial for all Hall samples

The coordinate is h = s². Division at zero produces a single polynomial
for the magnetic coupling. Multiplication by 1 - h/2 costs the velocity
coupling one degree. These are polynomial bounds on the modal symbols.
-/

namespace Navier.Analysis.Hall

open Polynomial

set_option autoImplicit false
noncomputable section

variable {g : ℝ[X]} {l : ℝ} {d : ℕ}

def trialPoly (l : ℝ) (g : ℝ[X]) : ℝ[X] := C (2 * l)⁻¹ * g.divX

def velocityPoly (p : ℝ[X]) : ℝ[X] := p * (1 - C (1 / 2) * X)

theorem trial_division (hl : 0 < l) (zero : g.eval 0 = 0) :
    C (2 * l) * trialPoly l g * X = g := by
  rw [trialPoly, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (by positivity), map_one, one_mul]
  simpa only [coeff_zero_eq_eval_zero, zero, map_zero, add_zero] using divX_mul_X_add g

theorem trial_degrees (l : ℝ) (hd : 0 < d) (deg : g.natDegree ≤ d) :
    (trialPoly l g).natDegree ≤ d - 1 ∧ (velocityPoly (trialPoly l g)).natDegree ≤ d := by
  have hp : (trialPoly l g).natDegree ≤ d - 1 := by
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_divX_eq_natDegree_tsub_one]
    exact Nat.sub_le_sub_right deg 1
  have hq : (1 - C (1 / 2 : ℝ) * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  exact ⟨hp, (natDegree_mul_le_of_le hp hq).trans (Nat.sub_add_cancel hd).le⟩

/-- Strict residual and storage window at one real mode. -/
def StrictMode (l s p : ℝ) : Prop :=
  Positive (trial l s p) ∧
    ∀ x v y w, x ≠ 0 ∨ v ≠ 0 ∨ y ≠ 0 ∨ w ≠ 0 →
      1 / 2 * energy x v y w < storage s p x v y w ∧
        storage s p x v y w < 2 * energy x v y w

theorem polynomial_trial_eq (l s : ℝ) (p : ℝ[X]) :
    trial l s (p.eval (s ^ 2)) =
    residual l s (p.eval (s ^ 2) * s / 2) (p.eval (s ^ 2))
      ((velocityPoly p).eval (s ^ 2)) (-p.eval (s ^ 2) * s / 2) := by
  simp only [trial, velocityPoly, eval_mul, eval_sub, eval_one, eval_C, eval_X,
    show 1 / 2 * s ^ 2 = s ^ 2 / 2 by ring]

variable {ι : Type*} {I : Finset ι} {s : ι → ℝ}

/-- Exact common-rate criterion for the divided polynomial on any finite sample. -/
theorem polynomial_trial_iff (hl : 0 < l) (zero : g.eval 0 = 0)
    (hs : ∀ i ∈ I, 0 < s i) (hu : ∀ i ∈ I, s i ≤ 1) :
    (∀ i ∈ I, StrictMode l (s i) ((trialPoly l g).eval (s i ^ 2))) ↔
      ∀ i ∈ I, 1 < g.eval (s i ^ 2) ∧ g.eval (s i ^ 2) < 7 / 5 ∧
        cost (s i ^ 2) (g.eval (s i ^ 2)) < l ^ 2 := by
  have gain (i : I) :
      g.eval (s i ^ 2) = 2 * l * (trialPoly l g).eval (s i ^ 2) * s i ^ 2 := by
    simpa only [eval_mul, eval_X, eval_C] using
      congrArg (Polynomial.eval (s i ^ 2)) (trial_division hl zero).symm
  have test := common_rate_iff (s := fun i : I => s i)
    (p := fun i => (trialPoly l g).eval (s i ^ 2)) (g := fun i => g.eval (s i ^ 2))
    hl (fun i => hs i i.property) (fun i => hu i i.property) gain
  constructor
  · intro feasible i hi
    exact test.mp (fun j => (feasible j j.property).1) ⟨i, hi⟩
  intro cap i hi
  have pos := test.mpr (fun j => cap j j.property) ⟨i, hi⟩
  exact ⟨pos, trial_storage_window (hs i hi).le (hu i hi) pos⟩

theorem polynomial_trial (hl : 0 < l) (hd : 0 < d) (deg : g.natDegree ≤ d)
    (zero : g.eval 0 = 0) (hs : ∀ i ∈ I, 0 < s i) (hu : ∀ i ∈ I, s i ≤ 1)
    (cap : ∀ i ∈ I, 1 < g.eval (s i ^ 2) ∧ g.eval (s i ^ 2) < 7 / 5 ∧
      cost (s i ^ 2) (g.eval (s i ^ 2)) < l ^ 2) :
    ∃ p : ℝ[X], C (2 * l) * p * X = g ∧ p.natDegree ≤ d - 1 ∧
      (velocityPoly p).natDegree ≤ d ∧ ∀ i ∈ I, StrictMode l (s i) (p.eval (s i ^ 2)) := by
  obtain ⟨hp, hz⟩ := trial_degrees l hd deg
  exact ⟨trialPoly l g, trial_division hl zero, hp, hz,
    (polynomial_trial_iff hl zero hs hu).mpr cap⟩

end
end Navier.Analysis.Hall

/-- info: 'Navier.Analysis.Hall.trial_division' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.trial_division

/-- info: 'Navier.Analysis.Hall.trial_degrees' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.trial_degrees

/-- info: 'Navier.Analysis.Hall.polynomial_trial_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.polynomial_trial_eq

/-- info: 'Navier.Analysis.Hall.polynomial_trial_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.polynomial_trial_iff

/-- info: 'Navier.Analysis.Hall.polynomial_trial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.polynomial_trial
