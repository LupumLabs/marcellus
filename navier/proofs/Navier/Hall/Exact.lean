import Navier.Hall.Lower
import Navier.Hall.Replay

/-!
# Exact minimum radius on the 1200-site physical Hall cycle

The weak exclusion and strict construction have independent certificates.
Only the budget factor remains a parameter.
-/

namespace Navier.Analysis.Hall

open Finset Necessity Witness

set_option autoImplicit false

theorem Witness.realized : Radius.Realized (Icc 1 300) sample 720000 221 :=
  Radius.of_pair (fun _ hi => sample_pos hi) degrees.1 degrees.2
    low.origin high.origin rows

/-- At every budget K × 600² with 2 ≤ K ≤ 18, weak feasibility at any
positive rate up to budget requires radius at least 442. A fully symmetric
strict law at budget exists for every radius bound at least 442. -/
theorem minimum_radius {K : ℝ} (factor : K ∈ Set.Icc (2 : ℝ) 18) :
    Threshold.Exact (K * 600 ^ 2) 442 :=
  Threshold.exact_radius Lower.sub Lower.size Lower.obstruction (by norm_num)
    Witness.realized ⟨by linarith only [factor.1], by linarith only [factor.2]⟩

end Navier.Analysis.Hall

/-- info: 'Navier.Analysis.Hall.Witness.realized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Witness.realized

/-- info: 'Navier.Analysis.Hall.minimum_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.minimum_radius
