import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Trace

/-! # Cancelling the last pole of an even trace -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Forest

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Moments

/-- An even function with growth at most |z|^(-3/2) is removable.
First extend z f(z), then use reflection on f itself. -/
theorem reflected_of_even {f : ℂ → ℂ} {A : ℂ → ℝ}
    (an : ∀ᶠ z in cofinite, AnalyticAt ℂ f z)
    (even : ∀ᶠ z in cofinite, f (-z) = f z)
    (ca : Continuous A)
    (bound : ∀ᶠ z in cofinite, ‖f z * z^2‖^2 ≤ A z * ‖z‖) :
    Reflected f := by
  have first : Reflected (fun z => f z * z) := by
    refine ⟨an.mono fun _ hz => hz.mul analyticAt_id,
      fun z => A z * ‖z‖ + 1,fun z => 4 * A z,by fun_prop,by fun_prop,?_⟩
    filter_upwards [even,bound] with z he hb
    constructor
    · rw [mul_assoc,← sq]
      nlinarith [sq_nonneg (‖f z * z^2‖ - 1)]
    rw [he,show (f z * z - f z * -z) * z = 2 * (f z * z^2) by ring,
      norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,mul_pow]
    nlinarith
  obtain ⟨g,dg,agree⟩ := first.entire
  refine ⟨an,fun z => ‖g z‖,fun _ => 0,dg.continuous.norm,continuous_const,?_⟩
  filter_upwards [an,even,eventually_cofinite_ne (0:ℂ)] with z hz he nz
  rw [agree z nz (hz.continuousAt.mul continuousAt_id),he]
  simp

end
end Max.Hypotheses.PolyMax.ComplexDegree.Forest
