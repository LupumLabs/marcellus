import Navier.CyclicTail.RelaxationReplay
import Navier.CyclicTail.TwoColorReplay

/-! Bind a captured matrix and factor to the same concrete rational entries
as the direct integer test. The two acceptance criteria are independent. -/

namespace Navier.CyclicTail.Lattice.Relaxation.TwoColor

open Five Aeneas Aeneas.Std NavierFourierSchurCapture hom_poly.schur hom_poly.kernel
open Navier.FourierSchurCapture

set_option autoImplicit false

def fraction (q : ℚ) : Entry.Fraction := ⟨q.num, q.den⟩

theorem replayed {σ : Sector} (t : MetricTest) (l : Layout σ)
    {M Z : Fin l.size → Fin l.size → ℤ} {matrix factor : Slice I64} {size : Usize}
    (hm : RowMajor M matrix) (hz : RowMajor Z factor) (hn : size.val = l.size)
    (mirror : ∀ i j, M i j = M j i)
    (fit : ∀ i j : Fin l.size, j ≤ i →
      (fraction (ordered t σ l.codes i.val j.val)).fits (M i j) = true)
    (run : check_direct_gram matrix factor size = Result.ok HomStatus.Ok) :
    Replayed l.order (candidateEntry block.metric (971799 / 1000000) (1028201 / 1000000)
      (1 / 20) t σ) := by
  refine Replayed.of_triangle l.order (candidateEntry_symm _ _ _ _ block.selfAdjoint t σ)
    hm hz hn mirror (fun i j => fraction (ordered t σ l.codes i.val j.val)) ?_ fit run
  intro i j _
  rw [← ordered_eq t l i j]
  exact ⟨Rat.den_pos _, Rat.cast_def _⟩

theorem captured_decay {T a : ℝ}
    (checks : CandidateReplay block.metric (971799 / 1000000) (1028201 / 1000000) (1 / 20))
    (hT : 0 ≤ T) (ha : |a| ≤ 20) :
    ‖NormedSpace.exp (T • (-atAmplitude a))‖ ≤
      Real.sqrt (1028201 / 971799) * Real.exp (-(T / 20)) :=
  two_color_decay candidate checks hT ha

end Navier.CyclicTail.Lattice.Relaxation.TwoColor

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.TwoColor.replayed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.TwoColor.replayed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.TwoColor.captured_decay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.TwoColor.captured_decay
