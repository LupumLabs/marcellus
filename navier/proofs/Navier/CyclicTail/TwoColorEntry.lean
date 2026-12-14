import Navier.CyclicTail.FiveCrossing
import Navier.CyclicTail.FiveDirected
import Navier.CyclicTail.FiveStar
import Navier.CyclicTail.TwoColor

/-! Rational entries for the actual lattice operator, before Gram rounding. -/

namespace Navier.CyclicTail.Lattice.Relaxation.TwoColor

open Five ContinuousLinearMap
open scoped InnerProductSpace

set_option autoImplicit false

def mass (u v : Key) : ℚ := if u = v then mult u.1 else 0

def metricPair (σ : Sector) (u v : Key) : ℚ := mass u v + correction σ u v

/-- Only the column of H at v needs to be sparse. -/
def forward (σ : Sector) (u v : Key) : ℚ :=
  Five.directed σ u v + ((star σ v).map fun w =>
    correction σ w u / (mult w.1 : ℚ) * Five.directed σ w v).sum

def entry (t : MetricTest) (σ : Sector) (u v : Key) : ℚ :=
  match t with
  | .lower => metricPair σ u v - 971799 / 1000000 * mass u v
  | .upper => 1028201 / 1000000 * mass u v - metricPair σ u v
  | .schur => (forward σ u v + forward σ v u) / 2 - metricPair σ u v / 20 -
      portGram σ u v / (4 * (43 / 75 - 1 / 20))

variable {σ : Sector} {u v : Key}

private theorem mass_eq (hu : valid σ u) (hv : valid σ v) :
    ⟪column σ u, column σ v⟫_ℝ = (mass u v : ℝ) := by
  rw [column_inner hu hv]
  by_cases h : u = v <;> simp [mass, h]

private theorem metric_symm (x y : Lattice) :
    ⟪block.metric y, x⟫_ℝ = ⟪block.metric x, y⟫_ℝ := by
  have h := block.selfAdjoint
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff] at h
  rw [h y x, real_inner_comm]

private theorem metric_eq (hu : valid σ u) (hv : valid σ v) :
    ⟪block.metric (column σ u), column σ v⟫_ℝ = (metricPair σ u v : ℝ) := by
  rw [metric_symm, pairing hu hv]
  by_cases h : u = v <;> simp [metricPair, mass, h]

theorem forward_eq (hu : valid σ u) (hv : valid σ v) :
    ⟪block.metric (column σ u), atAmplitude 20 (column σ v)⟫_ℝ = (forward σ u v : ℝ) := by
  let f (w : Key) := correction σ w u / (mult w.1 : ℚ) * Five.directed σ w v
  have eq := sum_star hv f (fun w h ne => by simp only [f, directed_zero σ w v h ne, mul_zero])
  rw [OrbitBlock.column_apply block hu, inner_add_left, directed_eq hu hv, sum_inner,
    forward, ← eq, Rat.cast_add, Rat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [real_inner_smul_left, directed_eq ((mem_keys _ _).mp hw) hv]
  simp only [f, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
  rfl

/-- All three forms use one metric and the full shell-six crossing. -/
theorem entry_eq (t : MetricTest) (hu : valid σ u) (hv : valid σ v) :
    candidateForm block.metric (971799 / 1000000) (1028201 / 1000000) (1 / 20)
      t (column σ u) (column σ v) = (entry t σ u v : ℝ) := by
  have symm := metric_symm (column σ u) (column σ v)
  have cross (x : Lattice) : candidateCrossing block.metric x = port x := block.crossing x
  cases t <;> simp only [candidateForm, entry, shiftedGenerator, sub_apply, smul_apply,
    id_apply, inner_sub_right, real_inner_smul_right, symm, metric_eq hu hv, mass_eq hu hv,
    forward_eq hu hv, forward_eq hv hu, cross, portGram_eq hu hv] <;> push_cast <;> ring

end Navier.CyclicTail.Lattice.Relaxation.TwoColor

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.TwoColor.forward_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.TwoColor.forward_eq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.TwoColor.entry_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.TwoColor.entry_eq
