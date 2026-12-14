import Navier.CyclicTail.PeakSeed

/-!
# Raw rows of the drift and its adjoint

Read a coefficient directly at a representative. Transposing these rows
requires the ratio of the two orbit masses. This identity holds for sparse
frames, even when some of the output lies outside the selected orbits.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed

open ContinuousLinearMap Five Symmetry
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

theorem fixed_drift {v : Lattice} (h : candidate v = v) :
    candidate (drift v) = drift v ∧ candidate (adjoint drift v) = adjoint drift v := by
  have hc := (fixed_iff_carried v).mp h
  exact ⟨(fixed_iff_carried _).mpr fun r e => carried_forward r e (hc r e),
    (fixed_iff_carried _).mpr fun r e => carried_backward r e (hc r e)⟩

namespace Frame

variable {ι : Type*} (F : Frame ι)

/-- Rows index outputs. A raw coefficient is the field value at its representative. -/
def readout (y : Lattice) (i : ι) : ℝ := y (F.rep i).1 (F.rep i).2

def raw (i j : ι) : ℝ := F.readout (drift (F.atom j)) i

/-- The finite row expression uses the actual six directed blocks. -/
theorem raw_eq (i j : ι) :
    F.raw i j = (∑ a, ∑ s, block (F.rep i).1 a s
      (F.atom j (neighbor (F.rep i).1 a s))) (F.rep i).2 := by
  rw [raw, readout, drift_action]

/-- Weighted adjoint rule for the actual nonsymmetric stencil. -/
theorem raw_adjoint (i j : ι) :
    F.readout (adjoint drift (F.atom j)) i = F.gamma j * F.raw j i / F.gamma i := by
  apply (eq_div_iff (F.gamma_pos i).ne').mpr
  rw [mul_comm, raw, readout, readout, ← (fixed_drift (F.atom_fixed j)).2,
    ← (fixed_drift (F.atom_fixed i)).1, ← F.atom_inner, ← F.atom_inner,
    adjoint_inner_right, real_inner_comm]

variable [Fintype ι]

/-- The raw action of B = -weightedGenerator. The matrix argument stores drift only. -/
def forward (A : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  19 / 20 * x i + 10 / 3 * ∑ j, A i j * x j

def backward (A : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  19 / 20 * x i + 10 / 3 * ∑ j, (F.gamma j * A j i / F.gamma i) * x j

private theorem readout_sum (T : Lattice →L[ℝ] Lattice) (x : ι → ℝ) (i : ι) :
    F.readout (T (F.synth x)) i = ∑ j, F.readout (T (F.atom j)) i * x j := by
  have h (y : Lattice) : F.readout y i = ⟪impulse (F.rep i), y⟫_ℝ := by
    simp [readout, impulse, lp.inner_single_left, EuclideanSpace.inner_single_left]
  simp only [h, synth, map_sum, map_smul, inner_sum, real_inner_smul_right, mul_comm]

theorem readout_forward (x : ι → ℝ) :
    F.readout ((-weightedGenerator) (F.synth x)) = forward F.raw x := by
  funext i
  have hd : F.readout (drift (F.synth x)) i = ∑ j, F.raw i j * x j :=
    F.readout_sum drift x i
  unfold readout at hd
  simp only [readout, forward, weightedGenerator, neg_apply, sub_apply, smul_apply,
    one_apply_eq_self, lp.coeFn_neg, lp.coeFn_sub, lp.coeFn_smul, Pi.neg_apply, Pi.sub_apply,
    Pi.smul_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hd, synth_rep]
  ring

theorem readout_backward (x : ι → ℝ) :
    F.readout (adjoint (-weightedGenerator) (F.synth x)) = F.backward F.raw x := by
  funext i
  have hd := F.readout_sum (adjoint drift) x i
  simp only [raw_adjoint] at hd
  unfold readout at hd
  simp only [readout, backward, weightedGenerator, map_neg, map_sub, map_smul, adjoint_one,
    neg_apply, sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_neg, lp.coeFn_sub,
    lp.coeFn_smul, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, PiLp.neg_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hd, synth_rep]
  ring

end Frame
end
end Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.fixed_drift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.fixed_drift

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.raw_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.raw_eq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.raw_adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.raw_adjoint

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.readout_forward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.readout_forward

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.readout_backward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.readout_backward
