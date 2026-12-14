import Navier.CyclicTail.PeakSeedData
import Navier.CyclicTail.PeakSeedReplay

/-!
# Exact orbit-weighted moments of the peak proposal

Use signed integers until the final dot product. The trial needs
normalization, while the correction stays in the supplied coordinates.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed

open Octant Five

set_option autoImplicit false

def weight (p : Code) : ℕ :=
  3 * (if p.1 = 0 then 1 else 2) * (if p.2.1 = 0 then 1 else 2) *
    (if p.2.2 = 0 then 1 else 2)

def moment (a b : Code → ℤ) : ℤ := total 15 fun p => weight p * a p * b p

set_option maxHeartbeats 2000000 in
private theorem exact_moments :
    moment trial trial =
      28269553036454135915676762599483839646275844431709574903287379173521853952 ∧
    moment trial correction =
      -14022716861428263132508030210417413757064752171059510431232 ∧
    moment correction correction =
      57935275428051887450106575419944483829680951053504432021835924660875604312 := by
  decide +kernel

noncomputable section

def scaled (a : Code → ℤ) (i : Index 15) : ℝ := (a i.val : ℝ) / 2 ^ 122

abbrev raw := scaled trial
abbrev z := scaled correction
def u := ((frame 15).length raw)⁻¹ • raw

private theorem weight_eq (i : Index 15) : (weight i.val : ℝ) = (frame 15).gamma i := by
  simp [weight, Frame.gamma, frame, key, mult, Fin.prod_univ_three]
  norm_num

theorem dot_eq (a b : Code → ℤ) :
    (frame 15).dot (scaled a) (scaled b) = (moment a b : ℝ) / 2 ^ 244 := by
  rw [moment, total_eq, Int.cast_sum, Finset.sum_div, Frame.dot]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Int.cast_mul, Int.cast_natCast, weight_eq, scaled]
  ring

private theorem diag (a : Code → ℤ) :
    (frame 15).mass (scaled a) = (moment a a : ℝ) / 2 ^ 244 := by
  rw [← dot_eq]
  simp only [Frame.mass, Frame.dot, pow_two, mul_assoc]

theorem mass_window : (frame 15).mass raw ∈ Set.Ioo (1 - 1 / 10 ^ 15 : ℝ) 1 := by
  rw [raw, diag, exact_moments.1]
  norm_num [Set.mem_Ioo]

theorem correction_norm : (frame 15).length z ≤ 1.432 := by
  rw [Frame.length, z, diag, exact_moments.2.2, Real.sqrt_le_iff]
  norm_num

/-- The correction is nearly perpendicular, but its signed component
is strictly negative even after normalizing the trial. -/
theorem parallel_window :
    (frame 15).dot u z ∈ Set.Ioo (-5 / 10 ^ 16 : ℝ) (-49 / 10 ^ 17) := by
  have lower : 999 / 1000 ≤ (frame 15).length raw := by
    rw [Frame.length, Real.le_sqrt (by norm_num) (by linarith [mass_window.1])]
    linarith [mass_window.1]
  have upper : (frame 15).length raw ≤ 1 :=
    Real.sqrt_le_one.mpr mass_window.2.le
  have h : (frame 15).dot u z = (frame 15).dot raw z / (frame 15).length raw := by
    rw [u, Frame.dot, Frame.dot, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  have pos : 0 < (frame 15).length raw := by linarith
  rw [h, Set.mem_Ioo, lt_div_iff₀ pos, div_lt_iff₀ pos]
  have val : (frame 15).dot raw z =
      -14022716861428263132508030210417413757064752171059510431232 / 2 ^ 244 := by
    rw [raw, z, dot_eq, exact_moments.2.1]
    norm_num
  constructor <;> linarith

theorem raw_ne : raw ≠ 0 :=
  ((frame 15).mass_pos_iff raw).mp (by linarith [mass_window.1])

theorem padded {R : ℕ} (le : 11 ≤ R) (i : Index 15) (h : outsideCube R ((frame 15).rep i).1) :
    raw i = 0 ∧ z i = 0 := by
  have small : 11 < radius i.val :=
    lt_of_le_of_lt le ((outside R i.val).mp h)
  simp [raw, z, scaled, (padding small).1, (padding small).2]

open scoped InnerProductSpace

theorem lattice :
    ‖(frame 15).synth u‖ = 1 ∧ ‖(frame 15).synth z‖ ≤ 1.432 ∧
    ⟪(frame 15).synth u, (frame 15).synth z⟫_ℝ ∈ Set.Ioo (-5 / 10 ^ 16 : ℝ) (-49 / 10 ^ 17) ∧
    exterior 11 ((frame 15).synth u) = 0 ∧ exterior 11 ((frame 15).synth z) = 0 := by
  have norm := correction_norm
  rw [Frame.length, ← Frame.norm_synth_sq, Real.sqrt_sq (norm_nonneg _)] at norm
  rw [Frame.synth_inner]
  refine ⟨?_, norm, parallel_window, ?_, ?_⟩
  · rw [u, Frame.synth_smul]
    exact (frame 15).norm_unitSeed raw (((frame 15).mass_pos_iff raw).mpr raw_ne)
  · apply Frame.support_synth_of_zero
    intro i hi
    simp [u, (padded le_rfl i hi).1]
  · exact (frame 15).support_synth_of_zero z fun i hi => (padded le_rfl i hi).2

end
end Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.dot_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.dot_eq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.mass_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.mass_window

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.correction_norm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.correction_norm

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.parallel_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.parallel_window

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.raw_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.raw_ne

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.padded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.padded

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.lattice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.lattice
