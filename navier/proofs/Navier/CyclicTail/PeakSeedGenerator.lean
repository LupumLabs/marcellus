import Navier.CyclicTail.PeakSeedLeak
import Navier.CyclicTail.PeakSeedMoments

/-!
# Generator bound for the normalized peak proposal

Retain the trial through radius six. One more shell suffices for the
exact sparse action on this part. The omitted mass is small enough to
use the global operator norm on the remainder.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed

open Octant PeakPropagation

set_option autoImplicit false

private def core (p : Code) : ℤ := if radius p ≤ 6 then trial p else 0

private def remainder (p : Code) : ℤ := trial p - core p

private def coeff (i : Index 7) : ℚ := core i.val

private def rowSq (p : Code) : ℚ :=
  if h : radius p ≤ 7 ∧ live p then
    weight p * ((index 7).forward coeff ⟨p, h⟩) ^ 2
  else 0

set_option maxHeartbeats 2000000 in
private theorem small_remainder :
    10 ^ 10 * moment remainder remainder ≤ 121 * 2 ^ 244 := by decide +kernel

-- Only the small frame goes through the exact rational stencil.
set_option maxHeartbeats 50000000 in
private theorem small_core : total 7 rowSq ≤ (3582 / 1000) ^ 2 * 2 ^ 244 := by
  decide +kernel

noncomputable section

private theorem norm_length {ι : Type*} [Fintype ι] (F : Frame ι) (x : ι → ℝ) :
    ‖F.synth x‖ = F.length x := by
  rw [Frame.length, ← Frame.norm_synth_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem residual_norm : ‖(frame 15).synth (scaled remainder)‖ ≤ 11 / 100000 := by
  rw [norm_length, Frame.length, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have h : (10 : ℝ) ^ 10 * (moment remainder remainder : ℝ) ≤ 121 * 2 ^ 244 := by
    exact_mod_cast small_remainder
  have hm : (frame 15).mass (scaled remainder) =
      (frame 15).dot (scaled remainder) (scaled remainder) := by
    simp only [Frame.mass, Frame.dot, pow_two, mul_assoc]
  rw [hm, dot_eq]
  linarith only [h]

private theorem core_pad (i : Index 7) (hi : outsideCube 6 ((frame 7).rep i).1) :
    coeff i = 0 := by
  have h := (outside 6 i.val).mp hi
  simp [coeff, core, not_le.mpr h]

private theorem core_synth : (frame 15).synth (scaled core) =
    ((2 : ℝ) ^ 122)⁻¹ • (frame 7).synth (fun i => (coeff i : ℝ)) := by
  have support : exterior 7 ((frame 15).synth (scaled core)) = 0 := by
    apply Frame.support_synth_of_zero
    intro i hi
    have h : 6 < radius i.val := lt_trans (by decide : 6 < 7) ((outside 7 i.val).mp hi)
    simp [scaled, core, not_le.mpr h]
  rw [← (frame 7).synth_readout (covers 7) ((frame 15).deleted_synth _) support,
    ← Frame.synth_smul]
  apply congrArg (frame 7).synth
  funext i
  let j : Index 15 := ⟨i.val, i.property.1.trans (by decide), i.property.2⟩
  have he : (frame 7).rep i = (frame 15).rep j := rfl
  rw [Frame.readout, he, Frame.synth_rep, Pi.smul_apply, smul_eq_mul]
  simp [scaled, coeff, j, div_eq_mul_inv, mul_comm]

private theorem row_sum :
    ‖B ((frame 7).synth (fun i => (coeff i : ℝ)))‖ ^ 2 = ((total 7 rowSq : ℚ) : ℝ) := by
  have action := ((index 7).actions (covers 7) coeff core_pad).1
  rw [B, ← action, Frame.norm_synth_sq, Frame.mass, total_eq, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : (weight i.val : ℝ) = (frame 7).gamma i := by
    simp [weight, Frame.gamma, frame, key, Five.mult, Fin.prod_univ_three]
    norm_num
  rw [rowSq, dif_pos i.property, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, hw]

private theorem core_norm : ‖B ((frame 15).synth (scaled core))‖ ≤ 3582 / 1000 := by
  have h : ((total 7 rowSq : ℚ) : ℝ) ≤ (3582 / 1000) ^ 2 * 2 ^ 244 := by
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr small_core
  rw [core_synth, map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [row_sum]
  exact h.trans (by norm_num)

/-- The retained stencil bound plus the omitted tail, before normalizing. -/
theorem raw_generator : ‖B ((frame 15).synth raw)‖ ≤ 3.5851 := by
  have split : raw = scaled core + scaled remainder := by
    funext i
    simp only [raw, scaled, remainder, Pi.add_apply, Int.cast_sub]
    ring
  have small := B.le_of_opNorm_le decay_norm ((frame 15).synth (scaled remainder))
  have tail := small.trans (mul_le_mul_of_nonneg_left residual_norm (by norm_num))
  rw [split, Frame.synth_add, map_add]
  exact (norm_add_le _ _).trans ((add_le_add core_norm tail).trans (by norm_num))

/-- The exact generator premise for the signed third-variation check. -/
theorem generator : (frame 15).length (Frame.forward (frame 15).table u) ≤ 3.59 := by
  have lower : 999 / 1000 ≤ (frame 15).length raw := by
    rw [Frame.length, Real.le_sqrt (by norm_num) (by linarith [mass_window.1])]
    linarith [mass_window.1]
  have pos : 0 < (frame 15).length raw := by linarith
  have pad (i : Index 15) (h : outsideCube 14 ((frame 15).rep i).1) : u i = 0 := by
    simp [u, (padded (by decide : 11 ≤ 14) i h).1]
  have act := ((frame 15).actions_of_table (covers 15) u pad (frame 15).table (Stencil.row_cast _)).1
  rw [← norm_length, act, u, Frame.synth_smul, map_smul, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr pos).le, inv_mul_le_iff₀ pos]
  exact raw_generator.trans (by linarith)

end
end Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.raw_generator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.raw_generator

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.generator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.generator
