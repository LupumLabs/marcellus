import Navier.Analysis.ShearColumnPair

/-!
#. Sharp transfer on the two diagonal pairs

The unit vertical roll couples both diagonals to one common coefficient.
Two additional rolls at (1,±2) attain the remaining one-fifth allowance.
Their transverse partners are included, as are all the opposite waves.
This concerns a single instant, with no assertion about persistence.
-/

namespace Navier.Shear.Nonlinear.Column.Pair

open Real
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

def gain (P N : ℝ) := (P + N)^2 + (P^2 + N^2) / 5

/-- Exact upper bound with only diagonal scalar data. -/
theorem gain_bound {a b p n : ℂ} {y z : Index → ℂ} {Y : ℝ}
    (h : Domain y z 0 Y 0) :
    transferSq a b y z 0 p n ≤
      (‖a‖^2 + ‖b‖^2 + Y^2) * gain ‖p‖ ‖n‖ := by
  let A := √(‖a‖^2 + ‖b‖^2)
  let C := √((‖p‖^2 + ‖n‖^2) / 5)
  have ha : A^2 = ‖a‖^2 + ‖b‖^2 := sq_sqrt (by positivity)
  have hc : C^2 = (‖p‖^2 + ‖n‖^2) / 5 := sq_sqrt (by positivity)
  have hy : Domain y z 0 |Y| 0 := { h with energy := by rw [sq_abs]; exact h.energy }
  have cap := transfer hy ha.ge (sqrt_nonneg _) (abs_nonneg _) p n
  rw [sqrt_zero, add_zero] at cap
  refine cap.trans ?_
  unfold gain
  rw [← ha, ← hc, ← sq_abs Y, sqrt_sq (show 0 ≤ C from sqrt_nonneg _)]
  change (A * (‖p‖ + ‖n‖) + |Y| * C)^2 ≤ _
  linarith only [sq_nonneg (A * C - |Y| * (‖p‖ + ‖n‖))]

private def lobes (P N : ℝ) (k : Index) : ℂ :=
  if k = (1,2) ∨ k = (-1,-2) then P else
  if k = (1,-2) ∨ k = (-1,2) then N else 0

private theorem lobes_real (P N : ℝ) (k : Index) :
    lobes P N (-k) = conj (lobes P N k) := by
  simp [lobes, neg_eq_iff_eq_neg, or_comm, apply_ite (conj : ℂ → ℂ)]

private theorem trial (P N : ℝ) :
    Domain (lobes (-2 * P / 5) (2 * N / 5)) (lobes (P / 5) (N / 5)) 0
      √((P^2 + N^2) / 5) 0 where
  real_y := lobes_real _ _
  real_z := lobes_real _ _
  divergence := by
    intro k
    unfold lobes
    split
    · rename_i hk
      rcases hk with rfl | rfl <;> norm_num <;> ring
    split
    · rename_i hk
      rcases hk with rfl | rfl <;> norm_num <;> ring
    simp
  energy := by
    let S : Finset Index := {(1,2), (-1,-2), (1,-2), (-1,2)}
    rw [sq_sqrt (by positivity)]
    have off : ∀ k ∉ S, mass (lobes (-2 * P / 5) (2 * N / 5)) (lobes (P / 5) (N / 5)) k = 0 := by
      intro k hk
      simp [S] at hk
      simp [mass, lobes, hk]
    convert hasSum_sum_of_ne_finset_zero off using 1
    norm_num [S, mass, lobes, Prod.ext_iff, Complex.sq_norm, Complex.normSq_apply]
    ring
    infer_instance
  high := ⟨by simp, by simp, by unfold cost; simp⟩

/-- For every prescribed pair of nonnegative moduli, the velocity
energy is gain P N and the output norm is gain P N. Thus the squared
operator norm is exactly gain P N, including the case of zero data. -/
theorem attain (P N : ℝ) (hp : 0 ≤ P) (hn : 0 ≤ N) :
    ∃ (a b : ℂ) (y z : Index → ℂ) (Y : ℝ),
      Domain y z 0 Y 0 ∧ y (0,1) = 0 ∧ z (1,0) = 0 ∧
      ‖a‖^2 + ‖b‖^2 + Y^2 = gain P N ∧ transferSq a b y z 0 P N = (gain P N)^2 := by
  refine ⟨0, ↑(P + N), _, _, _, trial P N, by norm_num [lobes], by norm_num [lobes], ?_, ?_⟩
  · rw [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, gain,
      Complex.norm_of_nonneg (add_nonneg hp hn), sq_sqrt (show 0 ≤ (P^2 + N^2) / 5 by positivity)]
  norm_num [transferSq, axial, outer, tail, lobes, gain, Complex.sq_norm, Complex.normSq_apply,
    map_ofNat]
  ring

/-- The detector alone already exceeds 1.091. Balanced unit data give
the larger coefficient √(11/5). Neither requires high scalar modes. -/
theorem constants :
    1.091^2 < gain 1 0 ∧ gain 1 0 = 6 / 5 ∧ gain 1 1 = 2 * (11 / 5) := by
  norm_num [gain]

private def extra (k : Index) : ℂ :=
  if k = (1,3) ∨ k = (-1,-3) ∨ k = (1,-3) ∨ k = (-1,3) then 1/100 else 0

private theorem extra_tail : Tail extra 0.0018 where
  reality := by
    intro k
    simp [extra, neg_eq_iff_eq_neg, or_comm, or_assoc,
      apply_ite (conj : ℂ → ℂ), map_ofNat]
  support := by
    intro k hk
    unfold extra at hk
    split at hk
    · rename_i h
      rcases h with rfl | rfl | rfl | rfl <;> decide
    contradiction
  finite := by
    let S : Finset Index := {(1,3), (-1,-3), (1,-3), (-1,3)}
    have off : ∀ k ∉ S, cost extra k = 0 := by
      intro k hk
      simp [S] at hk
      simp [cost, extra, hk]
    convert hasSum_sum_of_ne_finset_zero off using 1
    · norm_num [S, cost, gap, extra, Prod.ext_iff, Complex.sq_norm, Complex.normSq_apply]
    infer_instance

/-- Even a small real tail at height three makes the diagonal-only
constant 11/5 too small for the squared dissipation estimate. -/
theorem spill :
    ∃ (y z q : Index → ℂ) (Y D : ℝ), Domain y z q Y D ∧ y (0,1) = 0 ∧ z (1,0) = 0 ∧
      2.202 * (4 + Y^2) * (2 + D) < transferSq 0 2 y z q 1 1 := by
  let H := trial 1 1
  refine ⟨_, _, extra, _, 0.0018, ⟨H.real_y, H.real_z, H.divergence, H.energy, extra_tail⟩,
    by norm_num [lobes], by norm_num [lobes], ?_⟩
  unfold transferSq
  refine lt_of_lt_of_le ?_ (le_add_of_nonneg_left (sq_nonneg _))
  let S : Finset Index := {(1,2), (-1,-2), (1,-2), (-1,2)}
  rw [sq_sqrt (by positivity), tail, tsum_eq_sum (s := S) (by
    intro k hk
    simp [S] at hk
    simp [lobes, hk])]
  norm_num [axial, outer, lobes, extra, S, Prod.ext_iff, Prod.mk_add_mk, Complex.sq_norm,
    Complex.normSq_apply, map_ofNat]

end
end Navier.Shear.Nonlinear.Column.Pair

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.gain_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.gain_bound

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.attain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.attain

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.constants' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.constants

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.spill' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.spill
