import Navier.Analysis.PeakHeight
import Navier.CyclicTail.PeakRivals

/-!
# A moving trial for the outer time intervals

A single complement cap and a signed residual test replace differentiation
outside the local cell. Each side compares against its own interior time.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open Set ContinuousLinearMap Symmetry Navier.Analysis PeakCell
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

def candidateFlow (t : ℝ) := (weightedFlow t).comp candidate

/-- The complement is relative to the candidate, including the projection
on the input. Its defining vector need not be the height trial. -/
def HeightTest (t L : ℝ) : Prop :=
  0.966 < L ∧ ∃ u v : Lattice,
    (∀ x : Lattice, ⟪u, x⟫_ℝ = 0 → ‖candidateFlow t x‖ ^ 2 ≤ 0.966 * ‖x‖ ^ 2) ∧
    (L - 0.966) * (‖candidateFlow t v‖ ^ 2 - L * ‖v‖ ^ 2) +
      ‖adjoint (candidateFlow t) (candidateFlow t v) - L • v‖ ^ 2 < 0

variable {r s t L H : ℝ}

theorem HeightTest.bound (h : HeightTest t L) : candidateGainSq t < L := by
  obtain ⟨gap, u, v, cap, test⟩ := h
  let A := candidateFlow t
  let M := (adjoint A).comp A
  have sym : M.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪adjoint A (A x), y⟫_ℝ = ⟪x, adjoint A (A y)⟫_ℝ
    rw [adjoint_inner_left, adjoint_inner_right]
  have form (x : Lattice) : ⟪x, M x⟫_ℝ = ‖A x‖ ^ 2 := by
    rw [comp_apply, adjoint_inner_right, real_inner_self_eq_norm_sq]
  obtain ⟨b, bl, hb⟩ := trial_height_bound (u := u) (v := v) sym
    (fun x hx => (form x).trans_le (cap x hx)) gap (by rw [form]; exact test)
  have bp : 0 ≤ max b 0 := le_max_right _ _
  refine lt_of_le_of_lt ?_ (max_lt bl (by linarith only [gap] : (0 : ℝ) < L))
  apply (Real.le_sqrt (norm_nonneg _) bp).mp
  refine opNorm_le_of_unit_norm (Real.sqrt_nonneg _) fun x hx => ?_
  apply (Real.le_sqrt (norm_nonneg _) bp).mpr
  exact le_max_of_le_left (by simpa only [form, hx, one_pow, mul_one] using! hb x)

/-- A first-order lower bound on the squared gain at any winning time.
Use the rate endpoint adverse to the side being excluded. -/
theorem RatePeakTime.tangent (ht : RatePeakTime r t) (hs : 0 ≤ s)
    (hh : 0 ≤ H) (ref : H ≤ candidateGainSq s) :
    H * (1 + 2 * (r - 1 / 20) * (s - t)) ≤ ‖weightedFlow t‖ ^ 2 := by
  have win := ht.2 s hs
  unfold rateScore at win
  have le : 2 * Real.log ‖weightedFlow s‖ + 2 * (r - 1 / 20) * (s - t) ≤
      2 * Real.log ‖weightedFlow t‖ := by linarith only [win]
  have he := Real.exp_le_exp.mpr le
  have sqexp (u : ℝ) : Real.exp (2 * Real.log ‖weightedFlow u‖) = ‖weightedFlow u‖ ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log (weightedFlow_pos _), sq]
  rw [Real.exp_add, sqexp, sqexp] at he
  have tangent := Real.add_one_le_exp (2 * (r - 1 / 20) * (s - t))
  rw [add_comm] at tangent
  exact (mul_le_mul_of_nonneg_left tangent hh).trans
      ((mul_le_mul_of_nonneg_right (ref.trans (candidate_included s))
        (Real.exp_pos _).le).trans he)

theorem HeightTest.excludes (nodes : RivalNodes) (hs : 0 ≤ s)
    (hh : 0 ≤ H) (ref : H ≤ candidateGainSq s)
    (mem : t ∈ Icc (47 / 200 : ℝ) (13 / 40)) (above : peakLower < ‖weightedFlow t‖)
    (test : HeightTest t (H * (1 + 2 * (r - 1 / 20) * (s - t)))) : ¬ RatePeakTime r t := by
  intro ht
  exact test.bound.not_ge ((ht.tangent hs hh ref).trans_eq (nodes.dominance mem above))

/-- Each interval includes the seam with the local curvature certificate.
Both lower bounds are on squared gain, before changing the rate. -/
structure OuterHeights : Prop where
  early : 1.03220291454847 ≤ candidateGainSq 0.276084
  center : 1.03220291454788 ≤ candidateGainSq 0.27609
  left : ∀ t ∈ Icc (47 / 200 : ℝ) 0.27608,
    HeightTest t (1.03220291454847 * (1 - 0.0000028 * (0.276084 - t)))
  right : ∀ t ∈ Icc (0.27610 : ℝ) (13 / 40),
    HeightTest t (1.03220291454788 * (1 - 0.0000028 * (t - 0.27609)))

/-- No derivative or eigenbranch hypothesis outside the local cell. -/
theorem PeakNodes.continuation_of_heights (h : PeakNodes) (nodes : RivalNodes)
    (outer : OuterHeights)
    (cell : Certificate (fun t => Real.log (candidateGainSq t) / 2)
      0.27608 0.27610 0.27609 0.00000344 0.49)
    (lower : ∀ t ∈ Icc (0.27608 : ℝ) 0.27610,
      -1 ≤ deriv (deriv (fun s => Real.log (candidateGainSq s) / 2)) t)
    (rate : r ∈ Ioo (0.0499986 : ℝ) 0.0500014) :
    (∃! t, RatePeakTime r t) ∧ DifferentiableAt ℝ logRatePeak r ∧
      deriv logRatePeak r ∈ Ioo (0.27608 : ℝ) 0.27610 ∧
      RatePeakTime r (deriv logRatePeak r) ∧
      HasDerivAt (deriv logRatePeak)
        (-deriv (deriv (fun s => Real.log (candidateGainSq s) / 2)) (deriv logRatePeak r))⁻¹ r ∧
      deriv (deriv logRatePeak) r ∈ Icc 1 (100 / 49) := by
  refine h.global_continuation (nodes.comparison (le_trans (by norm_num) outer.center))
    cell lower ?_ ?_ rate
  · intro t ht above
    refine HeightTest.excludes nodes (by norm_num) (by norm_num) outer.early
      ⟨ht.1.le, by linarith only [ht.2]⟩ above ?_
    convert outer.left t (Ioo_subset_Icc_self ht) using 1
    ring
  · intro t ht above
    refine HeightTest.excludes nodes (by norm_num) (by norm_num) outer.center
      ⟨by linarith only [ht.1], ht.2.le⟩ above ?_
    convert outer.right t (Ioo_subset_Icc_self ht) using 1
    ring

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.HeightTest.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.HeightTest.bound

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.tangent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.tangent

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.HeightTest.excludes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.HeightTest.excludes

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.continuation_of_heights' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.continuation_of_heights
