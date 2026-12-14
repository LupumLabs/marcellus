import Navier.CyclicTail.Capture.MeasuredPeak
import Navier.CyclicTail.PeakSigned

/-!
# Second-order control of the global winning time

The derivative of the log envelope is the unique winning time on the
open rate interval. The same measurements give its acceleration and a
quadratic bound on the error of linear prediction between any two rates.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open Filter Topology Navier.Analysis MeasuredOrbit PeakFrontier

set_option autoImplicit false
noncomputable section

variable {u z : Lattice} {r q : ℝ}

/-- The directional identity removes the uniform third-operator-norm
charge. No second reduced solve is required. -/
theorem PeakNodes.acceleration (h : PeakNodes) (nodes : RivalNodes) (outer : OuterHeights)
    (m : Measurements candidateGram u z) (rate : r ∈ Set.Ioo (0.0499986 : ℝ) 0.0500014) :
    HasDerivAt (deriv (deriv logRatePeak))
      (deriv (deriv (deriv (fun s => Real.log (candidateGainSq s) / 2)))
        (deriv logRatePeak r) * (deriv (deriv logRatePeak) r) ^ 3) r ∧
    |deriv (deriv (deriv logRatePeak)) r| ≤ 829 := by
  have run := h.continuation_of_measurements nodes outer m rate
  have time : deriv logRatePeak r ∈ cell := Set.Ioo_subset_Icc_self run.2.2.1
  refine frontier_acceleration_129 m candidateGram_family candidateGram_edge time
    (candidate_directional m time) ?_ run.2.2.2.2.2
  filter_upwards [isOpen_Ioo.mem_nhds rate] with s hs
  exact (h.continuation_of_measurements nodes outer m hs).2.2.2.2.1

private theorem prediction {T : ℝ → ℝ} {I : Set ℝ} {K : ℝ} (cv : Convex ℝ I)
    (d : ∀ x ∈ I, DifferentiableAt ℝ T x)
    (dd : ∀ x ∈ I, DifferentiableAt ℝ (deriv T) x)
    (cap : ∀ x ∈ I, |deriv (deriv T) x| ≤ K) (hr : r ∈ I) (hq : q ∈ I) :
    |T q - T r - deriv T r * (q - r)| ≤ K / 2 * (q - r) ^ 2 := by
  let x (s : ℝ) := r + s * (q - r)
  let e (s : ℝ) := T (x s) - T r - deriv T r * (s * (q - r))
  have mem (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) : x s ∈ I := by
    have h := cv hr hq (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    rw [show x s = (1 - s) • r + s • q by simp only [x, smul_eq_mul]; ring]
    exact h
  have diff (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt e ((deriv T (x s) - deriv T r) * (q - r)) s := by
    have path := (hasDerivAt_id' s).mul_const (q - r)
    have dt := (d _ (mem s hs)).hasDerivAt.comp s (path.const_add r)
    refine ((dt.sub_const (T r)).sub (path.const_mul (deriv T r))).congr_deriv ?_
    simp only [one_mul, sub_mul]
  have budget (s : ℝ) :
      HasDerivAt (fun b : ℝ => K / 2 * (q - r) ^ 2 * b ^ 2) (K * s * (q - r) ^ 2) s := by
    refine (((hasDerivAt_id' s).pow 2).const_mul _).congr_deriv ?_
    norm_num
    ring
  have est : ∀ ⦃s⦄, s ∈ Set.Icc (0 : ℝ) 1 → ‖e s‖ ≤ K / 2 * (q - r) ^ 2 * s ^ 2 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun s hs => (diff s hs).continuousAt.continuousWithinAt)
      (fun s hs => (diff s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (by simp [e, x]) budget ?_
    intro s hs
    have slope := cv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (dd y hy).hasDerivAt.hasDerivWithinAt)
      (fun y hy => by rw [Real.norm_eq_abs]; exact cap y hy) hr (mem s ⟨hs.1, hs.2.le⟩)
    rw [show x s - r = s * (q - r) by simp [x], norm_mul, Real.norm_of_nonneg hs.1] at slope
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right slope (norm_nonneg _)).trans_eq (by
      rw [Real.norm_eq_abs (q - r), mul_assoc, mul_assoc s, ← sq, sq_abs, mul_assoc])
  simpa [e, x, Real.norm_eq_abs] using est (Set.right_mem_Icc.mpr zero_le_one)

theorem PeakNodes.linear_prediction (h : PeakNodes) (nodes : RivalNodes) (outer : OuterHeights)
    (m : Measurements candidateGram u z) (hr : r ∈ Set.Ioo (0.0499986 : ℝ) 0.0500014)
    (hq : q ∈ Set.Ioo (0.0499986 : ℝ) 0.0500014) :
    |deriv logRatePeak q - deriv logRatePeak r - deriv (deriv logRatePeak) r * (q - r)| ≤
      829 / 2 * (q - r) ^ 2 := by
  refine prediction (convex_Ioo _ _) ?_ ?_ ?_ hr hq
  · exact fun _ hs => (h.continuation_of_measurements nodes outer m hs).2.2.2.2.1.differentiableAt
  · exact fun _ hs => (h.acceleration nodes outer m hs).1.differentiableAt
  · exact fun _ hs => (h.acceleration nodes outer m hs).2

/-- Three further scalar tests fix the sign of the acceleration. -/
theorem PeakNodes.signed_acceleration (h : PeakNodes) (nodes : RivalNodes) (outer : OuterHeights)
    (m : Measurements candidateGram u z) (data : SignedCenter candidateGram PeakPropagation.B u z)
    (rate : r ∈ Set.Ioo (0.0499986 : ℝ) 0.0500014) :
    deriv (deriv (deriv logRatePeak)) r ∈ Set.Icc (-12.2) (-0.58) := by
  have run := h.continuation_of_measurements nodes outer m rate
  have time : deriv logRatePeak r ∈ cell := Set.Ioo_subset_Icc_self run.2.2.1
  have small : ‖weightedGenerator u‖ ≤ 3.59 := by
    simpa only [PeakPropagation.B, neg_apply, norm_neg] using data.generator
  refine (frontier_signed_acceleration m candidateGram_family candidateGram_edge time data
    decay_norm (candidate_second_drift m small time) (candidate_third_identity u _)
    ?_ run.2.2.2.2.2).2
  filter_upwards [isOpen_Ioo.mem_nhds rate] with s hs
  exact (h.continuation_of_measurements nodes outer m hs).2.2.2.2.1

theorem PeakNodes.strictConcave_time (h : PeakNodes) (nodes : RivalNodes) (outer : OuterHeights)
    (m : Measurements candidateGram u z) (data : SignedCenter candidateGram PeakPropagation.B u z) :
    StrictConcaveOn ℝ (Set.Ioo (0.0499986 : ℝ) 0.0500014) (deriv logRatePeak) := by
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _)
  · exact fun _ hs =>
      (h.continuation_of_measurements nodes outer m hs).2.2.2.2.1.continuousAt.continuousWithinAt
  · exact fun _ hs => (h.signed_acceleration nodes outer m data hs).2.trans_lt (by norm_num)

/-- Subtract the midpoint curvature before applying the symmetric
estimate. The same bound holds in either direction of travel. -/
theorem PeakNodes.tangent_error (h : PeakNodes) (nodes : RivalNodes) (outer : OuterHeights)
    (m : Measurements candidateGram u z) (data : SignedCenter candidateGram PeakPropagation.B u z)
    (hr : r ∈ Set.Ioo (0.0499986 : ℝ) 0.0500014)
    (hq : q ∈ Set.Ioo (0.0499986 : ℝ) 0.0500014) :
    deriv logRatePeak r + deriv (deriv logRatePeak) r * (q - r) - deriv logRatePeak q ∈
      Set.Icc (0.29 * (q - r) ^ 2) (6.1 * (q - r) ^ 2) := by
  let I := Set.Ioo (0.0499986 : ℝ) 0.0500014
  let T := deriv logRatePeak
  let U (s : ℝ) := T s + 3.195 * s ^ 2
  have d (s) (hs : s ∈ I) : HasDerivAt U (deriv T s + 6.39 * s) s := by
    have dt : DifferentiableAt ℝ T s :=
      (h.continuation_of_measurements nodes outer m hs).2.2.2.2.1.differentiableAt
    refine (dt.hasDerivAt.add (((hasDerivAt_id' s).pow 2).const_mul 3.195)).congr_deriv ?_
    norm_num
    ring
  have dd (s) (hs : s ∈ I) : HasDerivAt (deriv U) (deriv (deriv T) s + 6.39) s := by
    have dt : DifferentiableAt ℝ (deriv T) s := (h.acceleration nodes outer m hs).1.differentiableAt
    have lin : HasDerivAt (fun y : ℝ => 6.39 * y) 6.39 s := by
      simpa using (hasDerivAt_id' s).const_mul (6.39 : ℝ)
    refine (dt.hasDerivAt.add lin).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
    exact (d y hy).deriv
  have cap (s) (hs : s ∈ I) : |deriv (deriv U) s| ≤ 5.81 := by
    rw [(dd s hs).deriv, abs_le]
    have a := h.signed_acceleration nodes outer m data hs
    dsimp only [T]
    constructor <;> linarith only [a.1, a.2]
  have est := prediction (convex_Ioo _ _) (fun s hs => (d s hs).differentiableAt)
    (fun s hs => (dd s hs).differentiableAt) cap hr hq
  rw [(d r hr).deriv, abs_le] at est
  dsimp only [U, T] at est
  constructor <;> linarith only [est.1, est.2]

end

end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.acceleration' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.acceleration

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.linear_prediction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.linear_prediction

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.signed_acceleration' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.signed_acceleration

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.strictConcave_time' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.strictConcave_time

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.tangent_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.tangent_error
