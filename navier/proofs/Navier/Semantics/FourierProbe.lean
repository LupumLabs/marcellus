import Navier.Semantics.FourierObservation

/-! Fixed spatial probes with absolutely summable Fourier amplitudes. -/

namespace Navier.Semantics.FourierBackground.Profile

open Filter Finset Set HybridModel FieldSampling CyclicSpectrum CyclicTransport
open scoped Fin.IntCast Topology NNReal

noncomputable section

/-- Dual pairing with positive-character amount coefficients. -/
def observe (p : Profile) (field : ℤ → ℂ) : ℝ :=
  ∑' k, (p.amplitude k * star (field k)).re

theorem observe_single (p : Profile) (k : ℤ) (value : ℂ) :
    p.observe (fun j => if j = k then value else 0) = (p.amplitude k * star value).re := by
  classical
  rw [observe, tsum_eq_single k]
  · simp
  · intro j hj
    simp [hj]

def tail (p : Profile) (modes : Finset ℤ) : ℝ :=
  (∑' k, ‖p.amplitude k‖) - ∑ k ∈ modes, ‖p.amplitude k‖

theorem tail_nonnegative (p : Profile) (modes : Finset ℤ) : 0 ≤ p.tail modes :=
  sub_nonneg.mpr (p.summable_norm.sum_le_tsum modes (fun _ _ => norm_nonneg _))

theorem tail_limit (p : Profile) : Tendsto p.tail atTop (𝓝 0) := by
  change Tendsto (fun modes : Finset ℤ => (∑' k, ‖p.amplitude k‖) -
    ∑ k ∈ modes, ‖p.amplitude k‖) atTop (𝓝 0)
  simpa only [sub_self, SummationFilter.unconditional_filter] using
    p.summable_norm.hasSum.const_sub (∑' k, ‖p.amplitude k‖)

theorem observe_summable (p : Profile) {field : ℤ → ℂ} {bound : ℝ}
    (bounded : ∀ k, ‖field k‖ ≤ bound) :
    Summable (fun k => (p.amplitude k * star (field k)).re) := by
  apply (p.summable_norm.mul_right bound).of_norm_bounded
  intro k
  exact (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left (bounded k) (norm_nonneg _))

/-- Exact nodal amount pairing, including unresolved aliases and signed probes. -/
theorem observe_coefficient (p : Profile) {cells : ℕ} [NeZero cells]
    (field : HybridModel.Field cells) :
    p.observe (fun k => coefficient (frequency (k : Fin cells)) field) = sample p.nodes field := by
  have commuted : sample p.nodes field = sampleLinear field p.nodes := by
    simp only [sampleLinear_apply, sample, mul_comm]
  rw [commuted, nodes, (sampleLinear field).map_tsum p.modes_summable]
  exact tsum_congr (fun k => (sample_mode field _ _).symm)

theorem observe_nodes (p : Profile) {cells : ℕ} [NeZero cells]
    (length : {L : ℝ // 0 < L}) (field : HybridModel.Field cells) :
    p.observe (fun k => coefficient (frequency (k : Fin cells)) field) =
      ∑ j, p.density length ((meshSpacing cells length : ℝ) * j.val) * field j := by
  rw [p.observe_coefficient, sample]
  simp only [p.nodes_apply length]

theorem observe_tail (p : Profile) (modes : Finset ℤ) {field : ℤ → ℂ}
    {bound : ℝ} (bounded : ∀ k, ‖field k‖ ≤ bound) :
    |p.observe field - ∑ k ∈ modes, (p.amplitude k * star (field k)).re| ≤
      bound * p.tail modes := by
  have term (k : ℤ) : ‖(p.amplitude k * star (field k)).re‖ ≤ ‖p.amplitude k‖ * bound :=
    (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (bounded k) (norm_nonneg _))
  have norms : Summable (fun k => ‖(p.amplitude k * star (field k)).re‖) :=
    (p.summable_norm.mul_right bound).of_nonneg_of_le (fun _ => norm_nonneg _) term
  rw [observe, ← norms.of_norm.sum_add_tsum_subtype_compl modes, add_sub_cancel_left]
  have tail_eq : p.tail modes = ∑' k : {k // k ∉ modes}, ‖p.amplitude k‖ := by
    rw [tail, ← p.summable_norm.sum_add_tsum_subtype_compl modes, add_sub_cancel_left]
  rw [tail_eq, mul_comm bound, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (norms.subtype _)).trans
    ((norms.subtype _).tsum_le_tsum (fun k => term k)
      ((p.summable_norm.mul_right bound).subtype _))

theorem observe_difference (p : Profile) (modes : Finset ℤ)
    {left right : ℤ → ℂ} {leftBound rightBound : ℝ}
    (left_bound : ∀ k, ‖left k‖ ≤ leftBound)
    (right_bound : ∀ k, ‖right k‖ ≤ rightBound) :
    |p.observe left - p.observe right| ≤
      (∑ k ∈ modes, ‖p.amplitude k‖ * ‖left k - right k‖) +
        (leftBound + rightBound) * p.tail modes := by
  let finite := fun field : ℤ → ℂ => ∑ k ∈ modes, (p.amplitude k * star (field k)).re
  have finite_bound : |finite left - finite right| ≤
      ∑ k ∈ modes, ‖p.amplitude k‖ * ‖left k - right k‖ := by
    dsimp only [finite]
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    rw [← Complex.sub_re, ← mul_sub, ← star_sub]
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  have split : p.observe left - p.observe right =
      (p.observe left - finite left) + (finite left - finite right) +
        (finite right - p.observe right) := by ring
  rw [split]
  have first := p.observe_tail modes left_bound
  have last := p.observe_tail modes right_bound
  have triangle : |(p.observe left - finite left) + (finite left - finite right) +
      (finite right - p.observe right)| ≤ |p.observe left - finite left| +
      |finite left - finite right| + |finite right - p.observe right| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_sub_comm (finite right)] at triangle
  exact triangle.trans (by dsimp only [finite] at *; nlinarith)

/-- Uniform fixed-mode convergence plus a common coefficient cap controls every fixed probe. -/
theorem observe_uniform (p : Profile) {domain : Set ℝ}
    (field : ℕ → ℝ → ℤ → ℂ) (reference : ℝ → ℤ → ℂ)
    (bound : ℝ≥0)
    (field_bound : ∀ᶠ n : ℕ in atTop, ∀ t ∈ domain, ∀ k, ‖field n t k‖ ≤ bound)
    (reference_bound : ∀ t ∈ domain, ∀ k, ‖reference t k‖ ≤ bound)
    (modes : ∀ k, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ domain,
      ‖field n t k - reference t k‖ < ε) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ domain,
      |p.observe (field n t) - p.observe (reference t)| < ε := by
  intro ε positive
  obtain ⟨retained, tail_small⟩ := ((tendsto_order.mp p.tail_limit).2
    (ε / (4 * ((bound : ℝ) + 1))) (by positivity)).exists
  let scale := 1 + ∑ k ∈ retained, ‖p.amplitude k‖
  have scale_positive : 0 < scale := by dsimp [scale]; positivity
  have finite_modes : ∀ᶠ n : ℕ in atTop, ∀ k ∈ retained, ∀ t ∈ domain,
      ‖field n t k - reference t k‖ < ε / (2 * scale) := by
    exact (eventually_all_finset retained).mpr (fun k _ => modes k _ (by positivity))
  filter_upwards [field_bound, finite_modes] with n hn modes_small
  intro t ht
  have finite_bound : (∑ k ∈ retained, ‖p.amplitude k‖ * ‖field n t k - reference t k‖) ≤
      (∑ k ∈ retained, ‖p.amplitude k‖) * (ε / (2 * scale)) := by
    rw [sum_mul]
    exact sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (modes_small k hk t ht).le (norm_nonneg _))
  have small_finite : (∑ k ∈ retained, ‖p.amplitude k‖) * (ε / (2 * scale)) < ε / 2 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have ratio : (ε / (2 * scale)) * (2 * scale) = ε := by field_simp
    dsimp [scale] at *
    nlinarith [div_pos positive (show 0 < 2 * scale by positivity)]
  have small_tail : ((bound : ℝ) + bound) * p.tail retained < ε / 2 := by
    have tail_nonnegative := p.tail_nonnegative retained
    have product := (lt_div_iff₀ (show 0 < 4 * ((bound : ℝ) + 1) by positivity)).mp tail_small
    nlinarith [bound.coe_nonneg]
  exact (p.observe_difference retained (hn t ht) (reference_bound t ht)).trans_lt
    (add_lt_add (finite_bound.trans_lt small_finite) small_tail |>.trans_eq (by ring))

end
end Navier.Semantics.FourierBackground.Profile

/-- info: 'Navier.Semantics.FourierBackground.Profile.observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.observe

/-- info: 'Navier.Semantics.FourierBackground.Profile.observe_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.observe_single

/-- info: 'Navier.Semantics.FourierBackground.Profile.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.tail

/-- info: 'Navier.Semantics.FourierBackground.Profile.tail_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.tail_nonnegative

/-- info: 'Navier.Semantics.FourierBackground.Profile.tail_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.tail_limit

/-- info: 'Navier.Semantics.FourierBackground.Profile.observe_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.observe_summable

/-- info: 'Navier.Semantics.FourierBackground.Profile.observe_coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.observe_coefficient

/-- info: 'Navier.Semantics.FourierBackground.Profile.observe_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.observe_nodes

/-- info: 'Navier.Semantics.FourierBackground.Profile.observe_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.observe_tail

/-- info: 'Navier.Semantics.FourierBackground.Profile.observe_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.observe_difference

/-- info: 'Navier.Semantics.FourierBackground.Profile.observe_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.observe_uniform
