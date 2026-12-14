import Navier.Semantics.DriftDepthMonotoneStages
import Navier.Semantics.DriftShearNative

/-! The absorbing slab moment in the depth coordinate of the drift rows. -/

namespace Navier.Semantics.DriftDepthMonotone

open Set

set_option autoImplicit false

/-- With the same speed under the depth change, the moment premise transfers exactly. -/
theorem nativeMoment_le_of_profile {h Mb : ℝ} {u U : ℝ → ℝ} (depth : 0 ≤ h)
    (same : ∀ y ∈ Icc 0 h, u (1 - y / h) = U y)
    (moment : DriftShearBound.profileMoment h U ≤ Mb) :
    DriftShearNative.nativeMoment h u ≤ Mb := by
  rw [DriftShearNative.nativeMoment_eq]
  refine le_trans (le_of_eq ?_) moment
  unfold DriftShearBound.profileMoment
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le depth] at hy
  change y * u (1 - y / h) ^ 2 = y * U y ^ 2
  rw [same y hy]

/-- Use an outward injected-mass word for the same actual speed at every time of a stage. -/
theorem nativeMoment_le_injected_word {h T Qword : ℝ} {Q : ℝ → ℝ} {u U : ℝ → ℝ → ℝ}
    (depth : 0 ≤ h)
    (same : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h, u t (1 - y / h) = U t y)
    (moment : ∀ t ∈ Icc 0 T, DriftShearBound.profileMoment h (U t) ≤ (Q t) ^ 2 / Real.pi)
    (injected : ∀ t ∈ Icc 0 T, 0 ≤ Q t ∧ Q t ≤ Qword) :
    ∀ t ∈ Icc 0 T, DriftShearNative.nativeMoment h (u t) ≤ Qword ^ 2 / Real.pi := by
  intro t ht
  refine (nativeMoment_le_of_profile depth (same t ht) (moment t ht)).trans ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (injected t ht).1 (injected t ht).2 2)
    Real.pi_pos.le

/-- An exact arithmetic row converts the injected impulse upper to a moment word. -/
theorem nativeMoment_le_moment_word {h T Qword piLo Mb : ℝ} {Q : ℝ → ℝ}
    {u U : ℝ → ℝ → ℝ} (depth : 0 ≤ h)
    (same : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h, u t (1 - y / h) = U t y)
    (moment : ∀ t ∈ Icc 0 T, DriftShearBound.profileMoment h (U t) ≤ (Q t) ^ 2 / Real.pi)
    (injected : ∀ t ∈ Icc 0 T, 0 ≤ Q t ∧ Q t ≤ Qword)
    (piPos : 0 < piLo) (piBound : piLo ≤ Real.pi) (checked : Qword ^ 2 ≤ piLo * Mb) :
    ∀ t ∈ Icc 0 T, DriftShearNative.nativeMoment h (u t) ≤ Mb := by
  have mbNonneg : 0 ≤ Mb := nonneg_of_mul_nonneg_right ((sq_nonneg Qword).trans checked) piPos
  intro t ht
  refine (nativeMoment_le_injected_word depth same moment injected t ht).trans ?_
  exact (div_le_iff₀ Real.pi_pos).2 <|
    checked.trans ((mul_le_mul_of_nonneg_right piBound mbNonneg).trans_eq (mul_comm _ _))

/-- The inherited smooth profile supplies the normalized moment on the entire schedule. -/
theorem SmoothStages.nativeMoment_le_from_rest {h : ℝ} {n : ℕ} {node : ℕ → ℝ}
    {Q : ℝ → ℝ} {W U u : ℝ → ℝ → ℝ} (chain : SmoothStages h n node Q W U)
    (depth : 0 < h) (rest : ∀ y ∈ Icc 0 h, U (node 0) y = 0)
    (same : ∀ t ∈ Icc (node 0) (node n), ∀ y ∈ Icc 0 h, u t (1 - y / h) = U t y) :
    ∀ t ∈ Icc (node 0) (node n), DriftShearNative.nativeMoment h (u t) ≤ (Q t) ^ 2 / Real.pi :=
  fun t ht => nativeMoment_le_of_profile depth.le (same t ht) (chain.profileMoment_le_from_rest depth rest t ht)

end Navier.Semantics.DriftDepthMonotone

/-- info: 'Navier.Semantics.DriftDepthMonotone.nativeMoment_le_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.nativeMoment_le_of_profile

/-- info: 'Navier.Semantics.DriftDepthMonotone.nativeMoment_le_injected_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.nativeMoment_le_injected_word

/-- info: 'Navier.Semantics.DriftDepthMonotone.nativeMoment_le_moment_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.nativeMoment_le_moment_word

/-- info: 'Navier.Semantics.DriftDepthMonotone.SmoothStages.nativeMoment_le_from_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.SmoothStages.nativeMoment_le_from_rest
