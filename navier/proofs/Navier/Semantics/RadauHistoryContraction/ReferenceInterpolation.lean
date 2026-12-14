import Navier.Semantics.RadauHistoryContraction.Reference
import Navier.Semantics.RadauHistoryContraction.Interpolation
import Navier.Semantics.RadauHistoryContraction.SampledComparison
import Navier.Semantics.RadauHistoryContraction.Consistency

/-! Taylor comparisons for the sampled reference history and the local Radau stages. -/

namespace Navier.Semantics.RadauHistoryContraction

set_option autoImplicit false

noncomputable section

variable {L R P : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem exp_small_offset {h δ : ℝ} (hs : h ≤ 1 / 1024) (hd : |δ| ≤ 2 * h) :
    Real.exp (3 * |δ|) ≤ 101 / 100 := by
  have hx : 3 * |δ| ≤ 3 / 512 := by linarith
  have hlt : 3 * |δ| < 2 := by linarith
  refine (Real.exp_le_two_add_div_two_sub (by positivity) hlt).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr hlt)]
  linarith

private theorem abs_negative_double {h : ℝ} (hh : 0 ≤ h) : |(-2 : ℝ) * h| = 2 * h := by
  rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]

private theorem third_generator_bound (A : Port L P) (B : Port R P) (y : L × R)
    {K : ℝ} (hy : ‖y‖ ≤ K) :
    ‖generator A B (generator A B (generator A B y))‖ ≤ 27 * K := by
  linarith only [generator_bound A B y, generator_bound A B (generator A B y),
    generator_bound A B (generator A B (generator A B y)), hy]

variable [CompleteSpace L] [CompleteSpace R]

/-- The virtual Taylor samples give an error bounded in the weighted history norm. -/
theorem reference_startup_error (A : Port L P) (B : Port R P) (x : L × R)
    {h M : ℝ} (hh : 0 ≤ h) (hs : h ≤ 1 / 1024) (size : ‖x‖ ≤ M) :
    ((startupHistory A B h x).difference
      (sampledHistory A B (reference A B x) h 0)).weightedNorm ≤ 328 * M * h ^ 3 := by
  have hM := (norm_nonneg x).trans size
  have remainder (δ : ℝ) (hδ : |δ| ≤ 2 * h) :
      ‖reference A B x δ - quadraticState A B x δ‖ ≤ (91 / 20) * M * |δ| ^ 3 := by
    calc
      _ ≤ (3 * |δ|) ^ 3 / 6 * (Real.exp (3 * |δ|) * ‖x‖) := by
        simpa only [quadraticState, zero_add, reference_zero] using reference_taylor2 A B x 0 δ
      _ ≤ (3 * |δ|) ^ 3 / 6 * ((101 / 100) * M) := mul_le_mul_of_nonneg_left
        (mul_le_mul (exp_small_offset hs hδ) size (norm_nonneg _) (by norm_num)) (by positivity)
      _ = (909 / 200) * M * |δ| ^ 3 := by ring
      _ ≤ _ := by nlinarith only [show 0 ≤ M * |δ| ^ 3 by positivity]
  apply startup_sampled_bound A B (reference A B x) h M hh hM x (reference_zero A B x)
  · have ha : |(-h)| = h := by rw [abs_neg, abs_of_nonneg hh]
    simpa only [ha] using remainder (-h) (by rw [ha]; linarith)
  · have ha := abs_negative_double hh
    refine (remainder (-2 * h) (by rw [ha])).trans_eq ?_
    rw [ha]
    ring

private theorem frozen_reference_state_bound (A : Port L P) (B : Port R P) (x : L × R)
    {h t M θ : ℝ} (hh : 0 ≤ h) (hs : h ≤ 1 / 1024) (ht : 0 ≤ t)
    (size : ‖x‖ ≤ M) (hθ : 0 ≤ θ ∧ θ ≤ 1) :
    let ref := reference A B x
    let K := M * Real.exp (-t)
    ‖frozen θ (ref t) (ref t - ref (t - h)) (ref (t - h) - ref (t - 2 * h)) -
      ref (t + θ * h)‖ ≤ 28 * K * h ^ 3 := by
  let ref := reference A B x
  let f := generator A B (ref t)
  let g := generator A B f
  let j := generator A B g
  let K := M * Real.exp (-t)
  have hRef : ‖ref t‖ ≤ K := calc
    _ ≤ Real.exp (-t) * ‖x‖ := reference_norm_le A B x ht
    _ ≤ Real.exp (-t) * M := mul_le_mul_of_nonneg_left size (Real.exp_pos _).le
    _ = _ := mul_comm _ _
  have hK := (norm_nonneg _).trans hRef
  have remainder (δ : ℝ) (hδ : |δ| ≤ 2 * h) :
      ‖ref (t + δ) - cubicSample (ref t) f g j δ‖ ≤ (7 / 2) * K * |δ| ^ 4 := by
    calc
      _ ≤ (3 * |δ|) ^ 4 / 24 * (Real.exp (3 * |δ|) * ‖ref t‖) :=
        reference_taylor3 A B x t δ
      _ ≤ (3 * |δ|) ^ 4 / 24 * ((101 / 100) * K) := mul_le_mul_of_nonneg_left
        (mul_le_mul (exp_small_offset hs hδ) hRef (norm_nonneg _) (by norm_num)) (by positivity)
      _ = (2727 / 800) * K * |δ| ^ 4 := by ring
      _ ≤ _ := by nlinarith only [show 0 ≤ K * |δ| ^ 4 by positivity]
  refine frozen_reference_error (ref t) f g j (ref (t - h)) (ref (t - 2 * h)) (ref (t + θ * h))
    hh hs hK hθ (third_generator_bound A B (ref t) hRef) ?_ ?_ ?_
  · have ha : |(-h)| = h := by rw [abs_neg, abs_of_nonneg hh]
    rw [sub_eq_add_neg t h]
    simpa only [ha] using remainder (-h) (by rw [ha]; linarith)
  · have ha := abs_negative_double hh
    rw [sub_eq_add_neg t (2 * h), ← neg_mul]
    refine (remainder (-2 * h) (by rw [ha])).trans_eq ?_
    rw [ha]
    ring
  · have hd : |θ * h| ≤ h := by
      rw [abs_of_nonneg (mul_nonneg hθ.1 hh)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ.2 hh
    rw [norm_sub_rev]
    apply (remainder (θ * h) (hd.trans (by linarith))).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd 4) (by positivity)

/-- Both sets of numerical nodes use the same exact sampled beginning-of-window history. -/
theorem exact_frozen_bounds (A : Port L P) (B : Port R P) (x : L × R)
    {h t M : ℝ} (hh : 0 ≤ h) (hs : h ≤ 1 / 1024) (ht : 0 ≤ t) (size : ‖x‖ ≤ M) :
    let ref := reference A B x
    let Y := sampledHistory A B ref h t
    let K := M * Real.exp (-t)
    (∀ i, ‖coarseWave B.output Y i - B.output (ref (t + coarseNode i * h)).2‖ ≤ 28 * K * h ^ 3) ∧
    (∀ j, ‖fineWave A.output Y j - A.output (ref (t + fineNode j * h)).1‖ ≤ 28 * K * h ^ 3) := by
  let ref := reference A B x
  let Y := sampledHistory A B ref h t
  let K := M * Real.exp (-t)
  have bound (θ : ℝ) (hθ : 0 ≤ θ ∧ θ ≤ 1) :
      ‖frozen θ (observation A B (ref t)) Y.recent Y.older -
        observation A B (ref (t + θ * h))‖ ≤ 28 * K * h ^ 3 := by
    let defect := frozen θ (ref t) (ref t - ref (t - h)) (ref (t - h) - ref (t - 2 * h)) -
      ref (t + θ * h)
    have map_defect : observation A B defect =
        frozen θ (observation A B (ref t)) Y.recent Y.older -
          observation A B (ref (t + θ * h)) := by
      simp only [defect, Y, sampledHistory, frozen, map_add, map_sub, map_smul]
    rw [← map_defect]
    exact (observation_le A B defect).trans (frozen_reference_state_bound A B x hh hs ht size hθ)
  constructor
  · intro i
    exact (le_max_right _ _).trans (bound _ (coarseNode_interval i))
  · intro j
    exact (le_max_left _ _).trans (bound _ (fineNode_interval j))

/-- The reference state and field samples satisfy the local Taylor bounds at each substep start. -/
theorem reference_localTaylor (A : Port L P) (B : Port R P) (x : L × R)
    {t s K : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hscale : Real.exp (-t) * ‖x‖ ≤ K) :
    let ref := reference A B x
    let f := generator A B (ref t)
    let g := generator A B f
    let k := generator A B g
    let z₁ := ref (t + s / 3)
    let z₂ := ref (t + s)
    LocalTaylor s K (ref t) f g k z₁ z₂ (generator A B z₁) (generator A B z₂) := by
  let ref := reference A B x
  let f := generator A B (ref t)
  let g := generator A B f
  let k := generator A B g
  have hRef : ‖ref t‖ ≤ K := (reference_norm_le A B x ht).trans hscale
  have state (u : ℝ) (hu : 0 ≤ u) :
      ‖ref (t + u) - statePolynomial (ref t) f g k u‖ ≤ (81 * u ^ 4 / 24) * K :=
    (reference_taylor3_of_nonneg A B x ht hu).trans (mul_le_mul_of_nonneg_left hscale (by positivity))
  have field (u : ℝ) (hu : 0 ≤ u) :
      ‖generator A B (ref (t + u)) - fieldPolynomial f g k u‖ ≤ (81 * u ^ 3 / 6) * K :=
    (reference_field_taylor2_of_nonneg A B x ht hu).trans
      (mul_le_mul_of_nonneg_left hscale (by positivity))
  exact ⟨third_generator_bound A B (ref t) hRef, state _ (by positivity), state _ hs,
    field _ (by positivity), field _ hs⟩

end

end Navier.Semantics.RadauHistoryContraction
