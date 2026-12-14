import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Projection and damping of an affine coupling residual

The projection uses only measured linear images of steps in the load space.
It allows a nonsymmetric operator and different load and residual spaces.
The damping section additionally assumes a positive symmetric response in
the chosen inner product. Neither property is inferred from pressure coupling.
All identities are exact. Solver tolerances, roundoff and approximate secants
require separate estimates.
-/

namespace Mhd.LoadProjection

open scoped InnerProductSpace

noncomputable section

variable {E V ι : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def residual (A : E →ₗ[ℝ] V) (b : V) (x : E) : V := b - A x

/-- A secant image is measured by subtracting the newer residual from the older. -/
theorem measure (A : E →ₗ[ℝ] V) (b : V) (x z : E) :
    A (z - x) = residual A b x - residual A b z := by
  rw [map_sub, residual, residual]
  abel

/-- Any orthogonalization on the images must also transform the steps. -/
structure History (A : E →ₗ[ℝ] V) (ι : Type*) where
  step : ι → E
  image : ι → V
  secant : ∀ i, A (step i) = image i
  orth : Orthonormal ℝ image

namespace History

variable {A : E →ₗ[ℝ] V} (h : History A ι)

def coeff (b : V) (x : E) (i : ι) : ℝ := ⟪h.image i, residual A b x⟫_ℝ

/-- Subtracting the same multiple of a stored pair from both arrays
preserves the measured secant relation. Common rescaling does too. -/
theorem paired_update (i : ι) (s : E) (y : V) (measured : A s = y) (α β : ℝ) :
    A (β • (s - α • h.step i)) = β • (y - α • h.image i) := by
  rw [map_smul, map_sub, map_smul, measured, h.secant]

/-- One sequential projection update on an unused direction. Its inner product
against the partially projected residual equals the original coefficient. -/
theorem sweep_insert [DecidableEq ι] (b : V) (x : E) (J : Finset ι) (i : ι)
    (fresh : i ∉ J) :
    let z := x + ∑ j ∈ J, h.coeff b x j • h.step j
    let r := residual A b x - ∑ j ∈ J, h.coeff b x j • h.image j
    let α := ⟪h.image i, r⟫_ℝ
    α = h.coeff b x i ∧
      z + α • h.step i = x + ∑ j ∈ insert i J, h.coeff b x j • h.step j ∧
      r - α • h.image i = residual A b x - ∑ j ∈ insert i J, h.coeff b x j • h.image j := by
  have perp : ⟪h.image i, ∑ j ∈ J, h.coeff b x j • h.image j⟫_ℝ = 0 := by
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have ne : i ≠ j := fun e => fresh (e.symm ▸ hj)
    rw [real_inner_smul_right, orthonormal_iff_ite.mp h.orth, if_neg ne, mul_zero]
  dsimp only
  rw [inner_sub_right, perp, sub_zero, Finset.sum_insert fresh, Finset.sum_insert fresh]
  change h.coeff b x i = h.coeff b x i ∧ _ ∧ _
  refine ⟨rfl, ?_, ?_⟩ <;> simp only [coeff] <;> abel

variable [Fintype ι]

def trial (x : E) (c : ι → ℝ) : E := x + ∑ i, c i • h.step i

def best (b : V) (x : E) : E := h.trial x (h.coeff b x)

/-- The trial residual can be evaluated from the history without a new solve. -/
theorem trial_residual (b : V) (x : E) (c : ι → ℝ) :
    residual A b (h.trial x c) = residual A b x - ∑ i, c i • h.image i := by
  simp only [trial, residual, map_add, map_sum, map_smul, h.secant, sub_add_eq_sub_sub]

theorem projection (b : V) (x : E) :
    residual A b (h.best b x) = residual A b x -
      ∑ i, ⟪h.image i, residual A b x⟫_ℝ • h.image i :=
  h.trial_residual b x (h.coeff b x)

theorem orthogonal (b : V) (x : E) (i : ι) :
    ⟪h.image i, residual A b (h.best b x)⟫_ℝ = 0 := by
  rw [best, h.trial_residual, inner_sub_right, h.orth.inner_right_fintype, coeff, sub_self]

/-- The excess squared residual is exactly the squared coefficient error. -/
theorem residual_gap (b : V) (x : E) (c : ι → ℝ) :
    ‖residual A b (h.trial x c)‖ ^ 2 = ‖residual A b (h.best b x)‖ ^ 2 +
      ∑ i, (h.coeff b x i - c i) ^ 2 := by
  let d (i : ι) := h.coeff b x i - c i
  let e := ∑ i, d i • h.image i
  have split : residual A b (h.trial x c) = e + residual A b (h.best b x) := by
    rw [h.trial_residual, best, h.trial_residual]
    simp only [e, d, sub_smul, Finset.sum_sub_distrib]
    abel
  have perp : ⟪e, residual A b (h.best b x)⟫_ℝ = 0 := by
    simp [e, sum_inner, real_inner_smul_left, h.orthogonal]
  have length : ‖e‖ ^ 2 = ∑ i, (h.coeff b x i - c i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [e, d, sq] using h.orth.inner_sum d d Finset.univ
  rw [split, norm_add_sq_real, perp, length, mul_zero, add_zero, add_comm]

theorem minimum (b : V) (x : E) (c : ι → ℝ) :
    ‖residual A b (h.best b x)‖ ≤ ‖residual A b (h.trial x c)‖ := by
  have gap := h.residual_gap b x c
  have nn : 0 ≤ ∑ i, (h.coeff b x i - c i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [norm_nonneg (residual A b (h.trial x c))]

theorem no_increase (b : V) (x : E) :
    ‖residual A b (h.best b x)‖ ≤ ‖residual A b x‖ := by
  simpa [trial] using h.minimum b x 0

theorem reduction (b : V) (x : E) :
    ‖residual A b x‖ ^ 2 = ‖residual A b (h.best b x)‖ ^ 2 +
      ∑ i, ⟪h.image i, residual A b x⟫_ℝ ^ 2 := by
  simpa [trial, coeff] using h.residual_gap b x 0

/-- The history solves the equation exactly iff the initial residual lies
in the span of its images. No injectivity assumption is needed. -/
theorem exact_iff (b : V) (x : E) :
    A (h.best b x) = b ↔ residual A b x ∈ Submodule.span ℝ (Set.range h.image) := by
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub]
  change residual A b (h.best b x) = 0 ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun, h.projection, sub_eq_zero]
  constructor
  · intro he
    exact ⟨h.coeff b x, he.symm⟩
  · rintro ⟨c, hc⟩
    rw [← hc]
    simp only [h.orth.inner_right_fintype]

/-- A known solution whose displacement lies in the step span is recovered
as a vector, even if other solutions exist outside this affine space. -/
theorem recover (b : V) (x z : E) (solution : A z = b)
    (inside : z - x ∈ Submodule.span ℝ (Set.range h.step)) :
    h.best b x = z := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp inside
  have image : (∑ i, c i • h.image i) = residual A b x := by
    simpa only [map_sum, map_smul, h.secant, map_sub, solution, residual] using
      congrArg A hc
  have coordinates : h.coeff b x = c := by
    funext i
    rw [coeff, ← image, h.orth.inner_right_fintype]
  rw [best, coordinates, trial, hc]
  abel

end History

section Damping

/-- Bounds in the residual inner product. This separate contract is only
used for a load endomorphism of the form `I + D`. -/
structure Response (D : V →ₗ[ℝ] V) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  symmetric : D.IsSymmetric
  positive : ∀ v, 0 ≤ ⟪v, D v⟫_ℝ
  upper : ∀ v, ⟪v, D v⟫_ℝ ≤ L * ‖v‖ ^ 2

variable {D : V →ₗ[ℝ] V} {L : ℝ}

/-- The form bounds imply the squared response bound even for a zero cap. -/
theorem Response.square_bound (h : Response D L) (v : V) :
    ‖D v‖ ^ 2 ≤ L * ⟪v, D v⟫_ℝ := by
  have quad (a : ℝ) :
      0 ≤ a ^ 2 * ⟪v, D v⟫_ℝ - 2 * a * ‖D v‖ ^ 2 + L * ‖D v‖ ^ 2 := by
    have hp := h.positive (a • v - D v)
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, ← h.symmetric v (D v), real_inner_self_eq_norm_sq] at hp
    linarith only [hp, h.upper (D v)]
  rcases h.nonneg.eq_or_lt with hz | hl
  · have hq := quad 1
    rw [← hz] at hq ⊢
    have up := h.upper v
    rw [← hz] at up
    linarith
  · apply le_of_mul_le_mul_left _ hl
    linarith only [quad L]

theorem Response.centered (h : Response D L) (v : V) :
    ‖L • v - (2 : ℝ) • D v‖ ≤ L * ‖v‖ := by
  have hs : ‖L • v - (2 : ℝ) • D v‖ ^ 2 ≤ (L * ‖v‖) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h.nonneg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [h.square_bound v]
  nlinarith only [hs, mul_nonneg h.nonneg (norm_nonneg v)]

/-- One relaxed fixed-point step at the minimax parameter for the interval
`[1, 1 + L]`. The contraction factor also covers the degenerate case `L = 0`. -/
theorem Response.relaxed (h : Response D L) (v : V) :
    ‖v - (2 / (L + 2)) • (v + D v)‖ ≤ L / (L + 2) * ‖v‖ := by
  have pos : 0 < L + 2 := by linarith [h.nonneg]
  have split : (L + 2) • (v - (2 / (L + 2)) • (v + D v)) =
      L • v - (2 : ℝ) • D v := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ pos.ne']
    module
  have hc := h.centered v
  rw [← split, norm_smul, Real.norm_eq_abs, abs_of_pos pos] at hc
  rw [div_mul_eq_mul_div, le_div_iff₀ pos, mul_comm]
  exact hc

def system (D : V →ₗ[ℝ] V) : V →ₗ[ℝ] V := LinearMap.id + D

def damped (A : V →ₗ[ℝ] V) (b z : V) (ω : ℝ) : V :=
  z + ω • residual A b z

theorem damped_residual (A : V →ₗ[ℝ] V) (b z : V) (ω : ℝ) :
    residual A b (damped A b z ω) = residual A b z - ω • A (residual A b z) := by
  rw [damped, residual, map_add, map_smul, sub_add_eq_sub_sub]
  rfl

theorem Response.factor (h : Response D L) :
    0 ≤ L / (L + 2) ∧ L / (L + 2) < 1 := by
  have hp : 0 < L + 2 := by linarith [h.nonneg]
  exact ⟨div_nonneg h.nonneg hp.le, (div_lt_one hp).2 (by linarith)⟩

/-- With any finite exact history, including the empty one, the fused step
contracts the residual by at most `L/(L+2)` in the stipulated norm. -/
theorem accelerated [Fintype ι] (h : Response D L) (history : History (system D) ι)
    (b x : V) :
    ‖residual (system D) b (damped (system D) b (history.best b x) (2 / (L + 2)))‖ ≤
      L / (L + 2) * ‖residual (system D) b x‖ := by
  rw [damped_residual]
  exact (h.relaxed _).trans (mul_le_mul_of_nonneg_left (history.no_increase b x) h.factor.1)

/-- For nonnegative relaxation this is the larger absolute endpoint gain
on the interval from 1 to 1 + L. -/
def endpointGain (L ω : ℝ) : ℝ := max (1 - ω) (ω * (1 + L) - 1)

/-- The two scalar endpoint responses preclude a smaller uniform factor.
The parameter in `accelerated` attains their common minimum. -/
theorem minimax {L : ℝ} (hL : 0 ≤ L) (ω : ℝ) :
    L / (L + 2) ≤ endpointGain L ω ∧
    endpointGain L (2 / (L + 2)) = L / (L + 2) := by
  have hp : 0 < L + 2 := by linarith
  have lo : 1 - ω ≤ endpointGain L ω := le_max_left _ _
  have hi : ω * (1 + L) - 1 ≤ endpointGain L ω := le_max_right _ _
  constructor
  · rw [div_le_iff₀ hp]
    linarith only [hi, mul_le_mul_of_nonneg_left lo (by linarith : 0 ≤ 1 + L)]
  · have a : 1 - 2 / (L + 2) = L / (L + 2) := by
      rw [eq_div_iff hp.ne', sub_mul, div_mul_cancel₀ _ hp.ne']
      ring
    have b : 2 / (L + 2) * (1 + L) - 1 = L / (L + 2) := by
      rw [eq_div_iff hp.ne', sub_mul, mul_right_comm, div_mul_cancel₀ _ hp.ne']
      ring
    rw [endpointGain, a, b, max_self]

theorem gain_lt_one_iff {L : ℝ} (hL : 0 ≤ L) (ω : ℝ) :
    endpointGain L ω < 1 ↔ 0 < ω ∧ ω < 2 / (1 + L) := by
  rw [endpointGain, max_lt_iff, lt_div_iff₀ (by linarith : 0 < 1 + L)]
  exact and_congr (by constructor <;> intro h <;> linarith)
    (by constructor <;> intro h <;> linarith)

/-- Bound for a prescribed relaxation. A heuristic step need not lie in
the contraction interval. -/
theorem Response.relaxed_bound (h : Response D L) (v : V) {ω : ℝ} (hw : 0 ≤ ω) :
    ‖v - ω • (v + D v)‖ ≤ endpointGain L ω * ‖v‖ := by
  have split : (2 : ℝ) • (v - ω • (v + D v)) =
      (2 - ω * (L + 2)) • v + ω • (L • v - (2 : ℝ) • D v) := by module
  have tri := norm_add_le ((2 - ω * (L + 2)) • v) (ω • (L • v - (2 : ℝ) • D v))
  rw [← split, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hw, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at tri
  have envelope : |2 - ω * (L + 2)| + ω * L ≤ 2 * endpointGain L ω := by
    rcases le_total 0 (2 - ω * (L + 2)) with ha | ha
    · rw [abs_of_nonneg ha]
      linarith only [show 1 - ω ≤ endpointGain L ω from le_max_left _ _]
    · rw [abs_of_nonpos ha]
      linarith only [show ω * (1 + L) - 1 ≤ endpointGain L ω from le_max_right _ _]
  linarith only [tri, mul_le_mul_of_nonneg_left (h.centered v) hw,
    mul_le_mul_of_nonneg_right envelope (norm_nonneg v)]

theorem accelerated_bound [Fintype ι] (h : Response D L)
    (history : History (system D) ι) (b x : V) {ω : ℝ} (hw : 0 ≤ ω) :
    ‖residual (system D) b (damped (system D) b (history.best b x) ω)‖ ≤
      endpointGain L ω * ‖residual (system D) b x‖ := by
  have hn := h.factor.1.trans (minimax h.nonneg ω).1
  rw [damped_residual]
  exact (h.relaxed_bound _ hw).trans (mul_le_mul_of_nonneg_left (history.no_increase b x) hn)

end Damping

end

/-- info: 'Mhd.LoadProjection.History.sweep_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms History.sweep_insert

/-- info: 'Mhd.LoadProjection.History.residual_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms History.residual_gap

/-- info: 'Mhd.LoadProjection.History.no_increase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms History.no_increase

/-- info: 'Mhd.LoadProjection.History.exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms History.exact_iff

/-- info: 'Mhd.LoadProjection.History.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms History.recover

/-- info: 'Mhd.LoadProjection.accelerated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accelerated

/-- info: 'Mhd.LoadProjection.minimax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minimax

/-- info: 'Mhd.LoadProjection.gain_lt_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gain_lt_one_iff

/-- info: 'Mhd.LoadProjection.accelerated_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accelerated_bound

end Mhd.LoadProjection
