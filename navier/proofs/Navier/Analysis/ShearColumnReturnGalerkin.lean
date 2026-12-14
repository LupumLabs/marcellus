import Navier.Analysis.ShearColumnReturnSplit
import Navier.Analysis.ShearColumnGalerkinPrice

/-!
# Fourier masks for a signed exterior certificate

Keep an arbitrary finite set of modes for the modified backward solve.
For skew transport the only payment outside this mask is the squared
transport of the test to omitted modes, divided by eight times the
passive price and the omitted spectral gap. The Fourier operator and
the reverse clock are those of the forward Galerkin column.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band

open SignedReturn Pair Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable (S : Band) (W : Finset Index)

/-- Exterior and retained coordinates share the same ambient normalization. -/
def mask : Split S.Field where
  P := {
    toFun := fun x => WithLp.toLp 2 fun j => if j.val ∈ W then x j else 0
    map_add' := by intro x y; ext j; by_cases h : j.val ∈ W <;> simp [h]
    map_smul' := by intro r x; ext j; by_cases h : j.val ∈ W <;> simp [h] }
  Q := {
    toFun := fun x => WithLp.toLp 2 fun j => if j.val ∈ W then 0 else x j
    map_add' := by intro x y; ext j; by_cases h : j.val ∈ W <;> simp [h]
    map_smul' := by intro r x; ext j; by_cases h : j.val ∈ W <;> simp [h] }
  total := by intro x; ext j; by_cases h : j.val ∈ W <;> simp [h]
  orth := by
    intro x y
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j.val ∈ W <;> simp [h]

theorem mask_in (x : S.Field) (j : S.waves) :
    (S.mask W).P x j = if j.val ∈ W then x j else 0 := rfl

theorem mask_out (x : S.Field) (j : S.waves) :
    (S.mask W).Q x j = if j.val ∈ W then 0 else x j := rfl

private theorem disjoint_damping (x y : S.Field) :
    ⟪(S.mask W).P x, S.damping ((S.mask W).Q y)⟫_ℝ = 0 := by
  rw [S.damp]
  apply Finset.sum_eq_zero
  intro j _
  rw [mask_in, mask_out]
  split <;> simp

/-- All cross-coupling terms cancel for every common velocity history. -/
theorem mask_skew (V : ℝ → Velocity) (T : ℝ) :
    (S.mask W).Skew (S.reverseOp V T) T := by
  intro t _ x y
  simp only [reverseOp, generator, LinearMap.sub_apply, inner_sub_right,
    disjoint_damping, sub_zero]
  rw [S.skew, real_inner_comm ((S.mask W).Q y) (S.transport _ _)]
  have hd : ⟪(S.mask W).Q y, S.damping ((S.mask W).P x)⟫_ℝ = 0 := by
    rw [S.damp]
    apply Finset.sum_eq_zero
    intro j _
    rw [mask_in, mask_out]
    split <;> simp
  rw [hd, sub_zero, neg_add_cancel]

variable {S W} {V : ℝ → Velocity} {T k c beta : ℝ} {u X x p r : ℝ → S.Field} {F f : ℝ → ℝ}

/-- A pointwise check on omitted wave numbers supplies the entire
quadratic damping hypothesis, regardless of velocity amplitude. -/
theorem mask_damping (V : ℝ → Velocity) (T : ℝ)
    (gapBound : ∀ j ∈ S.waves, j ∉ W → k ≤ (gap j : ℝ)) :
    (S.mask W).Damping (S.reverseOp V T) T k where
  skew := S.mask_skew W V T
  resolved _ _ _ := S.dissipative _ _
  exterior t _ z := by
    rw [reverseOp, S.dissipation, neg_mul, neg_le_neg_iff,
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [real_inner_self_eq_norm_sq]
    by_cases h : j.val ∈ W
    · simp [mask_out, h]
    exact mul_le_mul_of_nonneg_right (gapBound j j.property h) (sq_nonneg _)

/-- The computable correction. The spill term uses transport alone,
since diagonal damping preserves the mask. -/
def correction (S : Band) (W : Finset Index) (V : ℝ → Velocity) (T c k : ℝ)
    (p r : ℝ → S.Field) (t : ℝ) :=
  ⟪p t, r t⟫_ℝ - ‖(S.mask W).Q (S.transport (V (T-t)) (p t))‖^2 / (8*c*k)

theorem mask_outside {y : S.Field} (hy : (S.mask W).P y = y) (v : Velocity) :
    (S.mask W).Q (S.generator v y) = (S.mask W).Q (S.transport v y) := by
  rw [generator, LinearMap.sub_apply, map_sub, sub_eq_self]
  ext j
  have h := congrArg (fun z : S.Field => z j) hy
  simp only [mask_in] at h
  rw [mask_out]
  split
  · rfl
  rename_i hj
  rw [if_neg hj] at h
  simp [damping, ← h]

/-- Project the strong reversed adjoint equation onto W. The modified
source includes the primal defect, so only this larger window needs to
contain that defect. -/
structure Modified (S : Band) (W : Finset Index) (V : ℝ → Velocity) (T c : ℝ)
    (p r : ℝ → S.Field) : Prop where
  state : ContinuousOn p (Icc 0 T)
  resolved : ∀ t ∈ Icc 0 T, (S.mask W).P (p t) = p t
  source : ∀ t ∈ Ioo 0 T, (S.mask W).P (S.sourceTest t - (2*c) • r t) =
    S.sourceTest t - (2*c) • r t
  row : ∀ t ∈ Ioo 0 T, HasDerivAt p ((S.mask W).P
    (S.transport (V (T-t)) (p t) + S.damping (p t) - (S.sourceTest t - (2*c) • r t))) t

private theorem retained (y : S.Field) : (S.mask W).P ((S.mask W).P y) = (S.mask W).P y := by
  ext j
  by_cases h : j.val ∈ W <;> simp [mask_in, h]

theorem Modified.backward (h : S.Modified W V T c p r) :
    (S.mask W).Backward (S.reverseOp V T) (fun t => S.sourceTest t - (2*c) • r t) T p where
  state := h.state
  resolved := h.resolved
  source := h.source
  row t ht := by
    refine ⟨_, h.row t ht, retained _, fun z => ?_⟩
    have test (y : S.Field) : ⟪(S.mask W).P y, (S.mask W).P z⟫_ℝ =
        ⟪y, (S.mask W).P z⟫_ℝ := by
      rw [real_inner_comm ((S.mask W).P z), (S.mask W).resolved_inner (retained z),
        real_inner_comm y]
    rw [test, reverseOp, S.adjoint]
    simp only [inner_sub_left, inner_add_left, inner_neg_left]
    ring

/-- This upper test keeps the sign on the actual velocity history
for every forward scalar launch. Only the existence of an exact
detector trajectory is used. The test itself uses the two trials. -/
theorem corrected (hb : 0 < beta) (ht : 0 ≤ T) (hk : 0 < k)
    (flow : S.Forward V T u) (path : S.Exact V T X F) (seed : X 0 = S.detector)
    (gapBound : ∀ j ∈ S.waves, j ∉ W → k ≤ (gap j : ℝ))
    (trial : Path (S.reverseOp V T) S.sourceTest T x r f)
    (dual : S.Modified W V T (massPrice beta T) p r)
    (start : x 0 = S.detector) (terminal : p T = S.sourceTest T + (2 * massPrice beta T) • x T)
    (hi : IntegrableOn (S.correction W V T (massPrice beta T) k p r) (Icc 0 T)) :
    ⟪S.detector,u T⟫_ℝ / 2 - beta * (‖u 0‖^2 / 2) ≤
      value T (massPrice beta T) (S.sourceTest T) x f -
        ∫ t in (0 : ℝ)..T, S.correction W V T (massPrice beta T) k p r t := by
  have hc : 0 < massPrice beta T := by unfold massPrice; positivity
  have eq : EqOn (S.correction W V T (massPrice beta T) k p r)
      ((S.mask W).spillCredit (massPrice beta T) k (S.reverseOp V T) p r) (Icc 0 T) := by
    intro t h
    rw [correction, Split.spillCredit, reverseOp, mask_outside (dual.resolved t h)]
  rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le ht] : EqOn _ _ (uIcc 0 T))]
  have gain := Split.spill_le ht path trial dual.backward (start.trans seed.symm) terminal
    (mask_damping V T gapBound) hc hk (hi.congr_fun eq measurableSet_Icc)
  linarith only [gain, launch_bound hb ht flow path seed]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.mask_damping' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.mask_damping

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.corrected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.corrected
