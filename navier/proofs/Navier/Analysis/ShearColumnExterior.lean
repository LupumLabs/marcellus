import Navier.Analysis.ShearColumnExteriorGuard

/-!
# Exterior exchange for a physical first vertical sector

Subtract the retained squared norm from twice the whole sector norm.
The missing transport cancels against the work of the row defect.
The remaining reverse heat contribution is nonnegative.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

open Pair Set SignedReturn
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {S : Band} {a b T t alpha : ℝ} {f : ℝ → Sector} {x p : ℝ → S.Field}

def exterior (S : Band) (v : Sector) := 2 * ‖v‖^2 - ‖sample S v‖^2

private theorem exterior_launch (strip_eq : IsStrip S) :
    exterior S (reverseState T f T) = Real.exp (-T)^2 / 2 * (exterior S (f 0) / 2) := by
  have pair (v : Sector) : ⟪sample S v,S.base⟫_ℝ = 2 * ⟪v,background⟫_ℝ := by
    have h := sample_source strip_eq v 0
    rw [sourceTest, sourceSector, real_inner_smul_right, real_inner_smul_right,
      neg_zero, Real.exp_zero] at h
    linarith only [h]
  have norm := pair background
  rw [sample_background strip_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at norm
  simp only [exterior, reverseState, sub_self, map_smul, map_add, sample_background strip_eq,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real, pair, norm]
  ring

private theorem sample_reverse (strip_eq : IsStrip S) :
    S.rescaled T (sample S ∘ f) = sample S ∘ reverseState T f := by
  funext t
  change (Real.exp (-t) / 2) • (sample S (f (T-t)) + S.base) =
    sample S ((Real.exp (-t) / 2) • (f (T-t) + background))
  rw [map_smul, map_add, sample_background strip_eq]

def rowLeak (S : Band) (V : Velocity) (v w : Sector) :=
  sample S w - S.damping (sample S v) - S.transport V (sample S v)

/-- The full reverse row pays the retained heat work. Projection is
exact when tested against a path supported away from the two guard rows. -/
structure ReverseRows (S : Band) (V : ℝ → Velocity) (T : ℝ) (f : ℝ → Sector) : Prop where
  state : ContinuousOn (reverseState T f) (Icc 0 T)
  row : ∀ t ∈ Ioo 0 T, ∃ w : Sector, HasDerivAt (reverseState T f) w t ∧
    let v := reverseState T f t
    ⟪sample S v,S.damping (sample S v)⟫_ℝ ≤ 2 * ⟪v,w + sourceSector t⟫_ℝ ∧
    ∀ y : S.Field, (∀ j : S.waves, 6 < |j.val.1| → y j = 0) →
      ⟪rowLeak S (V (T-t)) v (w + sourceSector t), y⟫_ℝ = 0

namespace ReverseRows

variable {V : ℝ → Velocity}

private def defect (S : Band) (V : ℝ → Velocity) (T : ℝ) (f : ℝ → Sector) (t : ℝ) :=
  rowLeak S (V (T-t)) (reverseState T f t) (deriv (reverseState T f) t + sourceSector t)

private theorem restricted_row (flow : ReverseRows S V T f) (strip_eq : IsStrip S) :
    Dual (S.reverseOp V T) S.sourceTest T (sample S ∘ reverseState T f)
      (defect S V T f) where
  state := (sample S).continuous.comp_continuousOn flow.state
  row := by
    intro t ht
    obtain ⟨w,hw,_⟩ := flow.row t ht
    refine ⟨_, (sample S).hasFDerivAt.comp_hasDerivAt t hw, fun z => ?_⟩
    simp only [defect, rowLeak, hw.deriv, Function.comp_apply, map_add, sourceSector, map_smul,
      sample_background strip_eq, sourceTest, reverseOp, S.adjoint, inner_neg_left,
      inner_add_left, inner_sub_left]
    ring

private theorem exchange (flow : ReverseRows S V T f) (strip_eq : IsStrip S)
    (ht : t ∈ Ioo 0 T) : ∃ d, HasDerivAt (exterior S ∘ reverseState T f) d t ∧
      -2 * ⟪defect S V T f t, (sample S ∘ reverseState T f) t⟫_ℝ ≤ d := by
  obtain ⟨w,hw,work,_⟩ := flow.row t ht
  have h := (sample S).hasFDerivAt.comp_hasDerivAt t hw
  have der := ((HasDerivAt.inner ℝ hw hw).const_mul 2).sub (HasDerivAt.inner ℝ h h)
  simp only [real_inner_self_eq_norm_sq, Function.comp_apply] at der
  refine ⟨_, der, ?_⟩
  let v := reverseState T f t
  have skew := S.skew (V (T-t)) (sample S v) (sample S v)
  rw [real_inner_comm (sample S v)] at skew
  rw [inner_add_right] at work
  simp only [defect, rowLeak, hw.deriv, Function.comp_apply, map_add, sourceSector, map_smul,
    sample_background strip_eq, inner_add_left, inner_sub_left]
  rw [real_inner_comm v w, real_inner_comm (sample S v) (sample S w),
    real_inner_comm (sample S v) (S.damping _),
    real_inner_comm (sample S v) (S.transport _ _),
    real_inner_comm (sample S v) ((Real.exp (-t) / 2) • S.base)]
  rw [show (Real.exp (-t) / 2) • S.base = S.sourceTest t from rfl, sample_source strip_eq]
  dsimp only [v] at work skew ⊢
  linarith only [work, skew]

def projected (flow : ReverseRows S V T f) (strip_eq : IsStrip S)
    (hx : ∀ t ∈ Ioo 0 T, ∀ j : S.waves, 6 < |j.val.1| → x t j = 0)
    (hp : ∀ t ∈ Ioo 0 T, ∀ j : S.waves, 6 < |j.val.1| → p t j = 0) :
    Projected V T (sample S ∘ f) x p (exterior S (f 0) / 2) where
  q := defect S V T f
  e := exterior S ∘ reverseState T f
  row := by rw [sample_reverse strip_eq]; exact restricted_row flow strip_eq
  continuous := (continuousOn_const.mul (flow.state.norm.pow 2)).sub
    (((sample S).continuous.comp_continuousOn flow.state).norm.pow 2)
  nonneg := fun _ _ => sub_nonneg.mpr (sample_norm strip_eq _)
  launch := ⟨div_nonneg (sub_nonneg.mpr (sample_norm strip_eq _)) (by norm_num),
    (exterior_launch strip_eq).le⟩
  guard := by
    intro t ht
    obtain ⟨w,hw,_,guard⟩ := flow.row t ht
    rw [defect, hw.deriv]
    exact ⟨guard _ (hx _ ht), guard _ (hp _ ht)⟩
  exchange := by rw [sample_reverse strip_eq]; exact fun _ ht => exchange flow strip_eq ht

end ReverseRows

/-- Both the row error and the exchange estimate follow from the sector
equation. Neither requires an estimate of the velocity outside the strip. -/
def Evolution.projected (flow : Evolution a b T f) (strip_eq : IsStrip S)
    (hx : ∀ t ∈ Ioo 0 T, ∀ j : S.waves, 6 < |j.val.1| → x t j = 0)
    (hp : ∀ t ∈ Ioo 0 T, ∀ j : S.waves, 6 < |j.val.1| → p t j = 0) :
    Projected (velocity a b) T (sample S ∘ f) x p (exterior S (f 0) / 2) := by
  have rows : ReverseRows S (velocity a b) T f := by
    refine ⟨flow.reverse_cont, fun t ht => ?_⟩
    obtain ⟨w,hw,row⟩ := flow.reverse_row ht
    exact ⟨w,hw,sample_damping strip_eq _ _ a b (T-t) row,
      leak_guard strip_eq _ _ a b (T-t) row⟩
  exact rows.projected strip_eq hx hp

theorem Evolution.rectangle (flow : Evolution a b T f) (strip_eq : IsStrip S)
    (hx : ∀ t ∈ Ioo 0 T, ∀ j : S.waves, 6 < |j.val.1| → x t j = 0)
    (hp : ∀ t ∈ Ioo 0 T, ∀ j : S.waves, 6 < |j.val.1| → p t j = 0)
    {n : ℕ} {knot : ℕ → ℝ}
    (ll : Fits T x p n knot 1.65 (-0.68) alpha)
    (hl : Fits T x p n knot 1.95 (-0.68) alpha)
    (lh : Fits T x p n knot 1.65 (-0.38) alpha)
    (hh : Fits T x p n knot 1.95 (-0.38) alpha)
    (ha : a ∈ Icc (1.65:ℝ) 1.95) (hb : b ∈ Icc (-0.68:ℝ) (-0.38)) :
    (f T 1).re ≤ alpha + 0.192 * (a^2 + b^2 + ‖f 0‖^2) := by
  have bound := TwoRoll.rectangle ll hl lh hh ha hb (flow.projected strip_eq hx hp)
  rw [Function.comp_apply, sample_observation, Function.comp_apply, exterior] at bound
  linarith only [bound]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Evolution.projected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Evolution.projected

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Evolution.rectangle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Evolution.rectangle
