import Navier.Analysis.ShearColumnGalerkin
import Navier.Analysis.ShearColumnReturn
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# From a finite scalar evolution to a signed residual price

Use reverse time for the tested detector and forward time for the
physical scalar. At equal physical time their transport terms cancel.
The scalar launch can then be eliminated without an optimization oracle.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band

open SignedReturn Real Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {S : Band} {V : ℝ → Velocity} {T t : ℝ} {u X : ℝ → S.Field} {F : ℝ → ℝ}

/-- V is indexed by forward time. -/
structure Forward (S : Band) (V : ℝ → Velocity) (T : ℝ) (u : ℝ → S.Field) : Prop where
  state : ContinuousOn u (Icc 0 T)
  row : ∀ t ∈ Ioo 0 T, HasDerivAt u
    (-u t - S.damping (u t) - S.transport (V t) (u t) - S.transport (V t) S.base) t

def reverseOp (S : Band) (V : ℝ → Velocity) (T t : ℝ) := S.generator (V (T-t))

def sourceTest (S : Band) (t : ℝ) := (exp (-t) / 2) • S.base

abbrev Exact (S : Band) (V : ℝ → Velocity) (T : ℝ) (X : ℝ → S.Field) (F : ℝ → ℝ) :=
  Path (S.reverseOp V T) S.sourceTest T X 0 F

private def total (T : ℝ) (u : ℝ → S.Field) (t : ℝ) := u (T-t) + S.base

private theorem backward (flow : S.Forward V T u) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (total T u)
      (total T u t - S.base + S.damping (total T u t) +
        S.transport (V (T-t)) (total T u t)) t := by
  have h : T-t ∈ Ioo (0:ℝ) T := by constructor <;> linarith [ht.1, ht.2]
  refine (((flow.row _ h).scomp t ((hasDerivAt_id' t).const_sub T)).add_const S.base).congr_deriv ?_
  simp only [total, map_add, S.base_gap, neg_smul, one_smul]
  abel

def rescaled (S : Band) (T : ℝ) (u : ℝ → S.Field) (t : ℝ) :=
  (exp (-t) / 2) • total T u t

theorem rescaled_end : S.rescaled T u T = S.sourceTest T + (exp (-T) / 2) • u 0 := by
  rw [rescaled, total, sub_self, smul_add, add_comm, sourceTest]

theorem rescaled_start :
    ⟪S.rescaled T u 0, S.detector⟫_ℝ = ⟪S.detector, u T⟫_ℝ / 2 := by
  rw [real_inner_comm S.detector, rescaled, real_inner_smul_right, total, inner_add_right,
    S.orthogonal, sub_zero, neg_zero, exp_zero]
  ring

private theorem total_cont (flow : S.Forward V T u) :
    ContinuousOn (total T u) (Icc 0 T) := by
  refine (flow.state.comp (f := fun t => T-t) (by fun_prop) ?_).add continuousOn_const
  intro t h
  exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

theorem Forward.dual (flow : S.Forward V T u) :
    Dual (S.reverseOp V T) S.sourceTest T (S.rescaled T u) 0 where
  state := (show ContinuousOn (fun t => exp (-t) / 2) (Icc 0 T) by fun_prop).smul (total_cont flow)
  row := by
    intro t ht
    have heat := ((hasDerivAt_id' t).neg.exp).div_const 2
    refine ⟨_, heat.smul (backward flow ht), fun z => ?_⟩
    simp only [Pi.zero_apply, inner_zero_left, inner_add_left, real_inner_smul_left,
      inner_sub_left, rescaled, sourceTest, reverseOp, S.adjoint, map_smul, inner_neg_left, Pi.neg_apply]
    ring

private def balance (T : ℝ) (u X : ℝ → S.Field) (F : ℝ → ℝ) (t : ℝ) :=
  exp (-t) / 2 * ⟪total T u t, X t⟫_ℝ + F t

private theorem conserved (flow : S.Forward V T u) (path : S.Exact V T X F)
    (ht : t ∈ Ioo 0 T) : HasDerivAt (balance T u X F) 0 t := by
  have dx := path.row t ht
  simp only [Pi.zero_apply, add_zero, reverseOp] at dx
  have product := HasDerivAt.inner ℝ (backward flow ht) dx
  have heat := ((hasDerivAt_id' t).neg.exp).div_const 2
  refine ((heat.mul product).add (path.read _ ht)).congr_deriv ?_
  rw [S.adjoint]
  simp only [sourceTest, real_inner_smul_left, inner_add_left, inner_sub_left,
    inner_neg_left, Pi.neg_apply]
  ring

/-- A single detector solve covers every forward scalar launch on this flow.
The offset F(0) cancels, so a primitive can be restarted at any value. -/
theorem reading (ht : 0 ≤ T) (flow : S.Forward V T u) (path : S.Exact V T X F)
    (seed : X 0 = S.detector) :
    ⟪S.detector,u T⟫_ℝ / 2 =
      F T - F 0 + ⟪S.sourceTest T, X T⟫_ℝ + exp (-T) / 2 * ⟪u 0, X T⟫_ℝ := by
  have ct := total_cont flow
  have const : balance T u X F T = balance T u X F 0 := by
    rcases ht.eq_or_lt with h|h
    · rw [h]
    have cont : ContinuousOn (balance T u X F) (Icc 0 T) :=
      ((show ContinuousOn (fun s => exp (-s) / 2) (Icc 0 T) by fun_prop).mul
        (ct.inner path.state)).add path.source
    obtain ⟨_,_,eq⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) h cont
      (fun _ hs => conserved flow path hs)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp eq.symm).resolve_right (sub_ne_zero.mpr h.ne'))
  simp only [balance, total, sub_self, sub_zero, neg_zero, exp_zero, seed, inner_add_left,
    real_inner_comm S.detector (u T), real_inner_comm S.detector S.base, S.orthogonal] at const
  rw [sourceTest, real_inner_smul_left]
  linarith only [const]

/-- Physical energy is half the full Fourier sum. -/
def massPrice (beta T : ℝ) := exp (-T)^2 / (8 * beta)

theorem launch_bound {beta : ℝ} (hb : 0 < beta) (ht : 0 ≤ T)
    (flow : S.Forward V T u) (path : S.Exact V T X F) (seed : X 0 = S.detector) :
    ⟪S.detector,u T⟫_ℝ / 2 - beta * (‖u 0‖^2 / 2) ≤
      value T (massPrice beta T) (S.sourceTest T) X F := by
  rw [reading ht flow path seed]
  have sq := sq_nonneg ‖(2*beta) • u 0 - exp (-T) • X T‖
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at sq
  unfold value massPrice
  field_simp
  linarith only [sq]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.reading' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.reading

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.launch_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.launch_bound
