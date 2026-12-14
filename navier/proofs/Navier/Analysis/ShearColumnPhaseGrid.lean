import Navier.Analysis.ShearColumnGalerkinGrid

/-!
# Projected grid with a quarter-time weight

Apply the full-time estimate to four times the trial detector, then
divide by four. Both the interior square and the exterior mass acquire
weight t/4. The old terminal price still covers the smaller weight.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

open SignedReturn Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {S : Band} {V : ℝ → Velocity} {T t d : ℝ} {u x p : ℝ → S.Field}

def density (V : ℝ → Velocity) (T : ℝ) (x p : ℝ → S.Field) (t : ℝ) :=
  ⟪S.sourceTest t, x t⟫_ℝ - ⟪p t, primalDefect V T x t⟫_ℝ +
    ‖primalDefect V T x t - (t/2) • dualDefect V T p t‖^2

private def test (flow : Projected V T u x p d) (t : ℝ) :=
  potential (S.rescaled T u) (fun s => (4:ℝ) • x s) p t + t * flow.e t

private theorem slope (flow : Projected V T u x p d) (ht : t ∈ Ioo 0 T)
    (dx : DifferentiableAt ℝ x t) (dp : DifferentiableAt ℝ p t) :
    DifferentiableAt ℝ (test flow) t ∧ -4 * density V T x p t ≤ deriv (test flow) t := by
  let r := primalDefect V T x
  let s := dualDefect V T p
  obtain ⟨a,ha,low⟩ := potential_rate (x := fun t => (4:ℝ) • x t) (p := p)
    (r := fun t => (4:ℝ) • r t) (s := s) flow.row ht
    ((dx.hasDerivAt.const_smul (4:ℝ)).congr_deriv (by
      rw [map_smul, ← smul_add]; unfold r primalDefect; rw [add_sub_cancel]))
    ⟨_, dp.hasDerivAt, fun z => by
      rw [show s = dualDefect V T p from rfl, dualDefect, reverseOp, S.adjoint]
      simp only [inner_add_left, inner_sub_left, inner_neg_left]
      ring⟩ (S.dissipative _)
  obtain ⟨v,hv,exchange⟩ := flow.exchange t ht
  obtain ⟨hx,hp⟩ := flow.guard t ht
  have scale : (4:ℝ) • r t - (2*t) • s t = (4:ℝ) • (r t - (t/2) • s t) := by
    rw [smul_sub, smul_smul, show (4:ℝ) * (t/2) = 2*t by ring]
  rw [lower, scale, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 4),
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hx,
    inner_sub_right (flow.q t), hp] at low
  have dA := ha.add ((hasDerivAt_id' t).mul hv)
  refine ⟨dA.differentiableAt, ?_⟩
  erw [dA.deriv]
  unfold density
  unfold r s at low
  linarith only [low, flow.nonneg t (Ioo_subset_Icc_self ht),
    mul_le_mul_of_nonneg_left exchange ht.1.le]

theorem grid_bound (flow : Projected V T u x p d) {n : ℕ} {knot cap : ℕ → ℝ}
    (first : knot 0 = 0) (last : knot n = T) (order : ∀ i < n, knot i < knot (i+1))
    (seed : x 0 = S.detector) (primal : ContinuousOn x (Icc 0 T))
    (dual : ContinuousOn p (Icc 0 T))
    (check : ∀ i < n, ∀ t ∈ Ioo (knot i) (knot (i+1)),
      DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ p t ∧ density V T x p t ≤ cap i) :
    ⟪S.detector,u T⟫_ℝ / 2 - 0.192 * (‖u 0‖^2 / 2 + d) ≤
      endpoint T x p + ∑ i ∈ Finset.range n, (knot (i+1) - knot i) * cap i := by
  have mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) : knot i ≤ knot j := by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (order j (by omega)).le
  have ht := mono (Nat.zero_le n) le_rfl
  rw [first, last] at ht
  have cont : ContinuousOn (test flow) (Icc 0 T) :=
    (potential_cont flow.row.state (continuousOn_const.smul primal) dual).add
      (continuousOn_id.mul flow.continuous)
  have cell (i : ℕ) (hi : i < n) :
      test flow (knot i) - test flow (knot (i+1)) ≤ 4 * ((knot (i+1) - knot i) * cap i) := by
    have left : 0 ≤ knot i := first.symm.trans_le (mono (Nat.zero_le i) hi.le)
    have right : knot (i+1) ≤ T := (mono hi le_rfl).trans_eq last
    have bound (t : ℝ) (h : t ∈ Ioo (knot i) (knot (i+1))) :
        DifferentiableAt ℝ (test flow) t ∧ -4 * cap i ≤ deriv (test flow) t := by
      obtain ⟨dx,dp,c⟩ := check i hi t h
      obtain ⟨diff,low⟩ := slope flow ⟨left.trans_lt h.1, h.2.trans_le right⟩ dx dp
      exact ⟨diff, by linarith only [low,c]⟩
    obtain ⟨t,h,e⟩ := exists_deriv_eq_slope (test flow) (order i hi)
      (cont.mono (Icc_subset_Icc left right)) (fun s hs => (bound s hs).1.differentiableWithinAt)
    have h := (le_div_iff₀ (sub_pos.mpr (order i hi))).mp ((bound t h).2.trans_eq e)
    linarith only [h]
  have h := Finset.sum_le_sum (s := Finset.range n) (fun i hi => cell i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub' (fun i => test flow (knot i)), first, last, ← Finset.mul_sum] at h
  simp only [test, potential, real_inner_smul_right, seed, rescaled_start, rescaled_end,
    zero_mul, add_zero] at h
  unfold endpoint
  dsimp
  have endpos := mul_nonneg ht (flow.nonneg T (right_mem_Icc.mpr ht))
  have square := mul_nonneg ht (sq_nonneg ‖S.sourceTest T + (Real.exp (-T) / 2) • u 0 - p T‖)
  linarith only [h, endpos, square, terminal ht (S.sourceTest T) (u 0) (x T) (p T),
    exterior_price ht flow.launch.1 flow.launch.2]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.grid_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.grid_bound
