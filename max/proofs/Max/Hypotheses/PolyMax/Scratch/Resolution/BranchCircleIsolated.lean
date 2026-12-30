import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCurve

/-! # Every isolated equilibrium of concyclic sources lies in their plane

The sign of the charges is irrelevant. At a point with vanishing signed
inverse-cube sum the exact distance-ratio curve prevents isolation, unless
the point lies on the source circle itself.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleIsolated

open Electrostatics BranchCircleField BranchCircleSites BranchCircleCurve Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x c e : Space} {R : ℝ}

theorem blocked (h : BranchCircleSites.Ring p c e R) (iso : x ∈ isolatedLocus p q)
    (zero : value p q x = 0) :
    ∀ᶠ a in 𝓝 (1:ℝ), 0 ≤ disc c e R x a → a = 1 := by
  have lim : Tendsto (curve c e R x) (𝓝 1) (𝓝 x) := by
    simpa only [base] using
      (BranchCircleCurve.continuous c e R x).continuousAt (x := 1) |>.tendsto
  filter_upwards [lim.eventually iso.2,eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)]
    with a ha pos ok
  by_contra ne
  exact separate h iso.1.1 pos ok ne (ha (root h iso.1 zero pos ok))

theorem plane (h : BranchCircleSites.Ring p c e R) (iso : x ∈ isolatedLocus p q) :
    ⟪e,x-c⟫ = 0 := by
  by_contra high
  have zero := balanced h iso.1 high
  have cont : Continuous (disc c e R x) := by unfold disc; fun_prop
  have pos : 0 < disc c e R x 1 := by simpa [disc] using sq_pos_of_ne_zero high
  have ev := (cont.continuousAt (x := 1)).eventually (lt_mem_nhds pos)
  obtain ⟨a,⟨eq,ha⟩,lt⟩ := (((blocked h iso zero).and ev).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (1:ℝ) ≤ 𝓝 1) |>.and self_mem_nhdsWithin).exists
  exact (ne_of_gt lt) (eq ha.le)

theorem on_circle (h : BranchCircleSites.Ring p c e R) (iso : x ∈ isolatedLocus p q)
    (zero : value p q x = 0) : ‖x-c‖^2 = R^2 := by
  have ev := blocked h iso zero
  have cont : Continuous (fun a : ℝ => a*‖x-c‖^2) := by fun_prop
  rcases lt_trichotomy (‖x-c‖^2) (R^2) with lo | eq | hi
  · have near := (cont.continuousAt (x := 1)).eventually
      (gt_mem_nhds (show 1*‖x-c‖^2 < R^2 by simpa using lo))
    obtain ⟨a,⟨eq,ha⟩,lt⟩ := (((ev.and near).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (1:ℝ) ≤ 𝓝 1)).and self_mem_nhdsWithin).exists
    exact False.elim ((ne_of_gt lt) (eq (add_nonneg (sq_nonneg _)
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_lt lt)) (sub_nonpos.mpr ha.le)))))
  · exact eq
  have near := (cont.continuousAt (x := 1)).eventually
    (lt_mem_nhds (show R^2 < 1*‖x-c‖^2 by simpa using hi))
  obtain ⟨a,⟨eq,ha⟩,lt⟩ := (((ev.and near).filter_mono
    (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)).and self_mem_nhdsWithin).exists
  exact False.elim ((ne_of_lt lt) (eq (add_nonneg (sq_nonneg _)
    (mul_nonneg (sub_nonneg.mpr (le_of_lt lt)) (sub_nonneg.mpr ha.le)))))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleIsolated
