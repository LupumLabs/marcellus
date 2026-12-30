import Max.Hypotheses.PolyMax.Challenge.Gluing.Capture
import Max.Hypotheses.PolyMax.Exterior

/-! # Excluding roots between the two scales

At a magnified zero multiply the field identity by the squared magnified
radius. The outer contribution then vanishes at the anchor, whereas the
inner contribution stays bounded below at large radii by the nonzero net
strength of the cluster.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Gluing

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin (n+1) → Space} {q : Fin (n+1) → ℝ}
  {b : Fin m → Space} {r : Fin m → ℝ} {t : ℝ} {x y : Space}

open Set Metric

theorem scale_balance (ht : 0 < t) (hz : micro p q b r t y = 0) :
    ‖y‖^2 * ‖field b r y‖ =
      ‖zoom p t y - p 0‖^2 * ‖field (rest p) (rest q) (zoom p t y)‖ := by
  rw [micro] at hz
  rw [eq_neg_of_add_eq_zero_left hz, norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg t),
    zoom, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
  ring

theorem gap_bound [NeZero m] (q : Fin (n+1) → ℝ) (b : Fin m → Space)
    (hp : Function.Injective p) (net : ∑ j, r j ≠ 0) :
    ∃ R : ℝ, ∀ᶠ x in 𝓝 (p 0), ∀ t : ℝ, 0 < t → ∀ y : Space,
      zoom p t y = x → micro p q b r t y = 0 → ‖y‖ ≤ R := by
  let ε := |∑ j, r j| / 2
  have pos : 0 < ε := half_pos (abs_pos.mpr net)
  obtain ⟨R,_,far⟩ := exterior_test b r 0 (V := Ioi ε) (lt_mem_nhds
    (by simpa only [zero_mul, sub_zero] using half_lt_self (abs_pos.mpr net)))
  have low (y : Space) (hy : R < ‖y‖) : ε < ‖y‖^2 * ‖field b r y‖ := by
    simpa only [zero_mul, sub_zero, mem_Ioi] using (far.self_of_nhds y hy).2
  have cont : ContinuousAt
      (fun x => ‖x - p 0‖^2 * ‖field (rest p) (rest q) x‖) (p 0) :=
    ((continuousAt_id.sub continuousAt_const).norm.pow _).mul
      (static_smooth _ (anchor_away hp)).continuousAt.norm
  refine ⟨R,?_⟩
  filter_upwards [cont.eventually (gt_mem_nhds (by simpa using pos))] with x hx
  rintro t ht y rfl hz
  exact le_of_not_gt fun hy => ((low y hy).trans_eq (scale_balance ht hz)).not_ge hx.le

variable {J : Type*} {c : J → Space} {h : J → ℝ → Space}

/-- Every equilibrium sufficiently near the anchor is on a magnified branch. -/
theorem anchor_capture [NeZero m] (hp : Function.Injective p) (hb : Function.Injective b)
    (hr : ∀ i, r i ≠ 0) (net : ∑ j, r j ≠ 0) (roots : ∀ y, Equilibrium b r y → ∃ j, c j = y)
    (br : ∀ j, Branch (micro p q b r) (c j) (h j)) :
    ∀ᶠ z : ℝ × Space in 𝓝 (0,p 0), 0 < z.1 →
      Equilibrium (place p b z.1) (charge q r) z.2 → ∃ j, zoom p z.1 (h j z.1) = z.2 := by
  obtain ⟨R,bound⟩ := gap_bound q b hp net
  have cover := micro_capture hp hb hr roots br (isCompact_closedBall (0 : Space) R)
  filter_upwards [continuousAt_fst.eventually cover, continuousAt_snd.eventually bound]
    with z all near
  intro ht root
  let y := z.1⁻¹ • (z.2 - p 0)
  have hy : zoom p z.1 y = z.2 := by
    unfold zoom y
    rw [smul_inv_smul₀ ht.ne', add_sub_cancel]
  have hz : micro p q b r z.1 y = 0 := by
    simp only [micro_eq p q b r ht, hy, root.2, smul_zero]
  have inside : y ∈ closedBall (0 : Space) R := by
    rw [mem_closedBall,dist_zero_right]
    exact near _ ht _ hy hz
  have away (j : Fin m) : y ≠ b j := by
    intro eq
    exact root.1 (.inr j) (hy.symm.trans (congrArg (zoom p z.1) eq))
  obtain ⟨j,hj⟩ := all y inside away hz
  exact ⟨j,(congrArg (zoom p z.1) hj).trans hy⟩

end
end Max.Hypotheses.PolyMax.Challenge.Gluing
