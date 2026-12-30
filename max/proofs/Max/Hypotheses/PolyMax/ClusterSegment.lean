import Max.Hypotheses.PolyMax.ClusterField
import Max.Hypotheses.PolyMax.Field

/-! # A whole ball of small field with many prescribed regular equilibria -/

namespace Max.Hypotheses.PolyMax.Cluster

open Electrostatics Set Filter Topology Metric

set_option autoImplicit false
noncomputable section

variable {κ : Type*} [Fintype κ] {p : κ → Space} {q : κ → ℝ}
  {x y : Space} {r τ : ℝ}

omit [Fintype κ] in
private theorem distances (hp : ∀ j, ‖p j‖ = 1) (hr : r ≤ 1 / 2)
    (hx : x ∈ closedBall (0 : Space) r) (j : κ) :
    1 / 2 ≤ dist x (p j) ∧ dist x (p j) ≤ 3 / 2 := by
  rw [mem_closedBall, dist_zero_right] at hx
  constructor
  · rw [dist_comm, dist_eq_norm]
    linarith [norm_sub_norm_le (p j) x, hp j]
  · rw [dist_eq_norm]
    linarith [norm_sub_le x (p j), hp j]

private theorem site_bound (u v : Space) {w : ℝ} (hw : 0 < w) (hu : 1 / 2 ≤ ‖u‖) :
    ‖(w / ‖u‖ ^ 3) • v - (3 * w / ‖u‖ ^ 5 * inner ℝ u v) • u‖ ≤
      2 * (w / ‖u‖ ^ 3) * ‖v‖ := by
  have hp : 0 < ‖u‖ := by linarith
  have he : 3 * w / ‖u‖ ^ 5 * inner ℝ u v =
      (w / ‖u‖ ^ 3) * (3 * inner ℝ u v / ‖u‖ ^ 2) := by field_simp
  rw [he, mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hc := sq_le_sq.mpr (show |inner ℝ u v| ≤ |‖u‖ * ‖v‖| by
    rw [abs_of_nonneg (by positivity : 0 ≤ ‖u‖ * ‖v‖)]
    exact abs_real_inner_le_norm _ _)
  have hl : ‖v - (3 * inner ℝ u v / ‖u‖ ^ 2) • u‖ ≤ 2 * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm u v]
    field_simp
    nlinarith
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

private theorem jac_bound (hp : ∀ j, ‖p j‖ = 1) (hq : ∀ j, 0 < q j)
    (mass : ∑ j, q j = 1) (hr : r ≤ 1 / 2) (hx : x ∈ closedBall (0 : Space) r) :
    ‖jacobian p q x‖ ≤ 16 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  rw [jacobian_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, 2 * (q j / (1 / 2) ^ 3) * ‖v‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hd := (distances hp hr hx j).1
      rw [dist_eq_norm] at hd ⊢
      refine (site_bound _ _ (hq j) hd).trans ?_
      gcongr
      exact (hq j).le
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div, mass]; ring

variable [Nonempty κ]

/-- The estimate uses neither charge separation nor relative strengths. -/
theorem ball_estimate (hp : ∀ j, ‖p j‖ = 1) (hq : ∀ j, 0 < q j)
    (mass : ∑ j, q j = 1) (hr : r ≤ 1 / 2)
    (hx : x ∈ closedBall (0 : Space) r) (hy : y ∈ closedBall (0 : Space) r) :
    (∀ j, 1 / 2 ≤ dist y (p j) ∧ dist y (p j) ≤ 3 / 2) ∧
    1 / 16 ≤ scale p q y ∧ ‖field p q y - field p q x‖ ≤ 16 * ‖y - x‖ := by
  refine ⟨distances hp hr hy, ?_, ?_⟩
  · have hw : 1 / 8 ≤ ∑ j, |weight p q y j| := by
      calc
        _ = ∑ j, q j / 2 ^ 3 := by rw [← Finset.sum_div, mass]; norm_num
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j _
          have a := distances hp hr hy j
          have hd : 0 < dist y (p j) := by linarith [a.1]
          refine le_trans ?_ (le_abs_self _)
          unfold weight
          exact div_le_div_of_nonneg_left (hq j).le (by positivity)
            (pow_le_pow_left₀ hd.le (by linarith [a.2]) _)
    rw [scale, show (1 : ℝ) / 16 = 1 / 2 * (1 / 8) by norm_num]
    have low : 1 / 2 ≤ Finset.univ.inf' Finset.univ_nonempty (fun j => dist y (p j)) :=
      (Finset.le_inf'_iff ..).mpr fun j _ => (distances hp hr hy j).1
    exact mul_le_mul low hw (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans low)
  · refine (convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℝ) (f' := jacobian p q) ?_ (fun _ h => jac_bound hp hq mass hr h) hx hy
    intro u hu
    apply HasFDerivAt.hasFDerivWithinAt
    apply HasStrictFDerivAt.hasFDerivAt
    apply hasStrictFDerivAt_field
    exact fun j => dist_pos.mp (lt_of_lt_of_le (by norm_num) (distances hp hr hu j).1)

/-- The full ball joins the component of the origin. -/
theorem ball_component (hp : ∀ j, ‖p j‖ = 1) (hq : ∀ j, 0 < q j)
    (mass : ∑ j, q j = 1) (hr : r ≤ 1 / 2) (ht : 512 * r < τ)
    (hx : x ∈ closedBall (0 : Space) r) (root : Equilibrium p q x) :
    closedBall (0 : Space) r ⊆ connectedComponentIn (smallField p q τ) 0 := by
  have h₀ : 0 ≤ r := dist_nonneg.trans hx
  have hτ : 0 < τ := by linarith
  refine (convex_closedBall _ _).isPreconnected.subset_connectedComponentIn
    (mem_closedBall_self h₀) ?_
  intro y hy
  obtain ⟨hd, hs, hf⟩ := ball_estimate hp hq mass hr hx hy
  rw [root.2, sub_zero] at hf
  rw [mem_closedBall, dist_zero_right] at hx hy
  refine ⟨fun j => dist_pos.mp (lt_of_lt_of_le (by norm_num) (hd j).1), ?_⟩
  linarith [norm_sub_le y x, mul_le_mul_of_nonneg_left hs hτ.le]

/-- Arbitrarily many prescribed regular roots occupy one small-field
component, with at most four sites per root plus two more. -/
theorem common_component {ι : Type*} [Fintype ι] [Nonempty ι] {z : ι → ℝ}
    (inj : Function.Injective z) (hr : r ≤ 1 / 2) (ht : 512 * r < τ)
    (hz : ∀ i, z i ∈ Ioo 0 r) :
    ∃ m ≤ 2 * Fintype.card ι + 1, ∃ _ : NeZero m,
    ∃ (p : Fin m × Bool → Space) (q : Fin m × Bool → ℝ),
      Function.Injective p ∧ (∀ j, ‖p j‖ = 1 ∧ p j 1 = 0 ∧ 0 < q j) ∧
      ∑ j, q j = 1 ∧ Function.Injective (fun i => z i • axis) ∧
      (∀ i, Nondegenerate p q (z i • axis) ∧ z i • axis ∈ closedBall (0 : Space) r) ∧
      closedBall (0 : Space) r ⊆ connectedComponentIn (smallField p q τ) 0 ∧
      ∀ y ∈ closedBall (0 : Space) r, ∀ j, 1 / 2 ≤ dist y (p j) ∧ dist y (p j) ≤ 3 / 2 := by
  have hz' : ∀ i, z i ∈ Ioo (0 : ℝ) 1 := fun i => ⟨(hz i).1, by linarith [(hz i).2]⟩
  obtain ⟨_, m, hm, p, q, hpi, hp, mass, roots⟩ :=
    (prescribe hz' inj (B := fun _ => 1) (fun _ => zero_lt_one)).exists
  have hm' : NeZero m := by
    constructor
    rintro rfl
    simp at mass
  have unit : ∀ j, ‖p j‖ = 1 := fun j => (hp j).1
  have mem (i : ι) : z i • axis ∈ closedBall (0 : Space) r := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (hz i).1.le]
    simpa [axis] using (hz i).2.le
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨m, hm, hm', p, q, hpi, hp, mass, ?_, fun j => ⟨(roots j).1, mem j⟩,
    ball_component unit (fun j => (hp j).2.2) mass hr ht (mem i) (roots i).1.1,
    fun _ hy => distances unit hr hy⟩
  exact (smul_left_injective ℝ (show axis ≠ 0 by simp [axis])).comp inj

end
end Max.Hypotheses.PolyMax.Cluster
