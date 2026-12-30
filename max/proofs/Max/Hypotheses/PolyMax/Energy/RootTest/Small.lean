import Max.Hypotheses.PolyMax.Energy.RootTest.Action
import Max.Hypotheses.PolyMax.Energy.RootTest.Cover
import Max.Hypotheses.PolyMax.Energy.Flux.Scale

/-! # Negligible tests around compact sets of field zeros

A ball of radius r centered at a zero admits a nonnegative test equal
to one there whose square-root Laplacian integral is O(r^(3/2)).
The constants are uniform over any compact set of equilibria.
-/

namespace Max.Hypotheses.PolyMax.Energy.RootTest

open Electrostatics Filter Topology MeasureTheory Laplacian Ratio Flux Metric Set
open scoped NNReal ENNReal

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s : Set Space}

private theorem uniform_bound (comp : IsCompact s) (zero : ∀ z ∈ s, Equilibrium p q z) :
    ∃ t : ℝ, 0 < t ∧ ∀ z ∈ s, ∀ y, dist y z ≤ 2*t →
      (∀ i, y ≠ p i) ∧ ‖field p q y‖ ≤ dist y z / t := by
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ s, 0 < t → field p q z = 0 →
      ∀ y, dist y z ≤ 2*t → (∀ i, y ≠ p i) ∧ ‖field p q y‖ ≤ dist y z / t := by
    apply comp.eventually_forall_of_forall_eventually
    intro z hz
    have an : ContDiffAt ℝ 1 (field p q) z := (analyticAt_field (zero z hz).1 q).contDiffAt
    obtain ⟨K, U, hU, lip⟩ := an.exists_lipschitzOnWith
    have off : ∀ᶠ y in 𝓝 z, ∀ i, y ≠ p i :=
      eventually_all.mpr fun i => eventually_ne_nhds ((zero z hz).1 i)
    obtain ⟨d, hd, sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU off)
    have c : Continuous (fun w : ℝ × Space => 2*w.1 + dist w.2 z) := by fun_prop
    have b : Continuous (fun w : ℝ × Space => (K:ℝ)*w.1) := by fun_prop
    filter_upwards [(c.tendsto (0,z)).eventually (gt_mem_nhds
      (show 2*(0:ℝ) + dist z z < d by simpa using hd)), (b.tendsto (0,z)).eventually
      (gt_mem_nhds (show (K:ℝ)*0 < 1 by simp))] with w hw hk pos eq y hy
    have yz := sub (mem_ball.mpr ((dist_triangle y w.2 z).trans_lt
      (lt_of_le_of_lt (add_le_add_left hy _) hw)))
    have wz := sub (mem_ball.mpr (show dist w.2 z < d by linarith))
    have l := lip.dist_le_mul y yz.1 w.2 wz.1
    rw [eq, dist_zero_right] at l
    refine ⟨yz.2, l.trans ((le_div_iff₀ pos).mpr ?_)⟩
    rw [mul_right_comm]
    exact mul_le_of_le_one_left dist_nonneg hk.le
  obtain ⟨t, ht, pos⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  exact ⟨t, pos, fun z hz => ht z hz pos (zero z hz).2⟩

private def model : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩

private theorem scaled_dist (z x : Space) {r : ℝ} (hr : 0 < r) :
    dist (r⁻¹ • (x-z)) 0 = dist x z / r := by
  rw [dist_zero_right, norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (by positivity),
    inv_mul_eq_div]

private theorem model_one (z : Space) {r : ℝ} (hr : 0 < r) (x : Space) (hx : x ∈ ball z r) :
    bump model z r x = 1 := by
  apply model.one_of_mem_closedBall
  rw [mem_closedBall, scaled_dist z x hr]
  exact (div_lt_one hr).mpr hx |>.le

private theorem model_test {z : Space} {r : ℝ} (hr : 0 < r)
    (off : ∀ y, dist y z ≤ 2*r → ∀ i, y ≠ p i) : Test p (bump model z r) := by
  refine ⟨bump_smooth model.contDiff z r, bump_compact model.hasCompactSupport z hr.ne', ?_⟩
  intro y hy
  apply off
  by_contra! bad
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hy
  filter_upwards [(continuous_id.dist (continuous_const (y := z))).continuousAt.eventually
    (lt_mem_nhds bad)] with x hx
  apply model.zero_of_le_dist
  rw [scaled_dist z x hr]
  exact (le_div_iff₀ hr).mpr hx.le

private theorem model_cost (p : Fin n → Space) (q : Fin n → ℝ) {t r : ℝ} (ht : 0 < t)
    (hr : 0 < r) (z : Space) (lip : ∀ x, dist x z ≤ 2*r → ‖field p q x‖ ≤ dist x z / t) :
    action p q (bump model z r) ≤
      (Real.sqrt (2/t) * ∫ y, ‖(Δ (model : Space → ℝ)) y‖) * r ^ (3/2 : ℝ) := by
  have h : ContDiff ℝ 2 model := model.contDiff
  have int : Integrable (fun y => ‖(Δ (model : Space → ℝ)) y‖) := by
    simpa only [one_mul] using (integrable_mul_laplacian h model.hasCompactSupport
      (f := fun _ => 1) (fun _ _ => continuousAt_const)).norm
  rw [action, test_bump h _ _ hr]
  rw [← mul_right_comm, ← integral_const_mul]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (int.const_mul _)
  filter_upwards with y
  rw [root, norm_mul, Real.norm_of_nonneg (mul_nonneg hr.le (Real.sqrt_nonneg _))]
  by_cases hy : y ∈ tsupport (model : Space → ℝ)
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [model.tsupport_eq, mem_closedBall, dist_zero_right] at hy
    have close : dist (z + r • y) z ≤ 2*r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
      exact mul_le_mul_of_nonneg_right hy hr.le
    have small := (lip _ close).trans (div_le_div_of_nonneg_right close ht.le)
    calc
      _ ≤ r * Real.sqrt (2 * r / t) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt small) hr.le
      _ = _ := by
        rw [mul_div_right_comm, Real.sqrt_mul (by positivity), show (3/2 : ℝ) = 1/2+1 by norm_num,
          Real.rpow_add_one hr.ne', ← Real.sqrt_eq_rpow]
        ring
  have out : y ∉ tsupport (Δ (model : Space → ℝ)) := fun h => hy (laplacian_support _ h)
  rw [image_eq_zero_of_notMem_tsupport out]
  simp

private theorem test_sum (q : Fin n → ℝ) (I : Finset ℕ) {f : ℕ → Space → ℝ}
    (h : ∀ i, Test p (f i)) :
    Test p (∑ i ∈ I, f i) ∧
      action p q (∑ i ∈ I, f i) = ∑ i ∈ I, action p q (f i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨⟨contDiff_const, HasCompactSupport.zero, by simp⟩, ?_⟩
    change action p q (fun _ => 0) = 0
    simp [action, InnerProductSpace.laplacian_const]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, action_add (h i) ih.1, ih.2]
    exact ⟨(h i).add ih.1, rfl⟩

/-- The test can be made at least one throughout a neighborhood of the
compact set, while its integral against the Laplacian is arbitrarily small. -/
theorem small_test (comp : IsCompact s) (ne : s.Nonempty) (zero : ∀ z ∈ s, Equilibrium p q z)
    (dim : dimH s ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ β, Test p β ∧ (∀ x, 0 ≤ β x) ∧
      (∀ z ∈ s, ∀ᶠ x in 𝓝 z, 1 ≤ β x) ∧ action p q β < ε := by
  obtain ⟨t, ht, close⟩ := uniform_bound comp zero
  let C := Real.sqrt (2/t) * ∫ y, ‖(Δ (model : Space → ℝ)) y‖
  have pos : 0 < |C| + 1 := by positivity
  let a : ℝ≥0 := ⟨3/2, by norm_num⟩
  have da : dimH s < a := dim.trans_lt (ENNReal.one_lt_coe_iff.mpr
    (by change 1 < (⟨3/2, _⟩ : ℝ≥0); exact_mod_cast (show (1:ℝ) < 3/2 by norm_num)))
  obtain ⟨c, r, I, cs, rp, rt, cover, cost⟩ :=
    small_cover comp ne da ht (div_pos hε pos)
  let f := fun i => bump model (c i) (r i)
  have near (i) (y) (hy : dist y (c i) ≤ 2 * r i) :=
    close (c i) (cs i) y (hy.trans (by gcongr; exact (rt i).le))
  have tests (i) : Test p (f i) := model_test (rp i) fun y hy => (near i y hy).1
  have bound (i) : action p q (f i) ≤ (|C|+1) * r i ^ (a:ℝ) := by
    refine (model_cost p q ht (rp i) (c i) (fun y hy => (near i y hy).2)).trans ?_
    exact mul_le_mul_of_nonneg_right (show C ≤ |C|+1 by linarith [le_abs_self C])
      (Real.rpow_nonneg (rp i).le _)
  have all := test_sum q I tests
  refine ⟨_, all.1, ?_, ?_, ?_⟩
  · intro x
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun _ _ => model.nonneg
  · intro z hz
    obtain ⟨i, hi, ball⟩ := mem_iUnion₂.mp (cover hz)
    filter_upwards [isOpen_ball.mem_nhds ball] with x hx
    rw [Finset.sum_apply, ← model_one (c i) (rp i) x hx]
    exact Finset.single_le_sum (f := fun j => f j x) (fun _ _ => model.nonneg) hi
  rw [all.2]
  refine (Finset.sum_le_sum fun i _ => bound i).trans_lt ?_
  rw [← Finset.mul_sum, mul_comm]
  exact (lt_div_iff₀ pos).mp cost

end
end Max.Hypotheses.PolyMax.Energy.RootTest
