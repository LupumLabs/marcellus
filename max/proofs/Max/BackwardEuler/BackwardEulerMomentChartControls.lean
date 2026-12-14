import Max.BackwardEuler.BackwardEulerMomentCharts
import Max.BackwardEuler.BackwardEulerPointwiseControls

/-! # Relative Euler margins at a disappearing row -/

namespace Max.BackwardEulerCoupled

open Set Metric

set_option autoImplicit false
noncomputable section

/-- The three centered rows in the reflected output basis. -/
def reflectedChartAtom (x : Fin 3 → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (coordinateRowResidual reflection x Fin.val Fin.val 1 (1, 1) p.1 p.2)

def reflectedRowHull (q : ℝ) (x : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (reflectedChartAtom x '' coupledBaseDomain q)

/-- The raw centered rows vary uniformly with the state on the whole schedule
domain. The bound uses the squared length of each reflection row. -/
theorem reflectedChartAtom_sub_norm_le (x y : EuclideanSpace ℝ (Fin 3)) {q : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ coupledBaseDomain q) :
    ‖reflectedChartAtom x.ofLp p - reflectedChartAtom y.ofLp p‖ ≤ 2 * ‖x - y‖ := by
  let d (i j : Fin 3) := p.1 ^ i.val * p.2 ^ j.val - unitMoment i.val * unitMoment j.val
  have unit (i : Fin 3) : unitMoment i.val ∈ Icc 0 1 :=
    ⟨by unfold unitMoment; positivity, inv_le_one_of_one_le₀ (by simp)⟩
  have bounded (i j : Fin 3) : |d i j| ≤ 1 := by
    have mono : p.1 ^ i.val * p.2 ^ j.val ≤ 1 := mul_le_one₀ (pow_le_one₀ hp.1.1 hp.1.2)
      (pow_nonneg hp.2.1.1 j.val) (pow_le_one₀ hp.2.1.1 hp.2.1.2)
    have target := mul_le_one₀ (unit i).2 (unit j).1 (unit j).2
    dsimp only [d]
    apply abs_le.mpr
    constructor
    · linarith only [target, mul_nonneg (pow_nonneg hp.1.1 i.val) (pow_nonneg hp.2.1.1 j.val)]
    · linarith only [mono, mul_nonneg (unit i).1 (unit j).1]
  have coeff (j : Fin 3) : ∑ i, (reflection j i * d i j) ^ 2 ≤ 1 := calc
    _ ≤ ∑ i, (reflection j i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply sq_le_sq.mpr
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (bounded i j)
    _ = 1 := by fin_cases j <;> norm_num [reflection, Fin.sum_univ_three, Fin.ext_iff]
  let z := reflectedChartAtom x.ofLp p - reflectedChartAtom y.ofLp p
  have row (j : Fin 3) : z j = ∑ i, (reflection j i * d i j) * (x - y) i := by
    simp only [z, PiLp.sub_apply, reflectedChartAtom, coordinateRowResidual,
      NNReal.coe_one, one_mul, ← Finset.sum_sub_distrib, d, unitMoment]
    exact Finset.sum_congr rfl fun i _ => by ring
  have rowSq (j : Fin 3) : (z j) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [row]
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => reflection j i * d i j)
      (fun i => (x - y) i)
    rw [← EuclideanSpace.real_norm_sq_eq] at cs
    exact cs.trans (mul_le_of_le_one_left (sq_nonneg _) (coeff j))
  have total := Finset.sum_le_sum (s := Finset.univ) fun j _ => rowSq j
  rw [← EuclideanSpace.real_norm_sq_eq] at total
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at total
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * ‖x - y‖)).mp
  change ‖z‖ ^ 2 ≤ _
  nlinarith only [total, sq_nonneg ‖x - y‖]

private theorem axis_atom (u v : ℝ) :
    reflectedChartAtom (rankDropState 0) (u, v) =
      WithLp.toLp 2 ![0, -(2 / 3) * (v - 1 / 2), -(2 / 3) * (v ^ 2 - 1 / 3)] := by
  ext j
  fin_cases j <;>
    norm_num [reflectedChartAtom, coordinateRowResidual, rankDropState, reflection, Fin.sum_univ_three,
      Matrix.cons_val_two, Fin.ext_iff, PiLp.toLp_apply]

/-- At cutoff `1/4`, three admissible pilots cover a Euclidean disk of radius
`1/72` in the plane of the two surviving rows. The entire hull lies in this plane. -/
theorem rank_drop_axis_relative_ball :
    let H := reflectedRowHull (1 / 4) (rankDropState 0)
    let plane := {z : EuclideanSpace ℝ (Fin 3) | z 0 = 0}
    closedBall 0 (1 / 72) ∩ plane ⊆ H ∧ H ⊆ plane := by
  dsimp only
  constructor
  · rintro z ⟨hz, h₀⟩
    change z 0 = 0 at h₀
    let x := z 1
    let y := z 2
    have small : x ^ 2 + y ^ 2 ≤ (1 / 72 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz) 2
      simpa only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h₀, zero_pow (by decide : 2 ≠ 0),
        zero_add] using h
    have weight (a b c : ℝ) (hc : 0 ≤ c) (cost : (a ^ 2 + b ^ 2) * (1 / 72) ^ 2 ≤ c ^ 2) :
        0 ≤ c + (a * x + b * y) := by
      have sq : (a * x + b * y) ^ 2 ≤ c ^ 2 := by
        nlinarith only [cost, sq_nonneg (b * x - a * y),
          mul_le_mul_of_nonneg_left small (add_nonneg (sq_nonneg a) (sq_nonneg b))]
      have bound := sq_le_sq.mp sq
      rw [abs_of_nonneg hc] at bound
      linarith only [(abs_le.mp bound).1]
    let v : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1]
    let w : Fin 3 → ℝ := ![4 / 9 + (12 * x + (-8) * y), 1 / 3 + ((-15) * x + 12 * y),
      2 / 9 + (3 * x + (-4) * y)]
    apply mem_convexHull_of_exists_fintype w (fun k => reflectedChartAtom (rankDropState 0) (1, v k))
    · intro k
      fin_cases k
      · exact weight 12 (-8) (4 / 9) (by norm_num) (by norm_num)
      · exact weight (-15) 12 (1 / 3) (by norm_num) (by norm_num)
      · exact weight 3 (-4) (2 / 9) (by norm_num) (by norm_num)
    · simp only [Fin.sum_univ_three]
      change (4 / 9 + (12 * x + (-8) * y)) + (1 / 3 + ((-15) * x + 12 * y)) +
        (2 / 9 + (3 * x + (-4) * y)) = 1
      ring
    · intro k
      refine ⟨(1, v k), ?_, rfl⟩
      fin_cases k <;> norm_num [coupledBaseDomain, v, Matrix.cons_val_two, mem_Icc]
    · ext j
      fin_cases j <;>
        norm_num [Fin.sum_univ_three, axis_atom, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.toLp_apply, w, v, x, y, h₀, Matrix.cons_val_two] <;> ring_nf
      rfl
  · apply convexHull_min
    · rintro _ ⟨⟨u, v⟩, _, rfl⟩
      rw [axis_atom]
      rfl
    · intro a ha b hb t u _ _ _
      change a 0 = 0 at ha
      change b 0 = 0 at hb
      change t * a 0 + u * b 0 = 0
      simp only [ha, hb, mul_zero, zero_add]

/-- A rational parametrization of unit states approaching the first axis. -/
def rankDropUnitState (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(16 - 97 * τ ^ 2) / (16 + 97 * τ ^ 2), 72 * τ / (16 + 97 * τ ^ 2),
    -32 * τ / (16 + 97 * τ ^ 2)]

theorem rankDropUnitState_norm (τ : ℝ) : ‖rankDropUnitState τ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  norm_num [rankDropUnitState, PiLp.toLp_apply, Matrix.cons_val_two]
  field_simp [show 16 + 97 * τ ^ 2 ≠ 0 by positivity]
  ring

private theorem rankDropUnitState_dist_sq (τ : ℝ) :
    ‖rankDropUnitState τ - WithLp.toLp 2 (rankDropState 0)‖ ^ 2 =
      388 * τ ^ 2 / (16 + 97 * τ ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  norm_num [rankDropUnitState, rankDropState, PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_two]
  field_simp [show 16 + 97 * τ ^ 2 ≠ 0 by positivity]
  ring

private theorem unscale_pointwise_law {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) {H : ℝ}
    (feasible : unitEulerPair firstGenerator secondGenerator (c • x) ∈
      pointwiseTimeHull firstGenerator secondGenerator (c • x) H) :
    unitEulerPair firstGenerator secondGenerator x ∈ pointwiseTimeHull firstGenerator secondGenerator x H := by
  obtain ⟨K, _, w, t, hw, mass, times, h⟩ := mem_pointwiseTimeHull_iff.mp feasible
  apply mem_pointwiseTimeHull_iff.mpr
  refine ⟨K, inferInstance, w, t, hw, mass, times, smul_right_injective _ hc ?_⟩
  calc
    c • (∑ k, w k • exactPair firstGenerator secondGenerator (t k) x) =
        ∑ k, w k • exactPair firstGenerator secondGenerator (t k) (c • x) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_comm c (w k)]
    _ = unitEulerPair firstGenerator secondGenerator (c • x) := h
    _ = c • unitEulerPair firstGenerator secondGenerator x := map_smul _ _ _

/-- Every positive parameter up to `1/256` gives an infeasible unit state at
the same cutoff `1/4` as the axis disk. Its distance to the axis is at most `5τ`. -/
theorem rank_drop_unit_family {τ : ℝ} (hτ : 0 < τ) (hle : τ ≤ 1 / 256) :
    ‖rankDropUnitState τ‖ = 1 ∧
      ‖rankDropUnitState τ - WithLp.toLp 2 (rankDropState 0)‖ ≤ 5 * τ ∧
      unitEulerPair firstGenerator secondGenerator (rankDropUnitState τ) ∉
        pointwiseTimeHull firstGenerator secondGenerator (rankDropUnitState τ) (Real.log 4) := by
  have den : 0 < 16 + 97 * τ ^ 2 := by positivity
  have bound := mul_self_le_mul_self hτ.le hle
  have num : 0 < 16 - 97 * τ ^ 2 := by nlinarith only [bound]
  let c := (16 - 97 * τ ^ 2) / (16 + 97 * τ ^ 2)
  let t := 32 * τ / (16 - 97 * τ ^ 2)
  have hc : 0 < c := div_pos num den
  have ht : 0 < t := div_pos (by positivity) num
  have limit : t ≤ 1 / 64 := (div_le_iff₀ num).mpr (by nlinarith only [bound, hle])
  have ct : c * t = 32 * τ / (16 + 97 * τ ^ 2) := by
    dsimp only [c, t]
    rw [div_mul_div_comm, mul_comm (16 - 97 * τ ^ 2) (32 * τ), mul_div_mul_right _ _ num.ne']
  have state : rankDropUnitState τ = c • WithLp.toLp 2 (rankDropState t) := by
    ext j
    fin_cases j
    · change c = c * 1
      rw [mul_one]
    · change 72 * τ / (16 + 97 * τ ^ 2) = c * (9 / 4 * t)
      rw [mul_left_comm c, ct]
      ring
    · change -32 * τ / (16 + 97 * τ ^ 2) = c * -t
      rw [mul_neg, ct, neg_mul, neg_div]
  refine ⟨rankDropUnitState_norm τ, ?_, ?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 5 * τ)).mp
    rw [rankDropUnitState_dist_sq]
    apply (div_le_iff₀ den).mpr
    nlinarith only [sq_nonneg τ, sq_nonneg (τ ^ 2)]
  · rw [state]
    exact fun h => rank_drop_nearby_not_pointwise ht limit (unscale_pointwise_law hc.ne' _ h)

/-- A relative disk and arbitrarily small uniform raw-row displacement coexist
with loss of feasibility on the unit sphere at the same deadline. -/
theorem rank_drop_axis_not_robust (δ : ℝ) (hδ : 0 < δ) :
    let axis := WithLp.toLp 2 (rankDropState 0)
    (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 72) ∩ {z | z 0 = 0} ⊆
      reflectedRowHull (1 / 4) axis.ofLp) ∧
    unitEulerPair firstGenerator secondGenerator axis ∈
      pointwiseTimeHull firstGenerator secondGenerator axis (Real.log 4) ∧
    ∃ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = 1 ∧ ‖y - axis‖ < δ ∧
      (∀ p ∈ coupledBaseDomain (1 / 4), ‖reflectedChartAtom y.ofLp p - reflectedChartAtom axis.ofLp p‖ < δ) ∧
      unitEulerPair firstGenerator secondGenerator y ∉ pointwiseTimeHull firstGenerator secondGenerator y (Real.log 4) := by
  dsimp only
  refine ⟨rank_drop_axis_relative_ball.1, ?_, ?_⟩
  · obtain ⟨K, _, w, t, hw, mass, times, eq⟩ := mem_pointwiseTimeHull_iff.mp rank_drop_axis_pointwise
    exact mem_pointwiseTimeHull_iff.mpr ⟨K, inferInstance, w, t, hw, mass,
      fun k => (times k).trans (Real.log_le_log (by norm_num) (by norm_num)), eq⟩
  · let τ := min (δ / 20) (1 / 256)
    have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
    have size : τ ≤ δ / 20 := min_le_left _ _
    obtain ⟨unit, dist, missing⟩ := rank_drop_unit_family hτ (min_le_right _ _)
    refine ⟨rankDropUnitState τ, unit, by linarith only [size, dist, hδ], ?_, missing⟩
    intro p hp
    have near := reflectedChartAtom_sub_norm_le (rankDropUnitState τ) (WithLp.toLp 2 (rankDropState 0)) hp
    linarith only [near, dist, size, hδ]

/-- A bijective chart on the same one-dimensional range can make two fixed
normalized pilots arbitrarily thin. -/
theorem bijective_chart_no_uniform_raw_radius (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : ℝ →ₗ[ℝ] ℝ, Function.Bijective L ∧
      convexHull ℝ ({-1, 1} : Set ℝ) = closedBall 0 1 ∧
      convexHull ℝ (L '' ({-1, 1} : Set ℝ)) = closedBall 0 (δ / 2) ∧
      ¬ closedBall 0 δ ⊆ convexHull ℝ (L '' ({-1, 1} : Set ℝ)) := by
  let L := (δ / 2) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have applyL (x : ℝ) : L x = δ / 2 * x := rfl
  have pair (c : ℝ) (hc : 0 ≤ c) : convexHull ℝ ({-c, c} : Set ℝ) = closedBall 0 c := by
    rw [convexHull_pair, segment_eq_Icc (neg_le_self hc), Real.closedBall_eq_Icc, zero_sub, zero_add]
  have image : convexHull ℝ (L '' ({-1, 1} : Set ℝ)) = closedBall 0 (δ / 2) := by
    rw [image_insert_eq, image_singleton, applyL, applyL, mul_neg_one, mul_one]
    exact pair _ (by positivity)
  refine ⟨L, ⟨fun x y h => mul_left_cancel₀ (by positivity : δ / 2 ≠ 0) h, ?_⟩,
    pair 1 zero_le_one, image, ?_⟩
  · intro y
    exact ⟨y / (δ / 2), by rw [applyL, mul_comm, div_mul_cancel₀ _ (by positivity)]⟩
  · rw [image]
    intro cover
    have := cover (mem_closedBall_zero_iff.mpr (le_of_eq (Real.norm_of_nonneg hδ.le)) :
      δ ∈ closedBall (0 : ℝ) δ)
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg hδ.le] at this
    linarith

/-- info: 'Max.BackwardEulerCoupled.rank_drop_axis_relative_ball' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_drop_axis_relative_ball

/-- info: 'Max.BackwardEulerCoupled.rank_drop_unit_family' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_drop_unit_family

/-- info: 'Max.BackwardEulerCoupled.rank_drop_axis_not_robust' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_drop_axis_not_robust

/-- info: 'Max.BackwardEulerCoupled.bijective_chart_no_uniform_raw_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bijective_chart_no_uniform_raw_radius

end

end Max.BackwardEulerCoupled
