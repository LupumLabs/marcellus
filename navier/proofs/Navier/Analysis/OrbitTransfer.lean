import Navier.Analysis.MeasuredOrbit

/-!
# Transport the center measurements to the moving eigenline

The shift in the measured solve uses the center Rayleigh quotient. The
sine controls the change of projector, the oriented distance controls
the change in the differentiated input. Keep those errors separate.
-/

namespace Navier.Analysis.MeasuredOrbit

open Filter Topology Set ReducedCurvature
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : ℝ → E →L[ℝ] E} {u z : E} {t : ℝ} {v : ℝ → E} {μ : ℝ → ℝ}

/-- Bounds in the units of the operator, before conversion to checker words. -/
structure Bounds (M : ℝ → E →L[ℝ] E) (x z : E) (a t : ℝ) : Prop where
  value : a ∈ Icc 1.03219 1.03231
  gap : ∀ y, ⟪x, y⟫_ℝ = 0 → 0.062 * ‖y‖ ^ 2 ≤ ⟪y, shift a (M t) y⟫_ℝ
  fixed : ⟪x, deriv (deriv M) t x⟫_ℝ ∈ Icc (-2.01) (-1.74)
  slope : |⟪x, deriv M t x⟫_ℝ| ≤ 0.0001
  energy : trialEnergy (forcing (deriv M t) x) z (shift a (M t) z) ≤ 0.361
  solve : ‖forcing (deriv M t) x - shift a (M t) z‖ ≤ 0.00034

private theorem forcing_drift {S T : E →L[ℝ] E} (unit : ‖u‖ = 1) :
    ‖forcing S u - forcing T u‖ ≤ ‖S u - T u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [forcing, forcing, sub_sub_sub_comm, ← sub_smul, ← inner_sub_right, norm_sub_sq_real,
    norm_smul, Real.norm_eq_abs, unit, mul_one, sq_abs, real_inner_smul_right,
    real_inner_comm u (S u - T u)]
  linarith only [sq_nonneg ⟪u, S u - T u⟫_ℝ]

private theorem variation {S : E →L[ℝ] E} {x : E} {ε b p : ℝ}
    (sym : ∀ a b, ⟪S a, b⟫_ℝ = ⟪a, S b⟫_ℝ) (near : ‖x - u‖ ≤ ε)
    (op : ‖S‖ ≤ b) (act : ‖S u‖ ≤ p) :
    |⟪x, S x⟫_ℝ - ⟪u, S u⟫_ℝ| ≤ 2 * ε * p + b * ε ^ 2 :=
  (rayleigh_error sym near).trans (add_le_add
    (mul_le_mul_of_nonneg_left act (mul_nonneg (by norm_num) ((norm_nonneg _).trans near)))
    (mul_le_mul_of_nonneg_right op (sq_nonneg _)))

namespace Measurements

variable (m : Measurements M u z) (f : Family M)
  (ht : t ∈ cell) (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s)
  (sign : 0 < ⟪u, v t⟫_ℝ) (high : 0.9661 < μ t)

include m f ht h sign high

private theorem angle {σ ε : ℝ} (he : 0 ≤ ε)
    (res : ‖M t u - ray M u t • u‖ ≤ σ * (ray M u t - 0.9661))
    (budget : (1 - ε ^ 2 / 2) ^ 2 ≤ 1 - σ ^ 2) :
    1 - ⟪u, v t⟫_ℝ ^ 2 ≤ σ ^ 2 ∧ ‖v t - u‖ ≤ ε ∧
    ray M u t ≤ μ t ∧ μ t ≤ ray M u t + ‖M t u - ray M u t • u‖ ^ 2 / (ray M u t - 0.9661) := by
  obtain ⟨_, sym, cap, sep⟩ := (m.neighborhood f ht).self_of_nhds
  have pair := h.self_of_nhds
  have top := trial_complement_bound sym cap pair.unit pair.eigen high
  obtain ⟨lo, hi, sn⟩ := rayleigh_enclosure pair.sym pair.unit pair.eigen high top m.unit
    (show ⟪u, M t u⟫_ℝ = ray M u t from rfl) sep
  have gap := sub_pos.mpr sep
  have sine := sn.trans (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) gap.le)
    ((div_le_iff₀ gap).mpr res) 2)
  exact ⟨sine, direction_error pair.unit m.unit sign.le sine he budget, lo, hi⟩

omit sign high in
private theorem slope_bound {ε : ℝ} (near : ‖v t - u‖ ≤ ε) :
    |⟪v t, deriv M t (v t)⟫_ℝ - ⟪u, deriv M t u⟫_ℝ| ≤
      2 * ε * 0.353024 + 4.213 * ε ^ 2 :=
  variation (deriv_sym (f.diff t) (h.mono fun _ hs => hs.sym)) near
    (m.speed t ht) (m.action f ht)

omit sign high in
private theorem solve_bounds
    (near : ‖v t - u‖ ≤ 0.0000551) (sn : 1 - ⟪u, v t⟫_ℝ ^ 2 ≤ 0.000055 ^ 2)
    (move : |μ t - ray M u center| ≤ 0.000000001) :
    trialEnergy (forcing (deriv M t) (v t)) z (shift (μ t) (M t) z) ≤ 0.361 ∧
    ‖forcing (deriv M t) (v t) - shift (μ t) (M t) z‖ ≤ 0.00034 := by
  have q : ‖forcing (deriv M t) (v t) - forcing (deriv M center) u‖ ≤ 0.000275 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (forcing (deriv M t) u) _).trans ?_
    have hq := forcing_error (deriv M t) h.self_of_nhds.unit m.unit near (by norm_num) sn
    exact (add_le_add (hq.trans (add_le_add (mul_le_mul_of_nonneg_right (m.speed t ht)
      (by norm_num)) (mul_le_mul_of_nonneg_left (m.action f ht) (by norm_num))))
      ((forcing_drift m.unit).trans (m.first_drift f ht))).trans (by norm_num)
  have op : ‖M t z - M center z‖ ≤ 0.00004213 * 1.432 :=
    ((M t - M center).le_of_opNorm_le (m.operator_drift f ht) z).trans
      (mul_le_mul_of_nonneg_left m.size (by norm_num))
  obtain ⟨en, err⟩ := trial_bounds_of_approx q move op
  have cost := (abs_le.mp en).2
  rw [← shift_apply] at cost err
  constructor
  · exact (sub_le_iff_le_add.mp cost).trans ((add_le_add
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left m.size (by norm_num))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) m.size 2) (by norm_num)))
        (mul_le_mul_of_nonneg_right m.size (by norm_num))) m.energy).trans (by norm_num))
  · exact err.trans ((add_le_add_left
      (add_le_add (add_le_add_left m.solve _) (mul_le_mul_of_nonneg_left m.size
        (by norm_num))) _).trans (by norm_num))

theorem bounds : Bounds M (v t) z (μ t) t := by
  have drift := abs_le.mp (m.ray_drift f ht)
  have low : 1.03219 ≤ ray M u t := by linarith only [drift.1, m.value.1]
  have res := m.residual_drift f ht
  obtain ⟨sn, near, lo, hi⟩ := m.angle f ht h sign high (σ := 0.000055) (ε := 0.0000551)
    (by norm_num) (res.trans (by linarith only [low])) (by norm_num)
  have small : ‖M t u - ray M u t • u‖ ^ 2 / (ray M u t - 0.9661) ≤ 0.0000000003 := by
    rw [div_le_iff₀ (by linarith only [low])]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) res 2, low]
  have move : |μ t - ray M u center| ≤ 0.000000001 := by
    rw [abs_le]
    constructor <;> linarith only [hi, lo, small, drift.1, drift.2]
  obtain ⟨en, err⟩ := m.solve_bounds f ht h near sn move
  have pair := h.self_of_nhds
  refine ⟨⟨low.trans lo, by linarith only [m.value.2, (abs_le.mp move).2]⟩, ?_, ?_, ?_, en, err⟩
  · have cap := (m.neighborhood f ht).self_of_nhds.2.2.1
    have gap := trial_coercive (f.sym t) cap pair.unit pair.eigen (by norm_num) (low.trans lo)
    exact fun y hy => (mul_le_mul_of_nonneg_right (by norm_num : (0.062 : ℝ) ≤
      1.03219 - 0.9661) (sq_nonneg _)).trans (gap y hy)
  · have hv := variation (second_sym h (f.diff₂ t)) near (m.accel t ht) (m.second_action f ht)
    have hd := abs_real_inner_le_norm u ((deriv (deriv M) t - deriv (deriv M) center) u)
    have bound := (deriv (deriv M) t - deriv (deriv M) center).le_of_opNorm_le
      (m.second_drift f ht) u
    rw [m.unit, one_mul] at hd
    rw [m.unit, mul_one] at bound
    have hd' := hd.trans bound
    rw [sub_apply, inner_sub_right] at hd'
    constructor <;> linarith only [abs_le.mp hv, abs_le.mp hd', m.fixed.1, m.fixed.2]
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp (m.slope_bound f ht h near),
      abs_le.mp (m.slope_drift f ht)]

omit ht h sign high in
theorem center_slope (branch : ∀ᶠ s in 𝓝 center, EigenpairAt M v μ s)
    (orient : 0 < ⟪u, v center⟫_ℝ) (above : 0.9661 < μ center) :
    |deriv (fun s => Real.log (μ s) / 2) center| ≤ 0.00000344 := by
  have hc : center ∈ cell := by norm_num [center, cell]
  obtain ⟨_, near, lo, _⟩ := m.angle f hc branch orient above (σ := 0.000001515)
    (ε := 0.00000152) (by norm_num) (m.residual.trans (by linarith only [m.value.1])) (by norm_num)
  have pos : 0 < μ center := lt_trans (by norm_num) above
  rw [(((eigenvalue_deriv branch).log pos.ne').div_const 2).deriv, abs_div, abs_div,
    abs_of_pos pos, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num),
    div_le_iff₀ pos]
  have d := m.slope_bound f hc branch near
  exact (abs_sub_abs_le_abs_sub _ _ |>.trans d |> sub_le_iff_le_add.mp).trans
    ((add_le_add le_rfl m.slope).trans (le_trans (by norm_num)
      (mul_le_mul_of_nonneg_left (m.value.1.trans lo) (by norm_num))))

end Measurements

/-- The lower bound needs no trial solve. The motion term is nonnegative. -/
theorem Bounds.lower (b : Bounds M (v t) z (μ t) t)
    (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s) (dd : DifferentiableAt ℝ (deriv M) t) :
    -1 ≤ deriv (deriv (fun s => Real.log (μ s) / 2)) t := by
  have pos : 0 < μ t := lt_of_lt_of_le (by norm_num) b.value.1
  have motion := motion_nonneg h (by norm_num) b.gap
  have floor : -1.99 ≤ deriv (deriv μ) t / μ t := by
    rw [le_div_iff₀ pos, (eigenvalue_second h dd).deriv]
    linarith only [b.fixed.1, motion, b.value.1]
  have slope : |deriv μ t / μ t| ≤ 0.0001 := by
    rw [abs_div, abs_of_pos pos, (eigenvalue_deriv h).deriv, div_le_iff₀ pos]
    exact b.slope.trans (le_mul_of_one_le_right (by norm_num) (by linarith only [b.value.1]))
  have sq := pow_le_pow_left₀ (abs_nonneg _) slope 2
  rw [sq_abs] at sq
  rw [(log_second h dd pos).deriv]
  linarith only [floor, sq]

end
end Navier.Analysis.MeasuredOrbit

/-- info: 'Navier.Analysis.MeasuredOrbit.Measurements.bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.MeasuredOrbit.Measurements.bounds

/-- info: 'Navier.Analysis.MeasuredOrbit.Measurements.center_slope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.MeasuredOrbit.Measurements.center_slope

/-- info: 'Navier.Analysis.MeasuredOrbit.Bounds.lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.MeasuredOrbit.Bounds.lower
