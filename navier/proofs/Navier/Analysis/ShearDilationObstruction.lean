import Navier.Analysis.ShearDilationClock

/-!
# Physical time at the initial endpoint

A real streak on one pair of frequencies loses a fixed fraction of its
amplitude in one heat time. The weighted derivative grows quadratically
and even the energy observation has no uniform Lipschitz constant.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set Real

set_option autoImplicit false
noncomputable section

namespace Streak

variable {T : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7) (k : K)

private def axis : Vec := !₂[1, 0, 0]

private theorem axis_norm : ‖axis‖ = 1 := by
  simp [axis, EuclideanSpace.norm_eq, Fin.sum_univ_three]

private def mode (j : K) : Vec :=
  if j = k ∨ j = -k then (1/2 : ℝ) • axis else 0

private theorem mode_real (j : K) : reflect (mode k j) = mode k (-j) := by
  have ha : reflect axis = axis := by ext i; fin_cases i <;> simp [reflect_apply, axis]
  simp only [mode, neg_eq_iff_eq_neg, neg_neg, or_comm (a := j = -k) (b := j = k)]
  split <;> simp [ha]

private theorem mode_proj (hk : k ≠ 0) (j : K) : proj j (mode k j) = mode k j := by
  unfold mode
  split
  · rename_i hj
    have h : j ≠ 0 := by rcases hj with rfl | rfl <;> simp [hk]
    rw [map_smul, proj_eq_self h (by simp [axis, freq, PiLp.inner_apply, Fin.sum_univ_three])]
  · exact map_zero _

private theorem mode_edge (j l : K) : edge false l (mode k j) = 0 := by
  have h : edge false l axis = 0 := by
    have hz : (!₂[0, 0, 0] : Vec) = 0 := by ext i; fin_cases i <;> simp
    rw [edge_false, show axis 2 = 0 by rfl, hz, smul_zero, map_zero]
  unfold mode
  split <;> simp [h]

def wave : Series T :=
  seriesOf (fun j => heatFree hT false j (mode k j)) (by
    apply summable_of_ne_finset_zero (s := {k, -k})
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [mode, if_neg hj, map_zero, norm_zero])

private theorem wave_apply (j : K) : wave hT k j = heatFree hT false j (mode k j) := rfl

theorem wave_formula (j : K) (t : Icc (0 : ℝ) T) :
    wave hT k j t =
      if j = k ∨ j = -k then (exp (-d j * t.val) / 2) • (!₂[1, 0, 0] : Vec) else 0 := by
  rw [wave_apply, heatFree_apply, show (heatTime hT false : ℝ) = 0 by rfl,
    show heatDir false = 1 by rfl, sub_zero, one_mul, mode]
  split
  · rw [smul_smul, mul_one_div]
    rfl
  · rw [smul_zero]

theorem wave_mem (hk : k ≠ 0) : wave hT k ∈ domain T := by
  constructor
  · intro j t
    rw [wave_apply, wave_apply, heatFree_comm, mode_real, heatFree_neg]
  · intro j t
    rw [wave_apply, heatFree_comm, mode_proj k hk]

theorem wave_norm (hne : k ≠ -k) : ‖wave hT k‖ = 1 := by
  have h (j : K) : ‖wave hT k j‖ = ‖mode k j‖ := by
    rw [wave_apply]
    refine le_antisymm (heatFree_le hT false j _) ?_
    simpa only [heatFree_start] using
      (heatFree hT false j (mode k j)).norm_coe_le_norm (heatTime hT false)
  rw [← tsum_norm, tsum_eq_sum (s := {k, -k}) (by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [h, mode, if_neg hj, norm_zero])]
  rw [Finset.sum_pair hne, h, h]
  norm_num [mode, norm_smul, axis_norm]

theorem wave_shift : shift false (decode (wave hT k)) = 0 := by
  apply lp.ext
  funext l
  apply ContinuousMap.ext
  intro t
  have h (j : K) : edge false l (coeff j (wave hT k) t) = 0 := by
    change edge false l ((wt j)⁻¹ • wave hT k j t) = _
    rw [wave_apply, map_smul, heatFree_comm, mode_edge, map_zero, ContinuousMap.zero_apply,
      smul_zero]
  rw [shift_apply, decode_apply, decode_apply, h, h, add_zero]
  rfl

theorem wave_free : linear hT false (wave hT k) = wave hT k := by
  have h : thermal hT false (wave hT k) = wave hT k := by
    apply lp.ext
    funext j
    change heatFree hT false j (wave hT k j (heatTime hT false)) = wave hT k j
    rw [wave_apply, heatFree_start]
  rw [linear, LinearMap.comp_apply, h, resolve_eq, wave_shift, map_zero, add_zero]

private theorem initial_norm :
    ‖coeff k (wave hT k) (heatTime hT false)‖ = (wt k)⁻¹ * (1 / 2) := by
  change ‖(wt k)⁻¹ • wave hT k k (heatTime hT false)‖ = _
  rw [wave_apply, heatFree_start, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (wt_pos k)).le]
  norm_num [mode, norm_smul, axis_norm]

theorem initial_rate :
    wt k * ‖rate false (wave hT k) 0 k (heatTime hT false)‖ = d k / 2 := by
  simp only [rate, wave_shift, lp.coeFn_zero, Pi.zero_apply,
    ContinuousMap.smul_apply, heatDir, Bool.false_eq_true,
    ↓reduceIte, add_zero, one_smul]
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (d_nonneg k), initial_norm]
  field_simp [(wt_pos k).ne']

theorem readout_loss (t : Icc (0 : ℝ) T) (ht : d k * t.val = 1) :
    1 / (8 * wt k) ≤ ‖readout t (wave hT k) - readout (heatTime hT false) (wave hT k)‖ := by
  have hw := wt_pos k
  have h : coeff k (wave hT k) t =
      exp (-1) • coeff k (wave hT k) (heatTime hT false) := by
    change (wt k)⁻¹ • wave hT k k t =
      exp (-1) • (wt k)⁻¹ • wave hT k k (heatTime hT false)
    rw [wave_apply, heatFree_start, heatFree_apply,
      show (heatTime hT false : ℝ) = 0 by rfl, show heatDir false = 1 by rfl,
      sub_zero, one_mul, neg_mul, ht, smul_comm]
  refine le_trans ?_ (lp.norm_apply_le_norm (by norm_num)
    (readout t (wave hT k) - readout (heatTime hT false) (wave hT k)) k)
  rw [lp.coeFn_sub, Pi.sub_apply, readout_apply, readout_apply, h, ← smul_sub,
    show ∀ v : Vec, exp (-1) • v - v = (exp (-1) - 1) • v from fun v => by rw [sub_smul, one_smul],
    norm_smul, norm_smul, initial_norm,
    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_neg (by linarith [exp_neg_one_lt_half] : exp (-1) - 1 < 0)]
  have hs : 1/2 ≤ (√2)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ = 1 / 2 * (1 / 2 * ((wt k)⁻¹ * (1 / 2))) := by ring
    _ ≤ _ := mul_le_mul hs
      (mul_le_mul_of_nonneg_right (by linarith [exp_neg_one_lt_half]) (by positivity))
      (by positivity) (by positivity)

end Streak

open Streak

variable {T : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7)

theorem dilation_obstruction (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x : Trajectory T) (k : K) (t : Icc (0 : ℝ) T),
      ‖x‖ = 1 ∧ x = (seed hT).free x ∧ Equation hT false x.val 0 ∧
      shift false (decode x.val) = 0 ∧ C < wt k ∧
      C < wt k * ‖rate false x.val 0 k (heatTime hT false)‖ ∧
      0 < t.val ∧ t.val < δ ∧
      C * t.val < ‖observe t x - observe (heatTime hT false) x‖ ∧ ‖clock hT false x‖ ≤ 36 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (8 * |C|) (max 2 δ⁻¹))
  obtain ⟨hc, h2, hd⟩ := (max_lt_iff.mp hn).imp_right max_lt_iff.mp
  have hp : 0 < (n:ℝ) := by linarith
  have hn2 : (n:ℝ) < n^2 := by nlinarith
  let k : K := (n,0)
  have hk : k ≠ 0 := by
    have hn0 : n ≠ 0 := by exact_mod_cast hp.ne'
    simp [k, Prod.ext_iff, hn0]
  have hne : k ≠ -k := by
    have hn0 : 0 < (n:ℤ) := by exact_mod_cast hp
    intro he
    have hnneg : (n : ℤ) = -(n : ℤ) := congrArg Prod.fst he
    omega
  have hdk : d k = (n:ℝ)^2 := by simp [k, d]
  have hw : wt k = n := by
    rw [wt, hdk, sqrt_sq hp.le, max_eq_right (by linarith)]
  have ht : ((n:ℝ)^2)⁻¹ < δ := (inv_lt_comm₀ (by positivity) hδ).mpr (hd.trans hn2)
  have hu : ((n:ℝ)^2)⁻¹ ≤ T := by
    have : ((n:ℝ)^2)⁻¹ < (2:ℝ)⁻¹ := (inv_lt_inv₀ (by positivity) (by norm_num)).mpr (h2.trans hn2)
    linarith [hT.1]
  let t : Icc (0 : ℝ) T := ⟨((n:ℝ)^2)⁻¹, by positivity, hu⟩
  let x : Trajectory T := ⟨wave hT k, wave_mem hT k hk⟩
  have hx : ‖x‖ = 1 := wave_norm hT k hne
  refine ⟨x, k, t, hx, Subtype.ext (wave_free hT k).symm, ?_, wave_shift hT k, ?_, ?_,
    show 0 < ((n:ℝ)^2)⁻¹ by positivity, ht, ?_, ?_⟩
  · have he := linear_equation hT false (wave hT k)
    rw [wave_free] at he
    exact he
  · rw [hw]
    linarith [le_abs_self C]
  · change C < wt k * ‖rate false (wave hT k) 0 k (heatTime hT false)‖
    rw [initial_rate, hdk]
    linarith [le_abs_self C]
  · have htime : d k * t.val = 1 := by
      rw [hdk]
      exact mul_inv_cancel₀ (by positivity)
    refine lt_of_lt_of_le ?_ (readout_loss hT k t htime)
    rw [hw]
    change C * ((n:ℝ)^2)⁻¹ < _
    field_simp
    linarith [le_abs_self C]
  · simpa only [hx, mul_one] using clock_apply_le hT false x

theorem no_uniform_observation_lipschitz :
    ¬ ∃ C δ : ℝ, 0 < δ ∧ ∀ x : Trajectory T, ‖x‖ = 1 →
      ∀ t : Icc (0 : ℝ) T, 0 < t.val → t.val < δ →
        ‖observe t ((seed hT).free x) - observe (heatTime hT false) ((seed hT).free x)‖ ≤
          C * t.val := by
  rintro ⟨C, δ, hδ, bound⟩
  obtain ⟨x, _, t, hx, he, _, _, _, _, ht, hu, loss, _⟩ := dilation_obstruction hT C hδ
  have h := bound x hx t ht hu
  rw [← he] at h
  exact (not_lt.mpr h) loss

theorem no_bounded_initial_rate :
    ¬ ∃ C : ℝ, ∀ x : Trajectory T, ‖x‖ = 1 → Equation hT false x.val 0 →
      ∃ y : Trajectory T, ‖y‖ ≤ C ∧ ∀ k, coeff k y.val (heatTime hT false) =
        rate false x.val 0 k (heatTime hT false) := by
  rintro ⟨C, bound⟩
  obtain ⟨x, k, _, hx, _, he, _, _, hr, _⟩ := dilation_obstruction hT C zero_lt_one
  obtain ⟨y, hy, h⟩ := bound x hx he
  rw [← h k, mul_comm] at hr
  apply (not_lt.mpr hy) (hr.trans_le _)
  refine (mul_le_mul_of_nonneg_right ((coeff k y.val).norm_coe_le_norm _) (wt_pos k).le).trans ?_
  rw [coeff_norm]
  exact lp.norm_apply_le_norm (by norm_num) y.val k

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.dilation_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.dilation_obstruction

/-- info: 'Navier.Shear.Nonlinear.Fourier.Streak.wave_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Streak.wave_formula

/-- info: 'Navier.Shear.Nonlinear.Fourier.Streak.initial_rate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Streak.initial_rate

/-- info: 'Navier.Shear.Nonlinear.Fourier.no_uniform_observation_lipschitz' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.no_uniform_observation_lipschitz

/-- info: 'Navier.Shear.Nonlinear.Fourier.no_bounded_initial_rate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.no_bounded_initial_rate
