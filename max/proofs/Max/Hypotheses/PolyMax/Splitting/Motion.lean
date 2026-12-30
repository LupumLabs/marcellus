import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.Electrostatics.CoulombDerivative
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # The graph of a one-site displacement

With all other sites fixed, the field they produce determines the unique
location of the remaining site at equilibrium. The inverse radial map
is smooth away from zero, for either sign of the moving charge.
-/

namespace Max.Hypotheses.PolyMax.OneSite

open Electrostatics Filter Topology Asymptotics

set_option autoImplicit false
noncomputable section

private def source (q : ℝ) (y : Space) := (q / ‖y‖ ^ 3) • y

private def inverse (q : ℝ) (w : Space) :=
  let z := q⁻¹ • w
  (‖z‖ * Real.sqrt ‖z‖)⁻¹ • z

private theorem left_inverse {q : ℝ} (hq : q ≠ 0) (y : Space) :
    inverse q (source q y) = y := by
  by_cases h : y = 0
  · simp [h, source, inverse]
  have hy := norm_pos_iff.mpr h
  have hn : ‖(‖y‖ ^ 3)⁻¹ • y‖ = (‖y‖⁻¹) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  rw [inverse, source, div_eq_mul_inv, ← smul_smul, inv_smul_smul₀ hq]
  rw [hn, Real.sqrt_sq (by positivity), smul_smul]
  convert one_smul ℝ y using 2
  field_simp

private theorem right_inverse {q : ℝ} (hq : q ≠ 0) (w : Space) :
    source q (inverse q w) = w := by
  let z := q⁻¹ • w
  suffices source 1 (inverse 1 z) = z by
    simp only [source, inverse, inv_one, one_smul] at this
    rw [source, div_eq_mul_one_div, mul_smul]
    exact (congrArg (q • ·) this).trans (smul_inv_smul₀ hq w)
  by_cases hz : z = 0
  · simp [hz, source, inverse]
  have hp := norm_pos_iff.mpr hz
  have hs := Real.sqrt_pos.mpr hp
  have hn : ‖(‖z‖ * Real.sqrt ‖z‖)⁻¹ • z‖ = (Real.sqrt ‖z‖)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  simp only [inverse, source, inv_one, one_smul, hn, smul_smul]
  convert one_smul ℝ z using 2
  field_simp
  exact Real.sq_sqrt hp.le

private theorem source_smooth (q : ℝ) {y : Space} (hy : y ≠ 0) :
    ContDiffAt ℝ 1 (source q) y :=
  (contDiffAt_const.div ((contDiffAt_id.norm ℝ hy).pow 3)
    (pow_ne_zero 3 (norm_ne_zero_iff.mpr hy))).smul contDiffAt_id

private theorem inverse_smooth {q : ℝ} {w : Space} (hq : q ≠ 0) (hw : w ≠ 0) :
    ContDiffAt ℝ 1 (inverse q) w := by
  have hp := norm_pos_iff.mpr (smul_ne_zero (inv_ne_zero hq) hw)
  have h : ContDiffAt ℝ 1 (fun z : Space => q⁻¹ • z) w := contDiffAt_id.const_smul _
  have hn := h.norm ℝ (norm_pos_iff.mp hp)
  exact ((hn.mul (hn.sqrt hp.ne')).inv (mul_pos hp (Real.sqrt_pos.mpr hp)).ne').smul h

private theorem inverse_derivative {q : ℝ} {w : Space} (hq : q ≠ 0) (hw : w ≠ 0) :
    ∃ A : Space ≃L[ℝ] Space, HasStrictFDerivAt (inverse q) (A : Space →L[ℝ] Space) w := by
  have ne : inverse q w ≠ 0 := by
    intro eq
    apply hw
    rw [← right_inverse hq w, eq]
    simp [source]
  have hi := (inverse_smooth hq hw).hasStrictFDerivAt one_ne_zero
  have h := (source_smooth q ne).differentiableAt one_ne_zero
  have eq := (h.hasFDerivAt.comp w hi.hasFDerivAt).fderiv
  rw [show source q ∘ inverse q = id from funext (right_inverse hq), fderiv_id] at eq
  have inj : Function.Injective (fderiv ℝ (inverse q) w) := by
    intro x y hxy
    have e := congrArg (fderiv ℝ (source q) (inverse q w)) hxy
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← eq] at e
    exact e
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj)), hi⟩

variable {ι : Type*}

open scoped Classical in
def move (p : ι → Space) (j : ι) (h : Space) (i : ι) :=
  if i = j then p j + h else p i

@[simp] theorem move_self (p : ι → Space) (j : ι) (h : Space) :
    move p j h j = p j + h := by simp [move]

theorem move_other (p : ι → Space) {i j : ι} (h : Space) (hij : i ≠ j) :
    move p j h i = p i := by simp [move, hij]

@[simp] theorem move_zero (p : ι → Space) (j : ι) : move p j 0 = p := by
  funext i
  by_cases e : i = j
  · simp [e]
  exact move_other p _ e

theorem continuous_move (p : ι → Space) (j i : ι) :
    Continuous fun h => move p j h i := by
  by_cases hi : i = j
  · simp [hi]
    fun_prop
  simp_rw [move_other p _ hi]
  exact continuous_const

variable [Fintype ι] {p : ι → Space} {q : ι → ℝ} {j : ι} {x h : Space}

open scoped Classical in
private def demand (p : ι → Space) (q : ι → ℝ) (j : ι) (x : Space) :=
  -∑ i ∈ Finset.univ.erase j, source (q i) (x - p i)

/-- The displacement that puts an equilibrium at `x`, on the physical domain. -/
def displacement (p : ι → Space) (q : ι → ℝ) (j : ι) (x : Space) :=
  x - p j - inverse (q j) (demand p q j x)

private theorem balance (p : ι → Space) (q : ι → ℝ) (j : ι) (h x : Space) :
    field (move p j h) q x = source (q j) (x - p j - h) - demand p q j x := by
  classical
  rw [field, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), demand, sub_neg_eq_add]
  congr 1
  · simp [weight, source, dist_eq_norm, sub_add_eq_sub_sub]
  · exact Finset.sum_congr rfl fun i hi => by
      simp [weight, source, dist_eq_norm, move_other p h (Finset.mem_erase.mp hi).1]

private theorem demand_smooth (away : ∀ i, i ≠ j → x ≠ p i) :
    ContDiffAt ℝ 1 (demand p q j) x := by
  classical
  exact (ContDiffAt.sum fun i hi => (source_smooth (q i)
    (sub_ne_zero.mpr (away i (Finset.mem_erase.mp hi).1))).comp x
      (contDiffAt_id.sub contDiffAt_const)).neg

private theorem demand_ne (hq : q j ≠ 0) (hx : Equilibrium (move p j h) q x) :
    demand p q j x ≠ 0 := by
  have he := hx.2
  rw [balance, sub_eq_zero] at he
  have ne := hx.1 j
  rw [move_self, ← sub_ne_zero, sub_add_eq_sub_sub] at ne
  rw [← he, source]
  exact smul_ne_zero (div_ne_zero hq (pow_ne_zero _ (norm_ne_zero_iff.mpr ne))) ne

theorem equilibrium_iff (hq : q j ≠ 0) (away : ∀ i, x ≠ move p j h i) :
    Equilibrium (move p j h) q x ↔ displacement p q j x = h := by
  rw [Equilibrium, and_iff_right away, balance, sub_eq_zero, displacement]
  constructor
  · intro eq
    rw [← eq, left_inverse hq]
    abel
  · intro eq
    rw [← eq, sub_sub_cancel, right_inverse hq]

theorem smooth_displacement (hq : q j ≠ 0) (hx : Equilibrium (move p j h) q x) :
    ContDiffAt ℝ 1 (displacement p q j) x := by
  have hd : ContDiffAt ℝ 1 (demand p q j) x := demand_smooth fun i hi =>
    by simpa [move_other p h hi] using hx.1 i
  exact (contDiffAt_id.sub contDiffAt_const).sub
    ((inverse_smooth hq (demand_ne hq hx)).comp x hd)

/-- The error is small relative to the field itself, even at a flat zero. -/
theorem comparison (hq : q j ≠ 0) (hx : Equilibrium (move p j h) q x) :
    ∃ A : Space ≃L[ℝ] Space,
      (fun y => displacement p q j y - h - A (field (move p j h) q y))
        =o[𝓝 x] field (move p j h) q := by
  obtain ⟨A,ha⟩ := inverse_derivative hq (demand_ne hq hx)
  have e := hx.2
  rw [balance, sub_eq_zero] at e
  have ne := hx.1 j
  rw [move_self, ← sub_ne_zero, sub_add_eq_sub_sub] at ne
  have hs : ContinuousAt (fun y => source (q j) (y - p j - h)) x :=
    (source_smooth (q j) ne).continuousAt.comp (f := fun y => y - p j - h)
      ((continuousAt_id.sub continuousAt_const).sub continuousAt_const)
  have hd : ContinuousAt (demand p q j) x := (demand_smooth fun i hi =>
    by simpa [move_other p h hi] using hx.1 i).continuousAt
  have ht : Tendsto (fun y => (source (q j) (y - p j - h), demand p q j y))
      (𝓝 x) (𝓝 (demand p q j x, demand p q j x)) :=
    (hs.tendsto.mono_right (le_of_eq (congrArg nhds e))).prodMk_nhds hd.tendsto
  refine ⟨A, (ha.isLittleO.comp_tendsto ht).congr (fun y => ?_) (fun y => (balance p q j h y).symm)⟩
  dsimp only [Function.comp_apply, displacement]
  rw [balance, left_inverse hq]
  simp only [ContinuousLinearEquiv.coe_coe]
  abel

theorem displacement_derivative (hq : q j ≠ 0) (hx : Equilibrium (move p j h) q x) :
    ∃ A : Space ≃L[ℝ] Space, HasFDerivAt (displacement p q j)
      ((A : Space →L[ℝ] Space) ∘L fderiv ℝ (field (move p j h) q) x) x := by
  obtain ⟨A,err⟩ := comparison hq hx
  have hd := (hasStrictFDerivAt_field (q := q) hx.1).hasFDerivAt
  have big := hd.isBigO_sub
  simp only [hx.2, sub_zero] at big
  have lin := ((A : Space →L[ℝ] Space).hasFDerivAt.comp x hd).isLittleO
  refine ⟨A, HasFDerivAt.of_isLittleO (((err.trans_isBigO big).add lin).congr
    (fun y => ?_) fun _ => rfl)⟩
  dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  rw [hx.2, map_zero, sub_zero, (equilibrium_iff hq hx.1).mp hx, fderiv_field hx.1]
  simp only [ContinuousLinearEquiv.coe_coe]
  abel

end
end Max.Hypotheses.PolyMax.OneSite
