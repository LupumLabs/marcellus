import Navier.CyclicTail.PeakSeedReplay

/-!
# A corrected scalar replay at the center

Use the existing backward polynomial as a test function for the forward
defect. The error left after correction pairs two defects in time order.
The mixed monomial weights below retain this order even in the norm bound.
All pairings, including those involving input discrepancies, use the full
lattice inner product.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect

open ContinuousLinearMap Navier.Analysis MeasuredOrbit
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Primitive of s^j (center - s)^k vanishing at zero. Its value at center
uses only rational arithmetic and can be tabulated by the same recursion. -/
def moment (j : ℕ) : ℕ → ℝ → ℝ
  | 0, t => t ^ (j + 1) / (j + 1 : ℝ)
  | k + 1, t => (t ^ (j + 1) * (center - t) ^ (k + 1) +
      (k + 1 : ℝ) * moment (j + 1) k t) / (j + 1 : ℝ)

private theorem moment_zero (j k : ℕ) : moment j k 0 = 0 := by
  induction k generalizing j with
  | zero => simp [moment]
  | succ k ih => simp [moment, ih]

private theorem moment_deriv (j k : ℕ) (t : ℝ) :
    HasDerivAt (moment j k) (t ^ j * (center - t) ^ k) t := by
  induction k generalizing j with
  | zero =>
    refine (((hasDerivAt_id' t).pow (j + 1)).div_const (j + 1 : ℝ)).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one, pow_zero]
    field_simp
  | succ k ih =>
    have dp := (hasDerivAt_id' t).pow (j + 1)
    have dq := ((hasDerivAt_id' t).const_sub center).pow (k + 1)
    refine (((dp.mul dq).add ((ih (j + 1)).const_mul
      (k + 1 : ℝ))).div_const (j + 1 : ℝ)).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one, Pi.pow_apply]
    field_simp
    ring

private def eval (p : Path) (t : ℝ) : Lattice :=
  ∑ j ∈ Finset.range (p.degree + 1), t ^ j • p.coeff j

private def residual (p : Path) (t : ℝ) : Lattice :=
  ∑ j ∈ Finset.range (p.degree + 1), t ^ j • p.defect B j

private theorem shift (p : Path) (t : ℝ) :
    eval p t = (∑ j ∈ Finset.range (p.degree + 1),
      t ^ (j + 1) • p.coeff (j + 1)) + p.coeff 0 := by
  have h := Finset.sum_range_succ' (fun j => t ^ j • p.coeff j) (p.degree + 1)
  rw [Finset.sum_range_succ, p.stop, smul_zero, add_zero, pow_zero, one_smul] at h
  exact h

private theorem eval_deriv (p : Path) (t : ℝ) :
    HasDerivAt (eval p) (residual p t - B (eval p t)) t := by
  have eq : residual p t - B (eval p t) =
      ∑ j ∈ Finset.range (p.degree + 1), t ^ j • (((j : ℝ) + 1) • p.coeff (j + 1)) := by
    simp [residual, eval, Path.defect, smul_add, Finset.sum_add_distrib]
  rw [eq, funext (shift p)]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro j _
  refine (((hasDerivAt_id' t).pow (j + 1)).smul_const (p.coeff (j + 1))).congr_deriv ?_
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, one_mul, smul_smul, mul_comm]

private def dualBudget (q : Path) (y : Lattice) (u : ℝ) : ℝ :=
  1.026 * (‖y - q.coeff 0‖ + ∑ k ∈ Finset.range (q.degree + 1),
    u ^ (k + 1) * (‖q.defect (adjoint B) k‖ / (k + 1 : ℝ)))

private theorem adjoint_bound (q : Path) (y : Lattice) {u : ℝ}
    (hu : u ∈ Set.Icc 0 center) :
    ‖adjoint (weightedFlow u) y - eval q u‖ ≤ dualBudget q y u := by
  let Q (s : ℝ) := adjoint (weightedFlow (u - s))
  have diff (s : ℝ) : HasDerivAt Q (Q s * adjoint B) s := by
    refine (((weightedFlow_deriv _).star).scomp s
      ((hasDerivAt_id' s).const_sub u)).congr_deriv ?_
    simp [Q, B, star_mul, star_eq_adjoint]
  have cap (s) (hs : s ∈ Set.Icc 0 u) : ‖Q s‖ ≤ 1.026 := by
    unfold Q
    rw [adjoint.norm_map]
    exact weightedFlow_local_norm (sub_nonneg.mpr hs.2)
      ((sub_le_self _ hs.1).trans (hu.2.trans (by norm_num [center])))
  have h := PolynomialTransport.polynomial hu.1 diff cap
    (r := fun k => ‖q.defect (adjoint B) k‖) q.stop (fun _ _ => le_rfl)
  have z : Q u = 1 := by simp [Q, weightedFlow]
  simp only [z, one_apply_eq_self] at h
  rw [dualBudget, mul_add]
  rw [show adjoint (weightedFlow u) = Q 0 by simp [Q]]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Q 0 (q.coeff 0)) _).trans (add_le_add ?_ ?_)
  · rw [← map_sub]
    exact (Q 0).le_of_opNorm_le (cap _ ⟨le_rfl, hu.1⟩) _
  · rw [norm_sub_rev]
    exact h

/-- Signed sum of forward defects against a reversed dual polynomial. -/
def tested (n m : ℕ) (a : ℕ → ℕ → ℝ) (t : ℝ) :=
  ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1), moment j k t * a j k

/-- Majorant for the unobserved part of the tested defect. The two input
discrepancies are r₀ and s₀. The sequences r and s bound defect norms. -/
def mixed (n m : ℕ) (r₀ s₀ : ℝ) (r s : ℕ → ℝ) (t : ℝ) :=
  r₀ * (1.026 * (s₀ + ∑ k ∈ Finset.range (m + 1),
      center ^ (k + 1) * (s k / (k + 1 : ℝ)))) +
    ∑ j ∈ Finset.range (n + 1), r j * (1.026 * (moment j 0 t * s₀ +
      ∑ k ∈ Finset.range (m + 1), moment j (k + 1) t * (s k / (k + 1 : ℝ))))

variable (p q : Path) (x y : Lattice)

private def test (t : ℝ) :=
  tested p.degree q.degree (fun j k => ⟪p.defect B j, q.coeff k⟫_ℝ) t

private theorem test_diff (t : ℝ) :
    HasDerivAt (test p q) ⟪residual p t, eval q (center - t)⟫_ℝ t := by
  rw [residual, sum_inner]
  simp only [eval, inner_sum, real_inner_smul_right, real_inner_smul_left]
  unfold test tested
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.fun_sum
  intro k _
  rw [mul_left_comm, ← mul_assoc]
  exact (moment_deriv j k t).mul_const _

def budget :=
  mixed p.degree q.degree ‖x - p.coeff 0‖ ‖y - q.coeff 0‖
    (fun j => ‖p.defect B j‖) (fun k => ‖q.defect (adjoint B) k‖)

private theorem budget_diff (t : ℝ) :
    HasDerivAt (budget p q x y)
      (∑ j ∈ Finset.range (p.degree + 1),
        ‖p.defect B j‖ * (t ^ j * dualBudget q y (center - t))) t := by
  unfold budget mixed
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.const_mul
  unfold dualBudget
  rw [mul_left_comm, mul_add (t ^ j), Finset.mul_sum]
  apply HasDerivAt.const_mul
  apply HasDerivAt.add
  · simpa only [pow_zero, mul_one] using (moment_deriv j 0 t).mul_const ‖y - q.coeff 0‖
  apply HasDerivAt.fun_sum
  intro k _
  rw [← mul_assoc]
  exact (moment_deriv j (k + 1) t).mul_const _

private def observed (t : ℝ) :=
  ⟪weightedFlow (center - t) (eval p t), y⟫_ℝ - ⟪weightedFlow center x, y⟫_ℝ +
    ⟪x - p.coeff 0, q.endpoint⟫_ℝ - test p q t

private theorem observed_diff (t : ℝ) :
    HasDerivAt (observed p q x y)
      ⟪residual p t, adjoint (weightedFlow (center - t)) y - eval q (center - t)⟫_ℝ t := by
  have d : HasDerivAt (fun s => weightedFlow (center - s))
      (weightedFlow (center - t) * B) t := by
    refine ((weightedFlow_deriv_right _).scomp t
      ((hasDerivAt_id' t).const_sub center)).congr_deriv ?_
    simp [B]
  have h := (d.clm_apply (eval_deriv p t)).inner ℝ (hasDerivAt_const (𝕜 := ℝ) t y)
  refine (((h.sub_const _).add_const _).sub (test_diff p q t)).congr_deriv ?_
  simp [mul_apply_eq_comp, inner_sub_right, adjoint_inner_right]

private theorem observed_zero :
    ‖observed p q x y 0‖ ≤ budget p q x y 0 := by
  have z : observed p q x y 0 =
      ⟪x - p.coeff 0, q.endpoint - adjoint (weightedFlow center) y⟫_ℝ := by
    simp only [observed, shift p 0, test, tested, moment_zero, sub_zero, zero_pow
      (Nat.succ_ne_zero _), zero_smul, zero_mul, Finset.sum_const_zero, zero_add,
      inner_sub_right, adjoint_inner_right, map_sub, inner_sub_left]
    ring
  rw [z, Real.norm_eq_abs]
  apply (abs_real_inner_le_norm _ _).trans
  rw [norm_sub_rev q.endpoint]
  simpa only [budget, mixed, moment_zero, zero_mul, Finset.sum_const_zero, zero_add,
    mul_zero, add_zero, Path.error] using mul_le_mul_of_nonneg_left (q.adjoint_error y)
      (norm_nonneg (x - p.coeff 0))

private theorem observed_bound {t : ℝ} (ht : t ∈ Set.Ico 0 center) :
    ‖⟪residual p t, adjoint (weightedFlow (center - t)) y - eval q (center - t)⟫_ℝ‖ ≤
      ∑ j ∈ Finset.range (p.degree + 1), ‖p.defect B j‖ * (t ^ j * dualBudget q y (center - t)) := by
  simp only [residual, sum_inner]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.1 j), mul_comm (t ^ j), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (adjoint_bound q y ⟨sub_nonneg.mpr ht.2.le, sub_le_self _ ht.1⟩)
    (pow_nonneg ht.1 _)) (norm_nonneg _)

/-- Finite correction to the output measured against y. -/
def correction :=
  ⟪x - p.coeff 0, q.endpoint⟫_ℝ -
    tested p.degree q.degree (fun j k => ⟪p.defect B j, q.coeff k⟫_ℝ) center

/-- Both paths can start at rounded inputs and have unrelated degrees.
Only the paired residual budget is charged after correction. -/
theorem output :
    |⟪weightedFlow center x - p.endpoint, y⟫_ℝ - correction p q x| ≤
      budget p q x y center := by
  have est : ∀ ⦃t⦄, t ∈ Set.Icc 0 center → ‖observed p q x y t‖ ≤ budget p q x y t :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t _ => (observed_diff p q x y t).continuousAt.continuousWithinAt)
      (fun t _ => (observed_diff p q x y t).hasDerivWithinAt)
      (observed_zero p q x y) (budget_diff p q x y)
      (fun _ h => observed_bound p q y h)
  have h := est (Set.right_mem_Icc.mpr (by norm_num [center]))
  rw [observed, sub_self, show weightedFlow 0 = 1 by simp [weightedFlow],
    one_apply_eq_self, Real.norm_eq_abs, ← abs_neg] at h
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  rw [inner_sub_left, correction]
  change _ - _ - (_ - test p q center) = - (⟪p.endpoint, y⟫_ℝ - _ + _ - _)
  ring

/-- The Rayleigh quotient estimate requires no backward endpoint accuracy
except through the paired budget. -/
def estimate := ‖p.endpoint‖ ^ 2 + 2 * correction p q x

theorem ray_interval :
    ray flowGram x center ∈ Set.Icc
      (estimate p q x - 2 * budget p q x p.endpoint center)
      (estimate p q x + 2 * budget p q x p.endpoint center + (p.error B x) ^ 2) := by
  have h := abs_le.mp (output p q x p.endpoint)
  have e := pow_le_pow_left₀ (norm_nonneg _) (p.forward_error x) 2
  have a := norm_add_sq_real (weightedFlow center x - p.endpoint) p.endpoint
  rw [sub_add_cancel] at a
  rw [ray, flowGram, mul_apply_eq_comp, adjoint_inner_right,
    real_inner_self_eq_norm_sq, a, estimate]
  constructor <;> linarith only [h, e, sq_nonneg ‖weightedFlow center x - p.endpoint‖]

/-- A product alone cannot enclose the Gram value. For the two zero paths
the test and mixed budget vanish, but the entire signal is in the square. -/
theorem square_necessary (hx : x ≠ 0) :
    ∃ a b : Path, budget a b x a.endpoint center = 0 ∧
      estimate a b x < ray flowGram x center := by
  let z : Path := ⟨0, fun _ => 0, rfl⟩
  have hn : weightedFlow center x ≠ 0 := by
    intro h
    apply hx
    have eq := congrArg (fun T : Lattice →L[ℝ] Lattice => T x)
      (weightedFlow_add (-center) center).symm
    simpa [mul_apply_eq_comp, h, show weightedFlow 0 = 1 by simp [weightedFlow]] using eq.symm
  refine ⟨z, z, ?_, ?_⟩
  · simp [budget, mixed, z, Path.endpoint, Path.defect]
  rw [ray, flowGram, mul_apply_eq_comp, adjoint_inner_right, real_inner_self_eq_norm_sq]
  simpa [estimate, correction, tested, z, Path.endpoint] using
    pow_pos (norm_pos_iff.mpr hn) 2

/-- The exact terminal weight of a defect against a reversed coefficient. -/
theorem moment_center (j k : ℕ) :
    moment j k center = center ^ (j + k + 1) *
      (j.factorial : ℝ) * k.factorial / (j + k + 1).factorial := by
  induction k generalizing j with
  | zero =>
    rw [moment, Nat.add_zero, Nat.factorial_succ, Nat.factorial_zero]
    push_cast
    have hj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    field_simp
  | succ k ih =>
    rw [moment, sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_add, ih,
      show j + 1 + k = j + (k + 1) by omega, Nat.factorial_succ j, Nat.factorial_succ k]
    push_cast
    field_simp

/-- Relative to separate integrated norm bounds, the two residuals pay
the reciprocal of a binomial coefficient for their time ordering. -/
theorem mixed_discount (j k : ℕ) :
    moment j (k + 1) center / (k + 1 : ℝ) =
      (center ^ (j + 1) / (j + 1 : ℝ)) * (center ^ (k + 1) / (k + 1 : ℝ)) /
        ((j + k + 2).choose (j + 1) : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial
    (show j + 1 ≤ j + k + 2 by omega)
  rw [show j + k + 2 - (j + 1) = k + 1 by omega] at h
  rw [moment_center, show j + (k + 1) + 1 = j + k + 2 by omega, ← h,
    Nat.factorial_succ j]
  have hj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hk : ((k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (k + 1).factorial_ne_zero
  have hc : ((j + k + 2).choose (j + 1) : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.choose_pos (show j + 1 ≤ j + k + 2 by omega)).ne'
  push_cast
  rw [show j + k + 2 = j + 1 + (k + 1) by omega, pow_add]
  field_simp

/-- A coarser bound uses just the two ordinary vector error budgets.
Only one factor of 1.026 is needed for the time between defects. -/
theorem budget_le_product :
    1.026 * budget p q x y center ≤ p.error B x * q.error (adjoint B) y := by
  have pair (j k : ℕ) : moment j (k + 1) center * (‖q.defect (adjoint B) k‖ / (k + 1 : ℝ)) ≤
      center ^ (j + 1) / (j + 1 : ℝ) *
        (center ^ (k + 1) * (‖q.defect (adjoint B) k‖ / (k + 1 : ℝ))) := by
    have hc : (1 : ℝ) ≤ ((j + k + 2).choose (j + 1) : ℝ) := by
      exact_mod_cast (Nat.choose_pos (show j + 1 ≤ j + k + 2 by omega))
    have ht : 0 < center := by norm_num [center]
    have h := (mixed_discount j k).trans_le (div_le_self (by positivity) hc)
    refine le_trans (le_of_eq ?_)
      ((mul_le_mul_of_nonneg_right h (norm_nonneg (q.defect (adjoint B) k))).trans_eq ?_)
    all_goals ring
  rw [Path.error, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [budget, mixed, add_mul, Finset.sum_mul]
  apply add_le_add le_rfl
  refine Finset.sum_le_sum fun j _ => ?_
  have h : moment j 0 center * ‖y - q.coeff 0‖ +
      (∑ k ∈ Finset.range (q.degree + 1),
        moment j (k + 1) center * (‖q.defect (adjoint B) k‖ / (k + 1 : ℝ))) ≤
      center ^ (j + 1) / (j + 1 : ℝ) *
        (‖y - q.coeff 0‖ + ∑ k ∈ Finset.range (q.degree + 1),
          center ^ (k + 1) * (‖q.defect (adjoint B) k‖ / (k + 1 : ℝ))) := by
    rw [moment, mul_add, Finset.mul_sum]
    exact add_le_add le_rfl (Finset.sum_le_sum fun k _ => pair j k)
  have bound := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1.026)) (norm_nonneg (p.defect B j))
  exact bound.trans_eq (by rw [Path.error]; ring)

namespace Finite

open PeakSeed

variable {ι : Type*} [Fintype ι] {F : Frame ι} {R : ℕ} (a : Pair F R) (v : ι → ℝ)

def defect (p : Series F R) (A : (ι → ℝ) → ι → ℝ) (j : ℕ) :=
  ((j : ℝ) + 1) • p.c (j + 1) + A (p.c j)

def value :=
  F.mass a.direct.value + 2 * (F.dot (v - a.direct.c 0) a.dual.value -
    tested a.direct.degree a.dual.degree
      (fun j k => F.dot (defect a.direct (Frame.forward F.table) j) (a.dual.c k)) center)

def radius :=
  mixed a.direct.degree a.dual.degree (F.length (v - a.direct.c 0))
    (F.length (a.direct.value - a.dual.c 0))
    (fun j => F.length (defect a.direct (Frame.forward F.table) j))
    (fun k => F.length (defect a.dual (F.backward F.table) k)) center

def lower := value a v - 2 * radius a v
def upper := value a v + 2 * radius a v + (a.direct.error (Frame.forward F.table) v) ^ 2

private theorem length_eq (w : ι → ℝ) : F.length w = ‖F.synth w‖ := by
  rw [Frame.length, ← Frame.norm_synth_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem dot_eq (u w : ι → ℝ) : F.dot u w = ⟪F.synth u, F.synth w⟫_ℝ :=
  (F.synth_inner u w).symm

variable (cover : F.Covers (R + 1))

include cover

private theorem direct_eq (j : ℕ) (hj : j ∈ Finset.range (a.direct.degree + 1)) :
    F.synth (defect a.direct (Frame.forward F.table) j) = a.direct.path.defect B j := by
  rw [defect, Frame.synth_add, Frame.synth_smul]
  exact congrArg (_ + ·) (Stencil.actions F cover _
    (a.direct.pad j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).1

private theorem dual_eq (k : ℕ) (hk : k ∈ Finset.range (a.dual.degree + 1)) :
    F.synth (defect a.dual (F.backward F.table) k) = a.dual.path.defect (adjoint B) k := by
  rw [defect, Frame.synth_add, Frame.synth_smul]
  exact congrArg (_ + ·) (Stencil.actions F cover _
    (a.dual.pad k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))).2

private theorem value_eq : value a v = estimate a.direct.path a.dual.path (F.synth v) := by
  rw [value, estimate, correction, ← Frame.norm_synth_sq, dot_eq, Frame.synth_sub,
    Series.value_eq, Series.value_eq]
  congr 3
  unfold tested
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k _ => ?_
  simp only [dot_eq, direct_eq a cover j hj]
  rfl

private theorem radius_eq :
    radius a v = budget a.direct.path a.dual.path (F.synth v) a.direct.path.endpoint center := by
  have eq (j : ℕ) (hj : j ∈ Finset.range (a.direct.degree + 1)) := direct_eq a cover j hj
  have eq' (k : ℕ) (hk : k ∈ Finset.range (a.dual.degree + 1)) := dual_eq a cover k hk
  simp +contextual only [radius, budget, mixed, length_eq, Frame.synth_sub,
    Series.value_eq, eq, eq']
  rfl

private theorem error_eq :
    a.direct.error (Frame.forward F.table) v = a.direct.path.error B (F.synth v) := by
  rw [Series.error, Path.error, length_eq, Frame.synth_sub]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [length_eq, ← direct_eq a cover j hj]
  rfl

/-- Only one halo is needed, including for the signed correction. The input
need not be normalized. The interval uses only finite series and the table. -/
theorem interval :
    ray candidateGram (F.synth v) center ∈ Set.Icc (lower a v) (upper a v) := by
  have h := F.deleted_synth v
  have eq : candidateGram center (F.synth v) = flowGram center (F.synth v) :=
    (candidate_gram_of_deleted center h.1 h.2).1
  rw [ray, eq, lower, upper, value_eq a v cover, radius_eq a v cover, error_eq a v cover]
  exact ray_interval _ _ _

/-- A lower certificate, for example the center field of OuterHeights.
It does not use a complement bound or a full Gram vector error. -/
theorem candidate_lower {H : ℝ} (nonzero : v ≠ 0)
    (test : H * F.mass v ≤ lower a v) : H ≤ candidateGainSq center := by
  refine le_of_mul_le_mul_right ?_ ((F.mass_pos_iff v).mpr nonzero)
  refine test.trans ((interval a v cover).1.trans ?_)
  rw [← F.norm_synth_sq]
  exact (candidateGram_edge center).1 _

/-- A strict upper certificate for the whole candidate sector. The coarser
vector budget is only used inside a square. The same pair supplies the
Rayleigh enclosure and the shifted residual, with no unit input required. -/
theorem candidate_upper {L : ℝ} (count : CenterCount) (gap : 0.966 < L)
    (test : (L - 0.966) * (upper a v - L * F.mass v) +
      (a.error v + F.length (a.dual.value - L • v)) ^ 2 < 0) :
    candidateGainSq center < L := by
  obtain ⟨w, hw, cap⟩ := count
  have h := F.deleted_synth v
  have eq : candidateGram center (F.synth v) = flowGram center (F.synth v) :=
    (candidate_gram_of_deleted center h.1 h.2).1
  have res : ‖candidateGram center (F.synth v) - L • F.synth v‖ ≤
      a.error v + F.length (a.dual.value - L • v) := by
    rw [eq, a.error_eq cover v, length_eq, Frame.synth_sub, Frame.synth_smul, Series.value_eq]
    exact (norm_sub_le_norm_sub_add_norm_sub _ a.pass.value _).trans
      (add_le_add (a.pass.bound _) le_rfl)
  have val := (interval a v cover).2
  rw [ray, candidateGram_form] at val
  apply HeightTest.bound
  refine ⟨gap, w, F.synth v, fun x hx => candidate_cap_of_deleted (by norm_num [center])
    hw.1 hw.2 (fun y hy fy => cap y ⟨hy, fy⟩) x hx, ?_⟩
  rw [Frame.norm_synth_sq]
  exact lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_sub val le_rfl) (sub_nonneg.mpr gap.le))
    (pow_le_pow_left₀ (norm_nonneg _) res 2)) test

end Finite
end
end Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.output' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.output

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.ray_interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.ray_interval

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.square_necessary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.square_necessary

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.moment_center' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.moment_center

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.mixed_discount' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.mixed_discount

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.budget_le_product' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.budget_le_product

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.Finite.interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.Finite.interval

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.Finite.candidate_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.Finite.candidate_lower

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.Finite.candidate_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.Finite.candidate_upper
