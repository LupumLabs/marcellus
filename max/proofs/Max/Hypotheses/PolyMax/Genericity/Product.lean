import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The squared field times the fourth powers of all distances

At a pole the corresponding distance cancels the singularity with zero
first derivative. At a farthest site the product of the other factors
increases to first order in the outward direction.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Filter Topology Asymptotics Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space}

private theorem pole_norm_extension (hp : Function.Injective p) (q : ι → ℝ) (i : ι) :
    ∃ g : Space → ℝ, g (p i) = ‖q i‖ ∧ HasFDerivAt g (0 : Space →L[ℝ] ℝ) (p i) ∧
      ∀ x, x ≠ p i → g x = ‖field p q x‖ * dist x (p i) ^ 2 := by
  classical
  let term (j : ι) (x : Space) := weight p q x j • (x - p j)
  let rest (x : Space) := ∑ j ∈ univ.erase i, term j x
  have cont : ContinuousAt rest (p i) := by
    apply tendsto_finsetSum (f := term)
    intro j hj
    have ne := dist_ne_zero.mpr (hp.ne (mem_erase.mp hj).1.symm)
    have hd : Continuous (fun x => dist x (p j)) := continuous_id.dist continuous_const
    exact (continuousAt_const.div (hd.continuousAt.pow 3) (pow_ne_zero 3 ne)).smul
      (continuousAt_id.sub continuousAt_const)
  let A (x : Space) := if x = p i then ‖q i‖ else ‖field p q x‖ * dist x (p i) ^ 2
  have center : A (p i) = ‖q i‖ := if_pos rfl
  have bound (x : Space) : |A x - A (p i)| ≤ ‖rest x‖ * dist x (p i) ^ 2 := by
    by_cases e : x = p i
    · simp [e]
    have scaled : ‖term i x‖ * dist x (p i) ^ 2 = ‖q i‖ := by
      have hn := dist_ne_zero.mpr e
      rw [show term i x = weight p q x i • (x - p i) from rfl, norm_smul,
        ← dist_eq_norm, weight, norm_div, norm_pow, Real.norm_of_nonneg dist_nonneg]
      field_simp
    have split : rest x + term i x = field p q x :=
      sum_erase_add univ (fun j => term j x) (mem_univ i)
    rw [center, show A x = ‖field p q x‖ * dist x (p i) ^ 2 from if_neg e, ← scaled,
      ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (dist x (p i)))]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [← split, add_sub_cancel_right] using abs_norm_sub_norm_le (field p q x) (term i x)
  have hA : HasFDerivAt A (0 : Space →L[ℝ] ℝ) (p i) := by
    apply HasFDerivAt.of_isLittleO
    refine IsLittleO.of_bound fun ε hε => ?_
    have hd : Continuous (fun x => dist x (p i)) := continuous_id.dist continuous_const
    have small := (cont.norm.mul hd.continuousAt).eventually
      (gt_mem_nhds (show ‖rest (p i)‖ * dist (p i) (p i) < ε by simpa using hε))
    filter_upwards [small] with x hx
    rw [zero_apply, sub_zero, Real.norm_eq_abs, ← dist_eq_norm]
    refine (bound x).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx.le dist_nonneg
  exact ⟨A, center, hA, fun _ hx => if_neg hx⟩

/-- After removing a site's radial term, the field magnitude has
no inverse-distance correction. -/
theorem tendsto_pole_remainder (hp : Function.Injective p) (q : ι → ℝ) (i : ι) :
    Tendsto (fun x => dist x (p i) * ‖field p q x‖ - |q i| / dist x (p i))
      (𝓝[≠] (p i)) (𝓝 0) := by
  obtain ⟨A, center, hA, eq⟩ := pole_norm_extension hp q i
  have t := hA.isLittleO.norm_right.tendsto_div_nhds_zero
  apply (t.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [eq x hx, center, Real.norm_eq_abs, zero_apply, sub_zero, ← dist_eq_norm]
  have := dist_ne_zero.mpr (show x ≠ p i from hx)
  field_simp

private theorem pole_extension (hp : Function.Injective p) (q : ι → ℝ) (i : ι) :
    ∃ g : Space → ℝ, g (p i) = q i ^ 2 ∧ HasFDerivAt g (0 : Space →L[ℝ] ℝ) (p i) ∧
      ∀ x, x ≠ p i → g x = ‖field p q x‖ ^ 2 * dist x (p i) ^ 4 := by
  obtain ⟨A, center, hA, eq⟩ := pole_norm_extension hp q i
  refine ⟨fun x => A x ^ 2, by simp [center], ?_, fun x hx => ?_⟩
  · simpa using hA.pow 2
  · simp only [eq x hx, mul_pow, ← pow_mul]

/-- Removing the fourth-order pole gives a limit independent of direction. -/
theorem tendsto_pole_factor (hp : Function.Injective p) (q : ι → ℝ) (i : ι) :
    Tendsto (fun x => ‖field p q x‖ ^ 2 * dist x (p i) ^ 4)
      (𝓝[≠] (p i)) (𝓝 (q i ^ 2)) := by
  obtain ⟨g, center, d, eq⟩ := pole_extension hp q i
  rw [← center]
  exact (d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (by filter_upwards [self_mem_nhdsWithin] with x hx using eq x hx)

private theorem outward_distance {u v : Space} (ne : u ≠ v) (le : ‖v‖ ≤ ‖u‖) :
    ∃ L : Space →L[ℝ] ℝ, HasFDerivAt (fun x => dist x v ^ 4) L u ∧ 0 < L u := by
  have pos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))
  have proj : 0 < ⟪u - v, u⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm u v]
    have h := pow_le_pow_left₀ (norm_nonneg _) le 2
    rw [norm_sub_sq_real] at pos
    linarith
  have der := (((hasFDerivAt_id (𝕜 := ℝ) u).sub_const v).norm_sq).pow 2
  simp only [← pow_mul, id_eq] at der
  simp only [dist_eq_norm]
  refine ⟨_, der, ?_⟩
  simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply]
  positivity

private theorem outward_product [DecidableEq ι] [Nontrivial ι]
    (hp : Function.Injective p) (i : ι) (far : ∀ j, ‖p j‖ ≤ ‖p i‖) :
    ∃ L : Space →L[ℝ] ℝ, HasFDerivAt (fun x => ∏ j ∈ univ.erase i, dist x (p j) ^ 4)
      L (p i) ∧ 0 < L (p i) := by
  let S := univ.erase i
  have ne (j) (hj : j ∈ S) := hp.ne (mem_erase.mp hj).1.symm
  let f (j) (x : Space) := dist x (p j) ^ 4
  let d (j) := fderiv ℝ (f j) (p i)
  have hd (j) (hj : j ∈ S) : HasFDerivAt (f j) (d j) (p i) ∧ 0 < d j (p i) := by
    obtain ⟨L, der, pos⟩ := outward_distance (ne j hj) (far j)
    have e : d j = L := der.fderiv
    rw [e]
    exact ⟨der, pos⟩
  refine ⟨_, HasFDerivAt.finsetProd (u := S) (fun j hj => (hd j hj).1), ?_⟩
  rw [_root_.sum_apply]
  refine Finset.sum_pos (fun j hj => ?_) ((erase_nonempty (mem_univ i)).mpr univ_nontrivial)
  rw [smul_apply, smul_eq_mul]
  exact mul_pos (Finset.prod_pos fun l hl =>
    pow_pos (dist_pos.mpr (ne l (mem_erase.mp hl).2)) _) (hd j hj).2

theorem eventually_off_poles (hp : Function.Injective p) (i : ι) : ∀ᶠ x in 𝓝[≠] p i, ∀ j, x ≠ p j := by
  refine eventually_all.mpr fun j => ?_
  by_cases e : j = i
  · subst j
    exact self_mem_nhdsWithin
  exact (isOpen_ne.eventually_mem (hp.ne (Ne.symm e))).filter_mono nhdsWithin_le_nhds

/-- A farthest site witnesses nonconstancy through the derivative of the
continuous extension there. All charges may have either sign. -/
theorem regularized_product_nonconstant {ι : Type*} [Fintype ι] [Nontrivial ι]
    {p : ι → Space} {q : ι → ℝ}
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (C : ℝ) :
    ∃ x : Space, (∀ i, x ≠ p i) ∧ ‖field p q x‖ ^ 2 * ∏ i, dist x (p i) ^ 4 ≠ C := by
  classical
  obtain ⟨i, _, far⟩ := univ.exists_max_image (fun j => ‖p j‖) univ_nonempty
  obtain ⟨g, center, dg, eq⟩ := pole_extension hp q i
  obtain ⟨L, dL, pos⟩ := outward_product hp i fun j => far j (mem_univ j)
  have der := dg.fun_mul dL
  by_contra! constant
  have away := eventually_off_poles hp i
  have flat : (fun x => g x * ∏ j ∈ univ.erase i, dist x (p j) ^ 4) =ᶠ[𝓝 (p i)] fun _ => C := by
    apply (der.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp
    filter_upwards [away] with x hx
    rw [eq x (hx i), mul_assoc,
      univ.mul_prod_erase (fun j => dist x (p j) ^ 4) (mem_univ i)]
    exact constant x hx
  have z := der.unique ((hasFDerivAt_const C (p i)).congr_of_eventuallyEq flat)
  rw [center, smul_zero, add_zero] at z
  have h : 0 < (q i ^ 2 • L) (p i) := by
    rw [smul_apply, smul_eq_mul]
    exact mul_pos (sq_pos_of_ne_zero (hq i)) pos
  rw [z, zero_apply] at h
  exact lt_irrefl _ h

end
end Max.Hypotheses.PolyMax
