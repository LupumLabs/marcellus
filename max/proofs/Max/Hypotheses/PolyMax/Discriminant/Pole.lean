import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.Electrostatics.CoulombDerivative
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp

/-! # The physical Jacobian determinant near a pole

After multiplying the Jacobian by the cube of the distance, the pole
contributes a rank-one perturbation of a scalar map. All other terms
vanish in the limit. The determinant of the leading map is independent
of direction, giving a full punctured limit.
-/

namespace Max.Hypotheses.PolyMax.Discriminant

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private theorem det_update (u : Space) (f : Space →L[ℝ] ℝ) :
    (ContinuousLinearMap.id ℝ Space + f.smulRight u).det = 1 + f u := by
  let e := PiLp.basisFun 2 ℝ (Fin 3)
  let A := ContinuousLinearMap.id ℝ Space + f.smulRight u
  have eq : LinearMap.toMatrix e e A.toLinearMap =
      1 + Matrix.replicateCol Unit (fun i => e.repr u i) *
        Matrix.replicateRow Unit (fun j => f (e j)) := by
    ext i j
    simp [LinearMap.toMatrix_apply, A, Matrix.one_apply, Matrix.mul_apply,
      Finsupp.single_apply, mul_comm, eq_comm]
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix e, eq, Matrix.det_one_add_replicateCol_mul_replicateRow,
    dotProduct]
  congr 1
  calc
    ∑ j, f (e j) * e.repr u j = f (∑ j, e.repr u j • e j) := by
      rw [map_sum]
      simp [mul_comm]
    _ = f u := by rw [e.sum_repr]

private def principal (c : ℝ) (u : Space) : Space →L[ℝ] Space :=
  c • (ContinuousLinearMap.id ℝ Space + ((-3 : ℝ) • innerSL ℝ u).smulRight u)

private theorem principal_det (c : ℝ) {u : Space} (hu : ‖u‖ = 1) :
    (principal c u).det = -2 * c ^ 3 := by
  let f := (-3 : ℝ) • innerSL ℝ u
  let A := ContinuousLinearMap.id ℝ Space + f.smulRight u
  change LinearMap.det (c • A.toLinearMap) = _
  rw [LinearMap.det_smul, show Module.finrank ℝ Space = 3 by simp [Space]]
  change c ^ 3 * (ContinuousLinearMap.id ℝ Space + f.smulRight u).det = _
  rw [det_update]
  simp [f, hu]
  ring

/-- The collapsed configuration is a monopole. -/
theorem collapsed_det {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) {u : Space}
    (hu : ‖u‖ = 1) :
    (jacobian ((0:ℝ) • p) q u).det = -2 * (∑ i, q i) ^ 3 := by
  have eq : jacobian ((0:ℝ) • p) q u = principal (∑ i, q i) u := by
    ext v
    simp [principal, jacobian_apply, Finset.sum_add_distrib, Finset.sum_mul,
      hu, smul_add, smul_smul, sub_eq_add_neg,
      mul_assoc, mul_comm, mul_left_comm]
    simp only [← Finset.sum_mul]
    ring
  rw [eq, principal_det _ hu]

private def term (c : ℝ) (v : Space) : Space →L[ℝ] Space :=
  (c / ‖v‖ ^ 3) • ContinuousLinearMap.id ℝ Space -
    (3 * c / ‖v‖ ^ 5) • (innerSL ℝ v).smulRight v

private theorem term_cont (c : ℝ) {v : Space} (hv : v ≠ 0) : ContinuousAt (term c) v := by
  let B := ContinuousLinearMap.smulRightL ℝ Space Space
  have ct : ContinuousAt (fun w => B (innerSL ℝ w) w) v :=
    (B.continuous.comp (innerSL ℝ).continuous).continuousAt.clm_apply continuousAt_id
  exact ((continuousAt_const.div (continuousAt_id.norm.pow 3)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))).smul continuousAt_const).sub
    ((continuousAt_const.div (continuousAt_id.norm.pow 5)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))).smul ct)

private theorem term_scale (c : ℝ) {v : Space} (hv : v ≠ 0) :
    ‖v‖ ^ 3 • term c v = principal c (NormedSpace.normalize v) := by
  have ne := norm_ne_zero_iff.mpr hv
  ext w : 1
  simp only [term, principal, NormedSpace.normalize, smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_smul_left, smul_sub, smul_add, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 1
  · congr 1
    field_simp
  · congr 1
    field_simp

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

private def rest (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :=
  ∑ j ∈ Finset.univ.erase i, term (q j) (x - p j)

private theorem rest_cont (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n) :
    ContinuousAt (rest p q i) (p i) := by
  apply tendsto_finsetSum (f := fun j x => term (q j) (x - p j))
    (a := fun j => term (q j) (p i - p j))
  intro j hj
  have ne := hp.ne (Finset.mem_erase.mp hj).1.symm
  exact ((term_cont (q j) (sub_ne_zero.mpr ne)).comp (f := fun x => x - p j)
    (continuousAt_id.sub continuousAt_const)).tendsto

private theorem rescale (i : Fin n) {x : Space} (off : ∀ j, x ≠ p j) :
    dist x (p i) ^ 9 * (fderiv ℝ (field p q) x).det =
      (principal (q i) (NormedSpace.normalize (x - p i)) +
        dist x (p i) ^ 3 • rest p q i x).det := by
  have split : jacobian p q x = term (q i) (x - p i) + rest p q i x := by
    rw [jacobian, ← Finset.univ.add_sum_erase _ (Finset.mem_univ i)]
    simp only [weight, dist_eq_norm, term, rest]
  rw [fderiv_field off, split, ← term_scale (q i) (sub_ne_zero.mpr (off i)), dist_eq_norm,
    ← smul_add (‖x - p i‖ ^ 3) (term (q i) (x-p i)) (rest p q i x)]
  let A := term (q i) (x - p i) + rest p q i x
  change _ = LinearMap.det (‖x - p i‖ ^ 3 • A.toLinearMap)
  rw [LinearMap.det_smul, show Module.finrank ℝ Space = 3 by simp [Space], ← pow_mul]

private theorem uniform (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n)
    {S : Set ℝ} (hs : S ∈ 𝓝 (-2 * q i ^ 3)) :
    ∀ᶠ x in 𝓝 (p i), ∀ u ∈ Metric.sphere (0:Space) 1,
      (principal (q i) u + dist x (p i) ^ 3 • rest p q i x).det ∈ S := by
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro u hu
  let B := ContinuousLinearMap.smulRightL ℝ Space Space
  have c : Continuous (principal (q i)) := by
    have b := (B.continuous.comp (continuous_const.smul (innerSL ℝ).continuous :
      Continuous (fun w : Space => (-3:ℝ) • innerSL ℝ w))).clm_apply continuous_id
    exact continuous_const.smul (continuous_const.add b)
  have cr : ContinuousAt (fun z : Space × Space => rest p q i z.1) (p i,u) :=
    (rest_cont hp q i).comp (f := Prod.fst) (x := (p i,u)) continuousAt_fst
  have ct : ContinuousAt (fun z : Space × Space =>
      (principal (q i) z.2 + dist z.1 (p i) ^ 3 • rest p q i z.1).det) (p i,u) :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((c.comp continuous_snd).continuousAt.add
        (((continuousAt_fst.dist continuousAt_const).pow 3).smul cr))
  apply ct.eventually
  simpa [principal_det (q i) (u := u) (by simpa using hu),zero_smul ℝ (rest p q i (p i))] using hs

/-- The normalized determinant tends to the same value from every direction. -/
theorem pole_limit (hp : Function.Injective p) (i : Fin n) :
    Tendsto (fun x => dist x (p i) ^ 9 * (fderiv ℝ (field p q) x).det)
      (𝓝[≠] (p i)) (𝓝 (-2 * q i ^ 3)) := by
  have away : ∀ᶠ x in 𝓝[≠] (p i), ∀ j, x ≠ p j := by
    apply eventually_all.mpr
    intro j
    by_cases e : i = j
    · subst j
      exact self_mem_nhdsWithin
    exact (eventually_ne_nhds (hp.ne e)).filter_mono nhdsWithin_le_nhds
  apply tendsto_def.mpr
  intro S hs
  filter_upwards [away,(uniform hp q i hs).filter_mono nhdsWithin_le_nhds] with x off h
  rw [Set.mem_preimage, rescale i off]
  exact h _ (by rw [Metric.mem_sphere, dist_zero_right,
    NormedSpace.norm_normalize (sub_ne_zero.mpr (off i))])

/-- Near a nonzero site the determinant has the opposite sign to its strength. -/
theorem pole (hp : Function.Injective p) (i : Fin n) (hi : q i ≠ 0) :
    ∀ᶠ x in 𝓝[≠] (p i), (fderiv ℝ (field p q) x).det * q i < 0 := by
  have lim := (pole_limit hp i (q := q)).mul_const (q i)
  have neg : -2 * q i ^ 3 * q i < 0 := by
    rw [mul_assoc, ← pow_succ]
    rw [show 3 + 1 = 2 * 2 by decide, pow_mul]
    exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero (pow_ne_zero _ hi))
  filter_upwards [lim.eventually (gt_mem_nhds neg)] with x hx
  rw [mul_assoc] at hx
  exact neg_of_mul_neg_right hx (by positivity)

end
end Max.Hypotheses.PolyMax.Discriminant
