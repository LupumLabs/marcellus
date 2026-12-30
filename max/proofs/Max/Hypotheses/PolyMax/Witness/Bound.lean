import Max.Hypotheses.PolyMax.Witness.Diagonal
import Max.Hypotheses.PolyMax.Witness.Probes

/-! # A uniform derivative bound from rationally testable inequalities -/

namespace Max.Hypotheses.PolyMax.Witness

open Lift Metric

set_option autoImplicit false
noncomputable section

variable {σ : Type*} [Fintype σ]

def rows (L : σ → σ → ℝ) : (σ → ℝ) →L[ℝ] (σ → ℝ) :=
  (Matrix.of L).mulVecLin.toContinuousLinearMap

theorem rows_apply (L : σ → σ → ℝ) (x : σ → ℝ) : rows L x = applyRows L x := rfl

private theorem bound_of_probes [Nonempty σ] [DecidableEq σ] {x z : σ → ℝ} {r : ℝ}
    (hr : 0 < r) (hz : z ∈ closedBall x r) (f : (σ → ℝ) → σ → ℝ)
    (aff : ∀ u v (t : ℝ), f (mix t u v) = mix t (f u) (f v))
    (samples : ∀ a, ‖f (probe x r a)‖ ≤ 1/2) : ‖f z‖ ≤ 1/2 := by
  refine mem_of_probes (S := {y | ‖f y‖ ≤ 1/2}) ?_ hr samples hz
  intro u hu v hv a b ha hb hab
  change ‖f u‖ ≤ 1/2 at hu
  change ‖f v‖ ≤ 1/2 at hv
  change ‖f (a • u + b • v)‖ ≤ 1/2
  have eq : f (a • u + b • v) = a • f u + b • f v := by
    simpa only [mix, show (1:ℝ) - a = b by linarith] using aff u v a
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  nlinarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]

omit [Fintype σ] in
private theorem mix_defect (A : (σ → ℝ) →L[ℝ] (σ → ℝ)) (d u v : σ → ℝ) (t : ℝ) :
    d - A (mix t u v) = mix t (d - A u) (d - A v) := by
  rw [mix, mix, map_add, map_smul, map_smul]
  module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → Fin 3 → ℝ} {q : ι → ℝ}
  {B : Box (Coord ι) ℝ}

private theorem Passes.position (test : Passes p q B)
    {z : Coord ι → ℝ} (hz : z ∈ closedBall B.center B.radius) (d : Coord ι × Bool) :
    ‖defect p q B.left z z z (probe 0 1 d)‖ ≤ 1/2 := by
  let v := probe (0 : Coord ι → ℝ) 1 d
  let A := rows B.left
  let F := fun a b c => v - A (polar p q a b c v)
  refine bound_of_probes test.1 hz (fun a => F a z z) ?_ (fun a => ?_)
  · intro u w t
    simp only [F, polar_first, mix_defect]
  let y := probe B.center B.radius a
  refine bound_of_probes test.1 hz (fun b => F y b z) ?_ (fun b => ?_)
  · intro u w t
    simp only [F, polar_second, mix_defect]
  let u := probe B.center B.radius b
  refine bound_of_probes test.1 hz (F y u) ?_ (fun c => ?_)
  · intro s w t
    simp only [F, polar_third, mix_defect]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |defect p q B.left y u (probe B.center B.radius c) v i| ≤ 1/2
  have h := test.2.2.2 a b c d i
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr h.le

theorem Passes.derivative (test : Passes p q B)
    (z : Coord ι → ℝ) (hz : z ∈ closedBall B.center B.radius) (v : Coord ι → ℝ) :
    ‖v - rows B.left (fderiv ℝ (system p q) z v)‖ ≤ (1/2 : ℝ) * ‖v‖ := by
  let M := ContinuousLinearMap.id ℝ (Coord ι → ℝ) - (rows B.left).comp (fderiv ℝ (system p q) z)
  have unit (w : Coord ι → ℝ) (hw : ‖w‖ ≤ 1) : ‖M w‖ ≤ 1/2 := by
    have ball : w ∈ closedBall 0 1 := by simpa using hw
    refine bound_of_probes zero_lt_one ball M (by intros; simp [mix]) fun d => ?_
    have est := test.position hz d
    rw [defect, polar_diagonal] at est
    exact est
  change ‖M v‖ ≤ _
  by_cases e : v = 0
  · simp [e]
  have pos := norm_pos_iff.mpr e
  have bd := unit (‖v‖⁻¹ • v) (by simp [norm_smul, pos.ne'])
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div] at bd
  exact (div_le_iff₀ pos).mp bd

end
end Max.Hypotheses.PolyMax.Witness
