import Max.Hypotheses.PolyMax.Conditioned.Directional.Harmonic
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # A maximum principle on physical balls -/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional.Harm

open InnerProductSpace Laplacian Filter Topology Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {x y : Space} {R ε B : ℝ} {f : Space → ℝ}

private theorem second_nonpos {g d : ℝ → ℝ} {a : ℝ}
    (hm : IsLocalMax g 0) (hd : ∀ᶠ t in 𝓝 0, HasDerivAt g (d t) t)
    (hd' : HasDerivAt d a 0) : a ≤ 0 := by
  have eq : _root_.deriv g =ᶠ[𝓝 0] d := hd.mono fun _ h => h.deriv
  have e := eq.deriv_eq.trans hd'.deriv
  by_contra! pos
  have mn := isLocalMin_of_deriv_deriv_pos (e.symm ▸ pos : 0 < _root_.deriv (_root_.deriv g) 0)
    hm.deriv_eq_zero hd.self_of_nhds.continuousAt
  have const : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hm, mn] with z a b using le_antisymm a b
  have z := const.deriv.deriv_eq
  rw [e] at z
  exact pos.ne' (by simpa using z)

private theorem test (h : Harm f x) (hm : IsLocalMax (fun z => f z + ε * ‖z-y‖^2) x)
    (v : Space) (hv : ‖v‖ = 1) :
    fderiv ℝ (fderiv ℝ f) x v v + ε * (2 * 1) ≤ 0 := by
  let line (t : ℝ) := x + t • v
  have der (t : ℝ) : HasDerivAt line v t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add x
  have h0 : line 0 = x := by simp [line]
  rw [← h0] at hm
  apply second_nonpos (hm.comp_continuous (der 0).continuousAt)
    (d := fun t => fderiv ℝ f (line t) v + ε * (2 * ⟪line t - y,v⟫))
  · have he : ∀ᶠ t in 𝓝 0, Harm f (line t) :=
      (der 0).continuousAt.eventually (h0.symm ▸ h : Harm f (line 0)).eventually
    filter_upwards [he] with t ht
    exact ((ht.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (der t)).add
      (((der t).sub_const y).norm_sq.const_mul ε)
  have df := (h.smooth.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  rw [← h0] at df ⊢
  apply HasDerivAt.add
  · simpa only [map_zero, add_zero, Function.comp_apply] using! (df.hasFDerivAt.comp_hasDerivAt 0 (der 0)).clm_apply
      (hasDerivAt_const 0 v)
  simpa only [inner_zero_right, zero_add, real_inner_self_eq_norm_sq, hv, one_pow] using
    (((((der 0).sub_const y).inner ℝ (hasDerivAt_const 0 v))).const_mul 2).const_mul ε

private theorem no_max (h : Harm f x) (pos : 0 < ε) :
    ¬ IsLocalMax (fun z => f z + ε * ‖z-y‖^2) x := by
  intro hm
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have lt : (Δ f) x < 0 := by
    simp_rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f e, iteratedFDeriv_two_apply]
    apply Finset.sum_neg
    · intro i _
      change fderiv ℝ (fderiv ℝ f) x (e i) (e i) < 0
      linarith [test h hm (e i) (e.orthonormal.1 i)]
    exact Finset.univ_nonempty
  exact lt.ne h.lap

private theorem upper (hr : 0 < R) (h : ∀ z, dist x z ≤ R → Harm f z)
    (bdry : ∀ z, dist x z = R → f z ≤ B) (hy : dist x y ≤ R) : f y ≤ B := by
  by_contra! bad
  let ε := (f y - B) / (2 * R^2)
  have pos : 0 < ε := div_pos (by linarith) (by positivity)
  let g (z : Space) := f z + ε * ‖z-x‖^2
  have ct : ContinuousOn g (closedBall x R) := by
    intro z hz
    have hf := (h z (by rw [dist_comm]; exact mem_closedBall.mp hz)).smooth.continuousAt
    exact (hf.add (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).norm.pow 2)))
      |>.continuousWithinAt
  obtain ⟨w,hw,mx⟩ := (isCompact_closedBall x R).exists_isMaxOn
    ⟨x, mem_closedBall_self hr.le⟩ ct
  have le := mem_closedBall.mp hw
  rcases le.eq_or_lt with eq|lt
  · have e : ε * ‖w - x‖ ^ 2 = (f y - B)/2 := by
      rw [← dist_eq_norm,eq]
      unfold ε
      field_simp
    have a := mx (show y ∈ closedBall x R from mem_closedBall.mpr (dist_comm y x ▸ hy))
    change f y + ε * ‖y-x‖^2 ≤ f w + ε * ‖w-x‖^2 at a
    linarith [bdry w ((dist_comm x w).trans eq), mul_nonneg pos.le (sq_nonneg ‖y-x‖)]
  exact no_max (h w (by rw [dist_comm]; exact lt.le)) pos
    (mx.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball.mpr lt)))

/-- The absolute value attains its maximum over a closed ball on its boundary. -/
theorem maximum (hr : 0 < R) (h : ∀ z, dist x z ≤ R → Harm f z) :
    ∃ w, dist x w = R ∧ ∀ y, dist x y ≤ R → |f y| ≤ |f w| := by
  have ct : ContinuousOn (fun w => |f w|) (sphere x R) := by
    intro w hw
    exact (h w (by rw [dist_comm]; exact (mem_sphere.mp hw).le)).smooth.continuousAt.abs
      |>.continuousWithinAt
  obtain ⟨w,hw,mx⟩ := (isCompact_sphere x R).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hr.le) ct
  have b (z : Space) (hz : dist x z = R) : |f z| ≤ |f w| :=
    mx (mem_sphere.mpr ((dist_comm z x).trans hz))
  refine ⟨w, (dist_comm x w).trans (mem_sphere.mp hw), fun y hy => abs_le.mpr ⟨?_,?_⟩⟩
  · have a (z : Space) (hz : dist x z ≤ R) : Harm (-f) z :=
      ⟨(h z hz).smooth.neg, (h z hz).harmonic.neg⟩
    exact neg_le.mp (upper hr a (fun z hz => (neg_le_abs _).trans (b z hz)) hy)
  exact upper hr h (fun z hz => (le_abs_self _).trans (b z hz)) hy

end
end Max.Hypotheses.PolyMax.Conditioned.Directional.Harm
