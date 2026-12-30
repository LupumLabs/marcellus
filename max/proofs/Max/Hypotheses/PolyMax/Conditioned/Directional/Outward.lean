import Max.Hypotheses.PolyMax.Index.Degree
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Robust zeros with independent linear output coordinates

Each ball admits its own invertible output transformation. The global
map being perturbed is the same on every ball. An outward collar
suffices by the signed count for compact perturbations of the identity.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open Filter Topology Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {R : ℝ} {x : Space} {F G : Space → Space}

private theorem outward_zero (smooth : ContDiff ℝ 2 F) (pos : 0 < R)
    (out : ∀ y, R/2 ≤ ‖y‖ → ‖y‖ ≤ R → 0 < ⟪y,F y⟫) :
    ∃ y, ‖y‖ ≤ R ∧ F y = 0 := by
  let b : ContDiffBump (0 : Space) := ⟨R/2, R, by positivity, by linarith⟩
  let g := (b : Space → ℝ) • (F - id) + id
  have support : HasCompactSupport (g - id) := by
    rw [show g - id = (b : Space → ℝ) • (F - id) by unfold g; rw [add_sub_cancel_right]]
    exact b.hasCompactSupport.smul_right
  have gd : ContDiff ℝ 2 g :=
    ((b.contDiff (n := 2)).smul (smooth.sub contDiff_id)).add contDiff_id
  by_contra! no
  have empty (y : Space) : y ∈ (∅ : Finset Space) ↔ g y = 0 := by
    simp only [Finset.notMem_empty, false_iff]
    by_cases hy : ‖y‖ < R/2
    · have e : b y = 1 := b.one_of_mem_closedBall (by simpa [b] using hy.le)
      simpa [g,e] using no y (by linarith)
    by_cases hy' : ‖y‖ ≤ R
    · have hx := out y (not_lt.mp hy) hy'
      have hn := sq_pos_of_pos (show 0 < ‖y‖ by linarith)
      have gt : 0 < ⟪y,g y⟫ := by
        change 0 < ⟪y,b y • (F y - y) + y⟫
        rw [inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
        by_cases h : b y = 1
        · simpa [h] using hx
        have lt : b y < 1 := lt_of_le_of_ne b.le_one h
        nlinarith [mul_nonneg (b.nonneg' y) hx.le, mul_pos (sub_pos.mpr lt) hn]
      exact fun e => by simp [e] at gt
    have e : b y = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.mp hy').le)
    simpa [g,e] using norm_pos_iff.mp (show 0 < ‖y‖ by linarith)
  simpa using Index.signed_count gd support ∅ empty (by simp)

/-- A fixed perturbation direction preserves at least one zero for all
sufficiently small perturbations, with no regularity of the old zeros. -/
theorem eventually_zero (sF : ContDiff ℝ 2 F) (sG : ContDiff ℝ 2 G) (pos : 0 < R)
    (A : Space →L[ℝ] Space) (inj : Function.Injective A)
    (out : ∀ y, R/2 ≤ dist x y → dist x y ≤ R → 0 < ⟪y-x,A (F y)⟫) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ y, dist x y ≤ R ∧ F y + t • G y = 0 := by
  let φ (t : ℝ) (v : Space) := A (F (x+v) + t • G (x+v))
  let S := closedBall (0 : Space) R \ ball 0 (R/2)
  have compact : IsCompact S := (isCompact_closedBall _ _).diff isOpen_ball
  have all : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v ∈ S, 0 < ⟪v,φ t v⟫ := by
    apply compact.eventually_forall_of_forall_eventually
    intro v hv
    have a : R/2 ≤ dist x (x+v) := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
      simpa using hv.2
    have b : dist x (x+v) ≤ R := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
      simpa using hv.1
    have c : Continuous (fun p : ℝ × Space => ⟪p.2,φ p.1 p.2⟫) := by
      have hf := sF.continuous
      have hg := sG.continuous
      unfold φ
      fun_prop
    exact (c.tendsto (0,v)).eventually (lt_mem_nhds (by simpa [φ] using out _ a b))
  filter_upwards [all] with t ht
  have sm : ContDiff ℝ 2 (φ t) := by unfold φ; fun_prop
  obtain ⟨v,hv,e⟩ := outward_zero sm pos (fun v l u => ht v ⟨by simpa using u,by simpa using l⟩)
  refine ⟨x+v,?_,inj (e.trans (map_zero _).symm)⟩
  rwa [dist_comm,dist_eq_norm,add_sub_cancel_left]

end
end Max.Hypotheses.PolyMax.Conditioned.Directional
