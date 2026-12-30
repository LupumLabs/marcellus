import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Motion

/-! # Which fixed points attract linearly?

At a physical nondegenerate maximum every nonzero Euclidean vector is
strictly shortened by the differential of the section maximum map.
Conversely this shortening forces a strictly negative physical Hessian.
At a fixed point a direction with positive physical curvature must be
strictly lengthened. The norm used here is Euclidean in the site plane.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Attraction

open Motion Fixed Chart Plane Contact Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {x z w : Param}

/-- Strict shortening in every Euclidean direction. -/
def Shortens (D : Param →L[ℝ] Param) : Prop := ∀ v ≠ 0, normSq (D v) < normSq v

theorem dot_le (v w : Param) : 2 * dot v w ≤ normSq v + normSq w := by
  unfold dot normSq
  nlinarith only [sq_nonneg (v.1 - w.1), sq_nonneg (v.2 - w.2)]

theorem norm_eq (v : Param) : dot v v = normSq v := by simp [dot, normSq, sq]

variable (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
  (g : Graph p q x x)

include hp hq g

/-- The combination of two Hessian evaluations which controls radial displacement. -/
theorem curvature (v : Param) :
    Local.hess (physical p q) x v v ≤ lap (physical p q) x *
      (normSq v - dot v (fderiv ℝ (peak p q) x v)) := by
  let w := fderiv ℝ (peak p q) x v
  have h := Local.hess_nonpos (osc_smooth hp.plane (away g) q) g.2.2.1 (v - w)
  have huv : Local.hess (osc p q x) x v w = Local.hess (osc p q x) x w v :=
    ((osc_smooth hp.plane (away g) q).isSymmSndFDerivAt (by simp)).eq v w
  have hvv := critical_hess hp.plane (away g) g.1 (critical hp.plane g) v
  have hwv := derivative hp hq g v v
  rw [norm_eq] at hwv
  have hww := derivative hp hq g v w
  change _ ≤ _ * (normSq v - dot v w)
  unfold Local.hess at *
  simp only [map_sub, sub_apply] at h
  dsimp only [w] at h huv hww ⊢
  linarith only [h, huv, hvv, hwv, hww]

theorem expands {v : Param} (pos : 0 < Local.hess (physical p q) x v v) :
    normSq v < normSq (fderiv ℝ (peak p q) x v) := by
  have h := pos.trans_le (curvature hp hq g v)
  have e := neg_of_mul_pos_right h (trace_neg hp.plane g).le
  linarith only [e, dot_le v (fderiv ℝ (peak p q) x v)]

/-- Strict negative curvature in all directions makes the derivative a contraction. -/
theorem shortens (mx : Local.NondegenerateLocalMax (physical p q) x) :
    Shortens (fderiv ℝ (peak p q) x) := by
  intro v hv
  let w := fderiv ℝ (peak p q) x v
  change normSq w < normSq v
  by_cases hw : w = 0
  · rw [hw, show normSq 0 = 0 by simp [normSq]]
    exact normSq_pos hv
  have hn := Local.hess_neg (physical_smooth hp.plane (away g) q) mx w hw
  have hw' : Local.hess (osc p q x) x w w = lap (physical p q) x * dot v w :=
    derivative hp hq g v w
  rw [critical_hess hp.plane (away g) g.1 (critical hp.plane g)] at hw'
  have h₁ : lap (physical p q) x * dot v w < lap (physical p q) x * normSq w := by
    linarith only [hw', hn]
  have h₂ : normSq w < dot v w := by
    by_contra! hno
    exact h₁.not_ge (mul_le_mul_of_nonpos_left hno (trace_neg hp.plane g).le)
  linarith only [h₂, dot_le v w]

theorem maximum_iff :
    Local.NondegenerateLocalMax (physical p q) x ↔ Shortens (fderiv ℝ (peak p q) x) := by
  refine ⟨shortens hp hq g, fun h => ?_⟩
  refine (Local.nondegenerate_iff (physical_smooth hp.plane (away g) q)).mpr
    ⟨critical hp.plane g, fun v hv => ?_⟩
  apply (curvature hp hq g v).trans_lt
  apply mul_neg_of_neg_of_pos (trace_neg hp.plane g)
  linarith only [h v hv, dot_le v (fderiv ℝ (peak p q) x v)]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Attraction
