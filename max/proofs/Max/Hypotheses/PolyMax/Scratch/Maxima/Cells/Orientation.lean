import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Motion

/-! # Signed Jacobian at a fixed point

The determinant of the differential of the residual x − peak(x) is the
physical Hessian determinant divided by the section Hessian determinant.
The denominator is positive. The numerator distinguishes genuine maxima,
saddles with negative definite shifted Hessian, and singular fixed points.
All coordinates refer to the original site plane.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Orientation

open Motion Fixed Chart Plane Contact Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {x z w : Param}

def a : Param := (1, 0)
def b : Param := (0, 1)

def area (v w : Param) : ℝ := v.1 * w.2 - v.2 * w.1

def jac (D : Param →L[ℝ] Param) : ℝ := area (D a) (D b)

def row (f : Param → ℝ) (x v : Param) : Param :=
  (Local.hess f x v a, Local.hess f x v b)

def det (f : Param → ℝ) (x : Param) : ℝ := area (row f x a) (row f x b)

theorem decompose (v : Param) : v = v.1 • a + v.2 • b := by
  ext <;> simp [a, b]

variable {f : Param → ℝ}

theorem entries (f : Param → ℝ) (x v w : Param) :
    Local.hess f x v w =
      v.1 * w.1 * Local.hess f x a a + v.1 * w.2 * Local.hess f x a b +
      v.2 * w.1 * Local.hess f x b a + v.2 * w.2 * Local.hess f x b b := by
  conv => lhs; rw [decompose v, decompose w]
  simp only [Local.hess, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

theorem rows (f : Param → ℝ) (x v w : Param) :
    area (row f x v) (row f x w) = area v w * det f x := by
  have h (s : Param) : row f x s = s.1 • row f x a + s.2 • row f x b := by
    conv => lhs; rw [decompose s]
    ext <;> simp [row, Local.hess, add_apply, smul_apply]
  rw [h v, h w]
  simp [area, det]
  ring

theorem norm_identity (hs : ContDiffAt ℝ 2 f x) (v : Param) :
    lap f x * Local.hess f x v v = normSq (row f x v) + det f x * normSq v := by
  have h : Local.hess f x b a = Local.hess f x a b :=
    (hs.isSymmSndFDerivAt (by simp)).eq b a
  unfold lap
  change (Local.hess f x a a + Local.hess f x b b) * _ = _
  simp only [row, normSq, det, area]
  rw [entries f x v v, entries f x v a, entries f x v b, h]
  simp only [a, b]
  ring

/-- The cofactor columns test both determinant signs using the trace. -/
theorem test (hs : ContDiffAt ℝ 2 f x) (lt : lap f x < 0) :
    ∃ v, v ≠ 0 ∧ ∃ c : ℝ, c < 0 ∧ Local.hess f x v v = c * det f x := by
  have h : Local.hess f x b a = Local.hess f x a b :=
    (hs.isSymmSndFDerivAt (by simp)).eq b a
  change Local.hess f x a a + Local.hess f x b b < 0 at lt
  by_cases ha : Local.hess f x a a < 0
  · refine ⟨(-Local.hess f x a b, Local.hess f x a a), fun e =>
      ha.ne (congrArg Prod.snd e), _, ha, ?_⟩
    rw [entries]
    simp only [det, area, row, h]
    ring
  have hb : Local.hess f x b b < 0 := by linarith
  refine ⟨(Local.hess f x b b, -Local.hess f x a b), fun e =>
    hb.ne (congrArg Prod.fst e), _, hb, ?_⟩
  rw [entries]
  simp only [det, area, row, h]
  ring

theorem pos_iff (hs : ContDiffAt ℝ 2 f x) (lt : lap f x < 0) :
    0 < det f x ↔ ∀ v ≠ 0, Local.hess f x v v < 0 := by
  constructor
  · intro h v hv
    have he := norm_identity hs v
    have hn : 0 ≤ normSq (row f x v) := by unfold normSq; positivity
    exact neg_of_mul_pos_right (he.symm ▸ add_pos_of_nonneg_of_pos hn
      (mul_pos h (normSq_pos hv))) lt.le
  intro h
  obtain ⟨v, hv, c, hc, he⟩ := test hs lt
  by_contra! hd
  exact (h v hv).not_ge (he.symm ▸ mul_nonneg_of_nonpos_of_nonpos hc.le hd)

theorem neg_iff (hs : ContDiffAt ℝ 2 f x) (lt : lap f x < 0) :
    det f x < 0 ↔ ∃ v, 0 < Local.hess f x v v := by
  constructor
  · intro hd
    obtain ⟨v, _, c, hc, he⟩ := test hs lt
    exact ⟨v, he.symm ▸ mul_pos_of_neg_of_neg hc hd⟩
  rintro ⟨v, hv⟩
  have h := mul_neg_of_neg_of_pos lt hv
  rw [norm_identity hs] at h
  by_contra! hd
  exact h.not_ge (add_nonneg (by unfold normSq; positivity)
    (mul_nonneg hd (by unfold normSq; positivity)))

theorem denominator (hp : ∀ i, p i 2 = 0) (g : Graph p q x x) :
    0 < det (osc p q x) x := by
  have hs := osc_smooth hp (away g) q
  have h := Local.hess_neg hs g.2.2
  exact (pos_iff hs (add_neg (h (1, 0) (by simp)) (h (0, 1) (by simp)))).mpr h

def residual (p : Fin n → Space) (q : Fin n → ℝ) (x : Param) := x - peak p q x

variable (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
  (g : Graph p q x x)

include hp hq g

theorem ratio :
    jac (fderiv ℝ (residual p q) x) = det (physical p q) x / det (osc p q x) x := by
  let D := fderiv ℝ (residual p q) x
  have d : ∀ v, D v = v - fderiv ℝ (peak p q) x v := by
    intro v
    have dp := (smooth_peak hp hq (q := q) (x := x) ⟨x, g⟩).differentiableAt one_ne_zero
    unfold D residual
    rw [show (fun z => z - peak p q z) = id - peak p q from rfl, fderiv_sub
      (differentiableAt_id) dp, fderiv_id]
    rfl
  have h (v : Param) : row (osc p q x) x (D v) = row (physical p q) x v := by
    simp only [row, d, Local.hess, displacement hp hq g]
  apply (eq_div_iff (denominator hp.plane g).ne').mpr
  change area (D a) (D b) * det (osc p q x) x = _
  rw [← rows, h, h]
  rfl

theorem maximum :
    0 < jac (fderiv ℝ (residual p q) x) ↔ Local.NondegenerateLocalMax (physical p q) x := by
  have hs := physical_smooth hp.plane (away g) q
  rw [ratio hp hq g, lt_div_iff₀ (denominator hp.plane g), zero_mul,
    pos_iff hs (trace_neg hp.plane g), Local.nondegenerate_iff hs, and_iff_right
    (critical hp.plane g)]

theorem saddle :
    jac (fderiv ℝ (residual p q) x) < 0 ↔ ∃ v, 0 < Local.hess (physical p q) x v v := by
  rw [ratio hp hq g, div_lt_iff₀ (denominator hp.plane g), zero_mul,
    neg_iff (physical_smooth hp.plane (away g) q) (trace_neg hp.plane g)]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Orientation
