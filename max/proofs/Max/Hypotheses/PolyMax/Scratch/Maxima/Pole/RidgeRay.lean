import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayField

/-! # Two observations on one bisector ray with arbitrary off-axis sources

A necessary condition for two maxima is a strictly negative tangent residual
from some near source. All closed far sources have nonnegative residual by
the scalar square certificate. The height and offset tests below also exclude
a large class of intervening near sources, including non-axial sources.
The two marked strengths need not agree. The proof only requires the signs of
the unmarked strengths.

This test concerns pairs of observations on the perpendicular bisector. It
does not assert that maxima remain on that line under asymmetric perturbations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRay

open Ridge RidgeFar RidgeAxisFrame RidgeRayField RidgeRaySupport
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n}
  {v e : Space} {b x y : ℝ} (A : Axes p i l v e b)

/-- Every same-ray pair requires a positive near label that fails the support
test. This holds with arbitrarily many near and far labels. -/
theorem witness (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j)
    (hx : 0 < x) (xy : x < y)
    (h : Maximum p q v b (A.axis x)) (h' : Maximum p q v b (A.axis y)) :
    ∃ j ∈ rest i l, 0 < q j ∧ p j ∈ side p i e ∧ residual A x y j < 0 ∧
      ¬Between (A.L ^ 2) (B A j) (A.z j) x y := by
  obtain ⟨j, hj, neg⟩ : ∃ j ∈ rest i l, q j * residual A x y j < 0 := by
    by_contra! none
    exact (strict A hx xy h h').not_ge (Finset.sum_nonneg none)
  have nj := mem_rest.mp hj
  have hq := pos j nj.1 nj.2
  have lt := neg_of_mul_neg_right neg hq
  have hp := lt_of_le_of_ne hq (fun eq => by rw [← eq, zero_mul] at neg; exact lt_irrefl _ neg)
  have up : p j ∈ side p i e := by
    rw [A.mem_side]
    exact lt_of_not_ge fun below =>
      lt.not_ge (far (pow_pos A.pos 2) (B_nonneg A j) below hx xy)
  refine ⟨j, hj, hp, up, lt, ?_⟩
  intro cond
  exact lt.not_ge (between (B_nonneg A j) (pow_pos A.pos 2) hx xy
    (D_pos A ((Challenge.mem_iff.mp h.1).1 j))
    (D_pos A ((Challenge.mem_iff.mp h'.1).1 j)) cond)

/-- In the one-near setting the unique pole must have negative tangent residual. -/
theorem one_near (s : Single p q i l k v e b)
    (hx : 0 < x) (xy : x < y)
    (h : Maximum p q v b (A.axis x)) (h' : Maximum p q v b (A.axis y)) :
    residual A x y k < 0 ∧ ¬Between (A.L ^ 2) (B A k) (A.z k) x y := by
  obtain ⟨j, hj, _, up, rest⟩ := witness A (fun j hi hl => (s.pos j hi hl).le) hx xy h h'
  have nj := mem_rest.mp hj
  have eq : j = k := by_contra fun ne => (s.far j nj.1 nj.2 ne).not_gt up
  exact eq ▸ rest

/-- An intervening pole must be outside the cone of nonnegative vertical
curvature at the lower observation when twice that height reaches the marked
half-distance. Thus an axial intervening pole is impossible in this range. -/
theorem outside_cone (s : Single p q i l k v e b)
    (hx : 0 < x) (xy : x < y) (high : A.L ≤ 2 * x) (lo : x ≤ A.z k) (hi : A.z k ≤ y)
    (h : Maximum p q v b (A.axis x)) (h' : Maximum p q v b (A.axis y)) :
    2 * (x - A.z k) ^ 2 < B A k := by
  have cond := (one_near A s hx xy h h').2
  exact lt_of_not_ge fun le =>
    cond ⟨lo, hi, Or.inl ⟨by nlinarith [A.pos], le⟩⟩

/-- The second necessary inequality for an intervening pole is independent of
its horizontal offset. It excludes sufficiently high poles at every offset. -/
theorem height_bound (s : Single p q i l k v e b)
    (hx : 0 < x) (xy : x < y) (lo : x ≤ A.z k) (hi : A.z k ≤ y)
    (h : Maximum p q v b (A.axis x)) (h' : Maximum p q v b (A.axis y)) :
    (4 * x ^ 2 - A.L ^ 2) * A.z k < 5 * x ^ 3 := by
  exact lt_of_not_ge fun le => (one_near A s hx xy h h').2 ⟨lo, hi, Or.inr le⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRay
