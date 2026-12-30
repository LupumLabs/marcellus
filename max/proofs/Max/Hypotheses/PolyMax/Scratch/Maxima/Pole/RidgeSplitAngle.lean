import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitDisk

/-! # A two-observation restriction involving both heights

At every split pair of maxima X and Y, some near positive site K satisfies
a strict quadratic bound on the ratio dist(X,K)/dist(Y,K). Its coefficients
are the two unsigned heights and the separation of X,Y. A far source P
satisfies the same strict bound with a strictly smaller ratio.

This is an angular restriction in the inverted disk. The two images have
different radii, but their squared radial gap must be less than twice the
wall radius times their mutual distance.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitAngle

open EuclideanGeometry Ridge RidgeFar DefectBasic RidgeKelvinDisk RidgeSplitDisk
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {o e X Y K P : Space}

/-- A source in the wall ball that sees X as the closer point gives a strict angular test. -/
theorem projection {r : ℝ} (inball : dist P o ≤ r) (nearer : dist X P < dist Y P) :
    dist X o ^ 2 - dist Y o ^ 2 < 2 * r * dist X Y := by
  have id : dist X o ^ 2 - dist Y o ^ 2 =
      dist X P ^ 2 - dist Y P ^ 2 + 2 * ⟪P - o, X - Y⟫ := by
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,dist_eq_norm,
      ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left,inner_sub_right,real_inner_comm P X,real_inner_comm P Y,
      real_inner_comm o X,real_inner_comm o Y]
    ring
  have bound : ⟪P - o, X - Y⟫ ≤ r * dist X Y := by
    rw [dist_eq_norm] at inball ⊢
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right inball (norm_nonneg _))
  linarith only [id,bound,pow_lt_pow_left₀ nearer dist_nonneg (by decide : 2 ≠ 0)]

/-- The unscaled quadratic test on a point K. It has the same value with the
roles of the two observations and the two sides exchanged. -/
def test (o e X Y K : Space) : Prop :=
  ⟪e, X - o⟫ * dist Y K ^ 2 - ⟪e, Y - o⟫ * dist X K ^ 2 <
    ‖e‖ * dist X Y * dist X K * dist Y K

theorem swap : test o (-e) Y X K ↔ test o e X Y K := by
  unfold test
  rw [inner_neg_left,inner_neg_left,norm_neg,dist_comm Y X]
  constructor <;> intro h <;> linarith only [h]

/-- Testing the far disk for a reversed pair gives the quadratic bound at K. -/
theorem quadratic (near : 0 < ⟪e, K - o⟫) (far : ⟪e, P - o⟫ < 0)
    (off : X ≠ K) (out : Y ≠ K) (yp : Y ≠ P)
    (lt : dist X P / dist Y P < dist X K / dist Y K) :
    test o e X Y K := by
  have pk : P ≠ K := fun eq => near.not_ge (eq ▸ far.le)
  have bound := projection (inside near far).le (closer off out pk yp lt)
  have dif := sub_lt_iff_lt_add.mp bound
  have h : ⟪e, X - o⟫ / (⟪e, K - o⟫ * dist X K ^ 2) -
      ⟪e, Y - o⟫ / (⟪e, K - o⟫ * dist Y K ^ 2) <
      2 * radius K o e * dist (inversion K 1 X) (inversion K 1 Y) := by
    rw [← excess near off,← excess near out]
    linarith only [dif]
  have hx := dist_pos.mpr off
  have hy := dist_pos.mpr out
  rw [radius_eq near,dist_inversion_inversion off out] at h
  field_simp at h
  unfold test
  linarith only [h]

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n}
  {v : Space} {b : ℝ}

/-- The two positive sources that reverse order are both strictly inside
the admissible interval of distance ratios. -/
theorem pair (f : Frame p i l v e b) (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j)
    (mx : Maximum p q v b X) (my : Maximum p q v b Y)
    (up : 0 < ⟪e, X - p i⟫) (dn : ⟪e, Y - p i⟫ < 0) :
    ∃ k j, 0 < q k ∧ 0 < q j ∧ 0 < ⟪e, p k - p i⟫ ∧ ⟪e, p j - p i⟫ < 0 ∧
      dist X (p j) / dist Y (p j) < dist X (p k) / dist Y (p k) ∧
      test (p i) e X Y (p k) ∧ test (p i) e X Y (p j) := by
  obtain ⟨k,j,qk,qj,near,far,lt⟩ := RidgeSplit.reversal f pos mx my up dn
  have off := (Challenge.mem_iff.mp mx.1).1
  have out := (Challenge.mem_iff.mp my.1).1
  refine ⟨k,j,qk,qj,near,far,lt,quadratic near far (off k) (out k) (out j) lt,swap.mp ?_⟩
  have nk : ⟪-e, p k - p i⟫ < 0 := by rw [inner_neg_left]; exact neg_neg_of_pos near
  have nj : 0 < ⟪-e, p j - p i⟫ := by rw [inner_neg_left]; exact neg_pos.mpr far
  apply quadratic nj nk (out j) (off j) (off k)
  rw [div_lt_div_iff₀ (dist_pos.mpr (off k)) (dist_pos.mpr (off j))]
  rw [div_lt_div_iff₀ (dist_pos.mpr (out j)) (dist_pos.mpr (out k))] at lt
  linarith only [lt]

/-- With one near source this test must hold at its fixed position. -/
theorem single (s : Single p q i l k v e b) (mx : Maximum p q v b X)
    (my : Maximum p q v b Y) (up : 0 < ⟪e, X - p i⟫) (dn : ⟪e, Y - p i⟫ < 0) :
    test (p i) e X Y (p k) := by
  obtain ⟨j,_,far,lt⟩ := RidgeSplit.single s mx my up dn
  have off := (Challenge.mem_iff.mp mx.1).1
  have out := (Challenge.mem_iff.mp my.1).1
  exact quadratic s.near far (off k) (out k) (out j) lt

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitAngle
