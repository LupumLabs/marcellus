import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Sign
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Far

/-! # The map of a triangle to the disc: the fold for weights of any sign

Three sites s of space, not on one line, and a parameter x with weights λ, point z, power Π
and Pᵢ = z − sᵢ. Write Qᵢ for the point of the copy (`Disc.copy`) minus site i of the copy,
A for twice the signed area of the copy and Ξ for the map of the copy. `Disc.fold_eq` assumes
positive weights, but uses them only to know that Π ≠ 0 and that z is no site.

Let no weight be zero and Π ≠ 0. Then the point of the copy is no site of the copy
(`Disc.off_of_ne`), so z is no site (`Disc.dist_copy`). The copy keeps the distances of the
point from the sites and, at the parameters of the sites, the lengths of the edges; by
polarisation ⟪Pᵢ, Pⱼ⟫ = Re (conj Qᵢ Qⱼ), so ⟪Pᵢ, Pⱼ⟫² = ‖Pᵢ‖² ‖Pⱼ‖² − (Im (conj Qᵢ Qⱼ))²,
which is ‖Pᵢ‖² ‖Pⱼ‖² − λₖ² A² for (i, j, k) a permutation of (0, 1, 2)
(`Disc.cross_zero_one` and its companions). The Coulomb weights of the charges of the point
are λᵢ / Π, and as for `Disc.fold_eq`, with `Disc.norm_map_sq_area` for the copy,

  fold = 9/4 (1/9 − ‖Ξ‖²) / Π²

(`Disc.fold_eq_any`). The factor 9/4 / Π² is positive, so the fold is positive if and only
if ‖Ξ‖ < 1/3 (`Disc.fold_pos_iff`). On the far region of the copy (`Disc.far`) no weight is
zero and Π < 0 (`Disc.power_copy_eq`), so there a positive fold gives ‖Ξ‖ < 1/3
(`Disc.fold_pos_far`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Disc

open ComplexConjugate Triangle
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- The parameter of site j: weight j is 1 and the other two weights are 0. -/
private def corner : Fin 3 → ℝ × ℝ :=
  ![(0, 0), (1, 0), (0, 1)]

/-- The point of the parameter of site j is site j. -/
private theorem point_corner (s : Fin 3 → Space) (j : Fin 3) :
    Triangle.point s (corner j) = s j := by
  fin_cases j <;> simp [Triangle.point,corner,weights,Fin.sum_univ_three]

/-- The point of the complex plane of the parameter of site j is site j. -/
private theorem disc_corner (p : Fin 3 → ℂ) (j : Fin 3) : Disc.point p (corner j) = p j := by
  fin_cases j <;> simp [Disc.point,corner,weights,Fin.sum_univ_three]

variable {s : Fin 3 → Space} {x : ℝ × ℝ}

/-- For sites not on one line, the distance of sites i and j of the copy is that of sites i
and j. -/
private theorem edge_copy (line : ¬Collinear ℝ (Set.range s)) (i j : Fin 3) :
    ‖copy s j - copy s i‖ = ‖s j - s i‖ := by
  have e := dist_copy line (corner j) i
  rwa [point_corner,disc_corner,dist_eq_norm] at e

/-- The squared norm of P − Q is ‖P‖² − 2 Re (conj P Q) + ‖Q‖². -/
private theorem norm_sub_sq_complex (P Q : ℂ) :
    ‖P - Q‖ ^ 2 = ‖P‖ ^ 2 - 2 * (conj P * Q).re + ‖Q‖ ^ 2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

/-- The square of Re (conj P Q) is ‖P‖² ‖Q‖² minus the square of Im (conj P Q). -/
private theorem re_sq (P Q : ℂ) :
    (conj P * Q).re ^ 2 = ‖P‖ ^ 2 * ‖Q‖ ^ 2 - (conj P * Q).im ^ 2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.conj_im]
  ring

/-- For sites not on one line, the inner product of the point minus sites i and j is the real
part of the conjugate of the point of the copy minus site i of the copy times the point of the
copy minus site j of the copy. -/
private theorem inner_copy (line : ¬Collinear ℝ (Set.range s)) (x : ℝ × ℝ) (i j : Fin 3) :
    ⟪Triangle.point s x - s i, Triangle.point s x - s j⟫ =
      (conj (Disc.point (copy s) x - copy s i) * (Disc.point (copy s) x - copy s j)).re := by
  have a := norm_sub_sq_real (Triangle.point s x - s i) (Triangle.point s x - s j)
  have b := norm_sub_sq_complex (Disc.point (copy s) x - copy s i)
    (Disc.point (copy s) x - copy s j)
  rw [sub_sub_sub_cancel_left] at a b
  rw [edge_copy line,dist_copy line,dist_copy line,dist_eq_norm,dist_eq_norm] at b
  linarith

/-- For sites not on one line, the squared inner product of the point minus sites i and j is
the product of the squared distances of the point from sites i and j, minus the square of the
imaginary part of the conjugate of the point of the copy minus site i of the copy times the
point of the copy minus site j of the copy. -/
private theorem inner_sq (line : ¬Collinear ℝ (Set.range s)) (x : ℝ × ℝ) (i j : Fin 3) :
    ⟪Triangle.point s x - s i, Triangle.point s x - s j⟫ ^ 2 =
      dist (Triangle.point s x) (s i) ^ 2 * dist (Triangle.point s x) (s j) ^ 2 -
        (conj (Disc.point (copy s) x - copy s i) * (Disc.point (copy s) x - copy s j)).im ^ 2 := by
  rw [inner_copy line,re_sq,dist_copy line,dist_copy line]

/-- For sites not on one line, a parameter with no weight zero and nonzero power, the fold of
the charges of the point at the point is 9/4 times 1/9 minus the squared norm of the map of
the copy, divided by the square of the power. -/
theorem fold_eq_any (line : ¬Collinear ℝ (Set.range s)) (h : ∀ i, weights x i ≠ 0)
    (hP : Triangle.power s x ≠ 0) :
    fold s (Triangle.charge s x) (Triangle.point s x) =
      9 / 4 * (1 / 9 - ‖map (copy s) x‖ ^ 2) / Triangle.power s x ^ 2 := by
  have off : ∀ i, Disc.point (copy s) x ≠ copy s i := off_of_ne (area_copy line) h
  have r (i : Fin 3) : dist (Triangle.point s x) (s i) ≠ 0 := by
    rw [← dist_copy line]
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (off i))
  have hw (i : Fin 3) : Electrostatics.weight s (Triangle.charge s x) (Triangle.point s x) i =
      weights x i / Triangle.power s x := by
    have := r i
    rw [Electrostatics.weight,Triangle.charge]
    field_simp
  have diag (i : Fin 3) : ⟪Triangle.point s x - s i, Triangle.point s x - s i⟫ =
      dist (Triangle.point s x) (s i) ^ 2 := by
    rw [real_inner_self_eq_norm_sq,dist_eq_norm]
  have c01 : ⟪Triangle.point s x - s 0, Triangle.point s x - s 1⟫ ^ 2 =
      dist (Triangle.point s x) (s 0) ^ 2 * dist (Triangle.point s x) (s 1) ^ 2 -
        weights x 2 ^ 2 * area (copy s) ^ 2 := by
    rw [inner_sq line,cross_zero_one,mul_pow]
  have c02 : ⟪Triangle.point s x - s 0, Triangle.point s x - s 2⟫ ^ 2 =
      dist (Triangle.point s x) (s 0) ^ 2 * dist (Triangle.point s x) (s 2) ^ 2 -
        weights x 1 ^ 2 * area (copy s) ^ 2 := by
    rw [real_inner_comm (Triangle.point s x - s 2),inner_sq line,cross_two_zero,mul_pow,
      mul_comm (dist (Triangle.point s x) (s 2) ^ 2)]
  have c12 : ⟪Triangle.point s x - s 1, Triangle.point s x - s 2⟫ ^ 2 =
      dist (Triangle.point s x) (s 1) ^ 2 * dist (Triangle.point s x) (s 2) ^ 2 -
        weights x 0 ^ 2 * area (copy s) ^ 2 := by
    rw [inner_sq line,cross_one_two,mul_pow]
  have m := norm_map_sq_area off
  simp only [dist_copy line] at m
  simp only [fold,hw,Fin.sum_univ_three,diag,
    real_inner_comm (Triangle.point s x - s 0) (Triangle.point s x - s 1),
    real_inner_comm (Triangle.point s x - s 0) (Triangle.point s x - s 2),
    real_inner_comm (Triangle.point s x - s 1) (Triangle.point s x - s 2),
    c01,c02,c12]
  rw [m]
  have := r 0
  have := r 1
  have := r 2
  simp only [weights,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.tail_cons,Matrix.head_cons]
  field_simp
  ring

/-- For sites not on one line, a parameter with no weight zero and nonzero power, the fold of
the charges of the point at the point is positive if and only if the map of the copy has norm
less than 1/3. -/
theorem fold_pos_iff (line : ¬Collinear ℝ (Set.range s)) (h : ∀ i, weights x i ≠ 0)
    (hP : Triangle.power s x ≠ 0) :
    0 < fold s (Triangle.charge s x) (Triangle.point s x) ↔ ‖map (copy s) x‖ < 1 / 3 := by
  have P : 0 < Triangle.power s x ^ 2 := by positivity
  have n := norm_nonneg (map (copy s) x)
  rw [fold_eq_any line h hP,div_pos_iff_of_pos_right P]
  constructor <;> intro k <;> nlinarith

/-- For sites not on one line and a parameter of the far region of the copy, if the fold of
the charges of the point at the point is positive then the map of the copy has norm less than
1/3. -/
theorem fold_pos_far (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ far (copy s))
    (hf : 0 < fold s (Triangle.charge s x) (Triangle.point s x)) : ‖map (copy s) x‖ < 1 / 3 := by
  obtain ⟨h0,h1,h2,hP⟩ := hx
  have h : ∀ i, weights x i ≠ 0 := fun i => by
    fin_cases i
    exacts [h0.ne',h1.ne',h2.ne]
  have hP' : Triangle.power s x ≠ 0 := by
    rw [power_copy_eq line]
    exact hP.ne
  exact (fold_pos_iff line h hP').mp hf

end

end Max.Hypotheses.PolyMax.Offplane.Disc
