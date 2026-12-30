import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Proper
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Cover

/-! # The map of a triangle to the disc: the region

Three sites s of space, not on one line. Put a = s₁ − s₀, b = s₂ − s₀ and
G = ‖a‖² ‖b‖² − ⟪a, b⟫². By Cauchy and Schwarz G ≥ 0, and G = 0 would make b a multiple of
a and the sites collinear, so G > 0.

`Disc.copy s` is a copy of the sites in the complex plane: 0, ‖a‖ and
(⟪a, b⟫ + √G i) / ‖a‖. Its edges α and β from site 0 have the norms and the inner product of a
and b, so for real c and d the number c α + d β has the norm of c a + d b. The point of a
parameter minus site i is such a combination, with the same coefficients in both places, so
the distances of the point from the sites are the same (`Disc.dist_copy`), and so is the power
(`Disc.power_copy`). Twice the signed area of the copy is √G, which is not zero
(`Disc.area_copy`).

Write λ for the weights, Pᵢ for the point minus site i in space, rᵢ = ‖Pᵢ‖ and Π for the
power. For (i, j, k) a permutation of (0, 1, 2), ‖Pᵢ‖² ‖Pⱼ‖² − ⟪Pᵢ, Pⱼ⟫² = λₖ² G, since the
coefficients of Pᵢ and Pⱼ in a and b form a matrix of determinant ±λₖ. For positive weights
the Coulomb weights of the charges of the point are λᵢ / Π, so in their fold the diagonal
terms vanish and the squared sines are λₖ² G / (rᵢ² rⱼ²). With `Disc.norm_map_sq_area` for the
copy this gives fold = 9/4 (1/9 − ‖Ξ‖²) / Π², with Ξ the map of the copy (`Disc.fold_eq`).
Hence the region of the triangle is the set of parameters of the open triangle with
‖Ξ‖ < 1/3 (`Disc.region_eq`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Disc

open Triangle
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- The copy of three sites of space in the complex plane: site 0 at 0, site 1 at ‖a‖ and
site 2 at (⟪a, b⟫ + √(‖a‖² ‖b‖² − ⟪a, b⟫²) i) / ‖a‖, where a and b are sites 1 and 2 minus
site 0. -/
def copy (s : Fin 3 → Space) : Fin 3 → ℂ :=
  ![0, (‖s 1 - s 0‖ : ℂ),
    (((⟪s 1 - s 0, s 2 - s 0⟫ : ℝ) : ℂ) +
      (Real.sqrt (‖s 1 - s 0‖ ^ 2 * ‖s 2 - s 0‖ ^ 2 - ⟪s 1 - s 0, s 2 - s 0⟫ ^ 2) : ℂ) *
        Complex.I) / (‖s 1 - s 0‖ : ℂ)]

/-- The Gram determinant ‖a‖² ‖b‖² − ⟪a, b⟫² of sites 1 and 2 minus site 0. -/
private def gram (s : Fin 3 → Space) : ℝ :=
  ‖s 1 - s 0‖ ^ 2 * ‖s 2 - s 0‖ ^ 2 - ⟪s 1 - s 0, s 2 - s 0⟫ ^ 2

/-- The coefficient of site 1 minus site 0 in the point minus site i. -/
private def first (x : ℝ × ℝ) : Fin 3 → ℝ :=
  ![x.1, x.1 - 1, x.1]

/-- The coefficient of site 2 minus site 0 in the point minus site i. -/
private def second (x : ℝ × ℝ) : Fin 3 → ℝ :=
  ![x.2, x.2, x.2 - 1]

variable {s : Fin 3 → Space} {x : ℝ × ℝ}

/-- The squared norm of c u + d v is c² ‖u‖² + 2 c d ⟪u, v⟫ + d² ‖v‖². -/
private theorem norm_comb (u v : Space) (c d : ℝ) :
    ‖c • u + d • v‖ ^ 2 = c ^ 2 * ‖u‖ ^ 2 + 2 * c * d * ⟪u, v⟫ + d ^ 2 * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm u v]
  ring

/-- The Gram determinant of c u + d v and e u + f v is (c f − d e)² times that of u and v. -/
private theorem gram_comb (u v : Space) (c d e f : ℝ) :
    ‖c • u + d • v‖ ^ 2 * ‖e • u + f • v‖ ^ 2 - ⟪c • u + d • v, e • u + f • v⟫ ^ 2 =
      (c * f - d * e) ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) := by
  rw [norm_comb,norm_comb]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm u v,real_inner_self_eq_norm_sq]
  ring

/-- If u is not zero and the Gram determinant of u and v is zero, then v is ⟪u, v⟫ / ‖u‖²
times u. -/
private theorem dep {u v : Space} (u0 : u ≠ 0) (h : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 = 0) :
    v = (⟪u, v⟫ / ‖u‖ ^ 2) • u := by
  have A : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr u0)
  have z : (-⟪u, v⟫) • u + (‖u‖ ^ 2) • v = 0 := by
    rw [← norm_eq_zero,← sq_eq_zero_iff,norm_comb]
    linear_combination ‖u‖ ^ 2 * h
  have e : (‖u‖ ^ 2) • v = ⟪u, v⟫ • u := by
    rw [neg_smul,neg_add_eq_zero] at z
    exact z.symm
  rw [div_eq_inv_mul,mul_smul,← e,smul_smul,inv_mul_cancel₀ A,one_smul]

/-- For sites not on one line, site 1 minus site 0 is not zero. -/
private theorem edge (line : ¬Collinear ℝ (Set.range s)) : s 1 - s 0 ≠ 0 :=
  sub_ne_zero.mpr fun h => absurd (three_injective line h) (by decide)

/-- For sites not on one line, the Gram determinant is positive. -/
private theorem gram_pos (line : ¬Collinear ℝ (Set.range s)) : 0 < gram s := by
  have cs := real_inner_mul_inner_self_le (s 1 - s 0) (s 2 - s 0)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at cs
  refine lt_of_le_of_ne (by rw [gram]; nlinarith) fun h => line ?_
  have e := dep (edge line) h.symm
  refine (collinear_iff_of_mem (Set.mem_range_self 0)).mpr ⟨s 1 - s 0,?_⟩
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩
  · show ∃ r : ℝ, s 2 = r • (s 1 - s 0) +ᵥ s 0
    exact ⟨_,by rw [vadd_eq_add,← e,sub_add_cancel]⟩

/-- Site 0 of the copy is 0. -/
private theorem copy_zero : copy s 0 = 0 :=
  rfl

/-- Site 1 of the copy is ‖a‖. -/
private theorem copy_one : copy s 1 = (‖s 1 - s 0‖ : ℂ) :=
  rfl

/-- The real part of site 2 of the copy is ⟪a, b⟫ / ‖a‖. -/
private theorem re_two : (copy s 2).re = ⟪s 1 - s 0, s 2 - s 0⟫ / ‖s 1 - s 0‖ := by
  simp [copy]

/-- The imaginary part of site 2 of the copy is √G / ‖a‖. -/
private theorem im_two : (copy s 2).im = Real.sqrt (gram s) / ‖s 1 - s 0‖ := by
  simp [copy,gram]

/-- For sites not on one line and real c and d, c times site 1 of the copy plus d times site 2
has the norm of c a + d b. -/
private theorem norm_copy (line : ¬Collinear ℝ (Set.range s)) (c d : ℝ) :
    ‖(c : ℂ) * copy s 1 + (d : ℂ) * copy s 2‖ = ‖c • (s 1 - s 0) + d • (s 2 - s 0)‖ := by
  have A : ‖s 1 - s 0‖ ≠ 0 := norm_ne_zero_iff.mpr (edge line)
  have R : Real.sqrt (gram s) ^ 2 =
      ‖s 1 - s 0‖ ^ 2 * ‖s 2 - s 0‖ ^ 2 - ⟪s 1 - s 0, s 2 - s 0⟫ ^ 2 :=
    Real.sq_sqrt (gram_pos line).le
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,norm_comb,Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul,re_two,
    im_two,copy_one,Complex.ofReal_re,Complex.ofReal_im]
  field_simp
  linear_combination d ^ 2 * R

/-- The point minus site i is `first x i` times a plus `second x i` times b. -/
private theorem space_sub (i : Fin 3) :
    Triangle.point s x - s i = first x i • (s 1 - s 0) + second x i • (s 2 - s 0) := by
  fin_cases i <;>
    simp [Triangle.point,Fin.sum_univ_three,weights,first,second] <;> module

/-- The point of the copy minus site i of the copy is `first x i` times site 1 of the copy plus
`second x i` times site 2. -/
private theorem disc_sub (i : Fin 3) :
    Disc.point (copy s) x - copy s i =
      (first x i : ℂ) * copy s 1 + (second x i : ℂ) * copy s 2 := by
  fin_cases i <;>
    simp [Disc.point,Fin.sum_univ_three,copy_zero,weights,first,second] <;> ring

/-- For sites not on one line, each parameter x and each index i, the distance of the point of
the copy from site i of the copy is the distance of the point from site i. -/
theorem dist_copy (line : ¬Collinear ℝ (Set.range s)) (x : ℝ × ℝ) (i : Fin 3) :
    ‖Disc.point (copy s) x - copy s i‖ = dist (Triangle.point s x) (s i) := by
  rw [disc_sub,norm_copy line,← space_sub,dist_eq_norm]

/-- For sites not on one line and each parameter x, the power is the sum of the weights times
the squared distances of the point of the copy from the sites of the copy. -/
theorem power_copy (line : ¬Collinear ℝ (Set.range s)) (x : ℝ × ℝ) :
    Triangle.power s x = ∑ i, weights x i * ‖Disc.point (copy s) x - copy s i‖ ^ 2 := by
  simp only [Triangle.power,dist_copy line]

/-- For sites not on one line, twice the signed area of the copy is √G. -/
private theorem area_eq (line : ¬Collinear ℝ (Set.range s)) :
    area (copy s) = Real.sqrt (gram s) := by
  have A : ‖s 1 - s 0‖ ≠ 0 := norm_ne_zero_iff.mpr (edge line)
  rw [area,copy_zero,sub_zero,sub_zero,Complex.mul_im,Complex.conj_re,Complex.conj_im,im_two,
    copy_one,Complex.ofReal_re,Complex.ofReal_im]
  field_simp
  ring

/-- For sites not on one line, twice the signed area of the copy is not zero. -/
theorem area_copy (line : ¬Collinear ℝ (Set.range s)) : area (copy s) ≠ 0 := by
  rw [area_eq line]
  exact (Real.sqrt_pos.mpr (gram_pos line)).ne'

/-- For sites not on one line, the square of twice the signed area of the copy is G. -/
private theorem area_sq (line : ¬Collinear ℝ (Set.range s)) : area (copy s) ^ 2 = gram s := by
  rw [area_eq line]
  exact Real.sq_sqrt (gram_pos line).le

/-- The squared inner product of the point minus sites 0 and 1 is r₀² r₁² − λ₂² G. -/
private theorem cross01 :
    ⟪Triangle.point s x - s 0, Triangle.point s x - s 1⟫ ^ 2 =
      dist (Triangle.point s x) (s 0) ^ 2 * dist (Triangle.point s x) (s 1) ^ 2 -
        weights x 2 ^ 2 * gram s := by
  have g := gram_comb (s 1 - s 0) (s 2 - s 0) (first x 0) (second x 0) (first x 1) (second x 1)
  rw [← space_sub,← space_sub] at g
  rw [dist_eq_norm,dist_eq_norm,gram]
  simp only [first,second,weights,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.tail_cons,Matrix.head_cons] at g ⊢
  linear_combination -g

/-- The squared inner product of the point minus sites 0 and 2 is r₀² r₂² − λ₁² G. -/
private theorem cross02 :
    ⟪Triangle.point s x - s 0, Triangle.point s x - s 2⟫ ^ 2 =
      dist (Triangle.point s x) (s 0) ^ 2 * dist (Triangle.point s x) (s 2) ^ 2 -
        weights x 1 ^ 2 * gram s := by
  have g := gram_comb (s 1 - s 0) (s 2 - s 0) (first x 0) (second x 0) (first x 2) (second x 2)
  rw [← space_sub,← space_sub] at g
  rw [dist_eq_norm,dist_eq_norm,gram]
  simp only [first,second,weights,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.tail_cons,Matrix.head_cons] at g ⊢
  linear_combination -g

/-- The squared inner product of the point minus sites 1 and 2 is r₁² r₂² − λ₀² G. -/
private theorem cross12 :
    ⟪Triangle.point s x - s 1, Triangle.point s x - s 2⟫ ^ 2 =
      dist (Triangle.point s x) (s 1) ^ 2 * dist (Triangle.point s x) (s 2) ^ 2 -
        weights x 0 ^ 2 * gram s := by
  have g := gram_comb (s 1 - s 0) (s 2 - s 0) (first x 1) (second x 1) (first x 2) (second x 2)
  rw [← space_sub,← space_sub] at g
  rw [dist_eq_norm,dist_eq_norm,gram]
  simp only [first,second,weights,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.tail_cons,Matrix.head_cons] at g ⊢
  linear_combination -g

/-- For sites not on one line and a parameter of the open triangle, the fold of the charges of
the point at the point is 9/4 times 1/9 minus the squared norm of the map of the copy, divided
by the square of the power. -/
theorem fold_eq (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ inside) :
    fold s (Triangle.charge s x) (Triangle.point s x) =
      9 / 4 * (1 / 9 - ‖map (copy s) x‖ ^ 2) / Triangle.power s x ^ 2 := by
  have hP := (Triangle.power_pos_of_pos line hx).ne'
  have r (i : Fin 3) : dist (Triangle.point s x) (s i) ≠ 0 :=
    dist_ne_zero.mpr (Triangle.away line hx i)
  have hw (i : Fin 3) : Electrostatics.weight s (Triangle.charge s x) (Triangle.point s x) i =
      weights x i / Triangle.power s x := by
    have := r i
    rw [Electrostatics.weight,Triangle.charge]
    field_simp
  have diag (i : Fin 3) : ⟪Triangle.point s x - s i, Triangle.point s x - s i⟫ =
      dist (Triangle.point s x) (s i) ^ 2 := by
    rw [real_inner_self_eq_norm_sq,dist_eq_norm]
  have off (i : Fin 3) : Disc.point (copy s) x ≠ copy s i := fun h =>
    r i (by rw [← dist_copy line,h,sub_self,norm_zero])
  have m := norm_map_sq_area off
  simp only [dist_copy line,area_sq line] at m
  simp only [fold,hw,Fin.sum_univ_three,diag,
    real_inner_comm (Triangle.point s x - s 0) (Triangle.point s x - s 1),
    real_inner_comm (Triangle.point s x - s 0) (Triangle.point s x - s 2),
    real_inner_comm (Triangle.point s x - s 1) (Triangle.point s x - s 2),
    cross01,cross02,cross12]
  rw [m]
  have := r 0
  have := r 1
  have := r 2
  simp only [weights,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.tail_cons,Matrix.head_cons]
  field_simp
  ring

/-- For sites not on one line, the region of the triangle is the set of parameters of the open
triangle at which the map of the copy has norm less than 1/3. -/
theorem region_eq (line : ¬Collinear ℝ (Set.range s)) :
    Triangle.region s = {x | x ∈ inside ∧ ‖map (copy s) x‖ < 1 / 3} := by
  ext x
  refine ⟨fun ⟨hx,f⟩ => ⟨hx,?_⟩,fun ⟨hx,h⟩ => ⟨hx,?_⟩⟩
  · have P := pow_pos (Triangle.power_pos_of_pos line hx) 2
    rw [fold_eq line hx,div_pos_iff_of_pos_right P] at f
    nlinarith [norm_nonneg (map (copy s) x)]
  · rw [fold_eq line hx]
    have := norm_nonneg (map (copy s) x)
    exact div_pos (by nlinarith) (pow_pos (Triangle.power_pos_of_pos line hx) 2)

end

end Max.Hypotheses.PolyMax.Offplane.Disc
