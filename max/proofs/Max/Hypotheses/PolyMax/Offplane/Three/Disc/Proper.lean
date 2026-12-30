import Max.Hypotheses.PolyMax.Offplane.Three.Disc

/-! # The map of a triangle to the disc: properness

Three sites p of the complex plane and parameters x, with weights λ, point z and
Pᵢ = z − pᵢ. Where no Pᵢ is zero, Ξ = `Disc.map p x` is the mean of the unit numbers
Pᵢ / conj Pᵢ = (Pᵢ / ‖Pᵢ‖)², so ‖Ξ‖² is 1 minus four times the sum over the pairs i < j of
λᵢ λⱼ (Im (Pᵢ conj Pⱼ))² / (‖Pᵢ‖² ‖Pⱼ‖²), the weighted squared sines (`Disc.norm_map_sq`).
Since Pᵢ = Σ λₘ (pₘ − pᵢ), the imaginary part of conj Pᵢ Pⱼ is λₖ times `Disc.area p` for
(i, j, k) a cyclic order of (0, 1, 2) (`Disc.cross_zero_one` and its two companions). So the
sum is (area p)² λ₀ λ₁ λ₂ times a positive number (`Disc.norm_map_sq_area`). For sites not on
one line this gives ‖Ξ‖ < 1 on the open triangle (`Disc.norm_lt_one`); for any sites it gives
‖Ξ‖ = 1 where a weight is zero and no Pᵢ is (`Disc.norm_edge`). The squared sines are at most
1, so for nonnegative weights 1 − ‖Ξ‖² is at most four times the sum of the pairwise products
of the weights (`Disc.one_sub_le`).

For sites not on one line the point is site i only where the other two weights are zero. The
map is continuous where the point is no site (`Disc.continuousAt_of_ne`), so on the open
triangle (`Disc.continuousOn`). For ρ < 1 the set of parameters of the open triangle with
‖Ξ‖ ≤ ρ is compact (`Disc.compact`). It is bounded. A limit y of its points has nonnegative
weights, and four times the sum of their pairwise products is at least 1 − ρ² > 0, so y is
no vertex and its point is no site. Hence Ξ is continuous at y with ‖Ξ‖ ≤ ρ there, so no
weight of y is zero, and y lies in the set.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Disc

open ComplexConjugate Triangle

set_option autoImplicit false
noncomputable section

/-- The real part of the quotient of a number by its conjugate. -/
private theorem quot_re (P : ℂ) :
    (P / conj P).re = (P.re * P.re - P.im * P.im) / Complex.normSq P := by
  rw [Complex.div_re,Complex.conj_re,Complex.conj_im,Complex.normSq_conj]
  ring

/-- The imaginary part of the quotient of a number by its conjugate. -/
private theorem quot_im (P : ℂ) : (P / conj P).im = 2 * P.re * P.im / Complex.normSq P := by
  rw [Complex.div_im,Complex.conj_re,Complex.conj_im,Complex.normSq_conj]
  ring

/-- The quotient of a nonzero number by its conjugate has norm 1. -/
private theorem unit {P : ℂ} (h : P ≠ 0) : (P / conj P).re ^ 2 + (P / conj P).im ^ 2 = 1 := by
  have r := (Complex.normSq_pos.mpr h).ne'
  rw [quot_re,quot_im]
  field_simp
  rw [Complex.normSq_apply]
  ring

/-- For nonzero P and Q, the squared sine (Im (P conj Q))² / (‖P‖² ‖Q‖²) is half of 1 minus
the real part of P / conj P times the conjugate of Q / conj Q. -/
private theorem pair {P Q : ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * conj Q).im ^ 2 / (‖P‖ ^ 2 * ‖Q‖ ^ 2) =
      (1 - (P / conj P).re * (Q / conj Q).re - (P / conj P).im * (Q / conj Q).im) / 2 := by
  have r := (Complex.normSq_pos.mpr hP).ne'
  have s := (Complex.normSq_pos.mpr hQ).ne'
  rw [quot_re,quot_re,quot_im,quot_im,Complex.sq_norm,Complex.sq_norm,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  field_simp
  rw [Complex.normSq_apply,Complex.normSq_apply]
  ring

/-- For real l of sum 1 and nonzero P, the squared norm of Σ lᵢ Pᵢ / conj Pᵢ is 1 minus four
times the sum over i < j of lᵢ lⱼ (Im (Pᵢ conj Pⱼ))² / (‖Pᵢ‖² ‖Pⱼ‖²). -/
private theorem identity {l : Fin 3 → ℝ} (one : l 0 + l 1 + l 2 = 1) {P : Fin 3 → ℂ}
    (h : ∀ i, P i ≠ 0) :
    ‖∑ i, (l i : ℂ) * (P i / conj (P i))‖ ^ 2 = 1 - 4 *
      (l 0 * l 1 * (P 0 * conj (P 1)).im ^ 2 / (‖P 0‖ ^ 2 * ‖P 1‖ ^ 2) +
        l 0 * l 2 * (P 0 * conj (P 2)).im ^ 2 / (‖P 0‖ ^ 2 * ‖P 2‖ ^ 2) +
          l 1 * l 2 * (P 1 * conj (P 2)).im ^ 2 / (‖P 1‖ ^ 2 * ‖P 2‖ ^ 2)) := by
  simp only [mul_div_assoc _ ((P _ * conj (P _)).im ^ 2)]
  rw [pair (h 0) (h 1),pair (h 0) (h 2),pair (h 1) (h 2),Complex.sq_norm,Complex.normSq_apply,
    Fin.sum_univ_three]
  simp only [Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  linear_combination l 0 ^ 2 * unit (h 0) + l 1 ^ 2 * unit (h 1) + l 2 ^ 2 * unit (h 2) +
    (l 0 + l 1 + l 2 + 1) * one

/-- The three weights have sum 1. -/
private theorem one (x : ℝ × ℝ) : weights x 0 + weights x 1 + weights x 2 = 1 := by
  rw [← Fin.sum_univ_three]
  exact weights_sum x

/-- The imaginary part of the conjugate of the point minus site 0 times the point minus site 1
is weight 2 times the area. -/
theorem cross_zero_one (p : Fin 3 → ℂ) (x : ℝ × ℝ) :
    (conj (point p x - p 0) * (point p x - p 1)).im = weights x 2 * area p := by
  simp only [point,area,weights,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,Complex.mul_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The imaginary part of the conjugate of the point minus site 1 times the point minus site 2
is weight 0 times the area. -/
theorem cross_one_two (p : Fin 3 → ℂ) (x : ℝ × ℝ) :
    (conj (point p x - p 1) * (point p x - p 2)).im = weights x 0 * area p := by
  simp only [point,area,weights,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,Complex.mul_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The imaginary part of the conjugate of the point minus site 2 times the point minus site 0
is weight 1 times the area. -/
theorem cross_two_zero (p : Fin 3 → ℂ) (x : ℝ × ℝ) :
    (conj (point p x - p 2) * (point p x - p 0)).im = weights x 1 * area p := by
  simp only [point,area,weights,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,Complex.mul_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The square of the imaginary part of P conj Q is that of conj P times Q. -/
private theorem im_sq (P Q : ℂ) : (P * conj Q).im ^ 2 = (conj P * Q).im ^ 2 := by
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

variable {p : Fin 3 → ℂ} {x : ℝ × ℝ}

/-- If the point is none of the sites, the squared norm of the map is 1 minus four times the
sum over the pairs i < j of λᵢ λⱼ (Im (Pᵢ conj Pⱼ))² / (‖Pᵢ‖² ‖Pⱼ‖²), where λ are the weights
and Pᵢ is the point minus site i. -/
theorem norm_map_sq (off : ∀ i, point p x ≠ p i) :
    ‖map p x‖ ^ 2 = 1 - 4 *
      (weights x 0 * weights x 1 * ((point p x - p 0) * conj (point p x - p 1)).im ^ 2 /
          (‖point p x - p 0‖ ^ 2 * ‖point p x - p 1‖ ^ 2) +
        weights x 0 * weights x 2 * ((point p x - p 0) * conj (point p x - p 2)).im ^ 2 /
          (‖point p x - p 0‖ ^ 2 * ‖point p x - p 2‖ ^ 2) +
        weights x 1 * weights x 2 * ((point p x - p 1) * conj (point p x - p 2)).im ^ 2 /
          (‖point p x - p 1‖ ^ 2 * ‖point p x - p 2‖ ^ 2)) :=
  identity (one x) fun i => sub_ne_zero.mpr (off i)

/-- If the point is none of the sites, the squared norm of the map is 1 minus four times the
squared area times λ₀ λ₁ λ₂ (λ₂ / (‖P₀‖² ‖P₁‖²) + λ₁ / (‖P₀‖² ‖P₂‖²) + λ₀ / (‖P₁‖² ‖P₂‖²)),
where λ are the weights and Pᵢ is the point minus site i. -/
theorem norm_map_sq_area (off : ∀ i, point p x ≠ p i) :
    ‖map p x‖ ^ 2 = 1 - 4 * area p ^ 2 * (weights x 0 * weights x 1 * weights x 2) *
      (weights x 2 / (‖point p x - p 0‖ ^ 2 * ‖point p x - p 1‖ ^ 2) +
        weights x 1 / (‖point p x - p 0‖ ^ 2 * ‖point p x - p 2‖ ^ 2) +
          weights x 0 / (‖point p x - p 1‖ ^ 2 * ‖point p x - p 2‖ ^ 2)) := by
  rw [norm_map_sq off,im_sq,cross_zero_one,mul_comm (point p x - p 0),cross_two_zero,im_sq,
    cross_one_two]
  ring

/-- For sites not on one line, if the point is site i then the weights other than weight i
are zero. -/
private theorem flat (line : area p ≠ 0) {i : Fin 3} (h : point p x = p i) :
    ∀ j, j ≠ i → weights x j = 0 := by
  have z := sub_eq_zero.mpr h
  have c0 := cross_zero_one p x
  have c1 := cross_one_two p x
  have c2 := cross_two_zero p x
  intro j hj
  fin_cases i <;> fin_cases j <;> simp_all

/-- For sites not on one line, the point of a parameter of the open triangle is no site. -/
private theorem away (line : area p ≠ 0) (hx : x ∈ inside) (i : Fin 3) : point p x ≠ p i := by
  intro h
  obtain ⟨j,hj⟩ := exists_ne i
  exact (hx j).ne' (flat line h j hj)

/-- For sites not on one line, the norm of the map at a parameter of the open triangle is less
than 1. -/
theorem norm_lt_one (line : area p ≠ 0) (hx : x ∈ inside) : ‖map p x‖ < 1 := by
  have r (i : Fin 3) : 0 < ‖point p x - p i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (away line hx i))
  have l0 := hx 0
  have l1 := hx 1
  have l2 := hx 2
  have r0 := r 0
  have r1 := r 1
  have r2 := r 2
  have pos : 0 < 4 * area p ^ 2 * (weights x 0 * weights x 1 * weights x 2) *
      (weights x 2 / (‖point p x - p 0‖ ^ 2 * ‖point p x - p 1‖ ^ 2) +
        weights x 1 / (‖point p x - p 0‖ ^ 2 * ‖point p x - p 2‖ ^ 2) +
          weights x 0 / (‖point p x - p 1‖ ^ 2 * ‖point p x - p 2‖ ^ 2)) := by
    positivity
  refine (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_map_sq_area (away line hx)]
  linarith

/-- If the point is none of the sites and some weight is zero, the map has norm 1. -/
theorem norm_edge (off : ∀ i, point p x ≠ p i) {k : Fin 3} (zero : weights x k = 0) :
    ‖map p x‖ = 1 := by
  have h : weights x 0 * weights x 1 * weights x 2 = 0 := by
    rw [← Fin.prod_univ_three]
    exact Finset.prod_eq_zero (Finset.mem_univ k) zero
  have e := norm_map_sq_area off
  rw [h,mul_zero,zero_mul,sub_zero] at e
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp e

/-- The square of the imaginary part of P conj Q is at most ‖P‖² ‖Q‖². -/
private theorem im_sq_le (P Q : ℂ) : (P * conj Q).im ^ 2 ≤ ‖P‖ ^ 2 * ‖Q‖ ^ 2 := by
  rw [sq,Complex.sq_norm,Complex.sq_norm,← Complex.normSq_conj Q,← Complex.normSq_mul]
  exact Complex.im_sq_le_normSq _

/-- For nonnegative a and b, a b times a squared sine is at most a b. -/
private theorem term_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (P Q : ℂ) :
    a * b * (P * conj Q).im ^ 2 / (‖P‖ ^ 2 * ‖Q‖ ^ 2) ≤ a * b := by
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right (mul_nonneg ha hb)
    (div_le_one_of_le₀ (im_sq_le P Q) (by positivity))

/-- If the point is none of the sites and the weights are nonnegative, then 1 minus the squared
norm of the map is at most four times the sum of the pairwise products of the weights. -/
theorem one_sub_le (off : ∀ i, point p x ≠ p i) (nn : ∀ i, 0 ≤ weights x i) :
    1 - ‖map p x‖ ^ 2 ≤
      4 * (weights x 0 * weights x 1 + weights x 0 * weights x 2 + weights x 1 * weights x 2) := by
  rw [norm_map_sq off]
  linarith [term_le (nn 0) (nn 1) (point p x - p 0) (point p x - p 1),
    term_le (nn 0) (nn 2) (point p x - p 0) (point p x - p 2),
    term_le (nn 1) (nn 2) (point p x - p 1) (point p x - p 2)]

/-- The weights are continuous in the parameters. -/
private theorem cont_weights (i : Fin 3) : Continuous fun x : ℝ × ℝ => weights x i := by
  fin_cases i
  · exact (continuous_const.sub continuous_fst).sub continuous_snd
  · exact continuous_fst
  · exact continuous_snd

/-- The point is continuous in the parameters. -/
private theorem cont_point : Continuous (point p) :=
  continuous_finsetSum _ fun i _ =>
    (Complex.continuous_ofReal.comp (cont_weights i)).mul continuous_const

/-- The map is continuous at each parameter whose point is none of the sites. -/
theorem continuousAt_of_ne (h : ∀ i, point p x ≠ p i) : ContinuousAt (map p) x := by
  have d (i : Fin 3) : Continuous fun x => point p x - p i := cont_point.sub continuous_const
  exact tendsto_finsetSum _ fun i _ =>
    (Complex.continuous_ofReal.comp (cont_weights i)).continuousAt.mul
      ((d i).continuousAt.div (Complex.continuous_conj.comp (d i)).continuousAt
        ((map_ne_zero _).mpr (sub_ne_zero.mpr (h i))))

/-- For sites not on one line, the map is continuous on the open triangle. -/
theorem continuousOn (line : area p ≠ 0) : ContinuousOn (map p) inside :=
  fun _ hx => (continuousAt_of_ne (away line hx)).continuousWithinAt

/-- For sites not on one line and ρ < 1, the set of parameters of the open triangle at which
the map has norm at most ρ is compact. -/
theorem compact (line : area p ≠ 0) {ρ : ℝ} (hρ : ρ < 1) :
    IsCompact {x | x ∈ inside ∧ ‖map p x‖ ≤ ρ} := by
  have F : Continuous fun x : ℝ × ℝ =>
      weights x 0 * weights x 1 + weights x 0 * weights x 2 + weights x 1 * weights x 2 :=
    (((cont_weights 0).mul (cont_weights 1)).add ((cont_weights 0).mul (cont_weights 2))).add
      ((cont_weights 1).mul (cont_weights 2))
  have closed : IsClosed {x | x ∈ inside ∧ ‖map p x‖ ≤ ρ} := by
    refine closure_subset_iff_isClosed.mp fun y hy => ?_
    obtain ⟨x,hx⟩ := Set.Nonempty.of_closure ⟨y,hy⟩
    have ρ0 : 0 ≤ ρ := (norm_nonneg _).trans hx.2
    have C : closure {x | x ∈ inside ∧ ‖map p x‖ ≤ ρ} ⊆ {x | (∀ i, 0 ≤ weights x i) ∧
        1 - ρ ^ 2 ≤ 4 * (weights x 0 * weights x 1 + weights x 0 * weights x 2 +
          weights x 1 * weights x 2)} := by
      refine closure_minimal (fun x hx => ⟨fun i => (hx.1 i).le,?_⟩) ?_
      · have sq := pow_le_pow_left₀ (norm_nonneg _) hx.2 2
        linarith [one_sub_le (away line hx.1) fun i => (hx.1 i).le]
      · rw [Set.setOf_and,Set.setOf_forall]
        exact (isClosed_iInter fun i => isClosed_le continuous_const (cont_weights i)).inter
          (isClosed_le continuous_const (continuous_const.mul F))
    obtain ⟨nn,big⟩ := C hy
    have off : ∀ i, point p y ≠ p i := fun i h => by
      have f := flat line h
      have zero : weights y 0 * weights y 1 + weights y 0 * weights y 2 +
          weights y 1 * weights y 2 = 0 := by
        fin_cases i
        · rw [f 1 (by decide),f 2 (by decide)]
          ring
        · rw [f 0 (by decide),f 2 (by decide)]
          ring
        · rw [f 0 (by decide),f 1 (by decide)]
          ring
      nlinarith
    have le : ‖map p y‖ ≤ ρ := ContinuousWithinAt.closure_le hy
      (continuousAt_of_ne off).norm.continuousWithinAt continuousWithinAt_const fun x hx => hx.2
    refine ⟨fun i => (nn i).lt_of_ne fun e => ?_,le⟩
    linarith [norm_edge off e.symm]
  refine (isCompact_Icc (a := ((0 : ℝ),(0 : ℝ))) (b := ((1 : ℝ),(1 : ℝ)))).of_isClosed_subset
    closed fun x hx => ?_
  have h0 : 0 < 1 - x.1 - x.2 := hx.1 0
  have h1 : 0 < x.1 := hx.1 1
  have h2 : 0 < x.2 := hx.1 2
  exact ⟨⟨h1.le,h2.le⟩,⟨by linarith,by linarith⟩⟩

end

end Max.Hypotheses.PolyMax.Offplane.Disc
