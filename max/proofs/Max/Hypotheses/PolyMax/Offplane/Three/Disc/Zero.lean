import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Sign
import Max.Hypotheses.PolyMax.Offplane.Three.Moment.Law

/-! # The map of a triangle to the disc: the zero beyond an edge

Let the sites p not be on one line, with a, b, c the lengths of the edges p₁p₂, p₀p₂, p₀p₁, and
let the parameters x lie in the far region: λ₀ > 0, λ₁ > 0, λ₂ < 0 for the weights λ and power
Π < 0. If Ξ = `Disc.map p x` vanishes, then

  λ₀ c = −λ₂ a and λ₁ c = −λ₂ b

(`Disc.zero_weights`). As the weights sum to 1, λ₂ (c − a − b) = c, and c > 0, so the sides fix
λ₂, then λ₀ and λ₁: Ξ has at most one zero in the far region (`Disc.zero_unique`).

Proof. No weight is zero, so the point z is no site (`Disc.off_of_ne`). Put Pᵢ = z − pᵢ,
u = √(−2Π), ζᵢ = u / Pᵢ and wᵢ = λᵢ ‖Pᵢ‖² / Π, and write E for the mean for w. The weights w
are nonzero of sum 1; E ζ = (u / Π) conj (Σ λᵢ Pᵢ) = 0 since z is the barycentre of the sites,
E ζ² = (u² / Π) conj Ξ = 0 and E |ζ|² = u² / Π = −2. So w and ζ form a `Moment.Law` with
s = −2, and `Moment.Law.weight` and `Moment.Law.inner` give

  λᵢ ‖Pᵢ‖² = Π (1 − 2λᵢ) and −2Π Re(Pⱼ conj Pᵢ) = ‖Pᵢ‖² ‖Pⱼ‖² for i ≠ j.

Since pᵢ − pⱼ = Pⱼ − Pᵢ, for {i, j, k} = {0, 1, 2} this gives
‖pᵢ − pⱼ‖² λᵢ λⱼ = Π (1 − λᵢ − λⱼ) = Π λₖ. Hence λ₀² c² = Π λ₀ λ₂ / λ₁ = λ₂² a² and
λ₁² c² = Π λ₁ λ₂ / λ₀ = λ₂² b², and the signs of the weights give the square roots.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Disc

open ComplexConjugate Triangle

set_option autoImplicit false
noncomputable section

variable {p : Fin 3 → ℂ} {x : ℝ × ℝ}

/-- For sites not on one line, no weight zero, the power Π negative and the map zero at x, the
weights λᵢ ‖Pᵢ‖² / Π on the points √(−2Π) / Pᵢ form a law with mean squared modulus −2. -/
private theorem law (line : area p ≠ 0) (h : ∀ i, weights x i ≠ 0) (hP : power p x < 0)
    (hz : map p x = 0) :
    Moment.Law (fun i => weights x i * ‖point p x - p i‖ ^ 2 / power p x)
      (fun i => (√(-2 * power p x) : ℂ) / (point p x - p i)) (-2) := by
  have P (i : Fin 3) : point p x - p i ≠ 0 := sub_ne_zero.mpr (off_of_ne line h i)
  have Pc (i : Fin 3) : conj (point p x - p i) ≠ 0 := (map_ne_zero _).mpr (P i)
  have hp : power p x ≠ 0 := hP.ne
  have hq : (power p x : ℂ) ≠ 0 := by exact_mod_cast hp
  have u2 : √(-2 * power p x) ^ 2 = -2 * power p x := Real.sq_sqrt (by linarith)
  refine ⟨fun i => ?_,?_,?_,?_,?_⟩
  · exact div_ne_zero (mul_ne_zero (h i) (pow_ne_zero 2 (norm_ne_zero_iff.mpr (P i)))) hP.ne
  · rw [← Finset.sum_div,← power]
    exact div_self hP.ne
  · have e (i : Fin 3) : ((weights x i * ‖point p x - p i‖ ^ 2 / power p x : ℝ) : ℂ) *
        ((√(-2 * power p x) : ℂ) / (point p x - p i)) =
        (√(-2 * power p x) : ℂ) / power p x * conj ((weights x i : ℂ) * (point p x - p i)) := by
      have := P i
      push_cast
      rw [← Complex.mul_conj',map_mul,Complex.conj_ofReal]
      field_simp
    simp only [e,← Finset.mul_sum,← map_sum,Disc.point_sub,map_zero,mul_zero]
  · have e (i : Fin 3) : ((weights x i * ‖point p x - p i‖ ^ 2 / power p x : ℝ) : ℂ) *
        ((√(-2 * power p x) : ℂ) / (point p x - p i)) ^ 2 =
        (√(-2 * power p x) : ℂ) ^ 2 / power p x *
          conj ((weights x i : ℂ) * ((point p x - p i) / conj (point p x - p i))) := by
      have := P i
      have := Pc i
      push_cast
      rw [← Complex.mul_conj',map_mul,map_div₀,Complex.conj_ofReal,Complex.conj_conj]
      field_simp
    rw [map] at hz
    simp only [e,← Finset.mul_sum,← map_sum,hz,map_zero,mul_zero]
  · have e (i : Fin 3) : weights x i * ‖point p x - p i‖ ^ 2 / power p x *
        ‖(√(-2 * power p x) : ℂ) / (point p x - p i)‖ ^ 2 = -2 * weights x i := by
      have := norm_ne_zero_iff.mpr (P i)
      rw [norm_div,Complex.norm_of_nonneg (Real.sqrt_nonneg _),div_pow,u2]
      field_simp
    simp only [e,← Finset.mul_sum,weights_sum,mul_one]

/-- For sites not on one line, no weight zero, the power Π negative and the map zero at x,
λᵢ ‖Pᵢ‖² = Π (1 − 2λᵢ) at each index i. -/
private theorem radius (line : area p ≠ 0) (h : ∀ i, weights x i ≠ 0) (hP : power p x < 0)
    (hz : map p x = 0) (i : Fin 3) :
    weights x i * ‖point p x - p i‖ ^ 2 = power p x * (1 - 2 * weights x i) := by
  have k := (law line h hP hz).weight (by norm_num) i
  have r := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (off_of_ne line h i))
  have hp : power p x ≠ 0 := hP.ne
  rw [norm_div,Complex.norm_of_nonneg (Real.sqrt_nonneg _),div_pow,
    Real.sq_sqrt (by linarith)] at k
  field_simp at k
  linear_combination -k

/-- For sites not on one line, no weight zero, the power Π negative and the map zero at x,
−2Π Re(Pⱼ conj Pᵢ) = ‖Pᵢ‖² ‖Pⱼ‖² for indices i ≠ j. -/
private theorem cross (line : area p ≠ 0) (h : ∀ i, weights x i ≠ 0) (hP : power p x < 0)
    (hz : map p x = 0) {i j : Fin 3} (hij : i ≠ j) :
    -2 * power p x * ((point p x - p j) * conj (point p x - p i)).re =
      ‖point p x - p i‖ ^ 2 * ‖point p x - p j‖ ^ 2 := by
  have k := (law line h hP hz).inner (by norm_num) hij
  have Pi := sub_ne_zero.mpr (off_of_ne line h i)
  have Pj := sub_ne_zero.mpr (off_of_ne line h j)
  have ri := norm_ne_zero_iff.mpr Pi
  have rj := norm_ne_zero_iff.mpr Pj
  have Pci : conj (point p x - p i) ≠ 0 := (map_ne_zero _).mpr Pi
  have Pcj : conj (point p x - p j) ≠ 0 := (map_ne_zero _).mpr Pj
  have e : (√(-2 * power p x) : ℂ) / (point p x - p i) *
      conj ((√(-2 * power p x) : ℂ) / (point p x - p j)) =
      ((√(-2 * power p x) ^ 2 / (‖point p x - p i‖ ^ 2 * ‖point p x - p j‖ ^ 2) : ℝ) : ℂ) *
        ((point p x - p j) * conj (point p x - p i)) := by
    push_cast
    rw [← Complex.mul_conj',← Complex.mul_conj',map_div₀,Complex.conj_ofReal]
    field_simp
  rw [e,Complex.re_ofReal_mul,Real.sq_sqrt (by linarith)] at k
  field_simp at k
  linear_combination k

/-- For sites not on one line, no weight zero, the power Π negative and the map zero at x,
‖pᵢ − pⱼ‖² λᵢ λⱼ = Π (1 − λᵢ − λⱼ) for indices i ≠ j. -/
private theorem side (line : area p ≠ 0) (h : ∀ i, weights x i ≠ 0) (hP : power p x < 0)
    (hz : map p x = 0) {i j : Fin 3} (hij : i ≠ j) :
    ‖p i - p j‖ ^ 2 * (weights x i * weights x j) =
      power p x * (1 - weights x i - weights x j) := by
  have d : ‖p i - p j‖ ^ 2 = ‖point p x - p i‖ ^ 2 + ‖point p x - p j‖ ^ 2 -
      2 * ((point p x - p j) * conj (point p x - p i)).re := by
    rw [show p i - p j = (point p x - p j) - (point p x - p i) by ring,Complex.sq_norm,
      Complex.normSq_sub,Complex.sq_norm,Complex.sq_norm]
    ring
  have ri := radius line h hP hz i
  have rj := radius line h hP hz j
  have c := cross line h hP hz hij
  apply mul_left_cancel₀ hP.ne
  rw [d]
  linear_combination power p x * (1 - weights x j) * ri +
    (power p x * weights x i + weights x i * ‖point p x - p i‖ ^ 2) * rj +
    weights x i * weights x j * c

/-- For sites not on one line, sites 0 and 1 differ. -/
private theorem ne_zero_one (line : area p ≠ 0) : p 0 ≠ p 1 := by
  intro e
  apply line
  rw [area,e,sub_self,map_zero,zero_mul,Complex.zero_im]

/-- For sites not on one line and parameters x with weights 0 and 1 positive, weight 2 negative
and the power negative, if the map vanishes at x, then weight 0 times the distance of sites 0
and 1 is −weight 2 times the distance of sites 1 and 2, and weight 1 times the distance of sites
0 and 1 is −weight 2 times the distance of sites 0 and 2. -/
theorem zero_weights {p : Fin 3 → ℂ} (line : area p ≠ 0) {x : ℝ × ℝ}
    (h0 : 0 < weights x 0) (h1 : 0 < weights x 1) (h2 : weights x 2 < 0) (hP : power p x < 0)
    (hz : map p x = 0) :
    weights x 0 * ‖p 0 - p 1‖ = -weights x 2 * ‖p 1 - p 2‖ ∧
      weights x 1 * ‖p 0 - p 1‖ = -weights x 2 * ‖p 0 - p 2‖ := by
  have h (i : Fin 3) : weights x i ≠ 0 := by
    fin_cases i
    exacts [h0.ne',h1.ne',h2.ne]
  have one : weights x 0 + weights x 1 + weights x 2 = 1 := by
    rw [← Fin.sum_univ_three]
    exact weights_sum x
  have s01 := side line h hP hz (i := 0) (j := 1) (by decide)
  have s02 := side line h hP hz (i := 0) (j := 2) (by decide)
  have s12 := side line h hP hz (i := 1) (j := 2) (by decide)
  have n2 : 0 ≤ -weights x 2 := neg_nonneg.mpr h2.le
  constructor
  · rw [← pow_left_inj₀ (mul_nonneg h0.le (norm_nonneg _)) (mul_nonneg n2 (norm_nonneg _))
      two_ne_zero]
    apply mul_left_cancel₀ (mul_ne_zero h1.ne' h2.ne)
    linear_combination weights x 0 * weights x 2 * s01 - weights x 2 ^ 2 * s12 -
      power p x * (weights x 0 * weights x 2 - weights x 2 ^ 2) * one
  · rw [← pow_left_inj₀ (mul_nonneg h1.le (norm_nonneg _)) (mul_nonneg n2 (norm_nonneg _))
      two_ne_zero]
    apply mul_left_cancel₀ (mul_ne_zero h0.ne' h2.ne)
    linear_combination weights x 1 * weights x 2 * s01 - weights x 2 ^ 2 * s02 -
      power p x * (weights x 1 * weights x 2 - weights x 2 ^ 2) * one

/-- For sites not on one line, if the map vanishes at parameters x and y, each with weights 0
and 1 positive, weight 2 negative and the power negative, then x = y. -/
theorem zero_unique {p : Fin 3 → ℂ} (line : area p ≠ 0) {x y : ℝ × ℝ}
    (hx0 : 0 < weights x 0) (hx1 : 0 < weights x 1) (hx2 : weights x 2 < 0) (hxP : power p x < 0)
    (hy0 : 0 < weights y 0) (hy1 : 0 < weights y 1) (hy2 : weights y 2 < 0) (hyP : power p y < 0)
    (hzx : map p x = 0) (hzy : map p y = 0) : x = y := by
  obtain ⟨x0,x1⟩ := zero_weights line hx0 hx1 hx2 hxP hzx
  obtain ⟨y0,y1⟩ := zero_weights line hy0 hy1 hy2 hyP hzy
  have ox : weights x 0 + weights x 1 + weights x 2 = 1 := by
    rw [← Fin.sum_univ_three]
    exact weights_sum x
  have oy : weights y 0 + weights y 1 + weights y 2 = 1 := by
    rw [← Fin.sum_univ_three]
    exact weights_sum y
  have c : 0 < ‖p 0 - p 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_zero_one line))
  have kx : weights x 2 * (‖p 0 - p 1‖ - ‖p 1 - p 2‖ - ‖p 0 - p 2‖) = ‖p 0 - p 1‖ := by
    linear_combination -x0 - x1 + ‖p 0 - p 1‖ * ox
  have ky : weights y 2 * (‖p 0 - p 1‖ - ‖p 1 - p 2‖ - ‖p 0 - p 2‖) = ‖p 0 - p 1‖ := by
    linear_combination -y0 - y1 + ‖p 0 - p 1‖ * oy
  have d : ‖p 0 - p 1‖ - ‖p 1 - p 2‖ - ‖p 0 - p 2‖ ≠ 0 := by
    intro d
    rw [d,mul_zero] at kx
    exact c.ne kx
  have e2 : weights x 2 = weights y 2 := mul_right_cancel₀ d (kx.trans ky.symm)
  have e1 : weights x 1 = weights y 1 := by
    apply mul_right_cancel₀ c.ne'
    rw [x1,y1,e2]
  exact Prod.ext e1 e2

end

end Max.Hypotheses.PolyMax.Offplane.Disc
