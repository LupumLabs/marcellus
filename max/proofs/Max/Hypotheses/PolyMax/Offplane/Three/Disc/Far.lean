import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Sign

/-! # The map of a triangle to the disc: the far region

Three sites p of the complex plane and parameters x, with weights λ, point z, Pᵢ = z − pᵢ,
rᵢ = ‖Pᵢ‖, dᵢⱼ = ‖pᵢ − pⱼ‖, A = `Disc.area p`, power Π = `Disc.power p x` and
Ξ = `Disc.map p x`. The far region (`Disc.far`) is the set of parameters with λ₀ > 0, λ₁ > 0,
λ₂ < 0 and Π < 0. The weights are affine and Π is a quadratic polynomial in them
(`Disc.power_eq`), so Π is continuous (`Disc.continuous_power`) and the far region is open
(`Disc.far_open`).

Let the sites not be on one line. On the far region the point is no site; of the three terms
of `Disc.norm_map_sq` the last two are at most 0 and the first is at most λ₀ λ₁, so
1 − ‖Ξ‖² ≤ 4 λ₀ λ₁ (`Disc.one_sub_le_far`). Since Im (conj P₁ P₂) = Im (conj (p₂ − p₁) P₂)
and the like, `Disc.cross_one_two` and its two companions give |λ₀| |A| ≤ r₂ d₁₂,
|λ₁| |A| ≤ r₂ d₀₂, |λ₂| |A| ≤ r₀ d₀₁ and |λ₂| |A| ≤ r₁ d₀₁. On the far region
−Π ≤ |λ₂| (λ₀ d₀₂² + λ₁ d₁₂²) by `Disc.power_eq`, and with `Disc.one_sub_norm_map_sq` these
bounds give the decay

  (1 − ‖Ξ‖²) |A|³ r₀ r₁ ≤ 4 D r₂, where D = d₁₂ d₀₂ d₀₁² (d₁₂ d₀₂² + d₀₂ d₁₂²)

(`Disc.decay_far`). For ρ < 1 the set of parameters of the far region with ‖Ξ‖ ≤ ρ is compact
(`Disc.far_compact`). It is bounded: with the decay, r₂ ≤ r₀ + d₀₂ and r₀ ≤ r₁ + d₀₁ bound r₀,
hence r₂, hence λ₀ and λ₁, and λ₂ = 1 − λ₀ − λ₁. It is closed: a limit y of its points has
λ₀ ≥ 0, λ₁ ≥ 0, λ₂ ≤ 0, Π ≤ 0 and 4 λ₀ λ₁ ≥ 1 − ρ² > 0, so its point is no site, Ξ is
continuous at y with ‖Ξ‖ ≤ ρ < 1 there, and `Disc.norm_map_lt_one_iff` gives λ₀ λ₁ λ₂ Π > 0,
so λ₂ < 0 and Π < 0.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Disc

open ComplexConjugate Triangle

set_option autoImplicit false
noncomputable section

/-- The far region: weights 0 and 1 positive, weight 2 negative, negative power. -/
def far (p : Fin 3 → ℂ) : Set (ℝ × ℝ) :=
  {x | 0 < weights x 0 ∧ 0 < weights x 1 ∧ weights x 2 < 0 ∧ power p x < 0}

/-- The weights are continuous in the parameters. -/
private theorem cont_weights (i : Fin 3) : Continuous fun x : ℝ × ℝ => weights x i := by
  fin_cases i
  · exact (continuous_const.sub continuous_fst).sub continuous_snd
  · exact continuous_fst
  · exact continuous_snd

/-- The power is continuous in the parameters. -/
theorem continuous_power (p : Fin 3 → ℂ) : Continuous (power p) :=
  Continuous.congr
    (((((cont_weights 0).mul (cont_weights 1)).mul continuous_const).add
      (((cont_weights 0).mul (cont_weights 2)).mul continuous_const)).add
        (((cont_weights 1).mul (cont_weights 2)).mul continuous_const))
    fun x => (power_eq p x).symm

/-- The far region is open. -/
theorem far_open (p : Fin 3 → ℂ) : IsOpen (far p) := by
  simp only [far,Set.setOf_and]
  exact (isOpen_lt continuous_const (cont_weights 0)).inter
    ((isOpen_lt continuous_const (cont_weights 1)).inter
      ((isOpen_lt (cont_weights 2) continuous_const).inter
        (isOpen_lt (continuous_power p) continuous_const)))

variable {p : Fin 3 → ℂ} {x : ℝ × ℝ}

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

/-- For sites not on one line, the point of a parameter of the far region is no site. -/
private theorem off_far (line : area p ≠ 0) (hx : x ∈ far p) : ∀ i, point p x ≠ p i :=
  off_of_ne line fun i => by
    fin_cases i
    exacts [hx.1.ne',hx.2.1.ne',hx.2.2.1.ne]

/-- The square of the imaginary part of P conj Q is at most ‖P‖² ‖Q‖². -/
private theorem im_sq_le (P Q : ℂ) : (P * conj Q).im ^ 2 ≤ ‖P‖ ^ 2 * ‖Q‖ ^ 2 := by
  rw [sq,Complex.sq_norm,Complex.sq_norm,← Complex.normSq_conj Q,← Complex.normSq_mul]
  exact Complex.im_sq_le_normSq _

/-- For a b ≥ 0, a b (Im (P conj Q))² / (‖P‖² ‖Q‖²) is at most a b. -/
private theorem term_le {a b : ℝ} (h : 0 ≤ a * b) (P Q : ℂ) :
    a * b * (P * conj Q).im ^ 2 / (‖P‖ ^ 2 * ‖Q‖ ^ 2) ≤ a * b := by
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right h (div_le_one_of_le₀ (im_sq_le P Q) (by positivity))

/-- For a b ≤ 0, a b (Im (P conj Q))² / (‖P‖² ‖Q‖²) is at most 0. -/
private theorem term_nonpos {a b : ℝ} (h : a * b ≤ 0) (P Q : ℂ) :
    a * b * (P * conj Q).im ^ 2 / (‖P‖ ^ 2 * ‖Q‖ ^ 2) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
    (by positivity)

/-- For sites not on one line and a parameter of the far region, 1 minus the squared norm of
the map is at most four times the product of weights 0 and 1. -/
theorem one_sub_le_far (line : area p ≠ 0) {x : ℝ × ℝ} (hx : x ∈ far p) :
    1 - ‖map p x‖ ^ 2 ≤ 4 * (weights x 0 * weights x 1) := by
  rw [norm_map_sq (off_far line hx)]
  linarith [term_le (mul_pos hx.1 hx.2.1).le (point p x - p 0) (point p x - p 1),
    term_nonpos (mul_nonpos_of_nonneg_of_nonpos hx.1.le hx.2.2.1.le) (point p x - p 0)
      (point p x - p 2),
    term_nonpos (mul_nonpos_of_nonneg_of_nonpos hx.2.1.le hx.2.2.1.le) (point p x - p 1)
      (point p x - p 2)]

/-- The imaginary part of conj P times Q is at most ‖P − Q‖ ‖Q‖ in absolute value. -/
private theorem im_le_left (P Q : ℂ) : |(conj P * Q).im| ≤ ‖P - Q‖ * ‖Q‖ := by
  have e : (conj P * Q).im = (conj (P - Q) * Q).im := by
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
    ring
  rw [e,← Complex.norm_conj (P - Q),← norm_mul]
  exact Complex.abs_im_le_norm _

/-- The imaginary part of conj P times Q is at most ‖P‖ ‖Q − P‖ in absolute value. -/
private theorem im_le_right (P Q : ℂ) : |(conj P * Q).im| ≤ ‖P‖ * ‖Q - P‖ := by
  have e : (conj P * Q).im = (conj P * (Q - P)).im := by
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
    ring
  rw [e,← Complex.norm_conj P,← norm_mul]
  exact Complex.abs_im_le_norm _

/-- The absolute value of weight 0 times that of the area is at most ‖P₂‖ ‖p₁ − p₂‖, where
P₂ is the point minus site 2. -/
private theorem bound_zero (p : Fin 3 → ℂ) (x : ℝ × ℝ) :
    |weights x 0| * |area p| ≤ ‖point p x - p 2‖ * ‖p 1 - p 2‖ := by
  have h := im_le_left (point p x - p 1) (point p x - p 2)
  rw [cross_one_two,sub_sub_sub_cancel_left,norm_sub_rev (p 2) (p 1),abs_mul] at h
  exact h.trans_eq (mul_comm _ _)

/-- The absolute value of weight 1 times that of the area is at most ‖P₂‖ ‖p₀ − p₂‖, where
P₂ is the point minus site 2. -/
private theorem bound_one (p : Fin 3 → ℂ) (x : ℝ × ℝ) :
    |weights x 1| * |area p| ≤ ‖point p x - p 2‖ * ‖p 0 - p 2‖ := by
  have h := im_le_right (point p x - p 2) (point p x - p 0)
  rwa [cross_two_zero,sub_sub_sub_cancel_left,norm_sub_rev (p 2) (p 0),abs_mul] at h

/-- The absolute value of weight 2 times that of the area is at most ‖P₀‖ ‖p₀ − p₁‖, where
P₀ is the point minus site 0. -/
private theorem bound_two (p : Fin 3 → ℂ) (x : ℝ × ℝ) :
    |weights x 2| * |area p| ≤ ‖point p x - p 0‖ * ‖p 0 - p 1‖ := by
  have h := im_le_right (point p x - p 0) (point p x - p 1)
  rwa [cross_zero_one,sub_sub_sub_cancel_left,abs_mul] at h

/-- The absolute value of weight 2 times that of the area is at most ‖p₀ − p₁‖ ‖P₁‖, where
P₁ is the point minus site 1. -/
private theorem bound_two' (p : Fin 3 → ℂ) (x : ℝ × ℝ) :
    |weights x 2| * |area p| ≤ ‖p 0 - p 1‖ * ‖point p x - p 1‖ := by
  have h := im_le_left (point p x - p 0) (point p x - p 1)
  rwa [cross_zero_one,sub_sub_sub_cancel_left,norm_sub_rev (p 1) (p 0),abs_mul] at h

/-- The arithmetic of the decay: for nonnegative a, u, v, w, r₀, r₁, r₂, d₀₁, d₀₂, d₁₂ with
u a ≤ r₂ d₁₂, v a ≤ r₂ d₀₂, w a ≤ r₀ d₀₁, w a ≤ d₀₁ r₁ and q ≤ w (u d₀₂² + v d₁₂²),
a⁵ u v w q ≤ d₁₂ d₀₂ d₀₁² (d₁₂ d₀₂² + d₀₂ d₁₂²) r₀ r₁ r₂³. -/
private theorem decay_aux {a u v w q r₀ r₁ r₂ d₀₁ d₀₂ d₁₂ : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (h₀ : 0 ≤ r₀) (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (e₀₁ : 0 ≤ d₀₁)
    (e₀₂ : 0 ≤ d₀₂) (e₁₂ : 0 ≤ d₁₂) (bu : u * a ≤ r₂ * d₁₂) (bv : v * a ≤ r₂ * d₀₂)
    (bw : w * a ≤ r₀ * d₀₁) (bw' : w * a ≤ d₀₁ * r₁) (hq : q ≤ w * (u * d₀₂ ^ 2 + v * d₁₂ ^ 2)) :
    a ^ 5 * u * v * w * q ≤
      d₁₂ * d₀₂ * d₀₁ ^ 2 * (d₁₂ * d₀₂ ^ 2 + d₀₂ * d₁₂ ^ 2) * (r₀ * r₁ * r₂ ^ 3) := by
  have m₁ := mul_le_mul bu bv (by positivity) (by positivity)
  have m₂ := mul_le_mul bw bw' (by positivity) (by positivity)
  have m₃ : u * a * d₀₂ ^ 2 + v * a * d₁₂ ^ 2 ≤ r₂ * d₁₂ * d₀₂ ^ 2 + r₂ * d₀₂ * d₁₂ ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_right bu (sq_nonneg _))
      (mul_le_mul_of_nonneg_right bv (sq_nonneg _))
  have m := mul_le_mul (mul_le_mul m₁ m₂ (by positivity) (by positivity)) m₃ (by positivity)
    (by positivity)
  have k := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ a ^ 5 * u * v * w)
  linarith

/-- For sites not on one line and a parameter of the far region, with Pᵢ the point minus
site i and dᵢⱼ = ‖pᵢ − pⱼ‖, 1 minus the squared norm of the map, times the cube of the
absolute value of the area, times ‖P₀‖ ‖P₁‖, is at most 4 D ‖P₂‖, where
D = d₁₂ d₀₂ d₀₁² (d₁₂ d₀₂² + d₀₂ d₁₂²). -/
theorem decay_far (line : area p ≠ 0) {x : ℝ × ℝ} (hx : x ∈ far p) :
    (1 - ‖map p x‖ ^ 2) * |area p| ^ 3 * (‖point p x - p 0‖ * ‖point p x - p 1‖) ≤
      4 * (‖p 1 - p 2‖ * ‖p 0 - p 2‖ * ‖p 0 - p 1‖ ^ 2 *
        (‖p 1 - p 2‖ * ‖p 0 - p 2‖ ^ 2 + ‖p 0 - p 2‖ * ‖p 1 - p 2‖ ^ 2)) *
          ‖point p x - p 2‖ := by
  obtain ⟨h0,h1,h2,hP⟩ := hx
  have off := off_far line ⟨h0,h1,h2,hP⟩
  have r (i : Fin 3) : 0 < ‖point p x - p i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (off i))
  have r0 := r 0
  have r1 := r 1
  have r2 := r 2
  have b0 := bound_zero p x
  have b1 := bound_one p x
  have b2 := bound_two p x
  have b2' := bound_two' p x
  rw [abs_of_pos h0] at b0
  rw [abs_of_pos h1] at b1
  rw [abs_of_neg h2] at b2 b2'
  have hq : -power p x ≤ -weights x 2 *
      (weights x 0 * ‖p 0 - p 2‖ ^ 2 + weights x 1 * ‖p 1 - p 2‖ ^ 2) := by
    have := mul_nonneg (mul_pos h0 h1).le (sq_nonneg ‖p 0 - p 1‖)
    rw [power_eq]
    linarith
  have k := decay_aux (abs_nonneg (area p)) h0.le h1.le (neg_pos.mpr h2).le r0.le r1.le r2.le
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) b0 b1 b2 b2' hq
  have k' := mul_le_mul_of_nonneg_left k (by positivity :
    0 ≤ 4 * ‖point p x - p 0‖ * ‖point p x - p 1‖)
  rw [one_sub_norm_map_sq off,← sq_abs (area p),div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  linarith

/-- From c r₀ r₁ ≤ E r₂, r₂ ≤ r₀ + d₀₂, r₀ ≤ r₁ + d₀₁ and c t = 2 E, with c and r₀ positive
and E, t, d₀₁, d₀₂ nonnegative, r₂ ≤ 2 d₀₂ + d₀₁ + t. -/
private theorem radius_le {c E t r₀ r₁ r₂ d₀₁ d₀₂ : ℝ} (hc : 0 < c) (hE : 0 ≤ E)
    (ht : c * t = 2 * E) (ht0 : 0 ≤ t) (h₀ : 0 < r₀) (e₀₁ : 0 ≤ d₀₁) (e₀₂ : 0 ≤ d₀₂)
    (h : c * (r₀ * r₁) ≤ E * r₂) (t₂ : r₂ ≤ r₀ + d₀₂) (t₀ : r₀ ≤ r₁ + d₀₁) :
    r₂ ≤ 2 * d₀₂ + d₀₁ + t := by
  suffices s : r₀ ≤ d₀₂ + d₀₁ + t by linarith
  by_contra hlt
  push Not at hlt
  have m₁ := mul_lt_mul_of_pos_left (by linarith : d₀₂ + t < r₁) (mul_pos hc h₀)
  have m₂ := mul_le_mul_of_nonneg_left t₂ hE
  have m₃ := mul_le_mul_of_nonneg_left (by linarith : d₀₂ ≤ r₀) hE
  have m₄ := mul_nonneg (mul_pos hc h₀).le e₀₂
  have m₅ : c * r₀ * t = 2 * E * r₀ := by rw [mul_right_comm,ht]
  linarith

/-- For sites not on one line and ρ < 1, the set of parameters of the far region at which the
map has norm at most ρ is compact. -/
theorem far_compact (line : area p ≠ 0) {ρ : ℝ} (hρ : ρ < 1) :
    IsCompact {x | x ∈ far p ∧ ‖map p x‖ ≤ ρ} := by
  have closed : IsClosed {x | x ∈ far p ∧ ‖map p x‖ ≤ ρ} := by
    refine closure_subset_iff_isClosed.mp fun y hy => ?_
    obtain ⟨x,hx⟩ := Set.Nonempty.of_closure ⟨y,hy⟩
    have ρ0 : 0 ≤ ρ := (norm_nonneg _).trans hx.2
    have C : closure {x | x ∈ far p ∧ ‖map p x‖ ≤ ρ} ⊆ {x | 0 ≤ weights x 0 ∧
        0 ≤ weights x 1 ∧ weights x 2 ≤ 0 ∧ power p x ≤ 0 ∧
          1 - ρ ^ 2 ≤ 4 * (weights x 0 * weights x 1)} := by
      refine closure_minimal (fun x hx => ⟨hx.1.1.le,hx.1.2.1.le,hx.1.2.2.1.le,hx.1.2.2.2.le,?_⟩) ?_
      · have sq := pow_le_pow_left₀ (norm_nonneg _) hx.2 2
        linarith [one_sub_le_far line hx.1]
      · simp only [Set.setOf_and]
        exact (isClosed_le continuous_const (cont_weights 0)).inter
          ((isClosed_le continuous_const (cont_weights 1)).inter
            ((isClosed_le (cont_weights 2) continuous_const).inter
              ((isClosed_le (continuous_power p) continuous_const).inter
                (isClosed_le continuous_const
                  (continuous_const.mul ((cont_weights 0).mul (cont_weights 1)))))))
    obtain ⟨n0,n1,n2,nP,big⟩ := C hy
    have pos : 0 < weights y 0 * weights y 1 := by nlinarith
    have l0 : 0 < weights y 0 := n0.lt_of_ne fun e => by
      rw [← e,zero_mul] at pos
      exact pos.false
    have l1 : 0 < weights y 1 := n1.lt_of_ne fun e => by
      rw [← e,mul_zero] at pos
      exact pos.false
    have off : ∀ i, point p y ≠ p i := fun i h => by
      fin_cases i
      · exact l1.ne' (flat line h 1 (by decide))
      · exact l0.ne' (flat line h 0 (by decide))
      · exact l0.ne' (flat line h 0 (by decide))
    have le : ‖map p y‖ ≤ ρ := ContinuousWithinAt.closure_le hy
      (continuousAt_of_ne off).norm.continuousWithinAt continuousWithinAt_const fun x hx => hx.2
    have prod := (norm_map_lt_one_iff line off).mp (le.trans_lt hρ)
    have l2 : weights y 2 < 0 := n2.lt_of_ne fun e => by
      rw [e,mul_zero,zero_mul] at prod
      exact prod.false
    have lP : power p y < 0 := nP.lt_of_ne fun e => by
      rw [e,mul_zero] at prod
      exact prod.false
    exact ⟨⟨l0,l1,l2,lP⟩,le⟩
  have ha : 0 < |area p| := abs_pos.mpr line
  obtain ⟨B,hB⟩ : ∃ B : ℝ, ∀ x ∈ {x | x ∈ far p ∧ ‖map p x‖ ≤ ρ},
      weights x 0 ≤ B ∧ weights x 1 ≤ B := by
    refine ⟨(2 * ‖p 0 - p 2‖ + ‖p 0 - p 1‖ + 2 * (4 * (‖p 1 - p 2‖ * ‖p 0 - p 2‖ *
      ‖p 0 - p 1‖ ^ 2 * (‖p 1 - p 2‖ * ‖p 0 - p 2‖ ^ 2 + ‖p 0 - p 2‖ * ‖p 1 - p 2‖ ^ 2))) /
        ((1 - ρ ^ 2) * |area p| ^ 3)) * (‖p 1 - p 2‖ + ‖p 0 - p 2‖) / |area p|,fun x hx => ?_⟩
    have ρ0 : 0 ≤ ρ := (norm_nonneg _).trans hx.2
    have c : 0 < (1 - ρ ^ 2) * |area p| ^ 3 := mul_pos (by nlinarith) (pow_pos ha 3)
    have off := off_far line hx.1
    have r0 : 0 < ‖point p x - p 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (off 0))
    have sq := pow_le_pow_left₀ (norm_nonneg _) hx.2 2
    have dec := decay_far line hx.1
    have h : (1 - ρ ^ 2) * |area p| ^ 3 * (‖point p x - p 0‖ * ‖point p x - p 1‖) ≤
        4 * (‖p 1 - p 2‖ * ‖p 0 - p 2‖ * ‖p 0 - p 1‖ ^ 2 *
          (‖p 1 - p 2‖ * ‖p 0 - p 2‖ ^ 2 + ‖p 0 - p 2‖ * ‖p 1 - p 2‖ ^ 2)) *
            ‖point p x - p 2‖ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (by positivity)).trans dec
    have t₂ : ‖point p x - p 2‖ ≤ ‖point p x - p 0‖ + ‖p 0 - p 2‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have t₀ : ‖point p x - p 0‖ ≤ ‖point p x - p 1‖ + ‖p 0 - p 1‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ (p 1) _).trans_eq (by rw [norm_sub_rev (p 1)])
    have R := radius_le c (by positivity) (mul_div_cancel₀ _ c.ne') (by positivity) r0
      (norm_nonneg _) (norm_nonneg _) h t₂ t₀
    have b0 := bound_zero p x
    have b1 := bound_one p x
    rw [abs_of_pos hx.1.1] at b0
    rw [abs_of_pos hx.1.2.1] at b1
    have R0 := (norm_nonneg (point p x - p 2)).trans R
    have m₀ := mul_le_mul_of_nonneg_right R (norm_nonneg (p 1 - p 2))
    have m₁ := mul_le_mul_of_nonneg_right R (norm_nonneg (p 0 - p 2))
    have n₀ := mul_nonneg R0 (norm_nonneg (p 0 - p 2))
    have n₁ := mul_nonneg R0 (norm_nonneg (p 1 - p 2))
    rw [le_div_iff₀ ha,le_div_iff₀ ha]
    constructor <;> linarith
  refine (isCompact_Icc (a := ((0 : ℝ),-2 * B)) (b := (B,(0 : ℝ)))).of_isClosed_subset closed
    fun x hx => ?_
  have h0 : 0 < 1 - x.1 - x.2 := hx.1.1
  have h1 : 0 < x.1 := hx.1.2.1
  have h2 : x.2 < 0 := hx.1.2.2.1
  have b0 : 1 - x.1 - x.2 ≤ B := (hB x hx).1
  have b1 : x.1 ≤ B := (hB x hx).2
  exact ⟨⟨h1.le,by linarith⟩,⟨b1,h2.le⟩⟩

end

end Max.Hypotheses.PolyMax.Offplane.Disc
