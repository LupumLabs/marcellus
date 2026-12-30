import Max.Hypotheses.PolyMax.Offplane.Three.Moment.Fold
import Max.Hypotheses.PolyMax.Offplane.Three.Moment.Law

/-! # Moments of a signed law at a fold

Let complex numbers c₀, c₁, c₂ carry real weights w₀, w₁, w₂ of sum 1 with w₀ < 0 and w₁ < 0,
write E for the mean with these weights, X = Re c and Y = Im c. Suppose E c = 0,
E c² = −1/3 and E |c|² = −1 (a signed law at a fold, `Anti`), and write mⱼₖ = E XʲYᵏ
(`mom`). Then:

* m₁₀ = 0, m₀₁ = 0, m₂₀ = −2/3, m₀₂ = −1/3 and m₁₁ = 0 (`Anti.second`);
* every real function g on the three points is g = E g − (3/2) E[gX] X − 3 E[gY] Y
  (`Anti.complete`);
* the points Z = √(3/2) X + i √3 Y with the weights w satisfy `Law` with s = −2: the
  weights are nonzero, E Z = 0, E Z² = 0 and E |Z|² = −2 (`Anti.law`);
* Δ = (5m₂₁ − 2m₀₃)(6m₂₁ − 4m₀₃) − (6m₁₂ − m₃₀)(2m₃₀ − 8m₁₂) is positive (`Anti.det_pos`);
* T = (m₃₀ − 6m₁₂)² + 4(3m₂₁ − 2m₀₃)(m₂₁ − m₀₃) is positive (`Anti.turn_pos`);
* G₋ = 2(6m₂₁ − 4m₀₃)² + 2(2m₃₀ − 8m₁₂)² − (2/3)(−4m₄₀ + 36m₂₂) − 16(m₂₁ + m₀₃)m₂₁ +
  (m₃₀ − 6m₁₂)(2m₃₀ − 8m₁₂) is positive (`Anti.cusp_pos`).

Δ and T are the polynomials of `Fold.det_pos` and `Fold.turn_pos`; G₋ is that of
`Fold.cusp_bound` with the sign of (2/3)(−4m₄₀ + 36m₂₂) reversed.

These rest on closed forms. Let zᵢ = √(3/2) Xᵢ + i √3 Yᵢ, R + iI = z₀z₁z₂ and
R′ + iI′ = z₀ + z₁ + z₂. Then

  Δ = (4/27)(3R² + 3I² − RR′ − II′), T = (2/27)(4R² + 3I² + II′),
  G₋ = (2/27)(24R² + 15I² + RR′ − II′ + R′² + 2I′² − 12)

(`Anti.det`, `Anti.turn`, `Anti.cusp`). Put M = R² + I². By `Law.product` and `Law.one_lt`,
R′² + I′² = M + 8 and M > 1. Hence (RR′ + II′)² ≤ M(M + 8) < 9M² and (II′)² ≤ M(M + 8) < 9M²,
so RR′ + II′ < 3M and −II′ < 3M ≤ 4R² + 3I². Moreover

  24R² + 15I² + RR′ − II′ + R′² + 2I′² − 12
    = (R + R′)²/2 + (3/2)(I′ − I/3)² + (R′² + I′² − M − 8)/2 + 24R² + (46/3)I² − 8,

and 24R² + (46/3)I² − 8 ≥ (46/3)M − 8 > 0.

For the closed forms, put r = (3/2)m₃₀ − 9m₁₂, r′ = (3/2)m₃₀ + 3m₁₂, q = (9/2)m₂₁ − 3m₀₃ and
q′ = (3/2)m₂₁ + 3m₀₃. By `Law.cube` and `Law.mixed`, R = √(3/2) r, R′ = −√(3/2) r′,
I = √3 q and I′ = −√3 q′. By `Law.fourth`, `Law.mixed_square` and `Law.quartic`,

  R′R − I′I = (9/4)m₄₀ − 27m₂₂ + 9m₀₄,  (−R′² + I′² + R′R + I′I)/2 = (9/4)m₄₀ − 9m₀₄,
  4 − R′² − I′² = (9/4)m₄₀ + 9m₂₂ + 9m₀₄,

so −4m₄₀ + 36m₂₂ = (12 + R′² − 7I′² − 15RR′ + 7II′)/9. The rest is expansion with
√(3/2)² = 3/2 and √3² = 3.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Moment

set_option autoImplicit false

variable {w : Fin 3 → ℝ} {c : Fin 3 → ℂ}

/-- A law on three complex numbers with weights 0 and 1 negative, of sum 1, mean 0, second
moment −1/3 and mean squared modulus −1. -/
structure Anti (w : Fin 3 → ℝ) (c : Fin 3 → ℂ) : Prop where
  /-- The weight 0 is negative. -/
  neg0 : w 0 < 0
  /-- The weight 1 is negative. -/
  neg1 : w 1 < 0
  /-- The weights sum to 1. -/
  one : ∑ i, w i = 1
  /-- The mean is 0. -/
  mean : ∑ i, (w i : ℂ) * c i = 0
  /-- The second moment is −1/3. -/
  square : ∑ i, (w i : ℂ) * c i ^ 2 = -(1 / 3)
  /-- The mean squared modulus is −1. -/
  size : ∑ i, w i * ‖c i‖ ^ 2 = -1

/-- For a signed law at a fold, m₁₀ = 0, m₀₁ = 0, m₂₀ = −2/3, m₀₂ = −1/3 and m₁₁ = 0:
E X = E Y = 0, E X² = −2/3, E Y² = −1/3 and E XY = 0. -/
theorem Anti.second (h : Anti w c) :
    mom w c 1 0 = 0 ∧ mom w c 0 1 = 0 ∧ mom w c 2 0 = -(2 / 3) ∧ mom w c 0 2 = -(1 / 3) ∧
      mom w c 1 1 = 0 := by
  have m := h.mean
  have s := h.square
  have n := h.size
  rw [Fin.sum_univ_three] at m s n
  simp only [Complex.sq_norm, Complex.normSq_apply] at n
  have m1 := congrArg Complex.re m
  have m2 := congrArg Complex.im m
  have s1 := congrArg Complex.re s
  have s2 := congrArg Complex.im s
  simp [pow_two] at m1 m2 s1 s2
  simp only [mom, Fin.sum_univ_three, pow_one, pow_zero, mul_one]
  exact ⟨by linear_combination m1, by linear_combination m2,
    by linear_combination (n + s1) / 2, by linear_combination (n - s1) / 2,
    by linear_combination s2 / 2⟩

/-- The squared modulus as a complex number. -/
private lemma nsq (u : ℂ) : (‖u‖ : ℂ) ^ 2 = ((u.re ^ 2 + u.im ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
  ring_nf

/-- The fourth power of the modulus. -/
private lemma n4 (u : ℂ) : ‖u‖ ^ 4 = (u.re ^ 2 + u.im ^ 2) ^ 2 := by
  rw [show ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 by ring, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The square of √(3/2). -/
private lemma sa : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)

/-- The square of √3. -/
private lemma sb : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- For a law with mean squared modulus −2, the sum of the points is minus the mean of
|Z|² Z. -/
private lemma sum_eq {z : Fin 3 → ℂ} (h : Law w z (-2)) :
    z 0 + z 1 + z 2 = -∑ i, (w i : ℂ) * ((‖z i‖ : ℂ) ^ 2 * z i) := by
  rw [h.mixed (by norm_num)]
  push_cast
  ring

/-- For a signed law at a fold and real a, b with a² = 3/2 and b² = 3, the points
a Xᵢ + i b Yᵢ carry a law with mean squared modulus −2. -/
private lemma iso (h : Anti w c) {a b : ℝ} (ha : a ^ 2 = 3 / 2) (hb : b ^ 2 = 3)
    {z : Fin 3 → ℂ}
    (hz : ∀ i, z i = ((a * (c i).re : ℝ) : ℂ) + ((b * (c i).im : ℝ) : ℂ) * Complex.I) :
    Law w z (-2) := by
  obtain ⟨mx, my, xx, yy, xy⟩ := h.second
  simp only [mom, Fin.sum_univ_three, pow_one, pow_zero, mul_one] at mx my xx yy xy
  have one := h.one
  rw [Fin.sum_univ_three] at one
  have h0 := h.neg0
  have h1 := h.neg1
  refine ⟨?_, h.one, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact h0.ne
    · exact h1.ne
    · exact (show (0 : ℝ) < w 2 by linarith).ne'
  · simp only [Fin.sum_univ_three, hz]
    apply Complex.ext <;> simp
    · linear_combination a * mx
    · linear_combination b * my
  · simp only [Fin.sum_univ_three, hz]
    apply Complex.ext <;> simp [pow_two]
    · linear_combination a ^ 2 * xx - b ^ 2 * yy - 2 / 3 * ha + 1 / 3 * hb
    · linear_combination 2 * a * b * xy
  · simp only [Fin.sum_univ_three, hz, Complex.sq_norm, Complex.normSq_apply]
    simp
    linear_combination a ^ 2 * xx + b ^ 2 * yy - 2 / 3 * ha - 1 / 3 * hb

/-- For a signed law at a fold and real a, b with a² = 3/2 and b² = 3, the real and
imaginary parts of the product and of the sum of the points a Xᵢ + i b Yᵢ in terms of the
third moments. -/
private lemma frame (h : Anti w c) {a b : ℝ} (ha : a ^ 2 = 3 / 2) (hb : b ^ 2 = 3)
    {z : Fin 3 → ℂ}
    (hz : ∀ i, z i = ((a * (c i).re : ℝ) : ℂ) + ((b * (c i).im : ℝ) : ℂ) * Complex.I) :
    (z 0 * z 1 * z 2).re = a * (3 / 2 * mom w c 3 0 - 9 * mom w c 1 2) ∧
    (z 0 * z 1 * z 2).im = b * (9 / 2 * mom w c 2 1 - 3 * mom w c 0 3) ∧
    (z 0 + z 1 + z 2).re = -(a * (3 / 2 * mom w c 3 0 + 3 * mom w c 1 2)) ∧
    (z 0 + z 1 + z 2).im = -(b * (3 / 2 * mom w c 2 1 + 3 * mom w c 0 3)) := by
  have hZ := iso h ha hb hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : (z 0 * z 1 * z 2).re = a ^ 3 * mom w c 3 0 - 3 * a * b ^ 2 * mom w c 1 2 := by
      rw [← hZ.cube]
      simp only [mom, Fin.sum_univ_three, hz]
      simp [pow_succ]
      ring
    linear_combination e + a * mom w c 3 0 * ha - 3 * a * mom w c 1 2 * hb
  · have e : (z 0 * z 1 * z 2).im = 3 * a ^ 2 * b * mom w c 2 1 - b ^ 3 * mom w c 0 3 := by
      rw [← hZ.cube]
      simp only [mom, Fin.sum_univ_three, hz]
      simp [pow_succ]
      ring
    linear_combination e + 3 * b * mom w c 2 1 * ha - b * mom w c 0 3 * hb
  · have e : (z 0 + z 1 + z 2).re = -(a ^ 3 * mom w c 3 0 + a * b ^ 2 * mom w c 1 2) := by
      rw [sum_eq hZ]
      simp only [mom, Fin.sum_univ_three, nsq, hz]
      simp [pow_succ]
      ring
    linear_combination e - a * mom w c 3 0 * ha - a * mom w c 1 2 * hb
  · have e : (z 0 + z 1 + z 2).im = -(a ^ 2 * b * mom w c 2 1 + b ^ 3 * mom w c 0 3) := by
      rw [sum_eq hZ]
      simp only [mom, Fin.sum_univ_three, nsq, hz]
      simp [pow_succ]
      ring
    linear_combination e - b * mom w c 2 1 * ha - b * mom w c 0 3 * hb

/-- For a signed law at a fold and real a, b with a² = 3/2 and b² = 3, three relations
between the product and the sum of the points a Xᵢ + i b Yᵢ and the fourth moments. -/
private lemma four (h : Anti w c) {a b : ℝ} (ha : a ^ 2 = 3 / 2) (hb : b ^ 2 = 3)
    {z : Fin 3 → ℂ}
    (hz : ∀ i, z i = ((a * (c i).re : ℝ) : ℂ) + ((b * (c i).im : ℝ) : ℂ) * Complex.I) :
    (z 0 + z 1 + z 2).re * (z 0 * z 1 * z 2).re - (z 0 + z 1 + z 2).im * (z 0 * z 1 * z 2).im =
      9 / 4 * mom w c 4 0 - 27 * mom w c 2 2 + 9 * mom w c 0 4 ∧
    (-(z 0 + z 1 + z 2).re ^ 2 + (z 0 + z 1 + z 2).im ^ 2 +
      (z 0 + z 1 + z 2).re * (z 0 * z 1 * z 2).re +
      (z 0 + z 1 + z 2).im * (z 0 * z 1 * z 2).im) / 2 =
      9 / 4 * mom w c 4 0 - 9 * mom w c 0 4 ∧
    4 - (z 0 + z 1 + z 2).re ^ 2 - (z 0 + z 1 + z 2).im ^ 2 =
      9 / 4 * mom w c 4 0 + 9 * mom w c 2 2 + 9 * mom w c 0 4 := by
  have hZ := iso h ha hb hz
  have k4 : (∑ i, (w i : ℂ) * z i ^ 4).re =
      a ^ 4 * mom w c 4 0 - 6 * a ^ 2 * b ^ 2 * mom w c 2 2 + b ^ 4 * mom w c 0 4 := by
    simp only [mom, Fin.sum_univ_three, hz]
    simp [pow_succ]
    ring
  have k2 : (∑ i, (w i : ℂ) * ((‖z i‖ : ℂ) ^ 2 * z i ^ 2)).re =
      a ^ 4 * mom w c 4 0 - b ^ 4 * mom w c 0 4 := by
    simp only [mom, Fin.sum_univ_three, nsq, hz]
    simp [pow_succ]
    ring
  have k0 : ∑ i, w i * ‖z i‖ ^ 4 =
      a ^ 4 * mom w c 4 0 + 2 * a ^ 2 * b ^ 2 * mom w c 2 2 + b ^ 4 * mom w c 0 4 := by
    simp only [mom, Fin.sum_univ_three, n4, hz]
    simp [pow_succ]
    ring
  rw [hZ.fourth] at k4
  rw [hZ.mixed_square (by norm_num)] at k2
  rw [hZ.quartic (by norm_num), Complex.sq_norm, Complex.normSq_apply] at k0
  generalize z 0 + z 1 + z 2 = e at k4 k2 k0 ⊢
  generalize z 0 * z 1 * z 2 = p at k4 k2 k0 ⊢
  simp [pow_two] at k4 k2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination k4 + ((a ^ 2 + 3 / 2) * mom w c 4 0 - 6 * b ^ 2 * mom w c 2 2) * ha +
      (-9 * mom w c 2 2 + (b ^ 2 + 3) * mom w c 0 4) * hb
  · linear_combination k2 + (a ^ 2 + 3 / 2) * mom w c 4 0 * ha - (b ^ 2 + 3) * mom w c 0 4 * hb
  · linear_combination k0 + ((a ^ 2 + 3 / 2) * mom w c 4 0 + 2 * b ^ 2 * mom w c 2 2) * ha +
      (3 * mom w c 2 2 + (b ^ 2 + 3) * mom w c 0 4) * hb

/-- For a signed law at a fold, the points Z = √(3/2) X + i √3 Y with the weights w satisfy
`Law` with s = −2: the weights are nonzero, E Z = 0, E Z² = 0 and E |Z|² = −2. -/
theorem Anti.law (h : Anti w c) :
    Law w (fun i => ((Real.sqrt (3 / 2) * (c i).re : ℝ) : ℂ) +
      ((Real.sqrt 3 * (c i).im : ℝ) : ℂ) * Complex.I) (-2) :=
  iso h sa sb fun _ => rfl

/-- For a signed law at a fold, let zᵢ = √(3/2) Xᵢ + i √3 Yᵢ, R + iI = z₀z₁z₂ and
R′ + iI′ = z₀ + z₁ + z₂. Then (5m₂₁ − 2m₀₃)(6m₂₁ − 4m₀₃) − (6m₁₂ − m₃₀)(2m₃₀ − 8m₁₂)
equals (4/27)(3R² + 3I² − RR′ − II′). -/
theorem Anti.det (h : Anti w c) {z : Fin 3 → ℂ}
    (hz : ∀ i, z i = ((Real.sqrt (3 / 2) * (c i).re : ℝ) : ℂ) +
      ((Real.sqrt 3 * (c i).im : ℝ) : ℂ) * Complex.I) :
    (5 * mom w c 2 1 - 2 * mom w c 0 3) * (6 * mom w c 2 1 - 4 * mom w c 0 3) -
      (6 * mom w c 1 2 - mom w c 3 0) * (2 * mom w c 3 0 - 8 * mom w c 1 2) =
    4 / 27 * (3 * (z 0 * z 1 * z 2).re ^ 2 + 3 * (z 0 * z 1 * z 2).im ^ 2 -
      (z 0 * z 1 * z 2).re * (z 0 + z 1 + z 2).re -
      (z 0 * z 1 * z 2).im * (z 0 + z 1 + z 2).im) := by
  obtain ⟨hR, hI, hR', hI'⟩ := frame h sa sb hz
  rw [hR, hI, hR', hI']
  generalize mom w c 3 0 = x30
  generalize mom w c 1 2 = x12
  generalize mom w c 2 1 = x21
  generalize mom w c 0 3 = x03
  linear_combination
    -(4 / 27) * (3 * (3 / 2 * x30 - 9 * x12) ^ 2 +
      (3 / 2 * x30 - 9 * x12) * (3 / 2 * x30 + 3 * x12)) * sa -
    (4 / 27) * (3 * (9 / 2 * x21 - 3 * x03) ^ 2 +
      (9 / 2 * x21 - 3 * x03) * (3 / 2 * x21 + 3 * x03)) * sb

/-- For a signed law at a fold, let zᵢ = √(3/2) Xᵢ + i √3 Yᵢ, R + iI = z₀z₁z₂ and
R′ + iI′ = z₀ + z₁ + z₂. Then (m₃₀ − 6m₁₂)² + 4(3m₂₁ − 2m₀₃)(m₂₁ − m₀₃) equals
(2/27)(4R² + 3I² + II′). -/
theorem Anti.turn (h : Anti w c) {z : Fin 3 → ℂ}
    (hz : ∀ i, z i = ((Real.sqrt (3 / 2) * (c i).re : ℝ) : ℂ) +
      ((Real.sqrt 3 * (c i).im : ℝ) : ℂ) * Complex.I) :
    (mom w c 3 0 - 6 * mom w c 1 2) ^ 2 +
      4 * (3 * mom w c 2 1 - 2 * mom w c 0 3) * (mom w c 2 1 - mom w c 0 3) =
    2 / 27 * (4 * (z 0 * z 1 * z 2).re ^ 2 + 3 * (z 0 * z 1 * z 2).im ^ 2 +
      (z 0 * z 1 * z 2).im * (z 0 + z 1 + z 2).im) := by
  obtain ⟨hR, hI, -, hI'⟩ := frame h sa sb hz
  rw [hR, hI, hI']
  generalize mom w c 3 0 = x30
  generalize mom w c 1 2 = x12
  generalize mom w c 2 1 = x21
  generalize mom w c 0 3 = x03
  linear_combination
    -(2 / 27) * (4 * (3 / 2 * x30 - 9 * x12) ^ 2) * sa -
    (2 / 27) * (3 * (9 / 2 * x21 - 3 * x03) ^ 2 -
      (9 / 2 * x21 - 3 * x03) * (3 / 2 * x21 + 3 * x03)) * sb

/-- For a signed law at a fold, let zᵢ = √(3/2) Xᵢ + i √3 Yᵢ, R + iI = z₀z₁z₂ and
R′ + iI′ = z₀ + z₁ + z₂. Then 2(6m₂₁ − 4m₀₃)² + 2(2m₃₀ − 8m₁₂)² − (2/3)(−4m₄₀ + 36m₂₂)
− 16(m₂₁ + m₀₃)m₂₁ + (m₃₀ − 6m₁₂)(2m₃₀ − 8m₁₂) equals
(2/27)(24R² + 15I² + RR′ − II′ + R′² + 2I′² − 12). -/
theorem Anti.cusp (h : Anti w c) {z : Fin 3 → ℂ}
    (hz : ∀ i, z i = ((Real.sqrt (3 / 2) * (c i).re : ℝ) : ℂ) +
      ((Real.sqrt 3 * (c i).im : ℝ) : ℂ) * Complex.I) :
    2 * (6 * mom w c 2 1 - 4 * mom w c 0 3) ^ 2 +
      2 * (2 * mom w c 3 0 - 8 * mom w c 1 2) ^ 2 -
      2 / 3 * (-4 * mom w c 4 0 + 36 * mom w c 2 2) -
      16 * (mom w c 2 1 + mom w c 0 3) * mom w c 2 1 +
      (mom w c 3 0 - 6 * mom w c 1 2) * (2 * mom w c 3 0 - 8 * mom w c 1 2) =
    2 / 27 * (24 * (z 0 * z 1 * z 2).re ^ 2 + 15 * (z 0 * z 1 * z 2).im ^ 2 +
      (z 0 * z 1 * z 2).re * (z 0 + z 1 + z 2).re -
      (z 0 * z 1 * z 2).im * (z 0 + z 1 + z 2).im +
      (z 0 + z 1 + z 2).re ^ 2 + 2 * (z 0 + z 1 + z 2).im ^ 2 - 12) := by
  obtain ⟨hR, hI, hR', hI'⟩ := frame h sa sb hz
  obtain ⟨f1, f2, f3⟩ := four h sa sb hz
  simp only [hR, hI, hR', hI'] at f1 f2 f3 ⊢
  generalize mom w c 3 0 = x30 at f1 f2 f3 ⊢
  generalize mom w c 1 2 = x12 at f1 f2 f3 ⊢
  generalize mom w c 2 1 = x21 at f1 f2 f3 ⊢
  generalize mom w c 0 3 = x03 at f1 f2 f3 ⊢
  linear_combination -(22 / 27) * f1 - 16 / 27 * f2 + 2 / 9 * f3 -
    2 / 27 * (2 * (3 * (3 / 2 * x30 - 9 * x12) + (3 / 2 * x30 + 3 * x12)) ^ 2 +
      2 * (3 / 2 * x30 - 9 * x12) *
        (3 * (3 / 2 * x30 - 9 * x12) + (3 / 2 * x30 + 3 * x12))) * sa -
    2 / 27 * (16 * (9 / 2 * x21 - 3 * x03) ^ 2 -
      ((9 / 2 * x21 - 3 * x03) + 5 * (3 / 2 * x21 + 3 * x03)) *
        ((9 / 2 * x21 - 3 * x03) + (3 / 2 * x21 + 3 * x03))) * sb

/-- For a signed law at a fold, there is a function z with zᵢ = √(3/2) Xᵢ + i √3 Yᵢ, and for
it R′² + I′² = R² + I² + 8 and 1 < R² + I², where R + iI = z₀z₁z₂ and
R′ + iI′ = z₀ + z₁ + z₂. -/
private lemma gap (h : Anti w c) : ∃ z : Fin 3 → ℂ,
    (∀ i, z i = ((Real.sqrt (3 / 2) * (c i).re : ℝ) : ℂ) +
      ((Real.sqrt 3 * (c i).im : ℝ) : ℂ) * Complex.I) ∧
    (z 0 + z 1 + z 2).re ^ 2 + (z 0 + z 1 + z 2).im ^ 2 =
      (z 0 * z 1 * z 2).re ^ 2 + (z 0 * z 1 * z 2).im ^ 2 + 8 ∧
    1 < (z 0 * z 1 * z 2).re ^ 2 + (z 0 * z 1 * z 2).im ^ 2 := by
  refine ⟨_, fun _ => rfl, ?_, ?_⟩
  · have W := h.law.product (by norm_num)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at W
    linear_combination -W
  · have L := h.law.one_lt h.neg0 h.neg1
    rw [Complex.sq_norm, Complex.normSq_apply] at L
    linarith

/-- A real t with t² ≤ M(M + 8) for some M > 1 is less than 3M. -/
private lemma lt3 {M t : ℝ} (hM : 1 < M) (ht : t ^ 2 ≤ M * (M + 8)) : t < 3 * M := by
  apply lt_of_pow_lt_pow_left₀ 2 (by linarith)
  nlinarith [mul_pos (by linarith : (0 : ℝ) < M) (by linarith : (0 : ℝ) < M - 1)]

/-- For a signed law at a fold, (5m₂₁ − 2m₀₃)(6m₂₁ − 4m₀₃) − (6m₁₂ − m₃₀)(2m₃₀ − 8m₁₂) is
positive. -/
theorem Anti.det_pos (h : Anti w c) :
    0 < (5 * mom w c 2 1 - 2 * mom w c 0 3) * (6 * mom w c 2 1 - 4 * mom w c 0 3) -
      (6 * mom w c 1 2 - mom w c 3 0) * (2 * mom w c 3 0 - 8 * mom w c 1 2) := by
  obtain ⟨z, hz, W, L⟩ := gap h
  rw [h.det hz]
  generalize (z 0 * z 1 * z 2).re = R at W L ⊢
  generalize (z 0 * z 1 * z 2).im = I at W L ⊢
  generalize (z 0 + z 1 + z 2).re = R' at W L ⊢
  generalize (z 0 + z 1 + z 2).im = I' at W L ⊢
  have e : (R ^ 2 + I ^ 2) * (R ^ 2 + I ^ 2 + 8) - (R * R' + I * I') ^ 2 =
      (R * I' - I * R') ^ 2 := by
    linear_combination -(R ^ 2 + I ^ 2) * W
  have t := lt3 L (t := R * R' + I * I') (by nlinarith [sq_nonneg (R * I' - I * R')])
  linarith

/-- For a signed law at a fold, (m₃₀ − 6m₁₂)² + 4(3m₂₁ − 2m₀₃)(m₂₁ − m₀₃) is positive. -/
theorem Anti.turn_pos (h : Anti w c) :
    0 < (mom w c 3 0 - 6 * mom w c 1 2) ^ 2 +
      4 * (3 * mom w c 2 1 - 2 * mom w c 0 3) * (mom w c 2 1 - mom w c 0 3) := by
  obtain ⟨z, hz, W, L⟩ := gap h
  rw [h.turn hz]
  generalize (z 0 * z 1 * z 2).re = R at W L ⊢
  generalize (z 0 * z 1 * z 2).im = I at W L ⊢
  generalize (z 0 + z 1 + z 2).re = R' at W L ⊢
  generalize (z 0 + z 1 + z 2).im = I' at W L ⊢
  have e : (R ^ 2 + I ^ 2) * (R ^ 2 + I ^ 2 + 8) - (-(I * I')) ^ 2 =
      R ^ 2 * I' ^ 2 + (R ^ 2 + I ^ 2) * R' ^ 2 := by
    linear_combination -(R ^ 2 + I ^ 2) * W
  have t := lt3 L (t := -(I * I')) (by
    nlinarith [mul_nonneg (sq_nonneg R) (sq_nonneg I'),
      mul_nonneg (add_nonneg (sq_nonneg R) (sq_nonneg I)) (sq_nonneg R')])
  nlinarith [sq_nonneg R]

/-- For a signed law at a fold, 2(6m₂₁ − 4m₀₃)² + 2(2m₃₀ − 8m₁₂)² − (2/3)(−4m₄₀ + 36m₂₂)
− 16(m₂₁ + m₀₃)m₂₁ + (m₃₀ − 6m₁₂)(2m₃₀ − 8m₁₂) is positive. -/
theorem Anti.cusp_pos (h : Anti w c) :
    0 < 2 * (6 * mom w c 2 1 - 4 * mom w c 0 3) ^ 2 +
      2 * (2 * mom w c 3 0 - 8 * mom w c 1 2) ^ 2 -
      2 / 3 * (-4 * mom w c 4 0 + 36 * mom w c 2 2) -
      16 * (mom w c 2 1 + mom w c 0 3) * mom w c 2 1 +
      (mom w c 3 0 - 6 * mom w c 1 2) * (2 * mom w c 3 0 - 8 * mom w c 1 2) := by
  obtain ⟨z, hz, W, L⟩ := gap h
  rw [h.cusp hz]
  generalize (z 0 * z 1 * z 2).re = R at W L ⊢
  generalize (z 0 * z 1 * z 2).im = I at W L ⊢
  generalize (z 0 + z 1 + z 2).re = R' at W L ⊢
  generalize (z 0 + z 1 + z 2).im = I' at W L ⊢
  nlinarith [sq_nonneg (R + R'), sq_nonneg (I' - I / 3), sq_nonneg R, sq_nonneg I]

/-- For a signed law at a fold, every real function g on the three points satisfies
gᵢ = E g − (3/2) E[gX] Xᵢ − 3 E[gY] Yᵢ at each point i. -/
theorem Anti.complete (h : Anti w c) (g : Fin 3 → ℝ) (i : Fin 3) :
    g i = ∑ j, w j * g j - 3 / 2 * (∑ j, w j * g j * (c j).re) * (c i).re -
      3 * (∑ j, w j * g j * (c j).im) * (c i).im := by
  obtain ⟨mx, my, xx, yy, xy⟩ := h.second
  have one := h.one
  simp only [mom, Fin.sum_univ_three, pow_one, pow_zero, mul_one] at mx my xx yy xy one
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k j => ![1, (c j).re, (c j).im] k
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun k j => ![w j, -(3 / 2) * w j * (c j).re, -3 * w j * (c j).im] k
  have e : U * V.transpose = 1 := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_three] <;>
      linarith
  have k := congrFun (Matrix.mulVec_mulVec g V.transpose U) i
  rw [mul_eq_one_comm.mp e, Matrix.one_mulVec] at k
  rw [← k]
  simp [U, V, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

end Max.Hypotheses.PolyMax.Offplane.Moment
