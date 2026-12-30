import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Local
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Sign
import Max.Hypotheses.PolyMax.Offplane.Three.Moment.Law

/-! # The map of a triangle to the disc beyond an edge

Let complex numbers z₀, z₁, z₂ carry a law with weights w and mean squared modulus s ≠ 0
(`Moment.Law`), write E for the expectation, e₁ = z₀ + z₁ + z₂ and e₃ = z₀z₁z₂. Let a, b > 0
with |a² − b²| (|s|/2) ‖e₁‖ < (a² + b²) ‖e₃‖ and cᵢ = a Re zᵢ + i b Im zᵢ. A real function θ on
the three points with

  E ‖c‖²θ = 0 and E c²θ · E ‖c‖² = E cθ · E ‖c‖²c − E c̄θ · E c³

is zero (`Core.zero_law`). This extends `Core.zero`, the case of an isotropic law (s = 2 with
positive weights), where the inequality holds since |a² − b²| < a² + b² and ‖e₁‖ < ‖e₃‖
(`Moment.sum_lt`), and its proof carries over. With σ = s/2, the functions 1, X = Re Z and
Y = Im Z are orthogonal for E with mean squares 1, σ and σ, so θ = r₀ + r₁X + r₂Y. Every mean
in the two hypotheses is a polynomial in a, b, σ, r and the third moments of X and Y. The real
part of the second hypothesis minus σ(a² − b²) times the first, and the imaginary part of the
second, are 2σa²b² and σab times the two equations of the system

  r₁ R + r₂ I = 0 and r₁ (S I + D I′) − r₂ (S R + D R′) = 0,

with S = a² + b², D = a² − b², R + iI = E Z³ = e₃ and R′ + iI′ = E ‖Z‖²Z = σ e₁
(`Moment.Law.cube`, `Moment.Law.mixed`). Its determinant −(S ‖e₃‖² + D (RR′ + II′)) is not
zero, since |RR′ + II′| ≤ ‖e₃‖ |σ| ‖e₁‖ and the inequality forces ‖e₃‖ > 0. So r₁ = r₂ = 0,
then r₀ = 0.

Let the sites p not be on one line and let x lie in the far region: the weights λ = `weights x`
have λ₀ > 0, λ₁ > 0 and λ₂ < 0, and the power Π = `power p x` is negative. If Ξ = `map p x`
has ‖Ξ‖ ≤ 1/3, then `linear p x` is injective (`linear_injective_far`) and `map p` is a local
homeomorphism at x (`local_far`, by the inverse function theorem as in `local`).

Injectivity follows `linear_injective`. Suppose `linear p x` h = 0. Let Pᵢ = `point p x` − pᵢ,
which is not zero (`off_of_ne`), wᵢ = λᵢ ‖Pᵢ‖² / Π, θᵢ = ℓᵢ / λᵢ with ℓ = `rate h`, and
cᵢ = u / Pᵢ for a nonzero u that makes E c² real. The weights w are nonzero of sum 1 with
w₀ < 0 and w₁ < 0, E c = 0, E ‖c‖²θ = 0, and the second hypothesis of `Core.zero_law` is
u³ conj u / Π² times the conjugate of the equation. Now E ‖c‖² = ‖u‖² / Π < 0 and
E c² = (u² / Π) conj Ξ, so |E c²| ≤ −E ‖c‖² / 3, and A = E (Re c)² = (E ‖c‖² + E c²) / 2 and
B = E (Im c)² = (E ‖c‖² − E c²) / 2 are negative. With a = √−A, b = √−B and
zᵢ = Re cᵢ / a + i Im cᵢ / b, z carries a law with weights w and mean squared modulus −2,
cᵢ = a Re zᵢ + i b Im zᵢ, a² + b² = −E ‖c‖² and |a² − b²| = |E c²| ≤ (a² + b²) / 3. Since
‖e₁‖ < 3 ‖e₃‖ (`Moment.Law.sum_lt`), `Core.zero_law` gives θ = 0, hence h = 0.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Disc

open ComplexConjugate Triangle

set_option autoImplicit false
noncomputable section

/-- The weights of a law with mean squared modulus s sum to 1, and its real and imaginary parts
have mean 0, mean square s/2 and mean product 0. -/
private lemma moments {w : Fin 3 → ℝ} {z : Fin 3 → ℂ} {s : ℝ} (h : Moment.Law w z s) :
    w 0 + w 1 + w 2 = 1 ∧
    w 0 * (z 0).re + w 1 * (z 1).re + w 2 * (z 2).re = 0 ∧
    w 0 * (z 0).im + w 1 * (z 1).im + w 2 * (z 2).im = 0 ∧
    w 0 * (z 0).re ^ 2 + w 1 * (z 1).re ^ 2 + w 2 * (z 2).re ^ 2 = s / 2 ∧
    w 0 * (z 0).im ^ 2 + w 1 * (z 1).im ^ 2 + w 2 * (z 2).im ^ 2 = s / 2 ∧
    w 0 * ((z 0).re * (z 0).im) + w 1 * ((z 1).re * (z 1).im) +
      w 2 * ((z 2).re * (z 2).im) = 0 := by
  have one := h.one
  have m := h.mean
  have q := h.square
  have n := h.size
  rw [Fin.sum_univ_three] at one m q n
  simp only [Complex.sq_norm,Complex.normSq_apply] at n
  have m1 := congrArg Complex.re m
  have m2 := congrArg Complex.im m
  have q1 := congrArg Complex.re q
  have q2 := congrArg Complex.im q
  simp [pow_two] at m1 m2 q1 q2
  exact ⟨one,by linear_combination m1,by linear_combination m2,
    by linear_combination (n + q1) / 2,by linear_combination (n - q1) / 2,
    by linear_combination q2 / 2⟩

/-- If the functions 1, X = Re z and Y = Im z on three points are orthogonal for weights w,
with mean squares 1, σ and σ for some σ ≠ 0, they span the real functions on the points. -/
private lemma span {w : Fin 3 → ℝ} {z : Fin 3 → ℂ} {σ : ℝ} (hσ : σ ≠ 0)
    (one : w 0 + w 1 + w 2 = 1)
    (mx : w 0 * (z 0).re + w 1 * (z 1).re + w 2 * (z 2).re = 0)
    (my : w 0 * (z 0).im + w 1 * (z 1).im + w 2 * (z 2).im = 0)
    (xx : w 0 * (z 0).re ^ 2 + w 1 * (z 1).re ^ 2 + w 2 * (z 2).re ^ 2 = σ)
    (yy : w 0 * (z 0).im ^ 2 + w 1 * (z 1).im ^ 2 + w 2 * (z 2).im ^ 2 = σ)
    (xy : w 0 * ((z 0).re * (z 0).im) + w 1 * ((z 1).re * (z 1).im) +
      w 2 * ((z 2).re * (z 2).im) = 0) (θ : Fin 3 → ℝ) :
    ∃ r : Fin 3 → ℝ, ∀ i, θ i = r 0 + r 1 * (z i).re + r 2 * (z i).im := by
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k i => ![1, (z i).re, (z i).im] k
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun k j => ![w j, w j * (z j).re / σ, w j * (z j).im / σ] k
  have e : U * V.transpose = 1 := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [U,V,Matrix.mul_apply,Fin.sum_univ_three] <;>
      field_simp <;> linarith
  refine ⟨U.mulVec θ,fun i => ?_⟩
  have k := congrFun (Matrix.mulVec_mulVec θ V.transpose U) i
  rw [mul_eq_one_comm.mp e,Matrix.one_mulVec] at k
  rw [← k]
  simp [U,V,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  field_simp

/-- The squared modulus as a complex number. -/
private lemma sqC (u : ℂ) : (‖u‖ : ℂ) ^ 2 = ((u.re ^ 2 + u.im ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow,Complex.sq_norm,Complex.normSq_apply]
  ring_nf

/-- The real system r₁ R + r₂ I = 0, r₁ (S I + D I′) − r₂ (S R + D R′) = 0 has only the zero
solution if N, M ≥ 0, N² = R² + I², M² = R′² + I′² and |D| M < S N. -/
private lemma system {S D R I R' I' N M r₁ r₂ : ℝ} (hN : N ^ 2 = R * R + I * I)
    (hM : M ^ 2 = R' * R' + I' * I') (N0 : 0 ≤ N) (M0 : 0 ≤ M) (gap : |D| * M < S * N)
    (q1 : r₁ * R + r₂ * I = 0) (q2 : r₁ * (S * I + D * I') - r₂ * (S * R + D * R') = 0) :
    r₁ = 0 ∧ r₂ = 0 := by
  have Npos : 0 < N := by
    refine N0.lt_of_ne fun e => ?_
    rw [← e,mul_zero] at gap
    exact (mul_nonneg (abs_nonneg D) M0).not_gt gap
  have cs : |R * R' + I * I'| ≤ N * M := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg N0 M0)
    rw [mul_pow,hN,hM]
    nlinarith [sq_nonneg (R * I' - I * R')]
  have pos : 0 < S * (R * R + I * I) + D * (R * R' + I * I') := by
    have k1 := neg_abs_le (D * (R * R' + I * I'))
    rw [abs_mul] at k1
    have k2 := mul_le_mul_of_nonneg_left cs (abs_nonneg D)
    have k3 := mul_lt_mul_of_pos_right gap Npos
    rw [← hN]
    nlinarith
  constructor
  · have e : r₁ * (S * (R * R + I * I) + D * (R * R' + I * I')) = 0 := by
      linear_combination (S * R + D * R') * q1 + I * q2
    exact (mul_eq_zero.mp e).resolve_right pos.ne'
  · have e : r₂ * (S * (R * R + I * I) + D * (R * R' + I * I')) = 0 := by
      linear_combination (S * I + D * I') * q1 - R * q2
    exact (mul_eq_zero.mp e).resolve_right pos.ne'

/-- Let z carry a law with weights w and mean squared modulus s ≠ 0 (`Moment.Law`), write E for
the mean with weights w, e₁ = z₀ + z₁ + z₂ and e₃ = z₀z₁z₂, let a, b > 0 with
|a² − b²| (|s|/2) ‖e₁‖ < (a² + b²) ‖e₃‖ and let cᵢ = a Re zᵢ + i b Im zᵢ. A real function θ on
the three points with E ‖c‖²θ = 0 and E c²θ · E ‖c‖² = E cθ · E ‖c‖²c − E c̄θ · E c³ is
zero. -/
theorem Core.zero_law {w : Fin 3 → ℝ} {z : Fin 3 → ℂ} {s : ℝ} (h : Moment.Law w z s)
    (hs : s ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c : Fin 3 → ℂ}
    (hc : ∀ i, c i = ((a * (z i).re : ℝ) : ℂ) + ((b * (z i).im : ℝ) : ℂ) * Complex.I)
    (gap : |a ^ 2 - b ^ 2| * (|s| / 2 * ‖z 0 + z 1 + z 2‖) <
      (a ^ 2 + b ^ 2) * ‖z 0 * z 1 * z 2‖)
    (θ : Fin 3 → ℝ) (bal : ∑ i, w i * ‖c i‖ ^ 2 * θ i = 0)
    (crit : (∑ i, (w i : ℂ) * c i ^ 2 * θ i) * (∑ i, (w i : ℂ) * (‖c i‖ : ℂ) ^ 2) =
      (∑ i, (w i : ℂ) * c i * θ i) * (∑ i, (w i : ℂ) * ((‖c i‖ : ℂ) ^ 2 * c i)) -
      (∑ i, (w i : ℂ) * conj (c i) * θ i) * (∑ i, (w i : ℂ) * c i ^ 3)) :
    θ = 0 := by
  obtain ⟨one,mx,my,xx,yy,xy⟩ := moments h
  have hσ : s / 2 ≠ 0 := div_ne_zero hs two_ne_zero
  obtain ⟨r,hr⟩ := span hσ one mx my xx yy xy θ
  obtain ⟨p30,h30⟩ : ∃ q, w 0 * (z 0).re ^ 3 + w 1 * (z 1).re ^ 3 + w 2 * (z 2).re ^ 3 = q :=
    ⟨_,rfl⟩
  obtain ⟨p21,h21⟩ : ∃ q, w 0 * ((z 0).re ^ 2 * (z 0).im) + w 1 * ((z 1).re ^ 2 * (z 1).im)
      + w 2 * ((z 2).re ^ 2 * (z 2).im) = q := ⟨_,rfl⟩
  obtain ⟨p12,h12⟩ : ∃ q, w 0 * ((z 0).re * (z 0).im ^ 2) + w 1 * ((z 1).re * (z 1).im ^ 2)
      + w 2 * ((z 2).re * (z 2).im ^ 2) = q := ⟨_,rfl⟩
  obtain ⟨p03,h03⟩ : ∃ q, w 0 * (z 0).im ^ 3 + w 1 * (z 1).im ^ 3 + w 2 * (z 2).im ^ 3 = q :=
    ⟨_,rfl⟩
  -- The means in the two hypotheses.
  have E1 : ∑ i, (w i : ℂ) * c i * θ i =
      ((s / 2 * (a * r 1) : ℝ) : ℂ) + ((s / 2 * (b * r 2) : ℝ) : ℂ) * Complex.I := by
    simp only [Fin.sum_univ_three,hc,hr]
    apply Complex.ext <;> simp
    · linear_combination a * r 0 * mx + a * r 1 * xx + a * r 2 * xy
    · linear_combination b * r 0 * my + b * r 1 * xy + b * r 2 * yy
  have E2 : ∑ i, (w i : ℂ) * conj (c i) * θ i =
      ((s / 2 * (a * r 1) : ℝ) : ℂ) - ((s / 2 * (b * r 2) : ℝ) : ℂ) * Complex.I := by
    simp only [Fin.sum_univ_three,hc,hr]
    apply Complex.ext <;> simp
    · linear_combination a * r 0 * mx + a * r 1 * xx + a * r 2 * xy
    · linear_combination -(b * r 0 * my + b * r 1 * xy + b * r 2 * yy)
  have E3 : ∑ i, (w i : ℂ) * c i ^ 2 * θ i =
      ((a ^ 2 * (s / 2 * r 0 + r 1 * p30 + r 2 * p21)
        - b ^ 2 * (s / 2 * r 0 + r 1 * p12 + r 2 * p03) : ℝ) : ℂ) +
      ((2 * a * b * (r 1 * p21 + r 2 * p12) : ℝ) : ℂ) * Complex.I := by
    simp only [Fin.sum_univ_three,hc,hr]
    apply Complex.ext <;> simp [pow_two]
    · linear_combination a ^ 2 * r 0 * xx + a ^ 2 * r 1 * h30 + a ^ 2 * r 2 * h21
        - b ^ 2 * r 0 * yy - b ^ 2 * r 1 * h12 - b ^ 2 * r 2 * h03
    · linear_combination 2 * a * b * (r 0 * xy + r 1 * h21 + r 2 * h12)
  have E4 : ∑ i, (w i : ℂ) * ((‖c i‖ : ℂ) ^ 2 * c i) =
      ((a ^ 3 * p30 + a * b ^ 2 * p12 : ℝ) : ℂ) +
      ((a ^ 2 * b * p21 + b ^ 3 * p03 : ℝ) : ℂ) * Complex.I := by
    simp only [Fin.sum_univ_three,sqC,hc]
    apply Complex.ext <;> simp [pow_succ]
    · linear_combination a ^ 3 * h30 + a * b ^ 2 * h12
    · linear_combination a ^ 2 * b * h21 + b ^ 3 * h03
  have E5 : ∑ i, (w i : ℂ) * c i ^ 3 =
      ((a ^ 3 * p30 - 3 * a * b ^ 2 * p12 : ℝ) : ℂ) +
      ((3 * a ^ 2 * b * p21 - b ^ 3 * p03 : ℝ) : ℂ) * Complex.I := by
    simp only [Fin.sum_univ_three,hc]
    apply Complex.ext <;> simp [pow_succ]
    · linear_combination a ^ 3 * h30 - 3 * a * b ^ 2 * h12
    · linear_combination 3 * a ^ 2 * b * h21 - b ^ 3 * h03
  have E6 : ∑ i, (w i : ℂ) * (‖c i‖ : ℂ) ^ 2 = ((s / 2 * (a ^ 2 + b ^ 2) : ℝ) : ℂ) := by
    simp only [Fin.sum_univ_three,sqC,hc]
    apply Complex.ext <;> simp [pow_two]
    linear_combination a ^ 2 * xx + b ^ 2 * yy
  have B : a ^ 2 * (s / 2 * r 0 + r 1 * p30 + r 2 * p21) +
      b ^ 2 * (s / 2 * r 0 + r 1 * p12 + r 2 * p03) = 0 := by
    simp only [Fin.sum_univ_three,Complex.sq_norm,Complex.normSq_apply,hc,hr] at bal
    simp at bal
    linear_combination bal - (a ^ 2 * r 0 * xx + a ^ 2 * r 1 * h30 + a ^ 2 * r 2 * h21
      + b ^ 2 * r 0 * yy + b ^ 2 * r 1 * h12 + b ^ 2 * r 2 * h03)
  -- The real and imaginary parts of the second hypothesis.
  rw [E1,E2,E3,E4,E5,E6] at crit
  have cr := congrArg Complex.re crit
  have ci := congrArg Complex.im crit
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.add_im,Complex.sub_im,Complex.mul_im] at cr ci
  have q1 : r 1 * (p30 - 3 * p12) + r 2 * (3 * p21 - p03) = 0 := by
    have e : s / 2 * (2 * a ^ 2 * b ^ 2) * (r 1 * (p30 - 3 * p12) + r 2 * (3 * p21 - p03)) = 0
        := by
      linear_combination cr - s / 2 * (a ^ 2 - b ^ 2) * B
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero hσ (by positivity))
  have q2 : r 1 * ((a ^ 2 + b ^ 2) * (3 * p21 - p03) + (a ^ 2 - b ^ 2) * (p21 + p03))
      - r 2 * ((a ^ 2 + b ^ 2) * (p30 - 3 * p12) + (a ^ 2 - b ^ 2) * (p30 + p12)) = 0 := by
    have e : s / 2 * (a * b) * (r 1 * ((a ^ 2 + b ^ 2) * (3 * p21 - p03)
        + (a ^ 2 - b ^ 2) * (p21 + p03))
        - r 2 * ((a ^ 2 + b ^ 2) * (p30 - 3 * p12) + (a ^ 2 - b ^ 2) * (p30 + p12))) = 0 := by
      linear_combination ci
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero hσ (by positivity))
  -- The determinant of the system.
  have R : (z 0 * z 1 * z 2).re = p30 - 3 * p12 := by
    rw [← h.cube,Fin.sum_univ_three]
    simp [pow_succ]
    linear_combination h30 - 3 * h12
  have I : (z 0 * z 1 * z 2).im = 3 * p21 - p03 := by
    rw [← h.cube,Fin.sum_univ_three]
    simp [pow_succ]
    linear_combination 3 * h21 - h03
  have R' : s / 2 * (z 0 + z 1 + z 2).re = p30 + p12 := by
    have k := congrArg Complex.re (h.mixed hs)
    rw [Fin.sum_univ_three] at k
    simp only [sqC] at k
    simp [pow_succ] at k
    rw [Complex.add_re,Complex.add_re]
    linear_combination -k + h30 + h12
  have I' : s / 2 * (z 0 + z 1 + z 2).im = p21 + p03 := by
    have k := congrArg Complex.im (h.mixed hs)
    rw [Fin.sum_univ_three] at k
    simp only [sqC] at k
    simp [pow_succ] at k
    rw [Complex.add_im,Complex.add_im]
    linear_combination -k + h21 + h03
  obtain ⟨r1,r2⟩ := system (N := ‖z 0 * z 1 * z 2‖) (M := |s| / 2 * ‖z 0 + z 1 + z 2‖)
    (by rw [Complex.sq_norm,Complex.normSq_apply,R,I])
    (by
      rw [← R',← I',mul_pow,div_pow,sq_abs,Complex.sq_norm,Complex.normSq_apply]
      ring)
    (norm_nonneg _) (by positivity) gap q1 q2
  have r0 : r 0 = 0 := by
    have e : s / 2 * (a ^ 2 + b ^ 2) * r 0 = 0 := by
      rw [r1,r2] at B
      linear_combination B
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero hσ (by positivity))
  funext i
  rw [hr i,r0,r1,r2]
  simp

/-- Some nonzero u makes u² S real. -/
private lemma turn (S : ℂ) : ∃ u : ℂ, u ≠ 0 ∧ (u ^ 2 * S).im = 0 := by
  by_cases h : conj S + (‖S‖ : ℂ) = 0
  · refine ⟨Complex.I,Complex.I_ne_zero,?_⟩
    have k := congrArg Complex.im h
    simp at k
    simp [k]
  · refine ⟨conj S + (‖S‖ : ℂ),h,?_⟩
    have n : ‖S‖ ^ 2 = S.re ^ 2 + S.im ^ 2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      ring
    simp [pow_two,Complex.mul_im,Complex.mul_re]
    linear_combination S.im * n

/-- Let w be nonzero of sum 1 and let c have mean 0, a real mean square and negative
E (Re c)² and E (Im c)² for w. Then there are a, b > 0 with a² = −E (Re c)², b² = −E (Im c)²
and z carrying a law with weights w and mean squared modulus −2 such that
cᵢ = a Re zᵢ + i b Im zᵢ. -/
private lemma scaled {w : Fin 3 → ℝ} {c : Fin 3 → ℂ} (ne : ∀ i, w i ≠ 0) (one : ∑ i, w i = 1)
    (mean : ∑ i, (w i : ℂ) * c i = 0) (square : (∑ i, (w i : ℂ) * c i ^ 2).im = 0)
    (ra : ∑ i, w i * (c i).re ^ 2 < 0) (ib : ∑ i, w i * (c i).im ^ 2 < 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ^ 2 = -∑ i, w i * (c i).re ^ 2 ∧
      b ^ 2 = -∑ i, w i * (c i).im ^ 2 ∧ ∃ z : Fin 3 → ℂ, Moment.Law w z (-2) ∧
        ∀ i, c i = ((a * (z i).re : ℝ) : ℂ) + ((b * (z i).im : ℝ) : ℂ) * Complex.I := by
  have m1 := congrArg Complex.re mean
  have m2 := congrArg Complex.im mean
  simp only [Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    Complex.zero_re,Complex.zero_im] at m1 m2
  simp only [Complex.im_sum,Complex.im_ofReal_mul] at square
  simp only [pow_two,Complex.mul_im] at square
  obtain ⟨A,hA⟩ : ∃ A, ∑ i, w i * (c i).re ^ 2 = A := ⟨_,rfl⟩
  obtain ⟨B,hB⟩ : ∃ B, ∑ i, w i * (c i).im ^ 2 = B := ⟨_,rfl⟩
  rw [hA] at ra ⊢
  rw [hB] at ib ⊢
  obtain ⟨a,ha,ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = -A :=
    ⟨√(-A),Real.sqrt_pos.mpr (neg_pos.mpr ra),Real.sq_sqrt (neg_pos.mpr ra).le⟩
  obtain ⟨b,hb,hb2⟩ : ∃ b : ℝ, 0 < b ∧ b ^ 2 = -B :=
    ⟨√(-B),Real.sqrt_pos.mpr (neg_pos.mpr ib),Real.sq_sqrt (neg_pos.mpr ib).le⟩
  refine ⟨a,b,ha,hb,ha2,hb2,fun i => ⟨(c i).re / a,(c i).im / b⟩,⟨ne,one,?_,?_,?_⟩,
    fun i => ?_⟩
  · apply Complex.ext <;> simp only [Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,
      Complex.im_ofReal_mul,Complex.zero_re,Complex.zero_im,mul_div_assoc']
    · rw [← Finset.sum_div,m1,zero_div]
    · rw [← Finset.sum_div,m2,zero_div]
  · apply Complex.ext <;> simp only [Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,
      Complex.im_ofReal_mul,Complex.zero_re,Complex.zero_im] <;>
      simp only [pow_two,Complex.mul_re,Complex.mul_im]
    · simp only [Fin.sum_univ_three] at hA hB ⊢
      field_simp
      linear_combination b ^ 2 * hA - a ^ 2 * hB + b ^ 2 * ha2 - a ^ 2 * hb2
    · simp only [Fin.sum_univ_three] at square ⊢
      field_simp
      linear_combination square
  · simp only [Complex.sq_norm,Complex.normSq_apply]
    simp only [Fin.sum_univ_three] at hA hB ⊢
    field_simp
    linear_combination b ^ 2 * hA + a ^ 2 * hB + b ^ 2 * ha2 + a ^ 2 * hb2
  · rw [mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ hb.ne']
    exact (Complex.re_add_im (c i)).symm

/-- The algebraic content of injectivity beyond an edge. Let λ be nonzero of sum 1 with λ₀ > 0
and λ₁ > 0, let P be nonzero with Σ λᵢ Pᵢ = 0, Σ λᵢ ‖Pᵢ‖² < 0 and
‖Σ λᵢ Pᵢ / conj Pᵢ‖ ≤ 1/3, and let ℓ be real of sum 0 with
Σ ℓᵢ Pᵢ / conj Pᵢ + Σ λᵢ (δ / conj Pᵢ − Pᵢ conj δ / (conj Pᵢ)²) = 0, where δ = −Σ ℓⱼ Pⱼ.
Then ℓ = 0. -/
private lemma kernel_far {lam ℓ : Fin 3 → ℝ} {P : Fin 3 → ℂ} (h0 : 0 < lam 0) (h1 : 0 < lam 1)
    (ne : ∀ i, lam i ≠ 0) (one : ∑ i, lam i = 1) (hP : ∀ i, P i ≠ 0)
    (cen : ∑ i, (lam i : ℂ) * P i = 0) (neg : ∑ i, lam i * ‖P i‖ ^ 2 < 0)
    (small : ‖∑ i, (lam i : ℂ) * (P i / conj (P i))‖ ≤ 1 / 3) (sum : ∑ i, ℓ i = 0)
    (hL : ∑ i, (ℓ i : ℂ) * (P i / conj (P i)) + ∑ i, (lam i : ℂ) *
      (-(∑ j, (ℓ j : ℂ) * P j) / conj (P i) -
        P i * conj (-(∑ j, (ℓ j : ℂ) * P j)) / conj (P i) ^ 2) = 0) :
    ℓ = 0 := by
  have hn : ∀ i, 0 < ‖P i‖ := fun i => norm_pos_iff.mpr (hP i)
  have hl : ∀ i, (lam i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.mpr (ne i)
  have hc' : ∀ i, conj (P i) ≠ 0 := fun i => (map_ne_zero _).mpr (hP i)
  obtain ⟨Q,hQ⟩ : ∃ Q, ∑ i, lam i * ‖P i‖ ^ 2 = Q := ⟨_,rfl⟩
  rw [hQ] at neg
  have Qne : Q ≠ 0 := neg.ne
  have Q0 : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Qne
  obtain ⟨u,hu,hS⟩ := turn (∑ i, (lam i : ℂ) * (conj (P i) / P i))
  obtain ⟨c,hc⟩ : ∃ c : Fin 3 → ℂ, ∀ i, c i = u / P i := ⟨_,fun i => rfl⟩
  obtain ⟨w,hw⟩ : ∃ w : Fin 3 → ℝ, ∀ i, w i = lam i * ‖P i‖ ^ 2 / Q := ⟨_,fun i => rfl⟩
  obtain ⟨θ,hθ⟩ : ∃ θ : Fin 3 → ℝ, ∀ i, θ i = ℓ i / lam i := ⟨_,fun i => rfl⟩
  have wc : ∀ i, (w i : ℂ) = lam i * (P i * conj (P i)) / Q := fun i => by
    rw [hw i,Complex.mul_conj']
    push_cast
    ring
  have wne : ∀ i, w i ≠ 0 := fun i => by
    rw [hw i]
    exact div_ne_zero (mul_ne_zero (ne i) (pow_pos (hn i) 2).ne') Qne
  have w0 : w 0 < 0 := by
    rw [hw 0]
    exact div_neg_of_pos_of_neg (mul_pos h0 (pow_pos (hn 0) 2)) neg
  have w1 : w 1 < 0 := by
    rw [hw 1]
    exact div_neg_of_pos_of_neg (mul_pos h1 (pow_pos (hn 1) 2)) neg
  have wone : ∑ i, w i = 1 := by
    simp only [hw,← Finset.sum_div,hQ]
    exact div_self Qne
  have mean : ∑ i, (w i : ℂ) * c i = 0 := by
    have t : ∀ i, (w i : ℂ) * c i = u / Q * ((lam i : ℂ) * conj (P i)) := fun i => by
      rw [wc,hc]
      field_simp [hP i]
    have k := congrArg conj cen
    simp only [map_sum,map_mul,Complex.conj_ofReal,map_zero] at k
    simp only [t,← Finset.mul_sum,k,mul_zero]
  have t2 : ∀ i, (w i : ℂ) * c i ^ 2 = u ^ 2 * ((lam i : ℂ) * (conj (P i) / P i)) / Q :=
    fun i => by
      rw [wc,hc]
      field_simp [hP i]
  have square : (∑ i, (w i : ℂ) * c i ^ 2).im = 0 := by
    simp only [t2,← Finset.sum_div,← Finset.mul_sum,Complex.div_ofReal_im,hS,zero_div]
  -- E (Re c)² and E (Im c)² are negative.
  have tn : ∀ i, w i * ‖c i‖ ^ 2 = ‖u‖ ^ 2 / Q * lam i := fun i => by
    rw [hw i,hc i,norm_div]
    have := (hn i).ne'
    field_simp
  have nsq : ∑ i, w i * ‖c i‖ ^ 2 = ‖u‖ ^ 2 / Q := by
    simp only [tn,← Finset.mul_sum,one,mul_one]
  have K : 0 < ‖u‖ ^ 2 / -Q := div_pos (pow_pos (norm_pos_iff.mpr hu) 2) (neg_pos.mpr neg)
  have bound : ‖∑ i, (w i : ℂ) * c i ^ 2‖ ≤ ‖u‖ ^ 2 / -Q / 3 := by
    have cj : ∑ i, (lam i : ℂ) * (conj (P i) / P i) =
        conj (∑ i, (lam i : ℂ) * (P i / conj (P i))) := by
      simp [map_sum,map_div₀]
    rw [Finset.sum_congr rfl fun i _ => t2 i,← Finset.sum_div,← Finset.mul_sum,cj,norm_div,
      norm_mul,Complex.norm_conj,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_neg neg]
    have k := mul_le_mul_of_nonneg_left small K.le
    calc ‖u‖ ^ 2 * ‖∑ i, (lam i : ℂ) * (P i / conj (P i))‖ / -Q =
        ‖u‖ ^ 2 / -Q * ‖∑ i, (lam i : ℂ) * (P i / conj (P i))‖ := by ring
      _ ≤ ‖u‖ ^ 2 / -Q * (1 / 3) := k
      _ = ‖u‖ ^ 2 / -Q / 3 := by ring
  have sumAB : ∑ i, w i * (c i).re ^ 2 + ∑ i, w i * (c i).im ^ 2 = ‖u‖ ^ 2 / Q := by
    rw [← nsq,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  have difAB : ∑ i, w i * (c i).re ^ 2 - ∑ i, w i * (c i).im ^ 2 =
      (∑ i, (w i : ℂ) * c i ^ 2).re := by
    rw [Complex.re_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul]
    simp only [pow_two,Complex.mul_re]
    ring
  have re := abs_le.mp ((Complex.abs_re_le_norm _).trans bound)
  have uQ : ‖u‖ ^ 2 / Q = -(‖u‖ ^ 2 / -Q) := by rw [div_neg,neg_neg]
  have ra : ∑ i, w i * (c i).re ^ 2 < 0 := by linarith [re.1,re.2]
  have ib : ∑ i, w i * (c i).im ^ 2 < 0 := by linarith [re.1,re.2]
  obtain ⟨a,b,ha,hb,ha2,hb2,z,law,hcz⟩ := scaled wne wone mean square ra ib
  -- The hypotheses of `Core.zero_law`.
  have bal : ∑ i, w i * ‖c i‖ ^ 2 * θ i = 0 := by
    have t : ∀ i, w i * ‖c i‖ ^ 2 * θ i = ‖u‖ ^ 2 / Q * ℓ i := fun i => by
      rw [hw i,hc i,hθ i,norm_div]
      have := (hn i).ne'
      have := ne i
      field_simp
    simp only [t,← Finset.mul_sum,sum,mul_zero]
  have T6 : ∑ i, (w i : ℂ) * (‖c i‖ : ℂ) ^ 2 = u * conj u / Q := by
    have e := congrArg (fun t : ℝ => (t : ℂ)) nsq
    push_cast at e
    rw [Complex.mul_conj']
    exact e
  have crit : (∑ i, (w i : ℂ) * c i ^ 2 * θ i) * (∑ i, (w i : ℂ) * (‖c i‖ : ℂ) ^ 2) =
      (∑ i, (w i : ℂ) * c i * θ i) * (∑ i, (w i : ℂ) * ((‖c i‖ : ℂ) ^ 2 * c i)) -
      (∑ i, (w i : ℂ) * conj (c i) * θ i) * (∑ i, (w i : ℂ) * c i ^ 3) := by
    have T1 : ∀ i, (w i : ℂ) * c i ^ 2 * θ i = u ^ 2 / Q * (ℓ i * (conj (P i) / P i)) :=
      fun i => by
        rw [wc,hc,hθ]
        push_cast
        field_simp [hP i,hl i]
    have T2 : ∀ i, (w i : ℂ) * c i * θ i = u / Q * (ℓ i * conj (P i)) := fun i => by
      rw [wc,hc,hθ]
      push_cast
      field_simp [hP i,hl i]
    have T3 : ∀ i, (w i : ℂ) * ((‖c i‖ : ℂ) ^ 2 * c i) = u ^ 2 * conj u / Q * (lam i / P i) :=
      fun i => by
        rw [← Complex.mul_conj',wc,hc,map_div₀]
        field_simp [hP i,hc' i]
    have T4 : ∀ i, (w i : ℂ) * conj (c i) * θ i = conj u / Q * (ℓ i * P i) := fun i => by
      rw [wc,hc,hθ,map_div₀]
      push_cast
      field_simp [hP i,hc' i,hl i]
    have T5 : ∀ i, (w i : ℂ) * c i ^ 3 = u ^ 3 / Q * (lam i * conj (P i) / P i ^ 2) :=
      fun i => by
        rw [wc,hc]
        field_simp [hP i]
    rw [T6]
    simp only [T1,T2,T3,T4,T5,← Finset.mul_sum]
    have k := congrArg conj hL
    simp only [map_add,map_sub,map_neg,map_mul,map_div₀,map_pow,map_sum,Complex.conj_conj,
      Complex.conj_ofReal,map_zero] at k
    simp only [Fin.sum_univ_three] at k ⊢
    linear_combination u ^ 3 * conj u / Q ^ 2 * k
  have gap : |a ^ 2 - b ^ 2| * (|(-2 : ℝ)| / 2 * ‖z 0 + z 1 + z 2‖) <
      (a ^ 2 + b ^ 2) * ‖z 0 * z 1 * z 2‖ := by
    have S : a ^ 2 + b ^ 2 = ‖u‖ ^ 2 / -Q := by linarith
    have D : |a ^ 2 - b ^ 2| ≤ ‖u‖ ^ 2 / -Q / 3 := by
      rw [abs_le]
      constructor <;> linarith [re.1,re.2]
    have two : |(-2 : ℝ)| / 2 = 1 := by norm_num
    rw [two,one_mul,S]
    calc |a ^ 2 - b ^ 2| * ‖z 0 + z 1 + z 2‖ ≤ ‖u‖ ^ 2 / -Q / 3 * ‖z 0 + z 1 + z 2‖ :=
          mul_le_mul_of_nonneg_right D (norm_nonneg _)
      _ < ‖u‖ ^ 2 / -Q / 3 * (3 * ‖z 0 * z 1 * z 2‖) :=
          mul_lt_mul_of_pos_left (law.sum_lt w0 w1) (by positivity)
      _ = ‖u‖ ^ 2 / -Q * ‖z 0 * z 1 * z 2‖ := by ring
  have z0 := Core.zero_law law (by norm_num) ha hb hcz gap θ bal crit
  funext i
  have k := congrFun z0 i
  rw [hθ i,Pi.zero_apply,div_eq_zero_iff] at k
  exact k.resolve_right (ne i)

/-- For sites not on one line and parameters x with weights 0 and 1 positive, weight 2
negative, negative power and ‖`map p x`‖ ≤ 1/3, `linear p x` is injective. -/
theorem linear_injective_far {p : Fin 3 → ℂ} (line : area p ≠ 0) {x : ℝ × ℝ}
    (h0 : 0 < weights x 0) (h1 : 0 < weights x 1) (h2 : weights x 2 < 0) (hP : power p x < 0)
    (hm : ‖map p x‖ ≤ 1 / 3) : Function.Injective (linear p x) := by
  have ne : ∀ i, weights x i ≠ 0 := fun i => by
    fin_cases i
    exacts [h0.ne',h1.ne',h2.ne]
  have off := off_of_ne line ne
  refine (injective_iff_map_eq_zero (linear p x)).mpr fun h hh => ?_
  rw [linear_apply] at hh
  have hδ : ∑ j, (rate h j : ℂ) * p j = -∑ j, (rate h j : ℂ) * (point p x - p j) := by
    simp [rate,Fin.sum_univ_three]
    ring
  rw [hδ] at hh
  have k := kernel_far (lam := weights x) (ℓ := rate h) (P := fun i => point p x - p i) h0 h1
    ne (weights_sum x) (fun i => sub_ne_zero.mpr (off i)) (point_sub p x) hP hm
    (by simp [rate,Fin.sum_univ_three]; ring) hh
  exact Prod.ext (by simpa [rate] using congrFun k 1) (by simpa [rate] using congrFun k 2)

/-- For sites not on one line and parameters x with weights 0 and 1 positive, weight 2
negative, negative power and ‖`map p x`‖ ≤ 1/3, `map p` is a local homeomorphism at x: some
open partial homeomorphism of the plane of parameters to ℂ with x in its source agrees with
`map p`. -/
theorem local_far {p : Fin 3 → ℂ} (line : area p ≠ 0) {x : ℝ × ℝ}
    (h0 : 0 < weights x 0) (h1 : 0 < weights x 1) (h2 : weights x 2 < 0) (hP : power p x < 0)
    (hm : ‖map p x‖ ≤ 1 / 3) :
    ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) ℂ, x ∈ φ.source ∧ (φ : ℝ × ℝ → ℂ) = map p := by
  have inj := linear_injective_far line h0 h1 h2 hP hm
  have surj : Function.Surjective (linear p x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (linear p x : ℝ × ℝ →ₗ[ℝ] ℂ)) (by simp [Complex.finrank_real_complex])).mp inj
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (linear p x : ℝ × ℝ →ₗ[ℝ] ℂ) ⟨inj,surj⟩).toContinuousLinearEquiv
  have off := off_of_ne (x := x) line fun i => by
    fin_cases i
    exacts [h0.ne',h1.ne',h2.ne]
  have d : HasStrictFDerivAt (map p) (e : ℝ × ℝ →L[ℝ] ℂ) x :=
    (deriv off).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  exact ⟨d.toOpenPartialHomeomorph (map p),d.mem_toOpenPartialHomeomorph_source,
    d.toOpenPartialHomeomorph_coe⟩

end

end Max.Hypotheses.PolyMax.Offplane.Disc
