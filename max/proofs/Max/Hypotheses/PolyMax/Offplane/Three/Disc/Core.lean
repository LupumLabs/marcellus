import Max.Hypotheses.PolyMax.Offplane.Three.Moment

/-! # The map of a triangle to the disc: the algebraic core

Let complex numbers z₀, z₁, z₂ carry an isotropic law with weights w (`Moment.Isotropic`), and
write E for the expectation, X = Re Z and Y = Im Z. Let a, b > 0 and cᵢ = a Xᵢ + i b Yᵢ. A real
function θ on the three points with

  E |c|²θ = 0 and E c²θ · (a² + b²) = E cθ · E |c|²c − E c̄θ · E c³

is zero (`zero`).

The vectors 1, X and Y are orthonormal for E, so they span the functions on the three points
(`complete`): θ = r₀ + r₁X + r₂Y. With the third moments p₃₀ = E X³, p₂₁ = E X²Y,
p₁₂ = E XY² and p₀₃ = E Y³, every mean in the two hypotheses is a polynomial in a, b, r and
the p. After eliminating r₀ with the first hypothesis, the real and imaginary parts of the
second read

  r₁ R + r₂ I = 0 and r₁ (s I + D I′) − r₂ (s R + D R′) = 0,

with s = a² + b², D = a² − b², R + iI = z₀z₁z₂ = E Z³ = p₃₀ − 3p₁₂ + i (3p₂₁ − p₀₃) and
R′ + iI′ = z₀ + z₁ + z₂ = E |Z|²Z = p₃₀ + p₁₂ + i (p₂₁ + p₀₃) (`Moment.cube`, `Moment.mixed`).
The determinant of this system is −(s (R² + I²) + D (RR′ + II′)). It is not zero, since
|D| < s and R′² + I′² < R² + I² (`Moment.sum_lt`). So r₁ = r₂ = 0, then r₀ = 0.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Disc.Core

open ComplexConjugate

set_option autoImplicit false

variable {w : Fin 3 → ℝ} {z : Fin 3 → ℂ}

/-- The first and second moments of the real and imaginary parts of an isotropic law. -/
private lemma real (h : Moment.Isotropic w z) :
    w 0 + w 1 + w 2 = 1 ∧
    w 0 * (z 0).re + w 1 * (z 1).re + w 2 * (z 2).re = 0 ∧
    w 0 * (z 0).im + w 1 * (z 1).im + w 2 * (z 2).im = 0 ∧
    w 0 * (z 0).re ^ 2 + w 1 * (z 1).re ^ 2 + w 2 * (z 2).re ^ 2 = 1 ∧
    w 0 * (z 0).im ^ 2 + w 1 * (z 1).im ^ 2 + w 2 * (z 2).im ^ 2 = 1 ∧
    w 0 * ((z 0).re * (z 0).im) + w 1 * ((z 1).re * (z 1).im) +
      w 2 * ((z 2).re * (z 2).im) = 0 := by
  have one := h.one
  have m := h.mean
  have s := h.square
  have n := h.size
  rw [Fin.sum_univ_three] at one m s n
  simp only [Complex.sq_norm,Complex.normSq_apply] at n
  have m1 := congrArg Complex.re m
  have m2 := congrArg Complex.im m
  have s1 := congrArg Complex.re s
  have s2 := congrArg Complex.im s
  simp [pow_two] at m1 m2 s1 s2
  exact ⟨one,m1,m2,by linear_combination (n + s1) / 2,by linear_combination (n - s1) / 2,
    by linear_combination s2 / 2⟩

/-- Functions 1, X and Y orthonormal for positive weights span the functions on three points. -/
private lemma complete (one : w 0 + w 1 + w 2 = 1)
    (mx : w 0 * (z 0).re + w 1 * (z 1).re + w 2 * (z 2).re = 0)
    (my : w 0 * (z 0).im + w 1 * (z 1).im + w 2 * (z 2).im = 0)
    (xx : w 0 * (z 0).re ^ 2 + w 1 * (z 1).re ^ 2 + w 2 * (z 2).re ^ 2 = 1)
    (yy : w 0 * (z 0).im ^ 2 + w 1 * (z 1).im ^ 2 + w 2 * (z 2).im ^ 2 = 1)
    (xy : w 0 * ((z 0).re * (z 0).im) + w 1 * ((z 1).re * (z 1).im) +
      w 2 * ((z 2).re * (z 2).im) = 0) (θ : Fin 3 → ℝ) :
    ∃ r : Fin 3 → ℝ, ∀ i, θ i = r 0 + r 1 * (z i).re + r 2 * (z i).im := by
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k i => ![1, (z i).re, (z i).im] k
  have e : V * Matrix.diagonal w * V.transpose = 1 := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [V,Matrix.mul_apply,Fin.sum_univ_three]
    exacts [by linear_combination one,by linear_combination mx,by linear_combination my,
      by linear_combination mx,by linear_combination xx,by linear_combination xy,
      by linear_combination my,by linear_combination xy,by linear_combination yy]
  refine ⟨(V * Matrix.diagonal w).mulVec θ,fun i => ?_⟩
  have k := congrFun (Matrix.mulVec_mulVec θ V.transpose (V * Matrix.diagonal w)) i
  rw [mul_eq_one_comm.mp e,Matrix.one_mulVec] at k
  rw [← k]
  simp [V,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

/-- The squared modulus as a complex number. -/
private lemma nsq (u : ℂ) : (‖u‖ : ℂ) ^ 2 = ((u.re ^ 2 + u.im ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow,Complex.sq_norm,Complex.normSq_apply]
  ring_nf

/-- The real system r₁ R + r₂ I = 0, r₁ (s I + D I′) − r₂ (s R + D R′) = 0 with s = a² + b²,
D = a² − b² and R′² + I′² < R² + I² has only the zero solution. -/
private lemma solve {a b R I R' I' r₁ r₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (lt : R' * R' + I' * I' < R * R + I * I) (q1 : r₁ * R + r₂ * I = 0)
    (q2 : r₁ * ((a ^ 2 + b ^ 2) * I + (a ^ 2 - b ^ 2) * I')
      - r₂ * ((a ^ 2 + b ^ 2) * R + (a ^ 2 - b ^ 2) * R') = 0) :
    r₁ = 0 ∧ r₂ = 0 := by
  have P : 0 < R * R + I * I + (R * R' + I * I') := by
    nlinarith [sq_nonneg (R + R'),sq_nonneg (I + I')]
  have Q : 0 < R * R + I * I - (R * R' + I * I') := by
    nlinarith [sq_nonneg (R - R'),sq_nonneg (I - I')]
  have D : 0 < (a ^ 2 + b ^ 2) * (R * R + I * I) + (a ^ 2 - b ^ 2) * (R * R' + I * I') := by
    have e : (a ^ 2 + b ^ 2) * (R * R + I * I) + (a ^ 2 - b ^ 2) * (R * R' + I * I') =
        a ^ 2 * (R * R + I * I + (R * R' + I * I')) + b ^ 2 * (R * R + I * I - (R * R' + I * I'))
        := by ring
    rw [e]
    exact add_pos (mul_pos (pow_pos ha 2) P) (mul_pos (pow_pos hb 2) Q)
  constructor
  · have e : r₁ * ((a ^ 2 + b ^ 2) * (R * R + I * I) + (a ^ 2 - b ^ 2) * (R * R' + I * I')) = 0
        := by
      linear_combination ((a ^ 2 + b ^ 2) * R + (a ^ 2 - b ^ 2) * R') * q1 + I * q2
    exact (mul_eq_zero.mp e).resolve_right D.ne'
  · have e : r₂ * ((a ^ 2 + b ^ 2) * (R * R + I * I) + (a ^ 2 - b ^ 2) * (R * R' + I * I')) = 0
        := by
      linear_combination ((a ^ 2 + b ^ 2) * I + (a ^ 2 - b ^ 2) * I') * q1 - R * q2
    exact (mul_eq_zero.mp e).resolve_right D.ne'

/-- Let z carry an isotropic law with weights w, write E for the mean with weights w, let
a, b > 0 and let cᵢ = a Re zᵢ + i b Im zᵢ. A real function θ on the three points with
E |c|²θ = 0 and E c²θ · (a² + b²) = E cθ · E |c|²c − E c̄θ · E c³ is zero. -/
theorem zero (h : Moment.Isotropic w z) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c : Fin 3 → ℂ}
    (hc : ∀ i, c i = ((a * (z i).re : ℝ) : ℂ) + ((b * (z i).im : ℝ) : ℂ) * Complex.I)
    (θ : Fin 3 → ℝ) (bal : ∑ i, w i * ‖c i‖ ^ 2 * θ i = 0)
    (crit : ∑ i, (w i : ℂ) * c i ^ 2 * θ i * (a ^ 2 + b ^ 2) =
      (∑ i, (w i : ℂ) * c i * θ i) * (∑ i, (w i : ℂ) * ((‖c i‖ : ℂ) ^ 2 * c i)) -
      (∑ i, (w i : ℂ) * conj (c i) * θ i) * (∑ i, (w i : ℂ) * c i ^ 3)) :
    θ = 0 := by
  obtain ⟨one,mx,my,xx,yy,xy⟩ := real h
  obtain ⟨r,hr⟩ := complete one mx my xx yy xy θ
  obtain ⟨p30,h30⟩ : ∃ q, w 0 * (z 0).re ^ 3 + w 1 * (z 1).re ^ 3 + w 2 * (z 2).re ^ 3 = q :=
    ⟨_,rfl⟩
  obtain ⟨p21,h21⟩ : ∃ q, w 0 * ((z 0).re ^ 2 * (z 0).im) + w 1 * ((z 1).re ^ 2 * (z 1).im)
      + w 2 * ((z 2).re ^ 2 * (z 2).im) = q := ⟨_,rfl⟩
  obtain ⟨p12,h12⟩ : ∃ q, w 0 * ((z 0).re * (z 0).im ^ 2) + w 1 * ((z 1).re * (z 1).im ^ 2)
      + w 2 * ((z 2).re * (z 2).im ^ 2) = q := ⟨_,rfl⟩
  obtain ⟨p03,h03⟩ : ∃ q, w 0 * (z 0).im ^ 3 + w 1 * (z 1).im ^ 3 + w 2 * (z 2).im ^ 3 = q :=
    ⟨_,rfl⟩
  -- The means in the two hypotheses.
  have E1 : ∑ i, (w i : ℂ) * c i * θ i = ((a * r 1 : ℝ) : ℂ) + ((b * r 2 : ℝ) : ℂ) * Complex.I := by
    simp only [Fin.sum_univ_three,hc,hr]
    apply Complex.ext <;> simp
    · linear_combination a * r 0 * mx + a * r 1 * xx + a * r 2 * xy
    · linear_combination b * r 0 * my + b * r 1 * xy + b * r 2 * yy
  have E2 : ∑ i, (w i : ℂ) * conj (c i) * θ i =
      ((a * r 1 : ℝ) : ℂ) - ((b * r 2 : ℝ) : ℂ) * Complex.I := by
    simp only [Fin.sum_univ_three,hc,hr]
    apply Complex.ext <;> simp
    · linear_combination a * r 0 * mx + a * r 1 * xx + a * r 2 * xy
    · linear_combination -(b * r 0 * my + b * r 1 * xy + b * r 2 * yy)
  have E3 : ∑ i, (w i : ℂ) * c i ^ 2 * θ i * (a ^ 2 + b ^ 2) =
      (((a ^ 2 * (r 0 + r 1 * p30 + r 2 * p21) - b ^ 2 * (r 0 + r 1 * p12 + r 2 * p03))
        * (a ^ 2 + b ^ 2) : ℝ) : ℂ) +
      ((2 * a * b * (r 1 * p21 + r 2 * p12) * (a ^ 2 + b ^ 2) : ℝ) : ℂ) * Complex.I := by
    simp only [Fin.sum_univ_three,hc,hr]
    apply Complex.ext <;> simp [pow_two]
    · linear_combination (a ^ 2 + b ^ 2) * (a ^ 2 * r 0 * xx + a ^ 2 * r 1 * h30
        + a ^ 2 * r 2 * h21 - b ^ 2 * r 0 * yy - b ^ 2 * r 1 * h12 - b ^ 2 * r 2 * h03)
    · linear_combination (a ^ 2 + b ^ 2) * 2 * a * b * (r 0 * xy + r 1 * h21 + r 2 * h12)
  have E4 : ∑ i, (w i : ℂ) * ((‖c i‖ : ℂ) ^ 2 * c i) =
      ((a ^ 3 * p30 + a * b ^ 2 * p12 : ℝ) : ℂ) +
      ((a ^ 2 * b * p21 + b ^ 3 * p03 : ℝ) : ℂ) * Complex.I := by
    simp only [Fin.sum_univ_three,nsq,hc]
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
  have B : a ^ 2 * (r 0 + r 1 * p30 + r 2 * p21) + b ^ 2 * (r 0 + r 1 * p12 + r 2 * p03) = 0 := by
    simp only [Fin.sum_univ_three,Complex.sq_norm,Complex.normSq_apply,hc,hr] at bal
    simp at bal
    linear_combination bal - (a ^ 2 * r 0 * xx + a ^ 2 * r 1 * h30 + a ^ 2 * r 2 * h21
      + b ^ 2 * r 0 * yy + b ^ 2 * r 1 * h12 + b ^ 2 * r 2 * h03)
  -- The real and imaginary parts of the second hypothesis.
  rw [E1,E2,E3,E4,E5] at crit
  have cr := congrArg Complex.re crit
  have ci := congrArg Complex.im crit
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.add_im,Complex.sub_im,Complex.mul_im] at cr ci
  have q1 : r 1 * (p30 - 3 * p12) + r 2 * (3 * p21 - p03) = 0 := by
    have e : 2 * a ^ 2 * b ^ 2 * (r 1 * (p30 - 3 * p12) + r 2 * (3 * p21 - p03)) = 0 := by
      linear_combination cr - (a ^ 2 - b ^ 2) * B
    exact (mul_eq_zero.mp e).resolve_left (by positivity)
  have q2 : r 1 * ((a ^ 2 + b ^ 2) * (3 * p21 - p03) + (a ^ 2 - b ^ 2) * (p21 + p03))
      - r 2 * ((a ^ 2 + b ^ 2) * (p30 - 3 * p12) + (a ^ 2 - b ^ 2) * (p30 + p12)) = 0 := by
    have e : a * b * (r 1 * ((a ^ 2 + b ^ 2) * (3 * p21 - p03) + (a ^ 2 - b ^ 2) * (p21 + p03))
        - r 2 * ((a ^ 2 + b ^ 2) * (p30 - 3 * p12) + (a ^ 2 - b ^ 2) * (p30 + p12))) = 0 := by
      linear_combination ci
    exact (mul_eq_zero.mp e).resolve_left (by positivity)
  -- The determinant of the system.
  have R : (z 0 * z 1 * z 2).re = p30 - 3 * p12 := by
    rw [← Moment.cube h,Fin.sum_univ_three]
    simp [pow_succ]
    linear_combination h30 - 3 * h12
  have I : (z 0 * z 1 * z 2).im = 3 * p21 - p03 := by
    rw [← Moment.cube h,Fin.sum_univ_three]
    simp [pow_succ]
    linear_combination 3 * h21 - h03
  have R' : (z 0 + z 1 + z 2).re = p30 + p12 := by
    rw [← Moment.mixed h,Fin.sum_univ_three]
    simp only [nsq]
    simp [pow_succ]
    linear_combination h30 + h12
  have I' : (z 0 + z 1 + z 2).im = p21 + p03 := by
    rw [← Moment.mixed h,Fin.sum_univ_three]
    simp only [nsq]
    simp [pow_succ]
    linear_combination h21 + h03
  have lt := pow_lt_pow_left₀ (Moment.sum_lt h) (norm_nonneg _) two_ne_zero
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,R,I,R',I']
    at lt
  obtain ⟨r1,r2⟩ := solve ha hb lt q1 q2
  have r0 : r 0 = 0 := by
    have e : (a ^ 2 + b ^ 2) * r 0 = 0 := by
      rw [r1,r2] at B
      linear_combination B
    exact (mul_eq_zero.mp e).resolve_left (by positivity)
  funext i
  rw [hr i,r0,r1,r2]
  simp

end Max.Hypotheses.PolyMax.Offplane.Disc.Core
