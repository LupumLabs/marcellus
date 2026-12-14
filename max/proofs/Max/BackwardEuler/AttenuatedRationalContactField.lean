import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic

/-! # Real parameters on a line with a Gaussian-rational power

If `z` and `w` have rational real and imaginary parts, `z` is nonreal, and
`(1 + t z)^d = w` for a real `t` and positive `d`, the squared modulus of
`1 + t z` is rational. Conjugating the equation gives a second circle.
Every field embedding fixing the two Gaussian-rational data puts the image of
`t` on both circles, hence on the real axis. All such embeddings fix the squared
modulus. This argument concerns every real solution, including irrational ones.
-/

namespace Max.AttenuatedRationalContact

noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate

/-- The subfield of complex points with rational coordinates. -/
def gaussianRationals : Subfield ℂ where
  carrier := {z | ∃ x y : ℚ, z.re = x ∧ z.im = y}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  one_mem' := ⟨1, 0, by simp, by simp⟩
  add_mem' := by
    rintro z w ⟨x, y, hx, hy⟩ ⟨u, v, hu, hv⟩
    exact ⟨x + u, y + v, by simp [hx, hu], by simp [hy, hv]⟩
  neg_mem' := by
    rintro z ⟨x, y, hx, hy⟩
    exact ⟨-x, -y, by simp [hx], by simp [hy]⟩
  mul_mem' := by
    rintro z w ⟨x, y, hx, hy⟩ ⟨u, v, hu, hv⟩
    exact ⟨x * u - y * v, x * v + y * u, by simp [Complex.mul_re, hx, hy, hu, hv],
      by simp [Complex.mul_im, hx, hy, hu, hv]⟩
  inv_mem' := by
    rintro z ⟨x, y, hx, hy⟩
    exact ⟨x / (x * x + y * y), -y / (x * x + y * y),
      by simp [Complex.inv_re, Complex.normSq_apply, hx, hy],
      by simp [Complex.inv_im, Complex.normSq_apply, hx, hy]⟩

theorem gaussianRationals_conj {z : ℂ} (hz : z ∈ gaussianRationals) :
    conj z ∈ gaussianRationals := by
  obtain ⟨x, y, hx, hy⟩ := hz
  exact ⟨x, -y, by simpa using hx, by simp [hy]⟩

private theorem circle_product {u v z : ℂ} {t : ℝ} {d : ℕ} (hd : 0 < d)
    (hu : u.im ≠ 0) (href : (1 + (t : ℂ) * u) ^ d = v)
    (h : (1 + z * u) ^ d = v) (hc : (1 + z * conj u) ^ d = conj v) :
    (1 + z * u) * (1 + z * conj u) = (Complex.normSq (1 + (t : ℂ) * u) : ℂ) := by
  have same {a b : ℂ} (hab : Complex.normSq (a ^ d) = Complex.normSq (b ^ d)) :
      Complex.normSq a = Complex.normSq b :=
    (pow_left_inj₀ (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) hd.ne').mp
      (by simpa only [map_pow] using hab)
  have equal := same (a := 1 + z * u) (b := 1 + z * conj u)
    (by rw [h, hc, Complex.normSq_conj])
  have identity : Complex.normSq (1 + z * u) - Complex.normSq (1 + z * conj u) =
      -4 * (z.im * u.im) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have real_z : conj z = z := Complex.conj_eq_iff_im.mpr
    ((mul_eq_zero.mp (show z.im * u.im = 0 by linarith)).resolve_right hu)
  calc
    _ = (1 + z * u) * conj (1 + z * u) := by simp [real_z]
    _ = (Complex.normSq (1 + z * u) : ℂ) := Complex.mul_conj _
    _ = _ := congrArg Complex.ofReal (same (by rw [h, href]))

/-- A real point on a nonhorizontal Gaussian-rational line whose positive
integer power is Gaussian rational has rational squared modulus. -/
theorem rational_normSq_of_real_parameter {u v : ℂ} (hu : u ∈ gaussianRationals)
    (hv : v ∈ gaussianRationals) (hI : u.im ≠ 0) {t : ℝ} {d : ℕ} (hd : 0 < d)
    (h : (1 + (t : ℂ) * u) ^ d = v) :
    ∃ r : ℚ, Complex.normSq (1 + (t : ℂ) * u) = (r : ℝ) := by
  let K := algebraicClosure gaussianRationals ℂ
  let base (z : ℂ) (hz : z ∈ gaussianRationals) : K :=
    algebraMap gaussianRationals K (⟨z, hz⟩ : gaussianRationals)
  have ht : (t : ℂ) ∈ K := by
    have root : 1 + (t : ℂ) * u ∈ K := mem_algebraicClosure_iff'.mpr <|
      IsIntegral.of_pow hd (h ▸ mem_algebraicClosure_iff'.mp (base v hv).property)
    have hn : u ≠ 0 := fun e => hI (by simp [e])
    have : (1 + (t : ℂ) * u - 1) / u ∈ K :=
      K.div_mem (K.sub_mem root K.one_mem) (base u hu).property
    simpa [hn] using this
  let T : K := ⟨(t : ℂ), ht⟩
  let U := base u hu
  let V := base v hv
  let U' := base (conj u) (gaussianRationals_conj hu)
  let V' := base (conj v) (gaussianRationals_conj hv)
  have h₁ : (1 + T * U) ^ d = V := Subtype.ext h
  have h₂ : (1 + T * U') ^ d = V' := by
    apply Subtype.ext
    change (1 + (t : ℂ) * conj u) ^ d = conj v
    simpa using congrArg (starRingEnd ℂ) h
  let N := (1 + T * U) * (1 + T * U')
  have image (f : K →ₐ[gaussianRationals] ℂ) :
      f N = (Complex.normSq (1 + (t : ℂ) * u) : ℂ) := by
    have fix (z : ℂ) (hz : z ∈ gaussianRationals) : f (base z hz) = z :=
      f.commutes (⟨z, hz⟩ : gaussianRationals)
    have first : (1 + f T * u) ^ d = v := by
      simpa only [U, V, map_pow, map_add, map_one, map_mul, fix] using congrArg f h₁
    have second : (1 + f T * conj u) ^ d = conj v := by
      simpa only [U', V', map_pow, map_add, map_one, map_mul, fix] using congrArg f h₂
    simpa only [N, U, U', map_mul, map_add, map_one, fix] using
      circle_product hd hI h first second
  have fixed : ∀ σ : K ≃ₐ[gaussianRationals] K, σ N = N := by
    intro σ
    apply Subtype.ext
    exact (image (K.val.comp σ.toAlgHom)).trans (image K.val).symm
  obtain ⟨r, hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed N).mpr fixed
  obtain ⟨a, _, ha, _⟩ := r.property
  refine ⟨a, ?_⟩
  have eq : (r : ℂ) = (Complex.normSq (1 + (t : ℂ) * u) : ℂ) :=
    (congrArg ((↑) : K → ℂ) hr).trans (image K.val)
  exact (congrArg Complex.re eq).symm.trans ha

/-- The parameter satisfies a rational quadratic whose leading coefficient is
strictly positive. The coefficients are the two coordinates of the line
direction combined with the rational squared modulus. -/
theorem quadratic_of_real_parameter {u v : ℂ} (hu : u ∈ gaussianRationals)
    (hv : v ∈ gaussianRationals) (hI : u.im ≠ 0) {t : ℝ} {d : ℕ} (hd : 0 < d)
    (h : (1 + (t : ℂ) * u) ^ d = v) :
    ∃ A B C : ℚ, 0 < A ∧ (A : ℝ) * t ^ 2 + (B : ℝ) * t + (C : ℝ) = 0 := by
  obtain ⟨r, hr⟩ := rational_normSq_of_real_parameter hu hv hI hd h
  obtain ⟨x, y, hx, hy⟩ := hu
  have ny : y ≠ 0 := fun e => hI (by simp [hy, e])
  refine ⟨x ^ 2 + y ^ 2, 2 * x, 1 - r, add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ny), ?_⟩
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hx, hy] at hr
  push_cast
  linarith only [hr]

end
end Max.AttenuatedRationalContact

/-- info: 'Max.AttenuatedRationalContact.rational_normSq_of_real_parameter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalContact.rational_normSq_of_real_parameter

/-- info: 'Max.AttenuatedRationalContact.quadratic_of_real_parameter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalContact.quadratic_of_real_parameter
