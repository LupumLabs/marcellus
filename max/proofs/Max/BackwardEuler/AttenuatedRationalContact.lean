import Max.BackwardEuler.AttenuatedRationalContactField
import Max.BackwardEuler.AttenuatedQuadraticTangentArithmetic
import Mathlib.Data.Nat.Factorization.Basic

/-! # An arithmetic exclusion of real Ito contact on the dyadic ray

The ratio of two successive positive integers cannot be a nontrivial rational
power. Together with the rationality of the squared radius on a line, this forces
`d ∣ 2s` whenever the Ito equation admits a real parameter at the dyadic point.
The signed exponent `qd − s` can have either sign. The arithmetic result applies
to every root of the specified equation.
-/

namespace Max.AttenuatedRationalContact

noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate
open Max.NeutralQuadraticEnvelope (generator)

private theorem exponent_one_of_consecutive_powers {u x y e : ℕ}
    (hu : 0 < u) (hx : u = x ^ e) (hy : u + 1 = y ^ e) : e = 1 := by
  cases e with
  | zero => simp_all
  | succ e =>
    cases e with
    | zero => rfl
    | succ j =>
      change u = x ^ (j + 2) at hx
      change u + 1 = y ^ (j + 2) at hy
      have xy : x < y := by
        by_contra! h
        have := Nat.pow_le_pow_left h (j + 2)
        omega
      have one : 0 < x := by
        by_contra! h
        have : x = 0 := by omega
        simp [this] at hx
        omega
      have step : x ^ (j + 1) < y ^ (j + 1) := Nat.pow_lt_pow_left xy (by omega)
      have gap : x ^ (j + 1) * x + 1 < y ^ (j + 1) * y := calc
        _ < (x ^ (j + 1) + 1) * (x + 1) := by nlinarith [pow_pos one (j + 1)]
        _ ≤ _ := Nat.mul_le_mul step xy
      rw [pow_succ] at hx hy
      omega

/-- If a power of the positive fraction `u/(u+1)` is a rational `d`-th power,
its exponent is divisible by `d`. -/
theorem dvd_exponent_of_consecutive_ratio {u d k : ℕ} (hu : 0 < u) (hd : 0 < d)
    {x : ℚ} (h : x ^ d = ((u : ℚ) / ((u + 1 : ℕ) : ℚ)) ^ k) : d ∣ k := by
  have cop : (u : ℤ).natAbs.Coprime ((u + 1 : ℕ) : ℤ).natAbs := by
    simpa only [Int.natAbs_natCast] using
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right u))
  have den_pos : (0 : ℤ) < ((u + 1 : ℕ) : ℤ) := by positivity
  have num : ((u : ℚ) / ((u + 1 : ℕ) : ℚ)).num = (u : ℤ) := by
    simpa using Rat.num_div_eq_of_coprime den_pos cop
  have den : ((u : ℚ) / ((u + 1 : ℕ) : ℚ)).den = u + 1 := by
    apply Int.ofNat_inj.mp
    simpa only [Int.cast_natCast] using Rat.den_div_eq_of_coprime den_pos cop
  have hn : x.num.natAbs ^ d = u ^ k := by
    simpa only [Rat.num_pow, Int.natAbs_pow, num, Int.natAbs_natCast] using
      congrArg (fun z : ℚ => z.num.natAbs) h
  have he : x.den ^ d = (u + 1) ^ k := by
    simpa only [Rat.den_pow, den] using congrArg Rat.den h
  obtain ⟨v, _, hv⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hd.ne') hn
  obtain ⟨w, _, hw⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hd.ne') he
  have unit := exponent_one_of_consecutive_powers hu hv hw
  have eq := Nat.div_mul_cancel (Nat.gcd_dvd_left d k)
  rw [unit, one_mul] at eq
  exact eq ▸ Nat.gcd_dvd_right d k

/-- The rational radial coordinate from the physical input. -/
def radius (b : ℕ) : ℚ := 1 - 1 / (2 : ℚ) ^ b

/-- The multiplier for the polygon rows, using the conjugate of the state rotation. -/
def point (b : ℕ) : ℂ := (radius b : ℂ) * conj (generator : ℂ)

theorem point_eq_rowAdvance (b : ℕ) :
    point b = Max.AttenuatedRotationReset.rowAdvance
      (Max.AttenuatedQuadraticTangent.binaryDamping b) 1 := by
  simp [point, radius, Max.AttenuatedRotationReset.rowAdvance,
    Max.AttenuatedQuadraticTangent.binaryDamping]

private theorem radius_pos {b : ℕ} (hb : 0 < b) : 0 < radius b := by
  have h : (1 : ℚ) < 2 ^ b := one_lt_pow₀ (by norm_num) hb.ne'
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr h)

private theorem point_mem (b : ℕ) : point b ∈ gaussianRationals := by
  have radial : (radius b : ℂ) ∈ gaussianRationals := ⟨radius b, 0, by simp, by simp⟩
  apply gaussianRationals.mul_mem radial
  apply gaussianRationals_conj
  exact ⟨3 / 5, 4 / 5, by norm_num [Max.NeutralQuadraticEnvelope.generator_coordinates],
    by norm_num [Max.NeutralQuadraticEnvelope.generator_coordinates]⟩

private theorem point_normSq (b : ℕ) : Complex.normSq (point b) = (radius b : ℝ) ^ 2 := by
  simp [point, Complex.normSq_eq_norm_sq, sq_abs]

private theorem point_norm {b : ℕ} (hb : 0 < b) : ‖point b‖ = (radius b : ℝ) := by
  have hr : (0 : ℝ) < radius b := by exact_mod_cast radius_pos hb
  simp [point, abs_of_pos hr]

private theorem point_ne_zero {b : ℕ} (hb : 0 < b) : point b ≠ 0 := by
  apply norm_pos_iff.mp
  rw [point_norm hb]
  exact_mod_cast radius_pos hb

private theorem point_pow_im_ne {b q : ℕ} (hb : 0 < b) (hq : 0 < q) :
    ((point b) ^ q).im ≠ 0 := by
  have gen : ((generator : ℂ) ^ q).im ≠ 0 := by
    intro hz
    have conj_eq := Complex.conj_eq_iff_im.mpr hz
    have one : (generator : ℂ) ^ (q * 2) = 1 := calc
      _ = conj ((generator : ℂ) ^ q) * (generator : ℂ) ^ q := by rw [pow_mul, pow_two, conj_eq]
      _ = _ := by simpa [Complex.normSq_eq_norm_sq] using
          (Complex.normSq_eq_conj_mul_self (z := (generator : ℂ) ^ q)).symm
    have h := Max.AttenuatedQuadraticTangent.gaussian_separation
      (k := q * 2) (by omega)
    rw [one, Complex.one_re] at h
    linarith [show (0 : ℝ) < 2 / 5 ^ (q * 2) by positivity]
  have hr : (radius b : ℝ) ≠ 0 := by exact_mod_cast (radius_pos hb).ne'
  have cast_eq : (radius b : ℂ) ^ q = (((radius b : ℝ) ^ q : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, Complex.ofReal_ratCast]
  rw [point, mul_pow, cast_eq, ← map_pow (starRingEnd ℂ)]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.conj_im]
  exact mul_ne_zero (pow_ne_zero _ hr) (neg_ne_zero.mpr gen)

/-- The Ito equation at a specified point and parameter. Integer subtraction is
essential when `s > qd`. -/
def Ito (z : ℂ) (α : ℝ) (q s d : ℕ) : Prop :=
  (z ^ q - (1 - (α : ℂ))) ^ d = (α : ℂ) ^ d * z ^ (((q * d : ℕ) : ℤ) - (s : ℤ))

private theorem ito_parameter_ne_zero {b q s d : ℕ} {α : ℝ} (hb : 0 < b)
    (hq : 0 < q) (hd : 0 < d) (h : Ito (point b) α q s d) : α ≠ 0 := by
  rintro rfl
  have zero : (point b ^ q - 1) ^ d = 0 := by simpa [Ito, hd.ne'] using h
  have unit : point b ^ q = 1 := by
    by_contra hne
    exact pow_ne_zero _ (sub_ne_zero.mpr hne) zero
  exact point_pow_im_ne hb hq (by rw [unit, Complex.one_im])

private theorem normalized_ito {z : ℂ} {α : ℝ} {q s d : ℕ} (hz : z ≠ 0)
    (hα : α ≠ 0) (h : Ito z α q s d) :
    (1 + ((α⁻¹ : ℝ) : ℂ) * (z ^ q - 1)) ^ d = z ^ (q * d) / z ^ s := by
  have hn : (α : ℂ) ≠ 0 := by exact_mod_cast hα
  have eq : 1 + ((α⁻¹ : ℝ) : ℂ) * (z ^ q - 1) = (z ^ q - (1 - (α : ℂ))) / α := by
    push_cast
    field_simp
    ring
  rw [eq, div_pow, h, zpow_natCast_sub_natCast₀ hz, mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]

/-- A necessary condition for **any real parameter** of the dyadic Ito equation.
Its hypotheses apply in particular to interior parameters of selected Farey arcs. -/
theorem dvd_twice_denominator_of_ito {b q s d : ℕ} {α : ℝ} (hb : 0 < b)
    (hq : 0 < q) (hd : 0 < d) (h : Ito (point b) α q s d) : d ∣ 2 * s := by
  have eq := normalized_ito (point_ne_zero hb) (ito_parameter_ne_zero hb hq hd h) h
  have mem := point_mem b
  obtain ⟨r, hr⟩ := rational_normSq_of_real_parameter
    (gaussianRationals.sub_mem (gaussianRationals.pow_mem mem q) gaussianRationals.one_mem)
    (gaussianRationals.div_mem (gaussianRationals.pow_mem mem _) (gaussianRationals.pow_mem mem _))
    (by simpa using point_pow_im_ne hb hq) hd eq
  have powers : r ^ d = ((radius b) ^ 2) ^ (q * d) / ((radius b) ^ 2) ^ s := by
    have real_eq := congrArg Complex.normSq eq
    simp only [map_pow, map_div₀, hr, point_normSq] at real_eq
    exact_mod_cast real_eq
  have hn := (radius_pos hb).ne'
  have ratio : ((((radius b) ^ 2) ^ q) / r) ^ d = (radius b) ^ (2 * s) := by
    rw [div_pow, powers, ← pow_mul, pow_mul (radius b) 2 s]
    field_simp [hn]
  have h2 : 1 < (2 : ℕ) ^ b := one_lt_pow₀ (by decide) hb.ne'
  let u := (2 : ℕ) ^ b - 1
  have hu : 0 < u := by dsimp [u]; omega
  have hden : u + 1 = (2 : ℕ) ^ b := by dsimp [u]; omega
  have hrad : radius b = (u : ℚ) / ((u + 1 : ℕ) : ℚ) := by
    rw [hden]
    simp only [u, Nat.cast_sub (by omega : 1 ≤ (2 : ℕ) ^ b), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, radius]
    field_simp
  exact dvd_exponent_of_consecutive_ratio hu hd (hrad ▸ ratio)

/-- The squared radius of the normalized power when `d ∣ 2s`. It uses only
rational arithmetic, including when the original signed exponent is negative. -/
def requiredNormSq (b q s d : ℕ) : ℚ :=
  radius b ^ (2 * q) / radius b ^ (2 * s / d)

/-- Each solution satisfies the same explicit quadratic in `α`. Its constant
term is positive because `(point b)^q` has nonzero imaginary part. -/
theorem explicit_quadratic_of_ito {b q s d : ℕ} {α : ℝ} (hb : 0 < b) (hq : 0 < q)
    (hd : 0 < d) (h : Ito (point b) α q s d) :
    let u := (point b) ^ q - 1
    (1 - (requiredNormSq b q s d : ℝ)) * α ^ 2 + 2 * u.re * α + Complex.normSq u = 0 := by
  let u := (point b) ^ q - 1
  let R := (requiredNormSq b q s d : ℝ)
  let r := (radius b : ℝ)
  change (1 - R) * α ^ 2 + 2 * u.re * α + Complex.normSq u = 0
  have pos : 0 < r := by
    dsimp [r]
    exact_mod_cast radius_pos hb
  have hα := ito_parameter_ne_zero hb hq hd h
  have eq := normalized_ito (point_ne_zero hb) hα h
  have hdiv := dvd_twice_denominator_of_ito hb hq hd h
  have defR : R = r ^ (2 * q) / r ^ (2 * s / d) := by simp [R, r, requiredNormSq]
  have Rp : 0 ≤ R := by rw [defR]; positivity
  have power : R ^ d = (r ^ 2) ^ (q * d) / (r ^ 2) ^ s := by
    rw [defR, div_pow, ← pow_mul, ← pow_mul, Nat.div_mul_cancel hdiv, ← pow_mul,
      ← pow_mul, Nat.mul_assoc]
  have norm : Complex.normSq (1 + ((α⁻¹ : ℝ) : ℂ) * u) = R := by
    apply (pow_left_inj₀ (Complex.normSq_nonneg _) Rp hd.ne').mp
    rw [← map_pow, eq, map_div₀, map_pow, map_pow, point_normSq, power]
  have expand (t : ℝ) : Complex.normSq (1 + (t : ℂ) * u) =
      1 + 2 * u.re * t + Complex.normSq u * t ^ 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [expand] at norm
  field_simp [hα] at norm
  linarith only [norm]

/-- A single finite list of at most two real candidates covers every solution
for fixed `b,q,s,d`. Each candidate must still satisfy the full Ito equation. -/
theorem at_most_two_parameters {b q d : ℕ} (s : ℕ) (hb : 0 < b) (hq : 0 < q)
    (hd : 0 < d) : ∃ candidates : Finset ℝ, candidates.card ≤ 2 ∧
      ∀ α : ℝ, Ito (point b) α q s d → α ∈ candidates := by
  classical
  let u := (point b) ^ q - 1
  let P : Polynomial ℝ := Polynomial.C (1 - (requiredNormSq b q s d : ℝ)) * Polynomial.X ^ 2 +
    Polynomial.C (2 * u.re) * Polynomial.X + Polynomial.C (Complex.normSq u)
  have nonreal : u.im ≠ 0 := by simpa [u] using point_pow_im_ne hb hq
  have hu : u ≠ 0 := fun e => nonreal (by simp [e])
  have nz : P ≠ 0 := by
    intro eq
    have atZero := congrArg (Polynomial.eval (0 : ℝ)) eq
    exact hu (Complex.normSq_eq_zero.mp (by simpa [P] using atZero))
  have deg : P.natDegree ≤ 2 := by unfold P; compute_degree
  refine ⟨P.roots.toFinset, (Multiset.toFinset_card_le _).trans (P.card_roots'.trans deg), ?_⟩
  intro α h
  rw [Multiset.mem_toFinset, Polynomial.mem_roots nz, Polynomial.IsRoot]
  simpa [P, u] using explicit_quadratic_of_ito hb hq hd h

/-- At any real solution the arc parameter itself satisfies a rational
polynomial of degree at most two. Its positive constant term ensures that the
polynomial is nonzero even when the quadratic coefficient vanishes. -/
theorem quadratic_of_ito {b q s d : ℕ} {α : ℝ} (hb : 0 < b) (hq : 0 < q)
    (hd : 0 < d) (h : Ito (point b) α q s d) :
    ∃ A B C : ℚ, 0 < C ∧ (A : ℝ) * α ^ 2 + (B : ℝ) * α + (C : ℝ) = 0 := by
  have hα := ito_parameter_ne_zero hb hq hd h
  have eq := normalized_ito (point_ne_zero hb) hα h
  have mem := point_mem b
  obtain ⟨C, B, A, pos, root⟩ := quadratic_of_real_parameter
    (gaussianRationals.sub_mem (gaussianRationals.pow_mem mem q) gaussianRationals.one_mem)
    (gaussianRationals.div_mem (gaussianRationals.pow_mem mem _) (gaussianRationals.pow_mem mem _))
    (by simpa using point_pow_im_ne hb hq) hd eq
  refine ⟨A, B, C, pos, ?_⟩
  field_simp [hα] at root
  linarith only [root]

/-- For `d = 1` the signed equation determines the complex candidate uniquely.
This identity permits exact rejection by a nonzero imaginary part. -/
theorem parameter_eq_of_ito_one {b q s : ℕ} {α : ℝ} (hb : 0 < b) (hqs : q < s)
    (h : Ito (point b) α q s 1) :
    (α : ℂ) = ((point b) ^ q - 1) / ((point b) ^ q / (point b) ^ s - 1) := by
  have nonzero := point_ne_zero hb
  have rpos : (0 : ℝ) < radius b := by exact_mod_cast radius_pos hb
  have small : (radius b : ℝ) < 1 := by
    have bound : radius b < 1 := sub_lt_self (1 : ℚ) (by positivity : (0 : ℚ) < 1 / 2 ^ b)
    exact_mod_cast bound
  have distinct : (point b) ^ q ≠ (point b) ^ s := by
    intro eq
    have norms := congrArg (‖·‖) eq
    rw [norm_pow, norm_pow, point_norm hb] at norms
    exact (pow_lt_pow_right_of_lt_one₀ rpos small hqs).ne norms.symm
  have divisor : (point b) ^ q / (point b) ^ s - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun eq => distinct ((div_eq_one_iff_eq (pow_ne_zero _ nonzero)).mp eq))
  rw [Ito, pow_one, pow_one, Nat.mul_one, zpow_natCast_sub_natCast₀ nonzero] at h
  apply (eq_div_iff divisor).mpr
  linear_combination -h

/-- A real solution on a `d = 1` arc has rational parameter. -/
theorem rational_parameter_of_ito_one {b q s : ℕ} {α : ℝ} (hb : 0 < b) (hqs : q < s)
    (h : Ito (point b) α q s 1) : ∃ a : ℚ, α = (a : ℝ) := by
  have mem := point_mem b
  have rational : (α : ℂ) ∈ gaussianRationals := by
    rw [parameter_eq_of_ito_one hb hqs h]
    exact gaussianRationals.div_mem (gaussianRationals.sub_mem (gaussianRationals.pow_mem mem _)
      gaussianRationals.one_mem) (gaussianRationals.sub_mem
        (gaussianRationals.div_mem (gaussianRationals.pow_mem mem _) (gaussianRationals.pow_mem mem _))
        gaussianRationals.one_mem)
  obtain ⟨x, _, hx, _⟩ := rational
  exact ⟨x, hx⟩

end
end Max.AttenuatedRationalContact

/-- info: 'Max.AttenuatedRationalContact.dvd_exponent_of_consecutive_ratio' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalContact.dvd_exponent_of_consecutive_ratio

/-- info: 'Max.AttenuatedRationalContact.dvd_twice_denominator_of_ito' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalContact.dvd_twice_denominator_of_ito

/-- info: 'Max.AttenuatedRationalContact.at_most_two_parameters' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalContact.at_most_two_parameters

/-- info: 'Max.AttenuatedRationalContact.explicit_quadratic_of_ito' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalContact.explicit_quadratic_of_ito

/-- info: 'Max.AttenuatedRationalContact.quadratic_of_ito' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalContact.quadratic_of_ito

/-- info: 'Max.AttenuatedRationalContact.rational_parameter_of_ito_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalContact.rational_parameter_of_ito_one
