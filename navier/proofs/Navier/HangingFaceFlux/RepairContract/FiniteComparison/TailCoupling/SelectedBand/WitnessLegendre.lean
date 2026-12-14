import Mathlib.Data.Nat.Choose.Bounds
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessNativePacket
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EndpointRecovery.Legendre

/-! One-dimensional transforms in the ordinary shifted Legendre modes `Pₙ(2t−1)`. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessFields

open Polynomial PhysicalRTk Finset
open Navier.Semantics.FreeSurfacePolynomial (moment moment_add)
open Navier.Semantics.FreeSurfacePolynomialDenotation (moment_smul)

/-- Entry in row `j` and column `n` of local-coordinate differentiation. -/
def derivativeEntry (j n : ℕ) : ℤ :=
  if j < n ∧ (n+j)%2 = 1 then 2 * (2*(j : ℤ)+1) else 0

noncomputable section

@[simp] theorem packetPolynomial_eval_zero (n : ℕ) :
    (packetPolynomial n).eval 0 = (-1 : ℚ)^n := by
  simp [packetPolynomial, EndpointRecovery.legendre_at_zero]

@[simp] theorem packetPolynomial_eval_one (n : ℕ) : (packetPolynomial n).eval 1 = 1 := by
  simp only [packetPolynomial, eval_smul, EndpointRecovery.legendre_at_one, smul_eq_mul]
  rw [← mul_pow]
  norm_num

@[simp] theorem packetPolynomial_natDegree (n : ℕ) : (packetPolynomial n).natDegree = n := by
  rw [packetPolynomial, natDegree_smul _ (pow_ne_zero _ (by norm_num)), natDegree_legendre]

@[simp] theorem packetPolynomial_zero : packetPolynomial 0 = 1 := by
  simp [packetPolynomial, legendre, shiftedLegendre]

theorem packetPolynomial_one : packetPolynomial 1 = C 2 * X - 1 := by
  norm_num [packetPolynomial, legendre, shiftedLegendre, Finset.sum_range_succ,
    Polynomial.smul_eq_C_mul]
  rw [C_ofNat]
  ring

theorem packet_orthogonal (n : ℕ) (p : ℚ[X]) (hp : p.natDegree < n) :
    moment (packetPolynomial n * p) = 0 := by
  rw [packetPolynomial, smul_mul_assoc, moment_smul, shiftedLegendre_orthogonal n p hp, mul_zero]

theorem residualCoordinate_eq_moment (j : ℕ) (p : ℚ[X]) :
    residualCoordinate j p = (2*(j : ℚ)+1)*moment (p * packetPolynomial j) := by
  change ((2*(j : ℚ)+1)*(-1)^j) * moment (p * legendre j) = _
  rw [packetPolynomial, mul_smul_comm, moment_smul]
  ring

theorem residualCoordinate_eq_zero_of_natDegree_lt (j : ℕ) (p : ℚ[X]) (hp : p.natDegree < j) :
    residualCoordinate j p = 0 := by
  rw [residualCoordinate_eq_moment, mul_comm p, packet_orthogonal j p hp, mul_zero]

private def packetSequence : Polynomial.Sequence ℚ where
  elems' := packetPolynomial
  degree_eq' i := by
    rw [degree_eq_natDegree (fun h => by simpa [h] using packetPolynomial_eval_one i),
      packetPolynomial_natDegree]

private def packetBasis := packetSequence.basis (fun i => isUnit_iff_ne_zero.mpr
  (leadingCoeff_ne_zero.mpr (packetSequence.ne_zero i)))

private theorem packetBasis_apply (i : ℕ) : packetBasis i = packetPolynomial i := by
  simp [packetBasis, packetSequence]

/-- Equality of all ordinary Legendre coordinates is polynomial equality. -/
theorem residualCoordinate_ext {p q : ℚ[X]}
    (h : ∀ j, residualCoordinate j p = residualCoordinate j q) : p = q := by
  apply packetBasis.ext_elem_iff.mpr
  intro j
  have hm : residualCoordinate j = packetBasis.coord j := by
    apply packetBasis.ext
    intro i
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, packetBasis_apply, residualCoordinate_mode]
    by_cases hi : j = i <;> simp [hi]
  change (packetBasis.coord j) p = (packetBasis.coord j) q
  rw [← hm]
  exact h j

/-- Integer derivative entries agree with the genuine dual moments, including the constant mode. -/
theorem residualCoordinate_derivative (j n : ℕ) :
    residualCoordinate j (packetPolynomial n).derivative = (derivativeEntry j n : ℚ) := by
  by_cases hj : j < n
  · have hd := natDegree_derivative_le (packetPolynomial j)
    rw [packetPolynomial_natDegree] at hd
    rw [residualCoordinate_eq_moment, moment_derivative_mul, packetPolynomial_eval_one,
      packetPolynomial_eval_one, packetPolynomial_eval_zero, packetPolynomial_eval_zero,
      packet_orthogonal n _ (by omega), sub_zero, one_mul, ← pow_add, derivativeEntry]
    by_cases he : (n+j)%2 = 1
    · rw [(Nat.odd_iff.mpr he).neg_one_pow, if_pos ⟨hj,he⟩]
      push_cast
      ring
    · have he' : Even (n+j) := Nat.even_iff.mpr (by omega)
      simp [he'.neg_one_pow, he]
  · rw [derivativeEntry, if_neg (fun h => hj h.1), Int.cast_zero]
    by_cases hn : n = 0
    · subst n
      simp [packetPolynomial_zero]
    · apply residualCoordinate_eq_zero_of_natDegree_lt
      have hd := natDegree_derivative_lt (p := packetPolynomial n) (by simpa using hn)
      rw [packetPolynomial_natDegree] at hd
      omega

/-- The integrated Legendre bubble is differentiated by dropping its two side modes. -/
theorem packet_derivative_difference (n : ℕ) :
    (packetPolynomial (n+2)).derivative = (packetPolynomial n).derivative +
      C (2*(2*(n : ℚ)+3)) * packetPolynomial (n+1) := by
  apply residualCoordinate_ext
  intro j
  rw [map_add, ← smul_eq_C_mul, map_smul, residualCoordinate_mode,
    residualCoordinate_derivative, residualCoordinate_derivative]
  by_cases hj : j = n+1
  · subst j
    simp [derivativeEntry, show (n+2+(n+1))%2 = 1 by omega, show ¬ n+1 < n by omega]
    ring
  · have he : (j < n+2 ∧ (n+2+j)%2 = 1) ↔ (j < n ∧ (n+j)%2 = 1) := by omega
    simp [derivativeEntry, hj, he]

private def derivativeRecurrence (n : ℕ) : Prop :=
  (C 2 * X - 1) * (packetPolynomial (n+1)).derivative =
    (packetPolynomial n).derivative + C (2*((n : ℚ)+1)) * packetPolynomial (n+1)

private def packetRecurrence (n : ℕ) : Prop :=
  C ((n : ℚ)+2) * packetPolynomial (n+2) =
    C (2*(n : ℚ)+3) * ((C 2 * X - 1) * packetPolynomial (n+1)) -
      C ((n : ℚ)+1) * packetPolynomial n

private theorem recurrence_of_derivative (n : ℕ) (h : derivativeRecurrence n) : packetRecurrence n := by
  let p : ℚ[X] := C ((n : ℚ)+2) * packetPolynomial (n+2) -
    C (2*(n : ℚ)+3) * ((C 2 * X - 1) * packetPolynomial (n+1)) +
    C ((n : ℚ)+1) * packetPolynomial n
  have hd : p.derivative = 0 := by
    dsimp [p]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
      derivative_one, mul_one, sub_zero, zero_mul]
    rw [packet_derivative_difference]
    unfold derivativeRecurrence at h
    rw [h]
    simp only [map_add, map_mul, map_ofNat, map_one]
    ring
  have he : p.eval 1 = 0 := by simp [p]; ring
  have hc := eq_C_of_derivative_eq_zero hd
  have hz := congrArg (Polynomial.eval 1) hc
  rw [he, eval_C] at hz
  rw [← hz, C_0] at hc
  unfold packetRecurrence
  dsimp [p] at hc
  linear_combination hc

private theorem recurrence_pair (n : ℕ) :
    (derivativeRecurrence n ∧ packetRecurrence n) ∧
    (derivativeRecurrence (n+1) ∧ packetRecurrence (n+1)) := by
  induction n with
  | zero =>
    have h₀ : derivativeRecurrence 0 := by
      simp [derivativeRecurrence, packetPolynomial_one]
      ring
    have h₁ : derivativeRecurrence 1 := by
      have ha := packet_derivative_difference 0
      have hc := recurrence_of_derivative 0 h₀
      unfold packetRecurrence at hc
      unfold derivativeRecurrence
      simp only [packetPolynomial_zero, packetPolynomial_one, derivative_one, derivative_sub,
        derivative_C_mul, derivative_X, mul_one, sub_zero, Nat.cast_zero, zero_add, mul_zero]
        at ha hc ⊢
      norm_num [map_add, map_mul, C_ofNat] at ha hc ⊢
      linear_combination ((2 : ℚ[X]) * X - 1) * ha - 2 * hc
    exact ⟨⟨h₀, recurrence_of_derivative _ h₀⟩, h₁, recurrence_of_derivative _ h₁⟩
  | succ n ih =>
    have h₂ : derivativeRecurrence (n+2) := by
      have ha := packet_derivative_difference (n+1)
      have hb := ih.1.1
      have hc := packet_derivative_difference n
      have hd := ih.2.2
      unfold derivativeRecurrence at hb ⊢
      unfold packetRecurrence at hd
      simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul, map_ofNat, map_one]
        at ha hb hc hd ⊢
      linear_combination ((2 : ℚ[X]) * X - 1) * ha + hb - hc - 2 * hd
    exact ⟨ih.2, h₂, recurrence_of_derivative _ h₂⟩

/-- The ordinary three-term recurrence, in the packet's local coordinate. -/
theorem packetPolynomial_recurrence (n : ℕ) :
    C ((n : ℚ)+2) * packetPolynomial (n+2) =
      C (2*(n : ℚ)+3) * ((C 2 * X - 1) * packetPolynomial (n+1)) -
        C ((n : ℚ)+1) * packetPolynomial n := (recurrence_pair n).1.2

/-- The upper and lower half-polynomials in the fine cell's own coordinate. -/
def packetHalf (up : Bool) (p : ℚ[X]) : ℚ[X] :=
  p.comp (C (1/2) * X + C (if up then 1/2 else 0))

/-- Exact coefficient of a half restriction in the ordinary packet orientation. -/
def halfEntry (up : Bool) (j n : ℕ) : ℚ := residualCoordinate j (packetHalf up (packetPolynomial n))

/-- Multiplication by the shifted argument has tridiagonal coordinates. The low term
vanishes in coordinate zero. -/
theorem residualCoordinate_mul_argument (p : ℚ[X]) (j : ℕ) :
    residualCoordinate j ((C 2 * X - 1) * p) =
      (j : ℚ) / (2*(j : ℚ)-1) * residualCoordinate (j-1) p +
      ((j : ℚ)+1) / (2*(j : ℚ)+3) * residualCoordinate (j+1) p := by
  cases j with
  | zero =>
    simp only [residualCoordinate_eq_moment, Nat.cast_zero, mul_zero, zero_add, one_mul,
      packetPolynomial_zero, mul_one, packetPolynomial_one, zero_div]
    rw [mul_comm (C 2 * X - 1)]
    ring
  | succ j =>
    have hh : C (2*(j : ℚ)+3) * ((C 2 * X - 1) * packetPolynomial (j+1)) =
        C ((j : ℚ)+2) * packetPolynomial (j+2) + C ((j : ℚ)+1) * packetPolynomial j := by
      linear_combination -(packetPolynomial_recurrence j)
    have hm (c : ℚ) (q : ℚ[X]) : moment (p * (C c * q)) = c * moment (p * q) := by
      rw [← smul_eq_C_mul, mul_smul_comm, moment_smul]
    calc
      _ = moment (p * (C (2*(j : ℚ)+3) * ((C 2 * X - 1) * packetPolynomial (j+1)))) := by
        rw [hm, residualCoordinate_eq_moment]
        congr 1
        · push_cast
          ring
        · congr 1
          ring
      _ = _ := by
        rw [hh, mul_add, moment_add, hm, hm]
        simp only [residualCoordinate_eq_moment, Nat.add_sub_cancel, Nat.cast_succ]
        rw [show 2*((j:ℚ)+1)-1 = 2*(j:ℚ)+1 by ring]
        field_simp (disch := positivity)
        ring

def halfSign (up : Bool) : ℚ := if up then 1 else -1

/-- After scaling column `n` by `2^n`, the three-term transform matches the integer
recurrence for the half columns. -/
def scaledHalfEntry (up : Bool) (j n : ℕ) : ℚ := 2^n * halfEntry up j n

theorem scaledHalfEntry_zero (up : Bool) (j : ℕ) :
    scaledHalfEntry up j 0 = if j = 0 then 1 else 0 := by
  have h : packetHalf up (packetPolynomial 0) = packetPolynomial 0 := by simp [packetHalf]
  simp only [scaledHalfEntry, halfEntry, h, pow_zero, one_mul, residualCoordinate_mode]

theorem scaledHalfEntry_one (up : Bool) (j : ℕ) :
    scaledHalfEntry up j 1 = (if j = 0 then halfSign up else 0) + (if j = 1 then 1 else 0) := by
  have hh : packetHalf up (packetPolynomial 1) =
      (1/2 : ℚ) • (halfSign up • packetPolynomial 0 + packetPolynomial 1) := by
    apply Polynomial.funext
    intro x
    cases up <;> simp [packetHalf, packetPolynomial_one, halfSign] <;> ring
  simp only [scaledHalfEntry, halfEntry, hh, map_add, map_smul, residualCoordinate_mode, smul_eq_mul]
  by_cases h : j = 0 <;> simp [h]

theorem scaledHalfEntry_recurrence (up : Bool) (j n : ℕ) :
    ((n : ℚ)+2) * scaledHalfEntry up j (n+2) =
      (2*(n : ℚ)+3) * (halfSign up * scaledHalfEntry up j (n+1) +
        (j : ℚ) / (2*(j : ℚ)-1) * scaledHalfEntry up (j-1) (n+1) +
        ((j : ℚ)+1) / (2*(j : ℚ)+3) * scaledHalfEntry up (j+1) (n+1)) -
      4 * ((n : ℚ)+1) * scaledHalfEntry up j n := by
  have h := congrArg (packetHalf up) (packetPolynomial_recurrence n)
  simp only [packetHalf, mul_comp, sub_comp, C_comp, X_comp, one_comp] at h
  have harg : C 2 * (C (1/2) * X + C (if up then 1/2 else 0)) - 1 =
      (1/2 : ℚ) • (C (halfSign up) + (C 2 * X - 1)) := by
    apply Polynomial.funext
    intro x
    cases up <;> simp [halfSign] <;> ring
  rw [harg] at h
  change C ((n : ℚ)+2) * packetHalf up (packetPolynomial (n+2)) =
    C (2*(n : ℚ)+3) * ((1/2 : ℚ) • (C (halfSign up) + (C 2 * X - 1)) *
      packetHalf up (packetPolynomial (n+1))) - C ((n : ℚ)+1) * packetHalf up (packetPolynomial n)
    at h
  have hs : ((n : ℚ)+2) • packetHalf up (packetPolynomial (n+2)) =
      (2*(n : ℚ)+3) • ((1/2 : ℚ) • (halfSign up • packetHalf up (packetPolynomial (n+1)) +
        (C 2 * X - 1) * packetHalf up (packetPolynomial (n+1)))) -
        ((n : ℚ)+1) • packetHalf up (packetPolynomial n) := by
    simp only [smul_eq_C_mul] at h ⊢
    linear_combination h
  have hh := congrArg (residualCoordinate j) hs
  simp only [map_smul, map_sub, map_add, residualCoordinate_mul_argument, smul_eq_mul] at hh
  simp only [scaledHalfEntry, halfEntry, pow_add]
  linear_combination (2^n * 4) * hh

/-- A radix larger than all coefficient differences separates signed integer polynomials. -/
theorem integer_polynomial_eq_of_radix {p q : ℤ[X]} {B : ℤ} (hB : 0 < B)
    (hcoeff : ∀ i, |p.coeff i - q.coeff i| < B) (hEval : p.eval B = q.eval B) : p = q := by
  have hz (f : ℤ[X]) (ha : ∀ i, |f.coeff i| < B) (hf : f.eval B = 0) : f = 0 := by
    generalize he : f.natDegree = d
    induction d using Nat.strong_induction_on generalizing f with
    | h d ih =>
      have hpart := congrArg (Polynomial.eval B) (X_mul_divX_add f)
      simp only [eval_add, eval_mul, eval_X, eval_C, hf] at hpart
      have hdiv : B ∣ f.coeff 0 := ⟨-f.divX.eval B, by linear_combination hpart⟩
      have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by
        have hc := ha 0
        rw [Int.abs_eq_natAbs, ← Int.natAbs_of_nonneg hB.le] at hc
        exact_mod_cast hc)
      have hr : f.divX.eval B = 0 := by
        rw [h0, add_zero] at hpart
        exact (mul_eq_zero.mp hpart).resolve_left hB.ne'
      by_cases hd : d = 0
      · have hc := eq_C_of_natDegree_eq_zero (he.trans hd)
        simpa [h0] using hc
      · have hlt : f.divX.natDegree < d := by
          rw [natDegree_divX_eq_natDegree_tsub_one, he]
          omega
        have hx := ih f.divX.natDegree hlt f.divX (fun i => by simpa using ha (i+1)) hr rfl
        simpa [hx, h0] using (X_mul_divX_add f).symm
  apply sub_eq_zero.mp
  exact hz (p - q) (fun i => by simpa using hcoeff i) (by simp [hEval])

/-- A finite ordinary Legendre expansion, with inclusive degree cap p. -/
def packetCombination (p : ℕ) (a : ℕ → ℚ) : ℚ[X] :=
  ∑ i ∈ range (p+1), a i • packetPolynomial i

/-- Work in the reflected variable for the upper half. Both half restrictions then
dilate the monomial coordinate by 1/2. -/
def halfOriented (up : Bool) (a : ℕ → ℤ) (i : ℕ) : ℤ :=
  if up then a i else (-1)^i * a i

private def intMode (half : Bool) (p n : ℕ) : ℤ[X] :=
  ∑ j ∈ range (n+1), C ((shiftedLegendre n).coeff j * 2^(if half then p-j else 0)) * X^j

private theorem intMode_coeff (half : Bool) (p n j : ℕ) :
    (intMode half p n).coeff j = (shiftedLegendre n).coeff j * 2^(if half then p-j else 0) := by
  simp only [intMode, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hj : j < n+1
  · simp [hj]
  · have hn : n < j := by omega
    simp [hj, coeff_shiftedLegendre, Nat.choose_eq_zero_of_lt hn]

private theorem intMode_coeff_abs (half : Bool) (p n j : ℕ) (hn : n ≤ p) :
    |(intMode half p n).coeff j| ≤ (2 : ℤ)^(3*p + if half then p else 0) := by
  rw [intMode_coeff, coeff_shiftedLegendre]
  by_cases hj : j ≤ n
  · have h₁ : (n.choose j : ℤ) ≤ (2:ℤ)^n := by exact_mod_cast Nat.choose_le_two_pow n j
    have h₂ : ((n+j).choose n : ℤ) ≤ (2:ℤ)^(n+j) := by
      exact_mod_cast Nat.choose_le_two_pow (n+j) n
    have h₃ : (2:ℤ)^(if half then p-j else 0) ≤ 2^(if half then p else 0) :=
      pow_le_pow_right₀ (by norm_num) (by cases half <;> simp)
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Int.abs_natCast]
    have hw : |(2:ℤ)| = 2 := by norm_num
    rw [hw]
    calc
      _ ≤ ((2:ℤ)^n * (2:ℤ)^(n+j)) * (2:ℤ)^(if half then p else 0) := by gcongr
      _ ≤ _ := by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]

private theorem legendre_eval_sum (n : ℕ) (x : ℚ) :
    (legendre n).eval x = ∑ j ∈ range (n+1), (((shiftedLegendre n).coeff j : ℤ) : ℚ) * x^j := by
  conv_lhs => rw [legendre, eval_map, shiftedLegendre]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, Int.coe_castRingHom,
    coeff_shiftedLegendre]

private theorem intMode_eval (half : Bool) (p n : ℕ) (hn : n ≤ p) (x : ℚ) :
    ((intMode half p n).map (Int.castRingHom ℚ)).eval x =
      (if half then (2:ℚ)^p else 1) * (legendre n).eval (if half then x/2 else x) := by
  rw [legendre_eval_sum, mul_sum, eval_map]
  simp only [intMode, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, Int.coe_castRingHom,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  apply sum_congr rfl
  intro j hj
  cases half
  · simp
  · simp only [if_true, div_pow]
    have h : ((2:ℚ) ^ p) = 2 ^ (p-j) * 2 ^ j := by
      rw [← pow_add, Nat.sub_add_cancel (by simp at hj; omega)]
    rw [h]
    field_simp

private def intTrace (half up : Bool) (p : ℕ) (a : ℕ → ℤ) : ℤ[X] :=
  ∑ n ∈ range (p+1), C (halfOriented up a n) * intMode half p n

private theorem intTrace_eval (half up : Bool) (p : ℕ) (a : ℕ → ℤ) (x : ℚ) :
    ((intTrace half up p a).map (Int.castRingHom ℚ)).eval x =
      (if half then (2:ℚ)^p else 1) *
        ∑ n ∈ range (p+1), (halfOriented up a n : ℚ) * (legendre n).eval (if half then x/2 else x) := by
  simp only [intTrace, Polynomial.map_sum, eval_finsetSum, Polynomial.map_mul,
    map_C, eval_mul, eval_C, Int.coe_castRingHom, mul_sum]
  exact sum_congr rfl fun n hn => by
    rw [intMode_eval half p n (by simp at hn; omega)]
    ring

private theorem intTrace_coeff_abs (half up : Bool) (p : ℕ) (a : ℕ → ℤ) {A : ℤ}
    (ha : ∀ i < p+1, |a i| ≤ A) (j : ℕ) :
    |(intTrace half up p a).coeff j| ≤ ((p : ℤ)+1) * (A * 2^(3*p + if half then p else 0)) := by
  have habs (i : ℕ) : |halfOriented up a i| = |a i| := by
    cases up <;> simp [halfOriented, abs_mul]
  simp only [intTrace, finsetSum_coeff, coeff_C_mul]
  calc
    _ ≤ ∑ n ∈ range (p+1), |halfOriented up a n * (intMode half p n).coeff j| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _n ∈ range (p+1), A * 2^(3*p + if half then p else 0) := by
      apply sum_le_sum
      intro n hn
      rw [abs_mul, habs]
      have hi := Finset.mem_range.mp hn
      exact mul_le_mul (ha n hi) (intMode_coeff_abs half p n j (by omega)) (abs_nonneg _)
        ((abs_nonneg _).trans (ha n hi))
    _ = _ := by simp [Nat.cast_add]

private theorem packet_eval_reflect (n : ℕ) (x : ℚ) :
    (packetPolynomial n).eval (1-x) = (legendre n).eval x := by
  have h := shiftedLegendre_eval_symm n (1-x)
  have hh (x : ℚ) : aeval x (shiftedLegendre n) = (legendre n).eval x := by
    rw [aeval_def, legendre, eval_map]
    rfl
  rw [hh,hh,sub_sub_cancel] at h
  rw [packetPolynomial, eval_smul, h, smul_eq_mul, ← mul_assoc, ← mul_pow]
  norm_num

private theorem oriented_eval (up : Bool) (a : ℕ → ℤ) (n : ℕ) (x : ℚ) :
    (halfOriented up a n : ℚ) * (legendre n).eval x =
      (a n : ℚ) * (packetPolynomial n).eval (if up then 1-x else x) := by
  cases up
  · simp [halfOriented, packetPolynomial]
    ring
  · simp [halfOriented, packet_eval_reflect]

private theorem trace_compare_of_intTrace_eq (up : Bool) (p : ℕ) (a h : ℕ → ℤ)
    (he : intTrace true up p a = intTrace false up p h) :
    packetHalf up (packetCombination p fun i => (a i : ℚ)) =
      ((2:ℚ)^p)⁻¹ • packetCombination p (fun i => (h i : ℚ)) := by
  apply Polynomial.funext
  intro t
  have ha (x : ℚ) := congrArg (fun q : ℤ[X] => (q.map (Int.castRingHom ℚ)).eval x) he
  simp only [intTrace_eval, oriented_eval] at ha
  simp only [packetHalf, eval_comp, eval_add, eval_mul, eval_C, eval_X, packetCombination,
    eval_finsetSum, eval_smul, smul_eq_mul]
  cases up
  · specialize ha t
    simp at ha ⊢
    rw [show (2 : ℚ)⁻¹ * t = t/2 by ring]
    rw [← ha, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  · specialize ha (1-t)
    simp at ha ⊢
    rw [show (2 : ℚ)⁻¹ * t + 2⁻¹ = 1-((1-t)/2) by ring]
    rw [← ha, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private theorem packetHalf_of_radix (up : Bool) (p : ℕ) (a h : ℕ → ℤ) (A H B : ℤ)
    (ha : ∀ i < p+1, |a i| ≤ A) (hh : ∀ i < p+1, |h i| ≤ H) (hB : 0 < B)
    (hsafe : ((p:ℤ)+1) * (A * 2^(4*p) + H * 2^(3*p)) < B)
    (heval : (intTrace true up p a).eval B = (intTrace false up p h).eval B) :
    packetHalf up (packetCombination p (fun i => (a i : ℚ))) =
      ((2:ℚ)^p)⁻¹ • packetCombination p (fun i => (h i : ℚ)) := by
  apply trace_compare_of_intTrace_eq
  apply integer_polynomial_eq_of_radix hB _ heval
  intro i
  have hA := intTrace_coeff_abs true up p a ha i
  have hH := intTrace_coeff_abs false up p h hh i
  simp only [if_true, Bool.false_eq_true, if_false, add_zero] at hA hH
  rw [show 3*p+p = 4*p by omega] at hA
  apply lt_of_le_of_lt (abs_sub _ _)
  rw [mul_add] at hsafe
  exact (add_le_add hA hH).trans_lt hsafe


private def radixMode (e n : ℕ) : ℚ := (legendre n).eval ((2:ℚ)^e/2)

private theorem radixMode_zero (e : ℕ) : radixMode e 0 = 1 := by
  have h := packet_eval_reflect 0 ((2:ℚ)^e/2)
  simpa [radixMode] using h.symm

private theorem radixMode_one (e : ℕ) : radixMode e 1 = 1-(2:ℚ)^e := by
  have h := packet_eval_reflect 1 ((2:ℚ)^e/2)
  unfold radixMode
  rw [← h, packetPolynomial_one]
  simp
  ring

private theorem radixMode_recurrence (e n : ℕ) :
    ((n : ℚ)+2) * radixMode e (n+2) =
      (2*(n : ℚ)+3) * (1-(2:ℚ)^e) * radixMode e (n+1) - ((n : ℚ)+1)*radixMode e n := by
  let x : ℚ := 1-(2:ℚ)^e/2
  have h := congrArg (Polynomial.eval x) (packetPolynomial_recurrence n)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one] at h
  have hx : 2*x-1 = 1-(2:ℚ)^e := by dsimp [x]; ring
  rw [hx] at h
  simpa only [x, packet_eval_reflect, radixMode, mul_assoc] using h

private theorem radixMode_integer (e n : ℕ) :
    ∃ u : ℤ, (u : ℚ) = (2:ℚ)^n * radixMode e n := by
  refine ⟨(intMode true n n).eval ((2:ℤ)^e), ?_⟩
  have h := intMode_eval true n n le_rfl (((2:ℤ)^e : ℤ) : ℚ)
  change ((intMode true n n).map (Int.castRingHom ℚ)).eval
    (Int.castRingHom ℚ ((2:ℤ)^e)) = _ at h
  rw [eval_map_apply] at h
  simpa [radixMode] using h

end

private def radixStep (e n : ℕ) (prev cur : ℤ) : ℤ :=
  (2*(2*(n:ℤ)+1)*(cur-(cur <<< e)) - 4*(n:ℤ)*prev) / ((n:ℤ)+1)

private structure RadixState where
  previous : ℤ
  current : ℤ
  value : ℤ

/-- Shifted Legendre recurrence at one integer radix, with the unused powers of 2
kept as bit shifts. -/
private def radixLoop (a : ℕ → ℤ) (e p : ℕ) : ℕ → RadixState :=
  Nat.rec ⟨0, 1, a 0 <<< p⟩ fun n state =>
    let cur := radixStep e n state.previous state.current
    ⟨state.current, cur, state.value + ((a (n+1) * cur) <<< (p-(n+1)))⟩

/-- Evaluate a degree p expansion at the Legendre argument 1−2^e, scaled by 2^p. -/
def halfRadixEval (p e : ℕ) (a : ℕ → ℤ) : ℤ := (radixLoop a e p p).value

/-- At radix 2^e the fine expansion gets Legendre argument 1−2^(e+1).
The output mantissas are stored over the extra denominator 2^p. -/
def halfRadixCheck (up : Bool) (p e : ℕ) (a h : ℕ → ℤ) : Prop :=
  (halfRadixEval p e (halfOriented up a) <<< p) = halfRadixEval p (e+1) (halfOriented up h)

instance (up : Bool) (p e : ℕ) (a h : ℕ → ℤ) : Decidable (halfRadixCheck up p e a h) := by
  unfold halfRadixCheck
  infer_instance

private theorem radixStep_correct (e n : ℕ) (prev cur : ℤ)
    (hp : (prev : ℚ) = if n = 0 then 0 else (2:ℚ)^(n-1)*radixMode e (n-1))
    (hc : (cur : ℚ) = (2:ℚ)^n*radixMode e n) :
    (radixStep e n prev cur : ℚ) = (2:ℚ)^(n+1) * radixMode e (n+1) := by
  obtain ⟨v, hv⟩ := radixMode_integer e (n+1)
  have h : 2*(2*(n:ℤ)+1)*(cur-(cur <<< e)) - 4*(n:ℤ)*prev = ((n:ℤ)+1)*v := by
    apply (Int.cast_injective (α := ℚ))
    rw [Int.shiftLeft_eq]
    push_cast
    rw [hc,hp,hv]
    cases n with
    | zero =>
      simp [radixMode_zero, radixMode_one]
    | succ n =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.cast_succ, pow_succ]
      linear_combination -(4 * (2:ℚ)^n) * radixMode_recurrence e n
  unfold radixStep
  rw [h, Int.mul_ediv_cancel_left v (by positivity : (n:ℤ)+1 ≠ 0)]
  exact hv

private theorem radixLoop_correct (a : ℕ → ℤ) (e p n : ℕ) (hn : n ≤ p) :
    ((radixLoop a e p n).previous : ℚ) =
        (if n = 0 then 0 else (2:ℚ)^(n-1)*radixMode e (n-1)) ∧
    ((radixLoop a e p n).current : ℚ) = (2:ℚ)^n*radixMode e n ∧
    ((radixLoop a e p n).value : ℚ) =
        (2:ℚ)^p * ∑ j ∈ range (n+1), (a j : ℚ) * radixMode e j := by
  induction n with
  | zero =>
    simp [radixLoop, radixMode_zero, Int.shiftLeft_eq]
    ring
  | succ n ih =>
    obtain ⟨hp,hc,hv⟩ := ih (by omega)
    have hs := radixStep_correct e n _ _ hp hc
    have hstep : radixLoop a e p (n+1) =
        (let state := radixLoop a e p n
         let cur := radixStep e n state.previous state.current
         ⟨state.current, cur, state.value + ((a (n+1) * cur) <<< (p-(n+1)))⟩) := rfl
    rw [hstep]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    refine ⟨hc,hs,?_⟩
    rw [Int.cast_add, Int.shiftLeft_eq, Int.cast_mul, Int.cast_mul, hs, hv, sum_range_succ (n := n+1), mul_add]
    push_cast
    have he : (2:ℚ)^(n+1)*2^(p-(n+1)) = 2^p := by
      rw [← pow_add, Nat.add_sub_of_le hn]
    rw [← he]
    ring

theorem halfRadixEval_eq (p e : ℕ) (a : ℕ → ℤ) :
    (halfRadixEval p e a : ℚ) =
      (2:ℚ)^p * ∑ j ∈ range (p+1), (a j : ℚ) * (legendre j).eval ((2:ℚ)^e/2) :=
  (radixLoop_correct a e p p le_rfl).2.2

/-- Kernel-checkable arithmetic and a mantissa bound yield the exact homogeneous
Legendre half trace, with every mode retained. -/
theorem packetHalf_of_radix_check (up : Bool) (p e : ℕ) (a h : ℕ → ℤ) (A H : ℤ)
    (ha : ∀ i < p+1, |a i| ≤ A) (hh : ∀ i < p+1, |h i| ≤ H)
    (hsafe : ((p:ℤ)+1) * (A * 2^(4*p) + H * 2^(3*p)) < 2^e)
    (hcheck : halfRadixCheck up p e a h) :
    packetHalf up (packetCombination p (fun i => (a i : ℚ))) =
      ((2:ℚ)^p)⁻¹ • packetCombination p (fun i => (h i : ℚ)) := by
  apply packetHalf_of_radix up p a h A H (2^e) ha hh (by positivity) hsafe
  apply (Int.cast_injective (α := ℚ))
  have cast_eval (half : Bool) (v : ℕ → ℤ) :
      (((intTrace half up p v).eval ((2:ℤ)^e) : ℤ) : ℚ) =
        (if half then (2:ℚ)^p else 1) * ∑ j ∈ range (p+1), (halfOriented up v j : ℚ) *
          (legendre j).eval (if half then ((2:ℚ)^e)/2 else (2:ℚ)^e) := by
    have h' := intTrace_eval half up p v (((2:ℤ)^e : ℤ) : ℚ)
    change ((intTrace half up p v).map (Int.castRingHom ℚ)).eval
      (Int.castRingHom ℚ ((2:ℤ)^e)) = _ at h'
    rw [eval_map_apply] at h'
    simpa using h'
  rw [cast_eval,cast_eval]
  simp only [if_true, Bool.false_eq_true, if_false, one_mul]
  have hc := congrArg (fun z : ℤ => (z : ℚ)) hcheck
  change ((halfRadixEval p e (halfOriented up a) <<< p : ℤ) : ℚ) =
    (halfRadixEval p (e+1) (halfOriented up h) : ℚ) at hc
  rw [Int.shiftLeft_eq, Int.cast_mul, halfRadixEval_eq, halfRadixEval_eq, pow_succ] at hc
  have he : (2:ℚ)^e*2/2 = (2:ℚ)^e := by ring
  rw [he] at hc
  push_cast at hc
  exact mul_left_cancel₀ (by positivity : (2:ℚ)^p ≠ 0) (by linear_combination hc)


private def halfDenominator (n j : ℕ) : ℤ :=
  ((n:ℤ)+2) * (2*(j:ℤ)-1) * (2*(j:ℤ)+3)

private def halfNumerator (up : Bool) (n j : ℕ) (prev cur : ℕ → ℤ) : ℤ :=
  let a := 2*(j:ℤ)-1
  let b := 2*(j:ℤ)+3
  let sign : ℤ := if up then 1 else -1
  (2*(n:ℤ)+3) * (a*b*sign*cur j + (j:ℤ)*b*cur (j-1) + ((j:ℤ)+1)*a*cur (j+1)) -
    4*((n:ℤ)+1)*a*b*prev j

private theorem halfEntry_outside (up : Bool) {n j : ℕ} (hj : n < j) :
    scaledHalfEntry up j n = 0 := by
  unfold scaledHalfEntry halfEntry
  apply mul_eq_zero_of_right
  apply residualCoordinate_eq_zero_of_natDegree_lt
  unfold packetHalf
  have hlin : (C (1/2 : ℚ) * X + C (if up then 1/2 else 0)).natDegree ≤ 1 := by
    apply (natDegree_add_le ..).trans
    simp
  exact (natDegree_comp_le.trans (by
    rw [packetPolynomial_natDegree]
    exact (Nat.mul_le_mul_left n hlin).trans (by simp))).trans_lt hj

private theorem halfNumerator_denotation (up : Bool) (n j : ℕ) (prev cur : ℕ → ℤ)
    (hprev : ∀ i, (prev i : ℚ) = scaledHalfEntry up i n)
    (hcur : ∀ i, (cur i : ℚ) = scaledHalfEntry up i (n+1)) :
    (halfDenominator n j : ℚ) * scaledHalfEntry up j (n+2) =
      (halfNumerator up n j prev cur : ℚ) := by
  have a : (2*(j:ℚ)-1) ≠ 0 := by
    cases j with
    | zero => norm_num
    | succ j =>
      push_cast
      rw [show 2*((j:ℚ)+1)-1 = 2*(j:ℚ)+1 by ring]
      positivity
  have b : (2*(j:ℚ)+3) ≠ 0 := by positivity
  have hrec := scaledHalfEntry_recurrence up j n
  unfold halfDenominator halfNumerator
  dsimp
  push_cast
  simp only [hprev, hcur]
  unfold halfSign at hrec
  field_simp [a,b] at hrec
  linear_combination hrec

private theorem halfDenominator_ne_zero (n j : ℕ) : (halfDenominator n j : ℚ) ≠ 0 := by
  have a : (2*(j:ℚ)-1) ≠ 0 := by
    cases j with
    | zero => norm_num
    | succ j =>
      push_cast
      rw [show 2*((j:ℚ)+1)-1 = 2*(j:ℚ)+1 by ring]
      positivity
  unfold halfDenominator
  push_cast
  exact mul_ne_zero (mul_ne_zero (by positivity) a) (by positivity)

/-- Check a supplied packed column by an integer identity in every possible mode.
This avoids reducing the entire recursively generated array inside the kernel. -/
def scaledHalfColumnCheck (up : Bool) (n : ℕ) (prev cur next : ℕ → ℤ) : Prop :=
  ∀ j : Fin (n+3), halfDenominator n j * next j = halfNumerator up n j prev cur

instance (up : Bool) (n : ℕ) (prev cur next : ℕ → ℤ) :
    Decidable (scaledHalfColumnCheck up n prev cur next) := by
  unfold scaledHalfColumnCheck
  infer_instance

theorem scaledHalfColumnCheck_sound (up : Bool) (n : ℕ) (prev cur next : ℕ → ℤ)
    (hprev : ∀ j, (prev j : ℚ) = scaledHalfEntry up j n)
    (hcur : ∀ j, (cur j : ℚ) = scaledHalfEntry up j (n+1))
    (hpad : ∀ j, n+2 < j → next j = 0)
    (hcheck : scaledHalfColumnCheck up n prev cur next) (j : ℕ) :
    (next j : ℚ) = scaledHalfEntry up j (n+2) := by
  by_cases hj : j < n+3
  · apply mul_left_cancel₀ (halfDenominator_ne_zero n j)
    have h := congrArg (fun a : ℤ => (a : ℚ)) (hcheck ⟨j,hj⟩)
    push_cast at h
    exact h.trans (halfNumerator_denotation up n j prev cur hprev hcur).symm
  · rw [hpad j (by omega), Int.cast_zero, halfEntry_outside up (show n+2 < j by omega)]

open Navier.Semantics.FreeSurfacePolynomial (moment)

theorem packetHalf_false (p : ℚ[X]) : packetHalf false p = lowerHalf p := by
  simp [packetHalf, lowerHalf]

theorem packetHalf_true (p : ℚ[X]) : packetHalf true p = upperHalf p := by
  unfold packetHalf upperHalf
  rw [mul_add, mul_one]
  rfl

/-- Both halves share a single integer table. The lower half changes the sign
precisely on entries with opposite row and column parity. -/
theorem halfEntry_false_eq_sign_true (j n : ℕ) :
    halfEntry false j n = (-1:ℚ)^(j+n) * halfEntry true j n := by
  have hu : halfEntry true j n = (-1:ℚ)^(j+n) * halfEntry false j n := by
    simp only [halfEntry, packetHalf_true, packetHalf_false, packetPolynomial, upperHalf, lowerHalf,
      smul_comp, map_smul, smul_eq_mul]
    change (-1:ℚ)^n * (((2*(j:ℚ)+1)*(-1)^j) *
      moment (upperHalf (legendre n) * legendre j)) =
      (-1:ℚ)^(j+n) * ((-1:ℚ)^n * (((2*(j:ℚ)+1)*(-1)^j) *
        moment (lowerHalf (legendre n) * legendre j)))
    rw [legendre_half_sign]
    ring
  rw [hu, ← mul_assoc, ← mul_pow]
  norm_num

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessFields
