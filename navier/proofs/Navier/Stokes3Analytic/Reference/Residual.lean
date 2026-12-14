import Navier.Stokes3Analytic.Reference.Hermite
import Navier.Stokes3Analytic.Dissipation

/-! Actual finite-reference residuals and finite computed norm majorants.

Every signed convolution pair is retained. Finite support is a property of
the reference and its residual, never an assertion about a nonlinear solution.
-/

namespace Navier.Stokes3Analytic.Reference.Residual

open Set MeasureTheory Bilinear Mild Local Dissipation FinitePath
open scoped ENNReal

/-- Original lattice-index phases, before the integer frequency map is applied. -/
noncomputable def phaseAngle (phi : Fin 3 → ℝ) (m : Mode) : ℝ :=
  2 * Real.pi * ∑ i, (m i : ℝ) * phi i

noncomputable def phase (phi : Fin 3 → ℝ) (m : Mode) : ℂ :=
  Complex.exp ((phaseAngle phi m : ℂ) * Complex.I)

theorem phaseAngle_add (phi : Fin 3 → ℝ) (m n : Mode) :
    phaseAngle phi (m + n) = phaseAngle phi m + phaseAngle phi n := by
  simp only [phaseAngle, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem phaseAngle_neg (phi : Fin 3 → ℝ) (m : Mode) :
    phaseAngle phi (-m) = -phaseAngle phi m := by
  simp [phaseAngle, Finset.sum_neg_distrib]

theorem phase_add (phi : Fin 3 → ℝ) (m n : Mode) :
    phase phi (m + n) = phase phi m * phase phi n := by
  simp only [phase, phaseAngle_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_neg (phi : Fin 3 → ℝ) (m : Mode) :
    phase phi (-m) = starRingEnd ℂ (phase phi m) := by
  rw [phase, phase, phaseAngle_neg, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

theorem phase_zero (phi : Fin 3 → ℝ) : phase phi 0 = 1 := by
  simp [phase, phaseAngle]

theorem norm_phase (phi : Fin 3 → ℝ) (m : Mode) : ‖phase phi m‖ = 1 := by
  have product : phase phi m * starRingEnd ℂ (phase phi m) = 1 := by
    rw [← phase_neg, ← phase_add, add_neg_cancel, phase_zero]
  have squared := congrArg norm product
  simp only [norm_mul, Complex.norm_conj, norm_one] at squared
  nlinarith [norm_nonneg (phase phi m)]

/-- The complete output carrier of a finite bilinear convolution. -/
def sumCarrier (S R : Finset Mode) : Finset Mode :=
  (S ×ˢ R).image fun pair => pair.1 + pair.2

theorem convolve_eq_sum {R : Finset Mode} {b : Coeff} (finite : OnCarrier R b)
    (L : Lengths) (a : Coeff) (l : Mode) :
    convolve L a b l = ∑ m ∈ R, term L a b l m := by
  classical
  unfold convolve
  exact tsum_eq_sum fun m hm => by simp [term, finite m hm]

theorem term_norm_summable {R : Finset Mode} {b : Coeff} (finite : OnCarrier R b)
    (L : Lengths) (a : Coeff) (l : Mode) : Summable fun m => ‖term L a b l m‖ := by
  exact (hasSum_sum_of_ne_finset_zero (s := R) fun m hm => by
    simp [term, finite m hm]).summable

theorem B_onCarrier {S R : Finset Mode} {a b : Coeff}
    (left : OnCarrier S a) (right : OnCarrier R b) (L : Lengths) :
    OnCarrier (sumCarrier S R) (B L a b) := by
  classical
  intro l outside
  have off : ∀ m ∈ R, l - m ∉ S := by
    intro m hm inside
    apply outside
    exact Finset.mem_image.mpr ⟨(l - m, m), Finset.mem_product.mpr ⟨inside, hm⟩,
      by simp⟩
  unfold B
  rw [convolve_eq_sum right]
  have zero : (∑ m ∈ R, term L a b l m) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    simp [term, left (l - m) (off m hm), dot]
  rw [zero]
  simp [leray]

theorem B_real {R : Finset Mode} {a b : Coeff} (finite : OnCarrier R b)
    {L : Lengths} (left : IsReal a) (right : IsReal b) : IsReal (B L a b) :=
  Bilinear.B_isReal left right (term_norm_summable finite L a)

/-- The physical viscous diagonal, without a discretized wavenumber. -/
noncomputable def diagonal (nu : ℝ) (L : Lengths) (z : Coeff) : Coeff :=
  fun l => ((nu * ‖kappa L l‖ ^ 2 : ℝ) : ℂ) • z l

theorem diagonal_onCarrier {S : Finset Mode} {z : Coeff} (finite : OnCarrier S z)
    (nu : ℝ) (L : Lengths) : OnCarrier S (diagonal nu L z) := by
  intro l hl
  simp [diagonal, finite l hl]

theorem diagonal_real {z : Coeff} (real : IsReal z) (nu : ℝ) (L : Lengths) :
    IsReal (diagonal nu L z) := by
  intro l i
  simp [diagonal, kappa_neg, real l i, map_mul]

/-- Constant forcing from the same original initial field: `g=-nu*Delta U`. -/
noncomputable def forcing (nu : ℝ) (L : Lengths) (U : Coeff) : ℝ → Coeff :=
  fun _ => diagonal nu L U

/-- The defined momentum residual of the actual reference and actual derivative. -/
noncomputable def actual (nu : ℝ) (L : Lengths) (U : Coeff)
    (v vt : ℝ → Coeff) (t : ℝ) : Coeff :=
  vt t + diagonal nu L (v t - U) + B L (v t) (v t)

theorem actual_onCarrier {S : Finset Mode} {U : Coeff} {v vt : ℝ → Coeff} {t : ℝ}
    (initial : OnCarrier S U) (value : OnCarrier S (v t)) (rate : OnCarrier S (vt t))
    (nu : ℝ) (L : Lengths) :
    OnCarrier (S ∪ sumCarrier S S) (actual nu L U v vt t) := by
  exact ((rate.mono Finset.subset_union_left).add
    ((diagonal_onCarrier (value.sub initial) nu L).mono Finset.subset_union_left)).add
      ((B_onCarrier value value L).mono Finset.subset_union_right)

/-- The source of the linear coefficient ODE is derived from the defined residual. -/
theorem actual_source (nu : ℝ) (L : Lengths) (U : Coeff) (v vt : ℝ → Coeff)
    (t : ℝ) (l : Mode) :
    forcing nu L U t l - B L (v t) (v t) l + actual nu L U v vt t l =
      vt t l + ((nu * ‖kappa L l‖ ^ 2 : ℝ) : ℂ) • v t l := by
  simp only [forcing, actual, diagonal, Pi.add_apply, Pi.sub_apply, smul_sub]
  abel

theorem ofReal_smul (a : ℝ) (z : Vector) : (a : ℂ) • z = a • z :=
  IsScalarTower.algebraMap_smul ℂ a z

/-- The integrating factor is differentiated in the original physical time. -/
theorem hasDerivAt_backward_heat (nu T : ℝ) (L : Lengths) (l : Mode) (r : ℝ) :
    HasDerivAt (fun x => heat nu (T - x) L l)
      ((nu * ‖kappa L l‖ ^ 2) * heat nu (T - r) L l) r := by
  have line : HasDerivAt (fun x => -(nu * ‖kappa L l‖ ^ 2 * (T - x)))
      (nu * ‖kappa L l‖ ^ 2) r := by
    exact (((hasDerivAt_const r T).fun_sub (hasDerivAt_id' r)).const_mul
      (nu * ‖kappa L l‖ ^ 2)).neg.congr_deriv (by ring)
  simpa only [heat, mul_comm] using line.exp

/-- The heat identity follows from the actual physical derivative and the
defined residual. It is valid across every C1 join; no residual identity is
accepted as a premise. The concrete Hermite supplier supplies both premises. -/
theorem duhamel_of_derivative (nu : ℝ) (L : Lengths) (U : Coeff)
    (v vt : ℝ → Coeff)
    (derivative : ∀ r l, HasDerivAt (fun x => v x l) (vt r l) r)
    (continuous_rate : ∀ l, Continuous (fun r => vt r l)) (s t : ℝ) (l : Mode) :
    v t l = (heat nu (t - s) L l : ℂ) • v s l +
      ∫ r in s..t, (heat nu (t - r) L l : ℂ) •
        (forcing nu L U r l - B L (v r) (v r) l + actual nu L U v vt r l) := by
  have continuous_value : Continuous (fun r => v r l) :=
    continuous_iff_continuousAt.mpr fun r => (derivative r l).continuousAt
  have weighted : ∀ r, HasDerivAt (fun x => heat nu (t - x) L l • v x l)
      (heat nu (t - r) L l •
        (vt r l + (nu * ‖kappa L l‖ ^ 2) • v r l)) r := by
    intro r
    simpa only [smul_add, smul_smul, mul_comm] using
      (hasDerivAt_backward_heat nu t L l r).fun_smul (derivative r l)
  have continuous_integrand : Continuous fun r => heat nu (t - r) L l •
      (vt r l + (nu * ‖kappa L l‖ ^ 2) • v r l) :=
    (continuous_heat nu L l t).smul
      ((continuous_rate l).add (continuous_const.smul continuous_value))
  have fundamental := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => weighted r) (continuous_integrand.intervalIntegrable (a := s) (b := t))
  have identity : (∫ r in s..t, (heat nu (t - r) L l : ℂ) •
      (forcing nu L U r l - B L (v r) (v r) l + actual nu L U v vt r l)) =
        v t l - (heat nu (t - s) L l : ℂ) • v s l := by
    simpa only [actual_source, ofReal_smul, sub_self, heat, mul_zero, neg_zero,
      Real.exp_zero, one_smul] using fundamental
  exact (eq_sub_iff_add_eq.mp identity).symm.trans (add_comm _ _)

/-- A polynomial coefficient field, evaluated before taking any norms. -/
noncomputable def polynomial {d : ℕ} (coeff : Fin d → Coeff) (s : ℝ) : Coeff :=
  ∑ j : Fin d, (s ^ (j : ℕ)) • coeff j

theorem polynomial_onCarrier {S : Finset Mode} {d : ℕ} {coeff : Fin d → Coeff}
    (finite : ∀ j, OnCarrier S (coeff j)) (s : ℝ) : OnCarrier S (polynomial coeff s) := by
  intro l hl
  simp [polynomial, fun j => finite j l hl]

theorem real_smul_onCarrier {S : Finset Mode} {z : Coeff} (finite : OnCarrier S z)
    (r : ℝ) : OnCarrier S (r • z) := by
  intro l hl
  simp [finite l hl]

theorem polynomial_add {d : ℕ} (a b : Fin d → Coeff) (s : ℝ) :
    polynomial (fun j => a j + b j) s = polynomial a s + polynomial b s := by
  simp only [polynomial, smul_add, Finset.sum_add_distrib]

theorem polynomial_four (c : Fin 4 → Coeff) (s : ℝ) :
    polynomial c s = c 0 + s • c 1 + s ^ 2 • c 2 + s ^ 3 • c 3 := by
  simp [polynomial, Fin.sum_univ_succ, add_assoc]

theorem polynomial_seven (c : Fin 7 → Coeff) (s : ℝ) :
    polynomial c s = c 0 + s • c 1 + s ^ 2 • c 2 + s ^ 3 • c 3 +
      s ^ 4 • c 4 + s ^ 5 • c 5 + s ^ 6 • c 6 := by
  simp [polynomial, Fin.sum_univ_succ, add_assoc]

theorem leray_add (L : Lengths) (l : Mode) (a b : Vector) :
    leray L l (a + b) = leray L l a + leray L l b := by
  by_cases zero : l = 0
  · simp [leray, zero]
  · simp only [leray_eq_starProjection L zero, map_add]

theorem leray_real_smul (L : Lengths) (l : Mode) (r : ℝ) (a : Vector) :
    leray L l (r • a) = r • leray L l a := by
  by_cases zero : l = 0
  · simp [leray, zero]
  · simpa only [ofReal_smul, leray_eq_starProjection L zero] using
      map_smul (ℂ ∙ kappaC L l)ᗮ.starProjection (r : ℂ) a

theorem dot_add (L : Lengths) (m : Mode) (a b : Vector) :
    dot L m (a + b) = dot L m a + dot L m b := by
  simp [dot, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_real_smul (L : Lengths) (m : Mode) (r : ℝ) (a : Vector) :
    dot L m (r • a) = (r : ℂ) * dot L m a := by
  simp only [dot, PiLp.smul_apply, Complex.real_smul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem term_add_left (L : Lengths) (a b c : Coeff) (l m : Mode) :
    term L (a + b) c l m = term L a c l m + term L b c l m := by
  simp only [term, Pi.add_apply, dot_add, add_smul, smul_add]

theorem term_add_right (L : Lengths) (a b c : Coeff) (l m : Mode) :
    term L a (b + c) l m = term L a b l m + term L a c l m := by
  simp only [term, Pi.add_apply, smul_add]

theorem term_real_smul_left (L : Lengths) (a b : Coeff) (r : ℝ) (l m : Mode) :
    term L (r • a) b l m = r • term L a b l m := by
  ext i
  simp only [term, Pi.smul_apply, dot_real_smul, PiLp.smul_apply,
    Complex.real_smul, smul_eq_mul]
  ring

theorem term_real_smul_right (L : Lengths) (a b : Coeff) (r : ℝ) (l m : Mode) :
    term L a (r • b) l m = r • term L a b l m := by
  ext i
  simp only [term, Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

/-- Real coordinate arrays in the existing complex Euclidean coefficient space. -/
noncomputable def complexVector (b : Fin 3 → ℝ) : Vector :=
  WithLp.toLp 2 fun i => (b i : ℂ)

/-- The real coordinate projector, including the actual zero-mode convention. -/
noncomputable def realLeray (L : Lengths) (l : Mode) (b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => if l = 0 then 0 else
    b i - ((∑ j, kappa L l j * b j) / (∑ j, kappa L l j ^ 2)) * kappa L l i

theorem dot_complexVector (L : Lengths) (l : Mode) (b : Fin 3 → ℝ) :
    dot L l (complexVector b) = ((∑ i, kappa L l i * b i : ℝ) : ℂ) := by
  change (∑ i, ((kappa L l i : ℝ) : ℂ) * (b i : ℂ)) = _
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]

theorem dot_complex_smul (L : Lengths) (l : Mode) (c : ℂ) (v : Vector) :
    dot L l (c • v) = c * dot L l v := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem leray_complex_smul (L : Lengths) (l : Mode) (c : ℂ) (v : Vector) :
    leray L l (c • v) = c • leray L l v := by
  by_cases zero : l = 0
  · simp [leray, zero]
  · simpa only [leray_eq_starProjection L zero] using
      map_smul (ℂ ∙ kappaC L l)ᗮ.starProjection c v

/-- The finite real formula is derived from the actual Leray definition. -/
theorem leray_complexVector (L : Lengths) (l : Mode) (b : Fin 3 → ℝ) :
    leray L l (complexVector b) = complexVector (realLeray L l b) := by
  by_cases zero : l = 0
  · subst l
    ext i
    simp [leray, complexVector, realLeray]
  · ext i
    rw [leray_apply L zero, dot_complexVector, EuclideanSpace.real_norm_sq_eq]
    change (b i : ℂ) -
      (((∑ j, kappa L l j * b j : ℝ) : ℂ) /
        ((∑ j, kappa L l j ^ 2 : ℝ) : ℂ)) * ((kappa L l i : ℝ) : ℂ) =
      ((realLeray L l b i : ℝ) : ℂ)
    simp only [realLeray, if_neg zero, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_div]

theorem realLeray_orthogonal (L : Lengths) (l : Mode) (b : Fin 3 → ℝ) :
    (∑ i, kappa L l i * realLeray L l b i) = 0 := by
  apply Complex.ofReal_injective
  rw [← dot_complexVector, ← leray_complexVector]
  exact dot_leray L l (complexVector b)

/-- Negating a real signed array gives the conjugate negative-mode coefficient. -/
theorem signed_amplitude_neg (phi : Fin 3 → ℝ) (m : Mode) (b : Fin 3 → ℝ)
    (i : Fin 3) :
    -Complex.I * phase phi (-m) * ((-b i : ℝ) : ℂ) =
      starRingEnd ℂ (-Complex.I * phase phi m * (b i : ℂ)) := by
  rw [phase_neg]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

/-- One ordered signed spatial pair. The physical output index is obtained
from actual matrix additivity; its phase stays in the original raw index. -/
theorem term_signed_spatial_pair (L : Lengths) (K : Matrix (Fin 3) (Fin 3) ℤ)
    (phi : Fin 3 → ℝ) (p q : Mode) {a b : Coeff} {bp bq : Fin 3 → ℝ}
    (left : a (K.mulVec p) = (-Complex.I * phase phi p) • complexVector bp)
    (right : b (K.mulVec q) = (-Complex.I * phase phi q) • complexVector bq) :
    term L a b (K.mulVec (p + q)) (K.mulVec q) =
      (-Complex.I * phase phi (p + q)) •
        (((∑ i, kappa L (K.mulVec q) i * bp i : ℝ) : ℂ) • complexVector bq) := by
  have index : K.mulVec (p + q) - K.mulVec q = K.mulVec p := by
    rw [Matrix.mulVec_add, add_sub_cancel_right]
  unfold term
  rw [index, left, right, dot_complex_smul, dot_complexVector, phase_add]
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  calc
    _ = (Complex.I * Complex.I) * Complex.I * phase phi p * phase phi q *
        ((∑ j, kappa L (K.mulVec q) j * bp j : ℝ) : ℂ) * complexVector bq i := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

/-- The same composed phase multiplies a real vector after longitudinal
removal. The zero output uses the actual Leray zero-mode convention. -/
theorem leray_term_signed_spatial_pair (L : Lengths)
    (K : Matrix (Fin 3) (Fin 3) ℤ) (phi : Fin 3 → ℝ) (p q : Mode)
    {a b : Coeff} {bp bq : Fin 3 → ℝ}
    (left : a (K.mulVec p) = (-Complex.I * phase phi p) • complexVector bp)
    (right : b (K.mulVec q) = (-Complex.I * phase phi q) • complexVector bq) :
    leray L (K.mulVec (p + q)) (term L a b (K.mulVec (p + q)) (K.mulVec q)) =
      (-Complex.I * phase phi (p + q)) •
        (((∑ i, kappa L (K.mulVec q) i * bp i : ℝ) : ℂ) •
          complexVector (realLeray L (K.mulVec (p + q)) bq)) := by
  rw [term_signed_spatial_pair L K phi p q left right,
    leray_complex_smul, leray_complex_smul, leray_complexVector]

/-- Proportional physical frequencies give zero actual summand whenever
the advecting signed amplitude is physically transverse. -/
theorem term_signed_spatial_pair_eq_zero_of_parallel (L : Lengths)
    (K : Matrix (Fin 3) (Fin 3) ℤ) (phi : Fin 3 → ℝ) (p q : Mode)
    {a b : Coeff} {bp bq : Fin 3 → ℝ} (r : ℝ)
    (left : a (K.mulVec p) = (-Complex.I * phase phi p) • complexVector bp)
    (right : b (K.mulVec q) = (-Complex.I * phase phi q) • complexVector bq)
    (orthogonal : ∑ i, kappa L (K.mulVec p) i * bp i = 0)
    (parallel : ∀ i, kappa L (K.mulVec q) i = r * kappa L (K.mulVec p) i) :
    term L a b (K.mulVec (p + q)) (K.mulVec q) = 0 := by
  have paired : ∑ i, kappa L (K.mulVec q) i * bp i = 0 := by
    calc
      _ = r * ∑ i, kappa L (K.mulVec p) i * bp i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [parallel i]
        ring
      _ = 0 := by rw [orthogonal, mul_zero]
  rw [term_signed_spatial_pair L K phi p q left right, paired,
    Complex.ofReal_zero, zero_smul, smul_zero]

namespace TwoMode

def unitLengths : Lengths where
  L _ := 1
  positive _ := by norm_num

def p : Mode := ![1, 0, 0]
def q : Mode := ![0, 1, 0]
def output : Mode := p + q
def carrier : Finset Mode := {p, q, -p, -q}

noncomputable def coefficient (phi : Fin 3 → ℝ) (b : ℝ) : ℂ :=
  (-Complex.I * phase phi output) * ((2 * Real.pi * b ^ 2 : ℝ) : ℂ)

/-- At the mixed positive output, finite support leaves exactly the two
ordered positive pairs. No negative coefficient values need to be assumed. -/
theorem convolve_eq_two_terms {u : Coeff} (finite : OnCarrier carrier u) (L : Lengths) :
    convolve L u u output = term L u u output p + term L u u output q := by
  classical
  rw [convolve_eq_sum finite]
  apply Finset.sum_eq_add_of_mem p q (by simp [carrier]) (by simp [carrier])
    (by decide : p ≠ q)
  intro m inside distinct
  simp only [carrier, Finset.mem_insert, Finset.mem_singleton] at inside
  rcases inside with rfl | rfl | rfl | rfl
  · exact (distinct.1 rfl).elim
  · exact (distinct.2 rfl).elim
  · have outside : output - -p ∉ carrier := by decide
    unfold term
    rw [finite (output - -p) outside]
    simp [dot]
  · have outside : output - -q ∉ carrier := by decide
    unfold term
    rw [finite (output - -q) outside]
    simp [dot]

theorem realLeray_diagonal :
    realLeray unitLengths output ![1, 1, 1] = ![0, 0, 1] := by
  have nonzero : output ≠ 0 := by decide
  have numerator : (∑ i, kappa unitLengths output i * (![1, 1, 1] : Fin 3 → ℝ) i) =
      4 * Real.pi := by
    norm_num [unitLengths, output, p, q, kappa_apply, Fin.sum_univ_succ]
    ring
  have denominator : (∑ i, kappa unitLengths output i ^ 2) = 8 * Real.pi ^ 2 := by
    norm_num [unitLengths, output, p, q, kappa_apply, Fin.sum_univ_succ]
    ring
  funext i
  simp only [realLeray, if_neg nonzero, numerator, denominator]
  fin_cases i <;>
    norm_num [unitLengths, output, p, q, kappa_apply] <;>
    field_simp [Real.pi_ne_zero] <;> ring

theorem leray_diagonal (z : ℂ) :
    leray unitLengths output (WithLp.toLp 2 ![z, z, z]) =
      WithLp.toLp 2 ![0, 0, z] := by
  have factor : (WithLp.toLp 2 ![z, z, z] : Vector) =
      z • complexVector ![1, 1, 1] := by
    ext i
    fin_cases i <;> simp [complexVector]
  rw [factor, leray_complex_smul, leray_complexVector, realLeray_diagonal]
  ext i
  fin_cases i <;> simp [complexVector]

/-- The two-mode fixture retains both signs and both ordered pairs. Its raw
coefficient, removed longitudinal part, and transverse part are all explicit. -/
theorem coefficient_regression (phi : Fin 3 → ℝ) (b : ℝ) {u : Coeff}
    (finite : OnCarrier carrier u)
    (at_p : u p = (-Complex.I * phase phi p) • complexVector ![0, b, b])
    (at_q : u q = (-Complex.I * phase phi q) • complexVector ![b, 0, 0]) :
    convolve unitLengths u u output =
        WithLp.toLp 2 ![coefficient phi b, coefficient phi b, coefficient phi b] ∧
      convolve unitLengths u u output - B unitLengths u u output =
        WithLp.toLp 2 ![coefficient phi b, coefficient phi b, 0] ∧
      B unitLengths u u output = WithLp.toLp 2 ![0, 0, coefficient phi b] := by
  have pair_q := term_signed_spatial_pair unitLengths
    (1 : Matrix (Fin 3) (Fin 3) ℤ) phi p q
    (a := u) (b := u) (bp := ![0, b, b]) (bq := ![b, 0, 0])
    (by simpa only [Matrix.one_mulVec] using at_p)
    (by simpa only [Matrix.one_mulVec] using at_q)
  have pair_p := term_signed_spatial_pair unitLengths
    (1 : Matrix (Fin 3) (Fin 3) ℤ) phi q p
    (a := u) (b := u) (bp := ![b, 0, 0]) (bq := ![0, b, b])
    (by simpa only [Matrix.one_mulVec] using at_q)
    (by simpa only [Matrix.one_mulVec] using at_p)
  simp only [Matrix.one_mulVec, add_comm q p] at pair_p pair_q
  change term unitLengths u u output p = _ at pair_p
  change term unitLengths u u output q = _ at pair_q
  have raw : convolve unitLengths u u output =
      WithLp.toLp 2 ![coefficient phi b, coefficient phi b, coefficient phi b] := by
    rw [convolve_eq_two_terms finite, pair_p, pair_q]
    ext i
    fin_cases i <;>
      simp [unitLengths, output, p, q, kappa_apply, complexVector, coefficient,
        Fin.sum_univ_succ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      (ring_nf; simp)
  have projected : B unitLengths u u output =
      WithLp.toLp 2 ![0, 0, coefficient phi b] := by
    change leray unitLengths output (convolve unitLengths u u output) = _
    rw [raw, leray_diagonal]
  refine ⟨raw, ?_, projected⟩
  rw [raw, projected]
  ext i
  fin_cases i <;> simp

theorem coefficient_ne_zero (phi : Fin 3 → ℝ) {b : ℝ} (nonzero : b ≠ 0) :
    coefficient phi b ≠ 0 := by
  unfold coefficient phase
  exact mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero 2 nonzero)))

def originalTurns : Fin 3 → ℚ := ![1 / 7, 2 / 9, 3 / 11]

theorem original_phase :
    phase (fun i => (originalTurns i : ℝ)) output =
      Complex.exp (((2 * Real.pi * (23 / 63) : ℝ) : ℂ) * Complex.I) := by
  have turn : (∑ i, (output i : ℝ) * (originalTurns i : ℝ)) = (23 / 63 : ℝ) := by
    norm_num [originalTurns, output, p, q, Fin.sum_univ_succ]
  simp only [phase, phaseAngle, turn]

theorem original_coefficient :
    coefficient (fun i => (originalTurns i : ℝ)) (1 / 400) =
      (-Complex.I * Complex.exp (((2 * Real.pi * (23 / 63) : ℝ) : ℂ) * Complex.I)) *
        ((Real.pi / 80000 : ℝ) : ℂ) := by
  have scale : 2 * Real.pi * (1 / 400 : ℝ) ^ 2 = Real.pi / 80000 := by ring
  unfold coefficient
  rw [original_phase, scale]

/-- Original rational turns give a nonzero omitted order-one coefficient.
The same raw output is inside order two, without a support assertion for a solution. -/
theorem original_turn_regression {u : Coeff} (finite : OnCarrier carrier u)
    (at_p : u p = (-Complex.I * phase (fun i => (originalTurns i : ℝ)) p) •
      complexVector ![0, 1 / 400, 1 / 400])
    (at_q : u q = (-Complex.I * phase (fun i => (originalTurns i : ℝ)) q) •
      complexVector ![1 / 400, 0, 0]) :
    let z := (-Complex.I * Complex.exp (((2 * Real.pi * (23 / 63) : ℝ) : ℂ) * Complex.I)) *
      ((Real.pi / 80000 : ℝ) : ℂ)
    convolve unitLengths u u output = WithLp.toLp 2 ![z, z, z] ∧
      convolve unitLengths u u output - B unitLengths u u output =
        WithLp.toLp 2 ![z, z, 0] ∧
      B unitLengths u u output = WithLp.toLp 2 ![0, 0, z] ∧ z ≠ 0 ∧
      1 < (∑ i, |output i|) ∧ (∑ i, |output i|) ≤ 2 := by
  dsimp only
  have exact_coefficient := coefficient_regression
    (fun i => (originalTurns i : ℝ)) (1 / 400) finite at_p at_q
  rw [original_coefficient] at exact_coefficient
  refine ⟨exact_coefficient.1, exact_coefficient.2.1, exact_coefficient.2.2, ?_, ?_, ?_⟩
  · rw [← original_coefficient]
    exact coefficient_ne_zero _ (by norm_num : (1 / 400 : ℝ) ≠ 0)
  · norm_num [output, p, q, Fin.sum_univ_succ]
  · norm_num [output, p, q, Fin.sum_univ_succ]

end TwoMode

/-- The exact finite inner convolution. Output modes are not truncated. -/
noncomputable def finiteB (L : Lengths) (R : Finset Mode) (a b : Coeff) : Coeff :=
  fun l => leray L l (∑ m ∈ R, term L a b l m)

theorem B_eq_finiteB {R : Finset Mode} {b : Coeff} (finite : OnCarrier R b)
    (L : Lengths) (a : Coeff) : B L a b = finiteB L R a b := by
  funext l
  exact congrArg (leray L l) (convolve_eq_sum finite L a l)

theorem finiteB_add_left (L : Lengths) (R : Finset Mode) (a b c : Coeff) :
    finiteB L R (a + b) c = finiteB L R a c + finiteB L R b c := by
  funext l
  simp only [finiteB, term_add_left, Finset.sum_add_distrib, leray_add, Pi.add_apply]

theorem finiteB_add_right (L : Lengths) (R : Finset Mode) (a b c : Coeff) :
    finiteB L R a (b + c) = finiteB L R a b + finiteB L R a c := by
  funext l
  simp only [finiteB, term_add_right, Finset.sum_add_distrib, leray_add, Pi.add_apply]

theorem finiteB_real_smul_left (L : Lengths) (R : Finset Mode) (a b : Coeff) (r : ℝ) :
    finiteB L R (r • a) b = r • finiteB L R a b := by
  funext l
  simp only [finiteB, term_real_smul_left, ← Finset.smul_sum,
    leray_real_smul, Pi.smul_apply]

theorem finiteB_real_smul_right (L : Lengths) (R : Finset Mode) (a b : Coeff) (r : ℝ) :
    finiteB L R a (r • b) = r • finiteB L R a b := by
  funext l
  simp only [finiteB, term_real_smul_right, ← Finset.smul_sum,
    leray_real_smul, Pi.smul_apply]

/-- Every ordered pair of cubic coefficients appears exactly once. `B` is
not symmetrized: the six mixed pairs retain both orders. -/
noncomputable def convectionCoefficients (L : Lengths) (c : Fin 4 → Coeff) : Fin 7 → Coeff :=
  ![B L (c 0) (c 0),
    B L (c 0) (c 1) + B L (c 1) (c 0),
    B L (c 0) (c 2) + B L (c 1) (c 1) + B L (c 2) (c 0),
    B L (c 0) (c 3) + B L (c 1) (c 2) + B L (c 2) (c 1) + B L (c 3) (c 0),
    B L (c 1) (c 3) + B L (c 2) (c 2) + B L (c 3) (c 1),
    B L (c 2) (c 3) + B L (c 3) (c 2),
    B L (c 3) (c 3)]

theorem convection_expansion {S : Finset Mode} {c : Fin 4 → Coeff}
    (finite : ∀ j, OnCarrier S (c j)) (L : Lengths) (s : ℝ) :
    B L (polynomial c s) (polynomial c s) =
      polynomial (convectionCoefficients L c) s := by
  rw [B_eq_finiteB (polynomial_onCarrier finite s)]
  simp only [polynomial_four, finiteB_add_left, finiteB_add_right,
    finiteB_real_smul_left, finiteB_real_smul_right]
  rw [polynomial_seven]
  change _ = B L (c 0) (c 0) + s • (B L (c 0) (c 1) + B L (c 1) (c 0)) +
    s ^ 2 • (B L (c 0) (c 2) + B L (c 1) (c 1) + B L (c 2) (c 0)) +
    s ^ 3 • (B L (c 0) (c 3) + B L (c 1) (c 2) + B L (c 2) (c 1) + B L (c 3) (c 0)) +
    s ^ 4 • (B L (c 1) (c 3) + B L (c 2) (c 2) + B L (c 3) (c 1)) +
    s ^ 5 • (B L (c 2) (c 3) + B L (c 3) (c 2)) + s ^ 6 • B L (c 3) (c 3)
  simp only [B_eq_finiteB (finite 0), B_eq_finiteB (finite 1),
    B_eq_finiteB (finite 2), B_eq_finiteB (finite 3)]
  funext l
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    Complex.real_smul, Complex.ofReal_pow]
  ring

theorem convection_coefficients_onCarrier {S : Finset Mode} {c : Fin 4 → Coeff}
    (finite : ∀ j, OnCarrier S (c j)) (L : Lengths) (j : Fin 7) :
    OnCarrier (sumCarrier S S) (convectionCoefficients L c j) := by
  have pair := fun i j : Fin 4 => B_onCarrier (finite i) (finite j) L
  fin_cases j
  · exact pair 0 0
  · exact (pair 0 1).add (pair 1 0)
  · exact ((pair 0 2).add (pair 1 1)).add (pair 2 0)
  · exact (((pair 0 3).add (pair 1 2)).add (pair 2 1)).add (pair 3 0)
  · exact ((pair 1 3).add (pair 2 2)).add (pair 3 1)
  · exact (pair 2 3).add (pair 3 2)
  · exact pair 3 3

/-- Physical derivative of a cubic in `s=2(t-a)/h-1`. -/
noncomputable def physicalDerivative (h : ℝ) (c : Fin 4 → Coeff) (s : ℝ) : Coeff :=
  (2 / h) • (c 1 + (2 * s) • c 2 + (3 * s ^ 2) • c 3)

noncomputable def cellCoordinate (a h t : ℝ) : ℝ := (2 / h) * (t - a) - 1

noncomputable def cubicPath (a h : ℝ) (c : Fin 4 → Coeff) (t : ℝ) : Coeff :=
  polynomial c (cellCoordinate a h t)

noncomputable def cubicRate (a h : ℝ) (c : Fin 4 → Coeff) (t : ℝ) : Coeff :=
  physicalDerivative h c (cellCoordinate a h t)

theorem cubic_hasDerivAt (a h : ℝ) (c : Fin 4 → Coeff) (t : ℝ) (l : Mode) :
    HasDerivAt (fun r => cubicPath a h c r l) (cubicRate a h c t l) t := by
  have coordinate : HasDerivAt (cellCoordinate a h) (2 / h) t := by
    have line := (((hasDerivAt_id' t).sub_const a).const_mul (2 / h)).sub_const 1
    exact line.congr_deriv (by ring)
  have derivative := (((hasDerivAt_const t (c 0 l)).fun_add
    (coordinate.smul_const (c 1 l))).fun_add
      ((coordinate.pow 2).smul_const (c 2 l))).fun_add
        ((coordinate.pow 3).smul_const (c 3 l))
  have value : (fun r => cubicPath a h c r l) = fun r =>
      c 0 l + cellCoordinate a h r • c 1 l + cellCoordinate a h r ^ 2 • c 2 l +
        cellCoordinate a h r ^ 3 • c 3 l := by
    funext r
    simp only [cubicPath, polynomial_four, Pi.add_apply, Pi.smul_apply]
  rw [value]
  exact derivative.congr_deriv (by
    ext i
    simp only [cubicRate, physicalDerivative, Pi.smul_apply, Pi.add_apply,
      PiLp.add_apply, PiLp.smul_apply, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
    norm_num
    ring)

theorem cubicRate_continuous (a h : ℝ) (c : Fin 4 → Coeff) (l : Mode) :
    Continuous (fun t => cubicRate a h c t l) := by
  have coordinate : Continuous (cellCoordinate a h) := by
    unfold cellCoordinate
    fun_prop
  change Continuous fun t => (2 / h : ℝ) •
    (c 1 l + (2 * cellCoordinate a h t) • c 2 l +
      (3 * cellCoordinate a h t ^ 2) • c 3 l)
  exact continuous_const.smul
    ((continuous_const.add ((continuous_const.mul coordinate).smul continuous_const)).add
      ((continuous_const.mul (coordinate.pow 2)).smul continuous_const))

/-- A single physical cubic supplies the derivative and rate-continuity
premises of the integrating-factor theorem itself. -/
theorem cubic_duhamel (nu : ℝ) (L : Lengths) (U : Coeff)
    (a h : ℝ) (c : Fin 4 → Coeff) (s t : ℝ) (l : Mode) :
    cubicPath a h c t l = (heat nu (t - s) L l : ℂ) • cubicPath a h c s l +
      ∫ r in s..t, (heat nu (t - r) L l : ℂ) •
        (forcing nu L U r l - B L (cubicPath a h c r) (cubicPath a h c r) l +
          actual nu L U (cubicPath a h c) (cubicRate a h c) r l) :=
  duhamel_of_derivative nu L U _ _ (cubic_hasDerivAt a h c)
    (cubicRate_continuous a h c) s t l

/-- Cubic diffusion and the exact physical-time derivative, padded by zeros. -/
noncomputable def linearCoefficients (nu : ℝ) (L : Lengths) (h : ℝ)
    (U : Coeff) (c : Fin 4 → Coeff) : Fin 7 → Coeff :=
  ![(2 / h) • c 1 + diagonal nu L (c 0 - U),
    (4 / h) • c 2 + diagonal nu L (c 1),
    (6 / h) • c 3 + diagonal nu L (c 2),
    diagonal nu L (c 3), 0, 0, 0]

theorem linear_expansion (nu : ℝ) (L : Lengths) (h : ℝ)
    (U : Coeff) (c : Fin 4 → Coeff) (s : ℝ) :
    polynomial (linearCoefficients nu L h U c) s =
      physicalDerivative h c s + diagonal nu L (polynomial c s - U) := by
  rw [polynomial_seven, polynomial_four]
  change ((2 / h) • c 1 + diagonal nu L (c 0 - U)) +
    s • ((4 / h) • c 2 + diagonal nu L (c 1)) +
    s ^ 2 • ((6 / h) • c 3 + diagonal nu L (c 2)) +
    s ^ 3 • diagonal nu L (c 3) + s ^ 4 • (0 : Coeff) + s ^ 5 • (0 : Coeff) +
    s ^ 6 • (0 : Coeff) = _
  simp only [smul_zero, add_zero]
  funext l
  ext i
  simp only [physicalDerivative, diagonal,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow]
  norm_num
  ring

/-- Seven coefficients of the actual residual, before taking norms. -/
noncomputable def residualCoefficients (nu : ℝ) (L : Lengths) (h : ℝ)
    (U : Coeff) (c : Fin 4 → Coeff) : Fin 7 → Coeff :=
  fun j => linearCoefficients nu L h U c j + convectionCoefficients L c j

theorem residual_expansion {S : Finset Mode} {c : Fin 4 → Coeff}
    (finite : ∀ j, OnCarrier S (c j)) (nu : ℝ) (L : Lengths) (h : ℝ)
    (U : Coeff) (s : ℝ) :
    physicalDerivative h c s + diagonal nu L (polynomial c s - U) +
        B L (polynomial c s) (polynomial c s) =
      polynomial (residualCoefficients nu L h U c) s := by
  change _ = polynomial
    (fun j => linearCoefficients nu L h U c j + convectionCoefficients L c j) s
  rw [polynomial_add, linear_expansion, ← convection_expansion finite]

theorem cell_residual_expansion {S : Finset Mode} {c : Fin 4 → Coeff}
    (finite : ∀ j, OnCarrier S (c j)) (nu : ℝ) (L : Lengths) (a h : ℝ)
    (U : Coeff) (t : ℝ) :
    actual nu L U (cubicPath a h c) (cubicRate a h c) t =
      polynomial (residualCoefficients nu L h U c) (cellCoordinate a h t) :=
  residual_expansion finite nu L h U (cellCoordinate a h t)

theorem linear_coefficients_onCarrier {S : Finset Mode} {U : Coeff} {c : Fin 4 → Coeff}
    (initial : OnCarrier S U) (finite : ∀ j, OnCarrier S (c j))
    (nu : ℝ) (L : Lengths) (h : ℝ) (j : Fin 7) :
    OnCarrier S (linearCoefficients nu L h U c j) := by
  fin_cases j
  · exact (real_smul_onCarrier (finite 1) _).add
      (diagonal_onCarrier ((finite 0).sub initial) nu L)
  · exact (real_smul_onCarrier (finite 2) _).add (diagonal_onCarrier (finite 1) nu L)
  · exact (real_smul_onCarrier (finite 3) _).add (diagonal_onCarrier (finite 2) nu L)
  · exact diagonal_onCarrier (finite 3) nu L
  · exact onCarrier_zero S
  · exact onCarrier_zero S
  · exact onCarrier_zero S

theorem residual_coefficients_onCarrier {S : Finset Mode} {U : Coeff} {c : Fin 4 → Coeff}
    (initial : OnCarrier S U) (finite : ∀ j, OnCarrier S (c j))
    (nu : ℝ) (L : Lengths) (h : ℝ) (j : Fin 7) :
    OnCarrier (S ∪ sumCarrier S S) (residualCoefficients nu L h U c j) :=
  ((linear_coefficients_onCarrier initial finite nu L h j).mono Finset.subset_union_left).add
    ((convection_coefficients_onCarrier finite L j).mono Finset.subset_union_right)

theorem cellCoordinate_inside {a h t : ℝ} (width : 0 < h) (time : t ∈ Icc a (a + h)) :
    |cellCoordinate a h t| ≤ 1 := by
  have coordinate : cellCoordinate a h t = 2 * (t - a) / h - 1 := by
    unfold cellCoordinate
    ring
  rw [coordinate, abs_le]
  have lower : 0 ≤ 2 * (t - a) / h := div_nonneg (by linarith [time.1]) width.le
  have upper : 2 * (t - a) / h ≤ 2 := (div_le_iff₀ width).mpr (by linarith [time.2])
  constructor <;> linarith

/-- Deterministic finite coefficient majorant for moment order `k`.
`k=0,1,2` gives the norm, H and Q bounds. -/
noncomputable def majorant {d : ℕ} (S : Finset Mode) (ρ : ℝ) (L : Lengths)
    (k : ℕ) (coeff : Fin d → Coeff) : ℝ :=
  ∑ l ∈ S, weight ρ L l * ‖kappa L l‖ ^ k * ∑ j, ‖coeff j l‖

theorem majorant_nonneg {d : ℕ} (S : Finset Mode) (ρ : ℝ) (L : Lengths)
    (k : ℕ) (coeff : Fin d → Coeff) : 0 ≤ majorant S ρ L k coeff := by
  unfold majorant
  apply Finset.sum_nonneg
  intro l hl
  exact mul_nonneg
    (mul_nonneg (weight_pos ρ L l).le (pow_nonneg (norm_nonneg _) _))
    (Finset.sum_nonneg fun j _ => norm_nonneg _)

theorem polynomial_norm_le {d : ℕ} (coeff : Fin d → Coeff) {s : ℝ}
    (inside : |s| ≤ 1) (l : Mode) : ‖polynomial coeff s l‖ ≤ ∑ j, ‖coeff j l‖ := by
  have power : ∀ n : ℕ, ‖s ^ n‖ ≤ 1 := by
    intro n
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg s) (by simpa [Real.norm_eq_abs] using inside)
  simp only [polynomial, Finset.sum_apply, Pi.smul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (power j)

theorem polynomial_normRho_le {S : Finset Mode} {d : ℕ} {coeff : Fin d → Coeff}
    (finite : ∀ j, OnCarrier S (coeff j)) (ρ : ℝ) (L : Lengths) {s : ℝ}
    (inside : |s| ≤ 1) : normRho ρ L (polynomial coeff s) ≤ majorant S ρ L 0 coeff := by
  rw [FinitePath.normRho_eq_sum (polynomial_onCarrier finite s)]
  unfold majorant
  simp only [pow_zero, mul_one]
  exact Finset.sum_le_sum fun l hl =>
    mul_le_mul_of_nonneg_left (polynomial_norm_le coeff inside l) (weight_pos ρ L l).le

theorem polynomial_H_le {S : Finset Mode} {d : ℕ} {coeff : Fin d → Coeff}
    (finite : ∀ j, OnCarrier S (coeff j)) (ρ : ℝ) (L : Lengths) {s : ℝ}
    (inside : |s| ≤ 1) : H ρ L (polynomial coeff s) ≤ majorant S ρ L 1 coeff := by
  rw [FinitePath.H_eq_sum (polynomial_onCarrier finite s)]
  unfold majorant
  simp only [pow_one]
  exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
    (polynomial_norm_le coeff inside l) (mul_nonneg (weight_pos ρ L l).le (norm_nonneg _))

theorem polynomial_Q_le {S : Finset Mode} {d : ℕ} {coeff : Fin d → Coeff}
    (finite : ∀ j, OnCarrier S (coeff j)) (ρ : ℝ) (L : Lengths) {s : ℝ}
    (inside : |s| ≤ 1) : Q ρ L (polynomial coeff s) ≤ majorant S ρ L 2 coeff := by
  rw [FinitePath.Q_eq_sum (polynomial_onCarrier finite s)]
  unfold majorant
  exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
    (polynomial_norm_le coeff inside l) (mul_nonneg (weight_pos ρ L l).le (sq_nonneg _))

/-- Finite cell coefficients supply the second moment before integration. -/
theorem cell_dissipation_le {S : Finset Mode} {c : Fin 4 → Coeff}
    (finite : ∀ j, OnCarrier S (c j)) (ρ : ℝ) (L : Lengths)
    {a h t : ℝ} (width : 0 < h) (time : t ∈ Icc a (a + h)) :
    dissipation ρ L (cubicPath a h c t) ≤ ENNReal.ofReal (majorant S ρ L 2 c) := by
  change dissipation ρ L (polynomial c (cellCoordinate a h t)) ≤ _
  rw [dissipation_eq (FinitePath.inQ (polynomial_onCarrier finite _) ρ L)]
  exact ENNReal.ofReal_le_ofReal
    (polynomial_Q_le finite ρ L (cellCoordinate_inside width time))

/-- Every substep of a closed cell has an explicit finite dissipation
integral, from its coefficient majorant and the finite interval measure. -/
theorem cell_dissipation_bound {S : Finset Mode} {c : Fin 4 → Coeff}
    (finite : ∀ j, OnCarrier S (c j)) (ρ : ℝ) (L : Lengths)
    {a h s t : ℝ} (width : 0 < h) (substep : Icc s t ⊆ Icc a (a + h)) :
    (∫⁻ r in Ioc s t, dissipation ρ L (cubicPath a h c r)) ≤
        ENNReal.ofReal (majorant S ρ L 2 c) * volume (Ioc s t) ∧
      (∫⁻ r in Ioc s t, dissipation ρ L (cubicPath a h c r)) ≠ ∞ := by
  have bound : (∫⁻ r in Ioc s t, dissipation ρ L (cubicPath a h c r)) ≤
      ENNReal.ofReal (majorant S ρ L 2 c) * volume (Ioc s t) := by
    calc
      _ ≤ ∫⁻ _r in Ioc s t, ENNReal.ofReal (majorant S ρ L 2 c) :=
        setLIntegral_mono' measurableSet_Ioc fun r hr =>
          cell_dissipation_le finite ρ L width (substep (Ioc_subset_Icc_self hr))
      _ = _ := setLIntegral_const _ _
  refine ⟨bound, ne_top_of_le_ne_top ?_ bound⟩
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top)

/-- Transfer uses the actual reference's legitimate equality on the closed
cell, including either choice at a shared Hermite endpoint. -/
theorem cell_dissipation_bound_of_on_cell {S : Finset Mode} {c : Fin 4 → Coeff}
    (finite : ∀ j, OnCarrier S (c j)) (ρ : ℝ) (L : Lengths)
    {a h s t : ℝ} {v : ℝ → Coeff} (width : 0 < h)
    (substep : Icc s t ⊆ Icc a (a + h))
    (same : ∀ r ∈ Icc a (a + h), v r = cubicPath a h c r) :
    (∫⁻ r in Ioc s t, dissipation ρ L (v r)) ≤
        ENNReal.ofReal (majorant S ρ L 2 c) * volume (Ioc s t) ∧
      (∫⁻ r in Ioc s t, dissipation ρ L (v r)) ≠ ∞ := by
  have equal : (∫⁻ r in Ioc s t, dissipation ρ L (v r)) =
      ∫⁻ r in Ioc s t, dissipation ρ L (cubicPath a h c r) :=
    setLIntegral_congr_fun measurableSet_Ioc fun r hr => by
      rw [same r (substep (Ioc_subset_Icc_self hr))]
  simpa only [equal] using cell_dissipation_bound finite ρ L width substep

/-- A computed finite coefficient sum bounds the full actual residual norm,
including all convection output modes outside the input carrier. -/
theorem cell_residual_majorant {S : Finset Mode} {U : Coeff} {c : Fin 4 → Coeff}
    (initial : OnCarrier S U) (finite : ∀ j, OnCarrier S (c j))
    (nu ρ : ℝ) (L : Lengths) {a h t : ℝ} (width : 0 < h)
    (time : t ∈ Icc a (a + h)) :
    normRho ρ L (actual nu L U (cubicPath a h c) (cubicRate a h c) t) ≤
      majorant (S ∪ sumCarrier S S) ρ L 0 (residualCoefficients nu L h U c) := by
  rw [cell_residual_expansion finite]
  exact polynomial_normRho_le (residual_coefficients_onCarrier initial finite nu L h)
    ρ L (cellCoordinate_inside width time)

theorem continuous_polynomial {d : ℕ} (c : Fin d → Coeff) (l : Mode) :
    Continuous (fun s => polynomial c s l) := by
  simpa only [polynomial, Finset.sum_apply, Pi.smul_apply, id_eq] using
    continuous_finsetSum Finset.univ (fun (j : Fin d) _ =>
      (continuous_id.pow (j : ℕ)).smul (continuous_const : Continuous fun _ : ℝ => c j l))

theorem cell_residual_continuous {S : Finset Mode} {c : Fin 4 → Coeff}
    (finite : ∀ j, OnCarrier S (c j)) (nu : ℝ) (L : Lengths)
    (a h : ℝ) (U : Coeff) (l : Mode) :
    Continuous (fun t => actual nu L U (cubicPath a h c) (cubicRate a h c) t l) := by
  have coordinate : Continuous (cellCoordinate a h) := by
    unfold cellCoordinate
    fun_prop
  simpa only [cell_residual_expansion finite, Function.comp_def] using
    (continuous_polynomial (residualCoefficients nu L h U c) l).comp coordinate

end Navier.Stokes3Analytic.Reference.Residual

/-- info: 'Navier.Stokes3Analytic.Reference.Residual.cell_residual_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Residual.cell_residual_expansion

/-- info: 'Navier.Stokes3Analytic.Reference.Residual.cell_residual_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Residual.cell_residual_majorant

/-- info: 'Navier.Stokes3Analytic.Reference.Residual.cell_dissipation_bound_of_on_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Residual.cell_dissipation_bound_of_on_cell

/-- info: 'Navier.Stokes3Analytic.Reference.Residual.TwoMode.original_turn_regression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Residual.TwoMode.original_turn_regression
