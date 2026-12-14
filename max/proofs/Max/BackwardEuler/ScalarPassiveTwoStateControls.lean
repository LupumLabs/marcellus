import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Four-row scalar controls for a two-state cap

The two-state passive interpolation records constrain four interior values and leave the direct term free. Their complete
degree-two pencils are tested on the unit circle. The first has one tight admissible member.
The second fails for every real parameter in the stability interval and has an explicit passive
three-state witness.
-/

namespace Max.ScalarPassiveTwoStateControls

open Polynomial

set_option autoImplicit false

/-- The four rows of record A, in increasing order of the sample location. -/
def controlA : List (ℚ × ℚ) :=
  [(-1 / 2, -6 / 17), (-1 / 4, -12 / 65), (1 / 4, 12 / 65), (1 / 2, 6 / 17)]

/-- The four rows of record B, in increasing order of the sample location. -/
def controlB : List (ℚ × ℚ) :=
  [(-1 / 2, -13 / 34), (-1 / 4, -1 / 5), (1 / 4, 1 / 5), (1 / 2, 13 / 34)]

noncomputable section

private def quadratic (a b d : ℝ) : Polynomial ℝ := C a + C b * X + C d * X ^ 2

/-- The common denominator pencil with constant term one. -/
def denominator (t : ℝ) : Polynomial ℝ := quadratic 1 t (1 / 4)

def numeratorA (t : ℝ) : Polynomial ℝ := quadratic (3 * t / 1105) (3 / 4) (768 * t / 1105)

def numeratorB (t : ℝ) : Polynomial ℝ := quadratic (t / 340) (13 / 16) (64 * t / 85)

/-- Interpolation after clearing the denominator, with every listed row imposed. -/
def Interpolates (rows : List (ℚ × ℚ)) (p q : Polynomial ℝ) : Prop :=
  ∀ row ∈ rows, p.eval (row.1 : ℝ) = (row.2 : ℝ) * q.eval (row.1 : ℝ)

def evalComplex (p : Polynomial ℝ) (z : ℂ) : ℂ := p.eval₂ Complex.ofRealHom z

@[simp] theorem evalComplex_ofReal (p : Polynomial ℝ) (x : ℝ) :
    evalComplex p (x : ℂ) = ((p.eval x : ℝ) : ℂ) := Polynomial.eval₂_at_apply Complex.ofRealHom x

def ClosedDiskPoleFree (q : Polynomial ℝ) : Prop :=
  ∀ z : ℂ, Complex.normSq z ≤ 1 → evalComplex q z ≠ 0

/-- The exact unit-circle inequality, written without dividing by the denominator. -/
def BoundaryContractive (p q : Polynomial ℝ) : Prop :=
  ∀ z : ℂ, Complex.normSq z = 1 → Complex.normSq (evalComplex p z) ≤ Complex.normSq (evalComplex q z)

theorem boundaryContractive_iff_transfer_normSq_le_one {p q : Polynomial ℝ}
    (hq : ClosedDiskPoleFree q) : BoundaryContractive p q ↔
      ∀ z : ℂ, Complex.normSq z = 1 → Complex.normSq (evalComplex p z / evalComplex q z) ≤ 1 := by
  refine forall_congr' fun z => ?_
  refine forall_congr' fun hz => ?_
  rw [Complex.normSq_div, div_le_iff₀ (Complex.normSq_pos.mpr (hq z hz.le)), one_mul]

/-- The hypotheses on the normalized, degree-at-most-two transfer payload. -/
structure IsCapTwoTransferFit (rows : List (ℚ × ℚ)) (p q : Polynomial ℝ) : Prop where
  numeratorDegree : p.natDegree ≤ 2
  denominatorDegree : q.natDegree ≤ 2
  normalized : q.eval 0 = 1
  interpolates : Interpolates rows p q
  poleFree : ClosedDiskPoleFree q
  boundary : BoundaryContractive p q

private theorem evalComplex_C_mul (k : ℝ) (p : Polynomial ℝ) (z : ℂ) :
    evalComplex (C k * p) z = (k : ℂ) * evalComplex p z := by
  simp [evalComplex]

/-- Normalize any pole-free cap-two pair by a common nonzero scalar while preserving its
transfer values and boundary test. -/
theorem normalize_cap_two_transfer {rows : List (ℚ × ℚ)} {p q : Polynomial ℝ}
    (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) (hi : Interpolates rows p q)
    (hfree : ClosedDiskPoleFree q) (hb : BoundaryContractive p q) :
    ∃ k : ℝ, k ≠ 0 ∧ IsCapTwoTransferFit rows (C k * p) (C k * q) ∧
      ∀ z : ℂ, evalComplex (C k * p) z / evalComplex (C k * q) z =
        evalComplex p z / evalComplex q z := by
  have h0 : q.eval 0 ≠ 0 := by
    intro hzero
    apply hfree ((0 : ℝ) : ℂ) (by simp)
    rw [evalComplex_ofReal, hzero, Complex.ofReal_zero]
  let k := (q.eval 0)⁻¹
  have hk : k ≠ 0 := inv_ne_zero h0
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  refine ⟨k, hk, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (natDegree_C_mul_le k p).trans hp
  · exact (natDegree_C_mul_le k q).trans hq
  · rw [eval_mul, eval_C, inv_mul_cancel₀ h0]
  · intro row hrow
    simp only [eval_mul, eval_C, hi row hrow]
    ring
  · intro z hz
    rw [evalComplex_C_mul]
    exact mul_ne_zero hkc (hfree z hz)
  · intro z hz
    simp only [evalComplex_C_mul, Complex.normSq_mul]
    exact mul_le_mul_of_nonneg_left (hb z hz) (Complex.normSq_nonneg _)
  · intro z
    rw [evalComplex_C_mul, evalComplex_C_mul, mul_div_mul_left _ _ hkc]

@[simp] private theorem eval_quadratic (a b d x : ℝ) :
    (quadratic a b d).eval x = a + b * x + d * x ^ 2 := by
  simp [quadratic]

private theorem evalComplex_quadratic (a b d : ℝ) (z : ℂ) :
    evalComplex (quadratic a b d) z = (a : ℂ) + (b : ℂ) * z + (d : ℂ) * z ^ 2 := by
  simp [evalComplex, quadratic]

theorem denominator_eval (t x : ℝ) : (denominator t).eval x = 1 + t * x + x ^ 2 / 4 := by
  rw [denominator, eval_quadratic]
  ring

@[simp] theorem denominator_normalized (t : ℝ) : (denominator t).eval 0 = 1 := by
  simp [denominator_eval]

theorem denominator_evalComplex (t : ℝ) (z : ℂ) :
    evalComplex (denominator t) z = 1 + (t : ℂ) * z + z ^ 2 / 4 := by
  rw [denominator, evalComplex_quadratic]
  push_cast
  ring

private theorem eq_quadratic_of_natDegree_le {p : Polynomial ℝ} (hp : p.natDegree ≤ 2) :
    p = quadratic (p.coeff 0) (p.coeff 1) (p.coeff 2) := by
  simpa [quadratic, Finset.sum_range_succ] using
    p.as_sum_range_C_mul_X_pow' (n := 3) (Nat.lt_succ_of_le hp)

private theorem quadratic_natDegree_le (a b d : ℝ) : (quadratic a b d).natDegree ≤ 2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  simp [quadratic, coeff_C, coeff_C_mul, coeff_X_pow, coeff_X, h0, h1.symm, h2]

private theorem interpolatesA_quadratic_iff (a b d t e : ℝ) :
    Interpolates controlA (quadratic a b d) (quadratic 1 t e) ↔
      a = 3 * t / 1105 ∧ b = 3 / 4 ∧ d = 768 * t / 1105 ∧ e = 1 / 4 := by
  simp only [Interpolates, controlA, List.forall_mem_cons, eval_quadratic]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    norm_num at h₁ h₂ h₃ h₄
    exact ⟨by linarith only [h₁, h₂, h₃, h₄], by linarith only [h₁, h₂, h₃, h₄],
      by linarith only [h₁, h₂, h₃, h₄], by linarith only [h₁, h₂, h₃, h₄]⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    repeat' constructor <;> norm_num <;> ring_nf

private theorem interpolatesB_quadratic_iff (a b d t e : ℝ) :
    Interpolates controlB (quadratic a b d) (quadratic 1 t e) ↔
      a = t / 340 ∧ b = 13 / 16 ∧ d = 64 * t / 85 ∧ e = 1 / 4 := by
  simp only [Interpolates, controlB, List.forall_mem_cons, eval_quadratic]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    norm_num at h₁ h₂ h₃ h₄
    exact ⟨by linarith only [h₁, h₂, h₃, h₄], by linarith only [h₁, h₂, h₃, h₄],
      by linarith only [h₁, h₂, h₃, h₄], by linarith only [h₁, h₂, h₃, h₄]⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    repeat' constructor <;> norm_num <;> ring_nf

/-- Every degree-at-most-two pair interpolating A lies in the displayed pencil. -/
theorem controlA_interpolation_iff {p q : Polynomial ℝ} (hp : p.natDegree ≤ 2)
    (hq : q.natDegree ≤ 2) (hn : q.eval 0 = 1) :
    Interpolates controlA p q ↔ ∃ t : ℝ, p = numeratorA t ∧ q = denominator t := by
  constructor
  · intro h
    have hp' := eq_quadratic_of_natDegree_le hp
    have hq' := eq_quadratic_of_natDegree_le hq
    rw [coeff_zero_eq_eval_zero, hn] at hq'
    rw [hp', hq', interpolatesA_quadratic_iff] at h
    refine ⟨q.coeff 1, ?_, ?_⟩
    · simpa only [numeratorA, h.1, h.2.1, h.2.2.1] using hp'
    · simpa only [denominator, h.2.2.2] using hq'
  · rintro ⟨t, rfl, rfl⟩
    exact (interpolatesA_quadratic_iff ..).mpr ⟨rfl, rfl, rfl, rfl⟩

/-- Every degree-at-most-two pair interpolating B lies in the displayed pencil. -/
theorem controlB_interpolation_iff {p q : Polynomial ℝ} (hp : p.natDegree ≤ 2)
    (hq : q.natDegree ≤ 2) (hn : q.eval 0 = 1) :
    Interpolates controlB p q ↔ ∃ t : ℝ, p = numeratorB t ∧ q = denominator t := by
  constructor
  · intro h
    have hp' := eq_quadratic_of_natDegree_le hp
    have hq' := eq_quadratic_of_natDegree_le hq
    rw [coeff_zero_eq_eval_zero, hn] at hq'
    rw [hp', hq', interpolatesB_quadratic_iff] at h
    refine ⟨q.coeff 1, ?_, ?_⟩
    · simpa only [numeratorB, h.1, h.2.1, h.2.2.1] using hp'
    · simpa only [denominator, h.2.2.2] using hq'
  · rintro ⟨t, rfl, rfl⟩
    exact (interpolatesB_quadratic_iff ..).mpr ⟨rfl, rfl, rfl, rfl⟩

/-- Both pencils have quadratic denominator, excluding every normalized lower-degree pair. -/
theorem denominator_natDegree (t : ℝ) : (denominator t).natDegree = 2 := by
  apply le_antisymm (quadratic_natDegree_le ..) (le_natDegree_of_ne_zero ?_)
  norm_num [denominator, quadratic, coeff_C_mul, coeff_X_pow, coeff_one]

private theorem evalComplex_quadratic_re (a b d : ℝ) (z : ℂ) :
    (evalComplex (quadratic a b d) z).re = a + b * z.re + d * (z.re ^ 2 - z.im ^ 2) := by
  simp [evalComplex_quadratic, pow_two, Complex.mul_re, Complex.mul_im]

private theorem evalComplex_quadratic_im (a b d : ℝ) (z : ℂ) :
    (evalComplex (quadratic a b d) z).im = z.im * (b + 2 * d * z.re) := by
  simp [evalComplex_quadratic, pow_two, Complex.mul_re, Complex.mul_im]
  ring

private theorem eval_pos_on_real_diameter {q : Polynomial ℝ} (hq : ClosedDiskPoleFree q)
    (hn : q.eval 0 = 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 < q.eval x := by
  by_contra! hneg
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ Set.Icc (-1 : ℝ) 1, q.eval y = 0 := by
    rcases le_total x 0 with h | h
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc h q.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (q.eval x) (q.eval 0) from ⟨hneg, by simp [hn]⟩)
      exact ⟨y, ⟨hx.1.trans hy.1, hy.2.trans zero_le_one⟩, hy0⟩
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' h q.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (q.eval x) (q.eval 0) from ⟨hneg, by simp [hn]⟩)
      exact ⟨y, ⟨(neg_nonpos.mpr zero_le_one).trans hy.1, hy.2.trans hx.2⟩, hy0⟩
  have hyNorm : Complex.normSq (y : ℂ) ≤ 1 := by
    simpa [Complex.normSq_ofReal, pow_two] using sq_le_sq' hy.1 hy.2
  exact hq (y : ℂ) hyNorm (by simp [hy0])

private theorem denominator_real_pos {t x : ℝ} (ht : -(5 / 4 : ℝ) < t ∧ t < 5 / 4)
    (hx : -1 ≤ x ∧ x ≤ 1) : 0 < 1 + t * x + x ^ 2 / 4 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have h₁ := mul_pos (sub_pos.mpr ht.2) (neg_pos.mpr hneg)
    have h₂ : 0 ≤ (1 + x) * (1 + x / 4) := mul_nonneg (by linarith only [hx.1])
      (by linarith only [hx.1])
    nlinarith only [h₁, h₂]
  · norm_num
  · have h₁ : 0 < (t + 5 / 4) * x := mul_pos (by linarith only [ht.1]) hpos
    have h₂ : 0 ≤ (1 - x) * (1 - x / 4) := mul_nonneg (by linarith only [hx.2])
      (by linarith only [hx.2])
    nlinarith only [h₁, h₂]

/-- Exact closed-disk pole freedom for the common real denominator. -/
theorem denominator_pole_free_iff (t : ℝ) :
    ClosedDiskPoleFree (denominator t) ↔ -(5 / 4 : ℝ) < t ∧ t < 5 / 4 := by
  constructor
  · intro hq
    have hneg := eval_pos_on_real_diameter hq (denominator_normalized t) (x := -1) (by norm_num)
    have hpos := eval_pos_on_real_diameter hq (denominator_normalized t) (x := 1) (by norm_num)
    rw [denominator_eval] at hneg hpos
    constructor <;> linarith only [hneg, hpos]
  · intro ht z hz hzero
    rw [Complex.normSq_apply] at hz
    have hx : -1 ≤ z.re ∧ z.re ≤ 1 := abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr
      ((le_add_of_nonneg_right (mul_self_nonneg z.im)).trans hz))
    have hre : 1 + t * z.re + (z.re ^ 2 - z.im ^ 2) / 4 = 0 := by
      have h := congrArg Complex.re hzero
      simp only [denominator, evalComplex_quadratic_re, Complex.zero_re] at h
      linear_combination h
    have him : z.im * (t + z.re / 2) = 0 := by
      have h := congrArg Complex.im hzero
      simp only [denominator, evalComplex_quadratic_im, Complex.zero_im] at h
      linear_combination h
    rcases mul_eq_zero.mp him with hy | ht'
    · exact (denominator_real_pos ht hx).ne' (by simpa [hy] using hre)
    · nlinarith only [hre, hz, congrArg (fun s : ℝ => s * z.re) ht']

private theorem normSq_evalComplex_quadratic (a b d : ℝ) {z : ℂ} (hz : Complex.normSq z = 1) :
    Complex.normSq (evalComplex (quadratic a b d) z) =
      4 * a * d * z.re ^ 2 + 2 * b * (a + d) * z.re + (a - d) ^ 2 + b ^ 2 := by
  simp only [Complex.normSq_apply, evalComplex_quadratic_re, evalComplex_quadratic_im] at hz ⊢
  linear_combination
    (b ^ 2 + d ^ 2 * (z.re ^ 2 + z.im ^ 2 + 1) - 2 * a * d + 2 * b * d * z.re) * hz

theorem controlA_boundary_defect (t : ℝ) {z : ℂ} (hz : Complex.normSq z = 1) :
    Complex.normSq (evalComplex (denominator t) z) - Complex.normSq (evalComplex (numeratorA t) z) =
      (1 - 9216 * t ^ 2 / 1221025) * z.re ^ 2 + (1606 * t / 1105) * z.re + 88 * t ^ 2 / 169 := by
  rw [denominator, numeratorA, normSq_evalComplex_quadratic _ _ _ hz, normSq_evalComplex_quadratic _ _ _ hz]
  ring

theorem controlB_boundary_defect (t : ℝ) {z : ℂ} (hz : Complex.normSq z = 1) :
    Complex.normSq (evalComplex (denominator t) z) - Complex.normSq (evalComplex (numeratorB t) z) =
      (1 - 64 * t ^ 2 / 7225) * z.re ^ 2 + (3459 * t / 2720) * z.re + (112 * t ^ 2 - 25) / 256 := by
  rw [denominator, numeratorB, normSq_evalComplex_quadratic _ _ _ hz, normSq_evalComplex_quadratic _ _ _ hz]
  ring

private theorem discriminant_nonpos_of_boundary {p q : Polynomial ℝ} {a b e : ℝ}
    (ha : 0 < a) (hb₁ : -2 * a ≤ b) (hb₂ : b ≤ 2 * a)
    (hdefect : ∀ {z : ℂ}, Complex.normSq z = 1 →
      Complex.normSq (evalComplex q z) - Complex.normSq (evalComplex p z) = a * z.re ^ 2 + b * z.re + e)
    (h : BoundaryContractive p q) : b ^ 2 - 4 * a * e ≤ 0 := by
  let c := -b / (2 * a)
  have hden : 0 < 2 * a := by positivity
  have hc : |c| ≤ 1 := abs_le.mpr ⟨(le_div_iff₀ hden).mpr (by linarith only [hb₂]),
    (div_le_iff₀ hden).mpr (by linarith only [hb₁])⟩
  let z : ℂ := ⟨c, Real.sqrt (1 - c ^ 2)⟩
  have hz : Complex.normSq z = 1 := by
    have h' : 0 ≤ 1 - c ^ 2 := by linarith only [sq_le_sq.mpr (by simpa using hc : |c| ≤ |(1 : ℝ)|)]
    simp [z, Complex.normSq_apply, ← pow_two, Real.sq_sqrt h']
  have hvertex : 0 ≤ a * c ^ 2 + b * c + e := by
    rw [← hdefect hz]
    exact sub_nonneg.mpr (h z hz)
  have hscaled := mul_nonneg (show 0 ≤ 4 * a by positivity) hvertex
  have hid : 4 * a * (a * c ^ 2 + b * c + e) = 4 * a * e - b ^ 2 := by
    dsimp [c]
    field_simp [ha.ne']
    ring
  linarith only [hscaled, hid]

/-- The admissible A parameter is zero even on the closed stability interval. -/
theorem controlA_parameter_eq_zero_of_boundary {t : ℝ} (ht : |t| ≤ (5 / 4 : ℝ))
    (h : BoundaryContractive (numeratorA t) (denominator t)) : t = 0 := by
  have ht' := abs_le.mp ht
  have ht₂ := sq_le_sq' ht'.1 ht'.2
  have ha : (48265 / 48841 : ℝ) ≤ 1 - 9216 * t ^ 2 / 1221025 := by linarith only [ht₂]
  have hb₁ : -(803 / 442 : ℝ) ≤ 1606 * t / 1105 := by linarith only [ht'.1]
  have hb₂ : 1606 * t / 1105 ≤ (803 / 442 : ℝ) := by linarith only [ht'.2]
  have hd := discriminant_nonpos_of_boundary
    (a := 1 - 9216 * t ^ 2 / 1221025) (b := 1606 * t / 1105) (e := 88 * t ^ 2 / 169)
    (by linarith only [ha]) (by linarith only [ha, hb₁]) (by linarith only [ha, hb₂])
    (controlA_boundary_defect t) h
  have hid : (1606 * t / 1105) ^ 2 - 4 * (1 - 9216 * t ^ 2 / 1221025) * (88 * t ^ 2 / 169) =
      396 * t ^ 2 * (8192 * t ^ 2 + 15379) / 206353225 := by ring
  rw [hid] at hd
  by_contra hne
  have htpos := sq_pos_of_ne_zero hne
  exact (show 0 < 396 * t ^ 2 * (8192 * t ^ 2 + 15379) / 206353225 by positivity).not_ge hd

/-- The B boundary test fails for every real parameter in the closed stability interval. -/
theorem controlB_boundary_impossible {t : ℝ} (ht : |t| ≤ (5 / 4 : ℝ)) :
    ¬ BoundaryContractive (numeratorB t) (denominator t) := by
  intro h
  have ht' := abs_le.mp ht
  have ht₂ := sq_le_sq' ht'.1 ht'.2
  have ha : (285 / 289 : ℝ) ≤ 1 - 64 * t ^ 2 / 7225 := by linarith only [ht₂]
  have hb₁ : -(3459 / 2176 : ℝ) ≤ 3459 * t / 2720 := by linarith only [ht'.1]
  have hb₂ : 3459 * t / 2720 ≤ (3459 / 2176 : ℝ) := by linarith only [ht'.2]
  have hd := discriminant_nonpos_of_boundary
    (a := 1 - 64 * t ^ 2 / 7225) (b := 3459 * t / 2720) (e := (112 * t ^ 2 - 25) / 256)
    (by linarith only [ha]) (by linarith only [ha, hb₁]) (by linarith only [ha, hb₂])
    (controlB_boundary_defect t) h
  have hid : (3459 * t / 2720) ^ 2 - 4 * (1 - 64 * t ^ 2 / 7225) * ((112 * t ^ 2 - 25) / 256) =
      (114688 * t ^ 4 - 1008119 * t ^ 2 + 2890000) / 7398400 := by ring
  rw [hid] at hd
  have hquartic : 0 ≤ t ^ 4 := by positivity
  have hlower : (841481 / 4734976 : ℝ) ≤ (114688 * t ^ 4 - 1008119 * t ^ 2 + 2890000) / 7398400 :=
    by linarith only [hquartic, ht₂]
  linarith only [hd, hlower]

/-- A single normalized pair passes all of A's cap-two transfer conditions. -/
theorem controlA_cap_two_iff (p q : Polynomial ℝ) :
    IsCapTwoTransferFit controlA p q ↔ p = numeratorA 0 ∧ q = denominator 0 := by
  constructor
  · intro h
    obtain ⟨t, rfl, rfl⟩ := (controlA_interpolation_iff h.numeratorDegree h.denominatorDegree
      h.normalized).mp h.interpolates
    have ht := (denominator_pole_free_iff t).mp h.poleFree
    have hzero := controlA_parameter_eq_zero_of_boundary (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) h.boundary
    simp [hzero]
  · rintro ⟨rfl, rfl⟩
    refine ⟨quadratic_natDegree_le .., (denominator_natDegree 0).le, denominator_normalized 0,
      (interpolatesA_quadratic_iff ..).mpr ⟨rfl, rfl, rfl, rfl⟩,
      (denominator_pole_free_iff 0).mpr (by norm_num), ?_⟩
    intro z hz
    apply sub_nonneg.mp
    have hdefect := controlA_boundary_defect 0 hz
    norm_num at hdefect
    rw [hdefect]
    exact sq_nonneg _

/-- The accepted A transfer attains unit gain at the imaginary unit. -/
theorem controlA_tight :
    Complex.normSq (evalComplex (numeratorA 0) Complex.I /
      evalComplex (denominator 0) Complex.I) = 1 := by
  have hz : Complex.normSq Complex.I = 1 := by simp
  have heq : Complex.normSq (evalComplex (denominator 0) Complex.I) =
      Complex.normSq (evalComplex (numeratorA 0) Complex.I) := by
    apply sub_eq_zero.mp
    simpa using controlA_boundary_defect 0 hz
  have hq := (denominator_pole_free_iff 0).mpr (by norm_num)
  rw [Complex.normSq_div, ← heq, div_self (Complex.normSq_pos.mpr (hq _ hz.le)).ne']

/-- No real degree-at-most-two pair satisfies B's pole-free transfer conditions. -/
theorem controlB_no_cap_two (p q : Polynomial ℝ) : ¬ IsCapTwoTransferFit controlB p q := by
  intro h
  obtain ⟨t, rfl, rfl⟩ := (controlB_interpolation_iff h.numeratorDegree h.denominatorDegree
    h.normalized).mp h.interpolates
  have ht := (denominator_pole_free_iff t).mp h.poleFree
  exact controlB_boundary_impossible (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) h.boundary

end

section StateWitnesses

variable {K : Type*} [Field K]

/-- State update, output, and storage for A's two-state witness. -/
def stepA (x : K × K) (u : K) : K × K := (u - x.2 / 4, x.1)

def readA (x : K × K) : K := 3 * x.1 / 4

def storageA (x : K × K) : K := 3 / 4 * x.1 ^ 2 + 3 / 16 * x.2 ^ 2

def sampleStateA (z : K) : K × K := (1 / (1 + z ^ 2 / 4), z / (1 + z ^ 2 / 4))

/-- State update, output, and storage for B's three-state witness. -/
def stepB (x : K × K × K) (u : K) : K × K × K := (u, x.1, x.2.1)

def readB (x : K × K × K) : K := (69 * x.1 - 16 * x.2.2) / 85

def storageB (x : K × K × K) : K := x.1 ^ 2 + 16 / 85 * x.2.1 ^ 2 + 16 / 85 * x.2.2 ^ 2

def sampleStateB (z : K) : K × K × K := (1, z, z ^ 2)

theorem controlA_slack_square [CharZero K] (x : K × K) (u : K) :
    storageA x + u ^ 2 - storageA (stepA x u) - readA x ^ 2 = (3 * x.2 / 8 + u / 2) ^ 2 := by
  simp only [storageA, stepA, readA]
  ring

theorem controlB_slack_square [CharZero K] (x : K × K × K) (u : K) :
    storageB x + u ^ 2 - storageB (stepB x u) - readB x ^ 2 = 1104 / 7225 * (x.1 + x.2.2) ^ 2 := by
  simp only [storageB, stepB, readB]
  ring

theorem controlA_sample_equations [CharZero K] (row : ℚ × ℚ) (h : row ∈ controlA) :
    stepA ((row.1 : K) • sampleStateA (row.1 : K)) 1 = sampleStateA (row.1 : K) ∧
      readA ((row.1 : K) • sampleStateA (row.1 : K)) = (row.2 : K) := by
  simp only [controlA, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    norm_num [stepA, readA, sampleStateA, Prod.smul_mk, smul_eq_mul, Prod.ext_iff]

theorem controlB_sample_equations [CharZero K] (row : ℚ × ℚ) (h : row ∈ controlB) :
    stepB ((row.1 : K) • sampleStateB (row.1 : K)) 1 = sampleStateB (row.1 : K) ∧
      readB ((row.1 : K) • sampleStateB (row.1 : K)) = (row.2 : K) := by
  simp only [controlB, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    norm_num [stepB, readB, sampleStateB, Prod.smul_mk, smul_eq_mul, Prod.ext_iff]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem controlA_storage_pos (x : K × K) (hx : x ≠ 0) : 0 < storageA x := by
  unfold storageA
  by_cases h : x.1 = 0
  · have hn : x.2 ≠ 0 := fun h₂ => hx (Prod.ext h h₂)
    linarith only [sq_nonneg x.1, sq_pos_of_ne_zero hn]
  · linarith only [sq_pos_of_ne_zero h, sq_nonneg x.2]

theorem controlB_storage_pos (x : K × K × K) (hx : x ≠ 0) : 0 < storageB x := by
  unfold storageB
  by_cases h₁ : x.1 = 0
  · by_cases h₂ : x.2.1 = 0
    · have hn : x.2.2 ≠ 0 := fun h₃ => hx (Prod.ext h₁ (Prod.ext h₂ h₃))
      linarith only [sq_nonneg x.1, sq_nonneg x.2.1, sq_pos_of_ne_zero hn]
    · linarith only [sq_nonneg x.1, sq_pos_of_ne_zero h₂, sq_nonneg x.2.2]
  · linarith only [sq_pos_of_ne_zero h₁, sq_nonneg x.2.1, sq_nonneg x.2.2]

/-- A's update and output obey the one-step storage inequality. -/
theorem controlA_passive (x : K × K) (u : K) :
    storageA (stepA x u) + readA x ^ 2 ≤ storageA x + u ^ 2 := by
  have h := controlA_slack_square x u
  linarith only [h, sq_nonneg (3 * x.2 / 8 + u / 2)]

/-- B's three-state update and output obey the one-step storage inequality. -/
theorem controlB_passive (x : K × K × K) (u : K) :
    storageB (stepB x u) + readB x ^ 2 ≤ storageB x + u ^ 2 := by
  have h := controlB_slack_square x u
  have hn : 0 ≤ (1104 / 7225 : K) * (x.1 + x.2.2) ^ 2 := by positivity
  linarith only [h, hn]

end StateWitnesses

end Max.ScalarPassiveTwoStateControls
