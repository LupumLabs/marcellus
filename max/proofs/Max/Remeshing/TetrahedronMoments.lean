import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

/-! Lebesgue moments of the four barycentric coordinates of a tetrahedron. -/

namespace Max.TetrahedronMoments

open MeasureTheory Set
open scoped Nat

set_option autoImplicit false

noncomputable section

abbrev Point := ℝ × ℝ × ℝ

/-- The closed unit Cartesian tetrahedron. -/
def reference : Set Point :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1}

/-- A product of powers of the four barycentric coordinates, in vertex order
origin, x, y, z. -/
def monomial (a b c d : ℕ) (p : Point) : ℝ :=
  (1 - p.1 - p.2.1 - p.2.2) ^ a * p.1 ^ b * p.2.1 ^ c * p.2.2 ^ d

private theorem beta (t : ℝ) (a b : ℕ) :
    (∫ x in 0..t, (t - x) ^ a * x ^ b) =
      t ^ (a + b + 1) * ((a ! : ℝ) * b ! / (a + b + 1) !) := by
  induction a generalizing b with
  | zero =>
    simp only [pow_zero, one_mul, Nat.zero_add, Nat.factorial_zero,
      integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ]
    field_simp
    norm_num
  | succ a ih =>
    have sub (x : ℝ) : (t - x) ^ (a + 1) * x ^ b =
        t * ((t - x) ^ a * x ^ b) - (t - x) ^ a * x ^ (b + 1) := by
      rw [pow_succ, pow_succ x]; ring
    have cont (k : ℕ) : Continuous (fun x : ℝ => (t - x) ^ a * x ^ k) := by fun_prop
    simp_rw [sub]
    rw [intervalIntegral.integral_sub (((cont b).intervalIntegrable _ _).const_mul t)
      ((cont (b + 1)).intervalIntegrable _ _), intervalIntegral.integral_const_mul, ih b, ih (b + 1)]
    rw [show a + 1 + b + 1 = (a + b + 1) + 1 by omega,
      show a + (b + 1) + 1 = (a + b + 1) + 1 by omega,
      Nat.factorial_succ (a + b + 1), Nat.factorial_succ a, Nat.factorial_succ b,
      pow_succ t (a + b + 1)]
    push_cast
    field_simp
    ring

theorem reference_closed : IsClosed reference :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd.fst).inter
      ((isClosed_le continuous_const continuous_snd.snd).inter
        (isClosed_le ((continuous_fst.add continuous_snd.fst).add continuous_snd.snd)
          continuous_const)))

theorem reference_measurable : MeasurableSet reference := reference_closed.measurableSet

theorem reference_compact : IsCompact reference := by
  have box := isCompact_Icc (a := (0 : ℝ)) (b := 1)
  apply (box.prod (box.prod box)).of_isClosed_subset reference_closed
  intro p ⟨hx, hy, hz, hsum⟩
  exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩, hz, by linarith⟩

theorem integrableOn_reference {f : Point → ℝ} (hf : Continuous f) :
    IntegrableOn f reference := hf.continuousOn.integrableOn_compact reference_compact

/-- Split a set integral into integrals over its Cartesian sections. -/
private theorem integral_sections {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)]
    {s : Set (ℝ × E)} (hs : MeasurableSet s) {f : ℝ × E → ℝ} (hf : IntegrableOn f s)
    {base : Set ℝ} (hb : MeasurableSet base) {fiber : ℝ → Set E}
    (hm : ∀ x, MeasurableSet (fiber x))
    (mem : ∀ x q, (x, q) ∈ s ↔ x ∈ base ∧ q ∈ fiber x) :
    (∫ p in s, f p) = ∫ x in base, ∫ q in fiber x, f (x, q) := by
  rw [← integral_indicator hs, ← integral_indicator hb, Measure.volume_eq_prod,
    integral_prod _ ((integrable_indicator_iff hs).mpr hf)]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ base
  · rw [indicator_of_mem hx, ← integral_indicator (hm x)]
    apply integral_congr_ae (ae_of_all _ fun q => ?_)
    by_cases hq : q ∈ fiber x
    · rw [indicator_of_mem hq, indicator_of_mem ((mem x q).mpr ⟨hx, hq⟩)]
    · rw [indicator_of_notMem hq, indicator_of_notMem (fun h => hq ((mem x q).mp h).2)]
  · rw [indicator_of_notMem hx]
    have hzero (q : E) : s.indicator f (x, q) = 0 :=
      indicator_of_notMem (fun h => hx ((mem x q).mp h).1) _
    simp [hzero]

/-- Closed reference triangle of coordinate width `t`. -/
def triangle (t : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ t}

private theorem triangle_measurable (t : ℝ) : MeasurableSet (triangle t) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

/-- Cartesian sections of the reference triangle. -/
theorem integral_triangle (t : ℝ) (ht : 0 ≤ t)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ q in triangle t, f q) = ∫ y in 0..t, ∫ z in 0..t - y, f (y, z) := by
  have hi : IntegrableOn f (triangle t) := by
    apply (hf.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := 0) (b := t)).prod (isCompact_Icc (a := 0) (b := t)))).mono_set
    intro q ⟨hy, hz, hsum⟩
    exact ⟨⟨hy, by linarith⟩, hz, by linarith⟩
  rw [integral_sections (triangle_measurable t) hi (base := Icc 0 t) measurableSet_Icc
    (fiber := fun y => Icc 0 (t - y)) (fun _ => measurableSet_Icc) (by
      intro y z
      change (0 ≤ y ∧ 0 ≤ z ∧ y + z ≤ t) ↔ (_ ∧ _) ∧ _ ∧ _
      constructor <;> rintro ⟨h, k, l⟩
      · exact ⟨⟨h, by linarith⟩, k, by linarith⟩
      · exact ⟨h.1, k, by linarith⟩),
    intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  dsimp only
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (sub_nonneg.mpr hy.2)]

/-- Cartesian section limits for any continuous integrand on the closed tetrahedron. -/
theorem integral_reference {f : Point → ℝ} (hf : Continuous f) :
    (∫ p in reference, f p) =
      ∫ x in (0 : ℝ)..1, ∫ y in 0..1 - x, ∫ z in 0..1 - x - y, f (x, y, z) := by
  rw [integral_sections reference_measurable (integrableOn_reference hf)
    (base := Icc 0 1) measurableSet_Icc (fiber := fun x => triangle (1 - x))
    (fun x => triangle_measurable (1 - x)) (by
      intro x q
      change (0 ≤ x ∧ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ x + q.1 + q.2 ≤ 1) ↔
        (_ ∧ _) ∧ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1 - x
      constructor
      · rintro ⟨hx, hy, hz, h⟩
        exact ⟨⟨hx, by linarith⟩, hy, hz, by linarith⟩
      · rintro ⟨hx, hy, hz, h⟩
        exact ⟨hx.1, hy, hz, by linarith⟩),
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  exact integral_triangle (1 - x) (sub_nonneg.mpr hx.2) (hf.comp (continuous_const.prodMk continuous_id))

/-- The integral of every barycentric monomial, including the constant. -/
theorem integral_monomial (a b c d : ℕ) :
    (∫ p in reference, monomial a b c d p) =
      (a ! : ℝ) * b ! * c ! * d ! / (3 + a + b + c + d) ! := by
  let factor (i j : ℕ) : ℝ := (i ! : ℝ) * j ! / Nat.factorial (i + j + 1)
  let m := a + d + 1
  let n := m + c + 1
  have inner (x y : ℝ) :
      (∫ z in 0..1 - x - y, monomial a b c d (x, y, z)) =
        (x ^ b * factor a d) * ((1 - x - y) ^ m * y ^ c) := by
    calc
      _ = ∫ z in 0..1 - x - y, (x ^ b * y ^ c) * ((1 - x - y - z) ^ a * z ^ d) := by
        apply intervalIntegral.integral_congr
        intro z _
        unfold monomial
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, beta]; dsimp [factor, m]; ring
  have middle (x : ℝ) :
      (∫ y in 0..1 - x, (x ^ b * factor a d) * ((1 - x - y) ^ m * y ^ c)) =
        (factor a d * factor m c) * ((1 - x) ^ n * x ^ b) := by
    rw [intervalIntegral.integral_const_mul, beta]
    dsimp [factor, n]
    ring
  rw [integral_reference (f := monomial a b c d) (by unfold monomial; fun_prop)]
  simp_rw [inner, middle]
  rw [intervalIntegral.integral_const_mul, beta, one_pow, one_mul]
  dsimp [factor, m, n]
  rw [show a + d + 1 + c + 1 + b + 1 = 3 + a + b + c + d by omega]
  field_simp

/-- Four barycentric coordinates in the same order as the monomial exponents. -/
def barycentric (p : Point) : Fin 4 → ℝ := ![1 - p.1 - p.2.1 - p.2.2, p.1, p.2.1, p.2.2]

theorem continuous_barycentric : Continuous barycentric := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [barycentric, Matrix.cons_val] <;> fun_prop

theorem integrableOn_polynomial (P : MvPolynomial (Fin 4) ℝ) :
    IntegrableOn (fun p => MvPolynomial.eval (barycentric p) P) reference :=
  integrableOn_reference (P.continuous_eval.comp continuous_barycentric)

/-- The coefficient assigned to one multi-index in the reference moment functional. -/
def referenceMoment (e : Fin 4 →₀ ℕ) : ℝ :=
  ((e 0).factorial : ℝ) * (e 1).factorial * (e 2).factorial * (e 3).factorial /
    (e 0 + e 1 + e 2 + e 3 + 3).factorial

/-- Evaluation and Lebesgue integration give the finite coefficient sum of factorial moments. -/
theorem integral_polynomial (P : MvPolynomial (Fin 4) ℝ) :
    (∫ p in reference, MvPolynomial.eval (barycentric p) P) =
      Finsupp.linearCombination ℝ referenceMoment P := by
  have evaluate (p : Point) : MvPolynomial.eval (barycentric p) P =
      ∑ e ∈ P.support, P.coeff e * monomial (e 0) (e 1) (e 2) (e 3) p := by
    rw [MvPolynomial.eval_eq']
    simp only [Fin.prod_univ_four]
    rfl
  simp_rw [evaluate]
  rw [integral_finsetSum _ (fun e _ =>
    integrableOn_reference (f := fun p => P.coeff e * monomial (e 0) (e 1) (e 2) (e 3) p)
      (by unfold monomial; fun_prop)), Finsupp.linearCombination_apply]
  change _ = ∑ e ∈ P.support, P.coeff e * referenceMoment e
  apply Finset.sum_congr rfl
  intro e _
  rw [integral_const_mul, integral_monomial, referenceMoment]
  rw [show 3 + e 0 + e 1 + e 2 + e 3 = e 0 + e 1 + e 2 + e 3 + 3 by omega]

/-- Integration over an affine image uses the absolute determinant of its linear part. -/
theorem integral_affine_image (A : Point ≃L[ℝ] Point) (o : Point) (f : Point → ℝ) :
    (∫ q in (fun p => A p + o) '' reference, f q) =
      |A.toContinuousLinearMap.det| * ∫ p in reference, f (A p + o) := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  letI : (volume : Measure Point).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (f := fun p => A p + o) reference_measurable
    (f' := fun _ => A.toContinuousLinearMap) (fun x _ =>
      (A.toContinuousLinearMap.hasFDerivAt.add_const o).hasFDerivWithinAt)
    (fun _ _ _ _ h => A.injective (add_right_cancel h)) f]
  simp only [smul_eq_mul, integral_const_mul]

/-- Physical barycentric moments for a nonsingular tetrahedral chart. -/
theorem integral_affine_monomial (A : Point ≃L[ℝ] Point) (o : Point) (a b c d : ℕ) :
    (∫ q in (fun p => A p + o) '' reference, monomial a b c d (A.symm (q - o))) =
      |A.toContinuousLinearMap.det| *
        ((a ! : ℝ) * b ! * c ! * d ! / (3 + a + b + c + d) !) := by
  rw [integral_affine_image]
  simp only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply, integral_monomial]

end

end Max.TetrahedronMoments

/-- info: 'Max.TetrahedronMoments.integral_monomial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TetrahedronMoments.integral_monomial

/-- info: 'Max.TetrahedronMoments.integral_affine_monomial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TetrahedronMoments.integral_affine_monomial

/-- info: 'Max.TetrahedronMoments.integral_polynomial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TetrahedronMoments.integral_polynomial
