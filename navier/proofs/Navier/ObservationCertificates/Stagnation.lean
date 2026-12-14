import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Two polynomial planar velocity fields with the same boundary velocity and different
interior stagnation counts on the unit disk. -/

namespace Navier.ObservationCertificates.Stagnation

open Set
open scoped BigOperators ContDiff

noncomputable section

abbrev Plane := ℝ × ℝ

def radiusSq (p : Plane) : ℝ := p.1 ^ 2 + p.2 ^ 2

private def diskSlack (p : Plane) : ℝ := 1 - radiusSq p

def baseStream (p : Plane) : ℝ := radiusSq p / 2

def perturbedStream (p : Plane) : ℝ := baseStream p + p.1 * diskSlack p ^ 2

private def streamX (p : Plane) : ℝ := p.1 + diskSlack p ^ 2 - 4 * p.1 ^ 2 * diskSlack p

private def streamY (p : Plane) : ℝ := p.2 * (1 - 4 * p.1 * diskSlack p)

def baseVelocity (p : Plane) : Plane := (p.2, -p.1)

def perturbedVelocity (p : Plane) : Plane := (streamY p, -streamX p)

theorem perturbedVelocity_apply (p : Plane) :
    perturbedVelocity p = (p.2 * (1 - 4 * p.1 * (1 - radiusSq p)),
      -(p.1 + (1 - radiusSq p) ^ 2 - 4 * p.1 ^ 2 * (1 - radiusSq p))) := rfl

theorem baseVelocity_smooth : ContDiff ℝ ∞ baseVelocity := by
  unfold baseVelocity
  fun_prop

theorem perturbedVelocity_smooth : ContDiff ℝ ∞ perturbedVelocity := by
  unfold perturbedVelocity streamX streamY diskSlack radiusSq
  fun_prop

private abbrev projX : Plane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ

private abbrev projY : Plane →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem hasFDerivAt_diskSlack (p : Plane) :
    HasFDerivAt diskSlack ((-2 * p.1) • projX + (-2 * p.2) • projY) p := by
  have hx : HasFDerivAt Prod.fst projX p := hasFDerivAt_fst
  have hy : HasFDerivAt Prod.snd projY p := hasFDerivAt_snd
  refine (((hx.pow 2).add (hy.pow 2)).const_sub 1).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro q
  simp [projX, projY, nsmul_eq_mul]
  ring

private theorem hasFDerivAt_baseStream (p : Plane) :
    HasFDerivAt baseStream (p.1 • projX + p.2 • projY) p := by
  have hx : HasFDerivAt Prod.fst projX p := hasFDerivAt_fst
  have hy : HasFDerivAt Prod.snd projY p := hasFDerivAt_snd
  change HasFDerivAt (fun q : Plane => (q.1 ^ 2 + q.2 ^ 2) / 2) _ p
  simp_rw [div_eq_mul_inv]
  refine (((hx.pow 2).add (hy.pow 2)).mul_const ((2 : ℝ)⁻¹)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro q
  simp [projX, projY, nsmul_eq_mul]
  ring

private theorem hasFDerivAt_perturbedStream (p : Plane) :
    HasFDerivAt perturbedStream (streamX p • projX + streamY p • projY) p := by
  have hx : HasFDerivAt Prod.fst projX p := hasFDerivAt_fst
  refine ((hasFDerivAt_baseStream p).add (hx.mul ((hasFDerivAt_diskSlack p).pow 2))).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro q
  simp [streamX, streamY, projX, projY, nsmul_eq_mul]
  ring

/-- Rotate the two coordinate derivatives of a stream function clockwise. -/
def streamVelocity (ψ : Plane → ℝ) (p : Plane) : Plane :=
  (fderiv ℝ ψ p (0, 1), -fderiv ℝ ψ p (1, 0))

theorem baseVelocity_from_stream (p : Plane) : baseVelocity p = streamVelocity baseStream p := by
  simp [baseVelocity, streamVelocity, (hasFDerivAt_baseStream p).fderiv, projX, projY]

theorem perturbedVelocity_from_stream (p : Plane) :
    perturbedVelocity p = streamVelocity perturbedStream p := by
  simp [perturbedVelocity, streamVelocity, (hasFDerivAt_perturbedStream p).fderiv, projX, projY]

private def streamXX (p : Plane) : ℝ := 1 - 12 * p.1 * diskSlack p + 8 * p.1 ^ 3

private def streamXY (p : Plane) : ℝ := -4 * p.2 * diskSlack p + 8 * p.1 ^ 2 * p.2

private def streamYY (p : Plane) : ℝ := 1 - 4 * p.1 * diskSlack p + 8 * p.1 * p.2 ^ 2

private theorem hasFDerivAt_streamX (p : Plane) :
    HasFDerivAt streamX (streamXX p • projX + streamXY p • projY) p := by
  have hx : HasFDerivAt Prod.fst projX p := hasFDerivAt_fst
  have hs := hasFDerivAt_diskSlack p
  refine ((hx.add (hs.pow 2)).sub (((hx.pow 2).const_mul 4).mul hs)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro q
  simp [streamXX, streamXY, projX, projY, nsmul_eq_mul]
  ring

private theorem hasFDerivAt_streamY (p : Plane) :
    HasFDerivAt streamY (streamXY p • projX + streamYY p • projY) p := by
  have hx : HasFDerivAt Prod.fst projX p := hasFDerivAt_fst
  have hy : HasFDerivAt Prod.snd projY p := hasFDerivAt_snd
  have hs := hasFDerivAt_diskSlack p
  refine (hy.mul (((hx.const_mul 4).mul hs).const_sub 1)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro q
  simp [streamXY, streamYY, projX, projY]
  ring

private theorem hasFDerivAt_baseVelocity (p : Plane) :
    HasFDerivAt baseVelocity (projY.prod (-projX)) p := by
  have hx : HasFDerivAt Prod.fst projX p := hasFDerivAt_fst
  have hy : HasFDerivAt Prod.snd projY p := hasFDerivAt_snd
  exact hy.prodMk hx.neg

private theorem hasFDerivAt_perturbedVelocity (p : Plane) :
    HasFDerivAt perturbedVelocity
      ((streamXY p • projX + streamYY p • projY).prod
        (-(streamXX p • projX + streamXY p • projY))) p :=
  (hasFDerivAt_streamY p).prodMk (hasFDerivAt_streamX p).neg

def divergence (v : Plane → Plane) (p : Plane) : ℝ :=
  (fderiv ℝ v p (1, 0)).1 + (fderiv ℝ v p (0, 1)).2

def jacobianDet (v : Plane → Plane) (p : Plane) : ℝ :=
  let dx := fderiv ℝ v p (1, 0)
  let dy := fderiv ℝ v p (0, 1)
  dx.1 * dy.2 - dy.1 * dx.2

theorem baseVelocity_divergence (p : Plane) : divergence baseVelocity p = 0 := by
  simp [divergence, (hasFDerivAt_baseVelocity p).fderiv, projX, projY]

theorem perturbedVelocity_divergence (p : Plane) : divergence perturbedVelocity p = 0 := by
  simp [divergence, (hasFDerivAt_perturbedVelocity p).fderiv, projX, projY]

theorem baseVelocity_jacobianDet (p : Plane) : jacobianDet baseVelocity p = 1 := by
  norm_num [jacobianDet, (hasFDerivAt_baseVelocity p).fderiv, projX, projY]

private theorem perturbedVelocity_jacobianDet (p : Plane) :
    jacobianDet perturbedVelocity p = streamXX p * streamYY p - streamXY p ^ 2 := by
  simp [jacobianDet, (hasFDerivAt_perturbedVelocity p).fderiv, projX, projY]
  ring

theorem boundary_velocity_eq (p : Plane) (boundary : radiusSq p = 1) :
    baseVelocity p = perturbedVelocity p := by
  simp [baseVelocity, perturbedVelocity, streamX, streamY, diskSlack, boundary]

def interiorZeros (v : Plane → Plane) : Set Plane := {p | radiusSq p < 1 ∧ v p = 0}

private theorem baseVelocity_eq_zero_iff {p : Plane} : baseVelocity p = 0 ↔ p = (0, 0) := by
  rcases p with ⟨x, y⟩
  change (y, -x) = (0, 0) ↔ (x, y) = (0, 0)
  simp [and_comm]

theorem boundary_velocity_ne_zero (p : Plane) (boundary : radiusSq p = 1) :
    baseVelocity p ≠ 0 ∧ perturbedVelocity p ≠ 0 := by
  have h : baseVelocity p ≠ 0 := by
    intro hz
    rw [baseVelocity_eq_zero_iff] at hz
    norm_num [hz, radiusSq] at boundary
  exact ⟨h, boundary_velocity_eq p boundary ▸ h⟩

theorem base_interior_zeros : interiorZeros baseVelocity = {(0, 0)} := by
  ext p
  change radiusSq p < 1 ∧ baseVelocity p = 0 ↔ p = (0, 0)
  rw [baseVelocity_eq_zero_iff]
  constructor
  · exact And.right
  · rintro rfl
    norm_num [radiusSq]

open Polynomial

/-- On the horizontal diameter the perturbed horizontal stream derivative is this quartic. -/
def axisPolynomial : Polynomial ℝ := C 5 * X ^ 4 - C 6 * X ^ 2 + X + 1

theorem axisPolynomial_eval (x : ℝ) : axisPolynomial.eval x = 5 * x ^ 4 - 6 * x ^ 2 + x + 1 := by
  simp [axisPolynomial]

private theorem streamX_axis (x : ℝ) : streamX (x, 0) = axisPolynomial.eval x := by
  rw [axisPolynomial_eval]
  simp [streamX, diskSlack, radiusSq]
  ring

private theorem perturbedVelocity_eq_zero_iff {p : Plane} :
    perturbedVelocity p = 0 ↔ streamX p = 0 ∧ streamY p = 0 := by
  change (streamY p, -streamX p) = (0, 0) ↔ _
  simp [and_comm]

private theorem ordinate_eq_zero {x y : ℝ} (inside : radiusSq (x, y) < 1)
    (hx : streamX (x, y) = 0) (hy : streamY (x, y) = 0) : y = 0 := by
  by_contra hyne
  have hscale : 1 - 4 * x * diskSlack (x, y) = 0 := (mul_eq_zero.mp hy).resolve_left hyne
  have hunit : 4 * x * diskSlack (x, y) = 1 := by linarith
  have hslack : 0 < diskSlack (x, y) := sub_pos.mpr inside
  have hcalc : 4 * x * streamX (x, y) = diskSlack (x, y) := by
    calc
      _ = 4 * x ^ 2 * (1 - 4 * x * diskSlack (x, y)) +
            diskSlack (x, y) * (4 * x * diskSlack (x, y)) := by simp [streamX]; ring
      _ = _ := by simp [hunit]
  rw [hx, mul_zero] at hcalc
  exact (ne_of_gt hslack) hcalc.symm

/-- Every stagnation point in the open disk is on the horizontal diameter and solves the quartic. -/
theorem mem_perturbed_interior_zeros_iff {x y : ℝ} :
    (x, y) ∈ interiorZeros perturbedVelocity ↔
      x ∈ Ioo (-1 : ℝ) 1 ∧ y = 0 ∧ axisPolynomial.eval x = 0 := by
  change radiusSq (x, y) < 1 ∧ perturbedVelocity (x, y) = 0 ↔ _
  rw [perturbedVelocity_eq_zero_iff]
  constructor
  · rintro ⟨inside, hx, hy⟩
    have hyzero := ordinate_eq_zero inside hx hy
    subst y
    have xSq : x ^ 2 < 1 := by simpa [radiusSq] using inside
    exact ⟨abs_lt.mp ((sq_lt_one_iff_abs_lt_one x).mp xSq), rfl, streamX_axis x ▸ hx⟩
  · rintro ⟨inside, rfl, hx⟩
    have xSq := (sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr inside)
    exact ⟨by simpa [radiusSq] using xSq, (streamX_axis x).trans hx, by simp [streamY]⟩

private theorem axisPolynomial_coeff_four : axisPolynomial.coeff 4 = 5 := by
  norm_num [axisPolynomial, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]

private theorem axisPolynomial_natDegree : axisPolynomial.natDegree = 4 := by
  have hf : (C (5 : ℝ) * X ^ 4).natDegree ≤ 4 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  have hs : (C (6 : ℝ) * X ^ 2).natDegree ≤ 4 :=
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by decide))
  have hx : (X : Polynomial ℝ).natDegree ≤ 4 := natDegree_X_le.trans (by decide)
  have hdiff := (natDegree_sub_le _ _).trans (max_le hf hs)
  have hsum := (natDegree_add_le _ _).trans (max_le hdiff hx)
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold axisPolynomial
    exact (natDegree_add_le _ _).trans (max_le hsum (by simp))
  · rw [axisPolynomial_coeff_four]
    norm_num

private theorem axisPolynomial_ne_zero : axisPolynomial ≠ 0 := by
  intro h
  have hc := axisPolynomial_coeff_four
  rw [h, coeff_zero] at hc
  norm_num at hc

private theorem exists_axis_root_between {a b : ℝ} (hab : a < b)
    (signs : (axisPolynomial.eval a < 0 ∧ 0 < axisPolynomial.eval b) ∨
      (axisPolynomial.eval b < 0 ∧ 0 < axisPolynomial.eval a)) :
    ∃ r ∈ Ioo a b, axisPolynomial.eval r = 0 := by
  have hcont : Continuous fun x => axisPolynomial.eval x := by
    simp_rw [axisPolynomial_eval]
    fun_prop
  have hzero : 0 ∈ (fun x => axisPolynomial.eval x) '' Icc a b := by
    rcases signs with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact intermediate_value_Icc hab.le hcont.continuousOn ⟨ha.le, hb.le⟩
    · exact intermediate_value_Icc' hab.le hcont.continuousOn ⟨hb.le, ha.le⟩
  obtain ⟨r, ⟨har, hrb⟩, hr⟩ := hzero
  have ha : axisPolynomial.eval a ≠ 0 := signs.elim (fun h => h.1.ne) (fun h => h.2.ne')
  have hb : axisPolynomial.eval b ≠ 0 := signs.elim (fun h => h.2.ne') (fun h => h.1.ne)
  exact ⟨r, ⟨har.lt_of_ne (fun h => ha (h ▸ hr)), hrb.lt_of_ne (fun h => hb (h ▸ hr))⟩, hr⟩

private theorem axisPolynomial_factorization :
    ∃ a b c d : ℝ, a ∈ Ioo (-2 : ℝ) (-1) ∧ b ∈ Ioo (-1 : ℝ) 0 ∧
      c ∈ Ioo (1 / 2 : ℝ) (3 / 4) ∧ d ∈ Ioo (3 / 4 : ℝ) 1 ∧
      axisPolynomial = C 5 * (X - C a) * (X - C b) * (X - C c) * (X - C d) := by
  obtain ⟨a, ha, har⟩ := exists_axis_root_between (a := -2) (b := -1)
    (by norm_num) (by norm_num [axisPolynomial_eval])
  obtain ⟨b, hb, hbr⟩ := exists_axis_root_between (a := -1) (b := 0)
    (by norm_num) (by norm_num [axisPolynomial_eval])
  obtain ⟨c, hc, hcr⟩ := exists_axis_root_between (a := 1 / 2) (b := 3 / 4)
    (by norm_num) (by norm_num [axisPolynomial_eval])
  obtain ⟨d, hd, hdr⟩ := exists_axis_root_between (a := 3 / 4) (b := 1)
    (by norm_num) (by norm_num [axisPolynomial_eval])
  have hab := ha.2.trans hb.1
  have hbc : b < c := hb.2.trans (by linarith [hc.1])
  have hcd := hc.2.trans hd.1
  have ha_notMem : a ∉ ({b, c, d} : Finset ℝ) := by
    simp [hab.ne, (hab.trans hbc).ne, (hab.trans (hbc.trans hcd)).ne]
  have hb_notMem : b ∉ ({c, d} : Finset ℝ) := by simp [hbc.ne, (hbc.trans hcd).ne]
  have hc_notMem : c ∉ ({d} : Finset ℝ) := by simp [hcd.ne]
  let roots : Finset ℝ := {a, b, c, d}
  have hcard : roots.card = 4 := by
    dsimp only [roots]
    rw [Finset.card_insert_of_notMem ha_notMem, Finset.card_insert_of_notMem hb_notMem,
      Finset.card_insert_of_notMem hc_notMem, Finset.card_singleton]
  have hreval (x : ℝ) (hx : x ∈ roots) : axisPolynomial.eval x = 0 := by
    simp only [roots, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hroots : axisPolynomial.roots = roots.val :=
    roots_eq_of_natDegree_le_card_of_ne_zero hreval
      (by rw [axisPolynomial_natDegree, hcard]) axisPolynomial_ne_zero
  have hfull : axisPolynomial.roots.card = axisPolynomial.natDegree := by
    rw [hroots, ← Finset.card, hcard, axisPolynomial_natDegree]
  have hlead : axisPolynomial.leadingCoeff = 5 := by
    rw [leadingCoeff, axisPolynomial_natDegree, axisPolynomial_coeff_four]
  have hfactor := (C_leadingCoeff_mul_prod_multiset_X_sub_C hfull).symm
  rw [hroots, hlead] at hfactor
  change axisPolynomial = C 5 * ∏ x ∈ roots, (X - C x) at hfactor
  dsimp only [roots] at hfactor
  rw [Finset.prod_insert ha_notMem, Finset.prod_insert hb_notMem,
    Finset.prod_insert hc_notMem, Finset.prod_singleton] at hfactor
  exact ⟨a, b, c, d, ha, hb, hc, hd, by simpa only [mul_assoc] using hfactor⟩

private theorem axisPolynomial_derivative_eval (x : ℝ) :
    axisPolynomial.derivative.eval x = streamXX (x, 0) := by
  simp [axisPolynomial, derivative_add, derivative_sub, derivative_mul, derivative_pow,
    streamXX, diskSlack, radiusSq]
  ring

private theorem streamYY_axis {x : ℝ} (hne : x ≠ 0) (hroot : axisPolynomial.eval x = 0) :
    streamYY (x, 0) = -((1 - x ^ 2) ^ 2) / x := by
  apply (eq_div_iff hne).mpr
  have hx := (streamX_axis x).trans hroot
  simp [streamX, diskSlack, radiusSq] at hx
  simp [streamYY, diskSlack, radiusSq]
  nlinarith only [hx]

private theorem perturbedVelocity_jacobianDet_axis (x : ℝ) :
    jacobianDet perturbedVelocity (x, 0) = streamXX (x, 0) * streamYY (x, 0) := by
  simp [perturbedVelocity_jacobianDet, streamXY]

/-- The three interior zeros are isolated by disjoint intervals and have signs `+,+,−`
in the order of their first coordinates. -/
theorem perturbed_interior_zeros_and_signs :
    ∃ b c d : ℝ, b ∈ Ioo (-1 : ℝ) 0 ∧ c ∈ Ioo (1 / 2 : ℝ) (3 / 4) ∧
      d ∈ Ioo (3 / 4 : ℝ) 1 ∧ interiorZeros perturbedVelocity = {(b, 0), (c, 0), (d, 0)} ∧
      0 < jacobianDet perturbedVelocity (b, 0) ∧ 0 < jacobianDet perturbedVelocity (c, 0) ∧
      jacobianDet perturbedVelocity (d, 0) < 0 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, factor⟩ := axisPolynomial_factorization
  have hab := ha.2.trans hb.1
  have hbc : b < c := hb.2.trans (by linarith [hc.1])
  have hcd := hc.2.trans hd.1
  have hbInside : b ∈ Ioo (-1 : ℝ) 1 := ⟨hb.1, hb.2.trans zero_lt_one⟩
  have hcInside : c ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hdInside : d ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hd.1], hd.2⟩
  have roots_iff (x : ℝ) : axisPolynomial.eval x = 0 ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
    rw [factor]
    simp [mul_eq_zero, sub_eq_zero, or_assoc]
  have hzeros : interiorZeros perturbedVelocity = {(b, 0), (c, 0), (d, 0)} := by
    ext p
    rcases p with ⟨x, y⟩
    rw [mem_perturbed_interior_zeros_iff, roots_iff x]
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hInside, rfl, rfl | rfl | rfl | rfl⟩
      · exact False.elim ((not_lt_of_gt ha.2) hInside.1)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hbInside, rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨hcInside, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hdInside, rfl, Or.inr (Or.inr (Or.inr rfl))⟩
  have hbDeriv : streamXX (b, 0) = 5 * (b - a) * (b - c) * (b - d) := by
    rw [← axisPolynomial_derivative_eval, factor]
    simp [derivative_mul, derivative_sub]
  have hcDeriv : streamXX (c, 0) = 5 * (c - a) * (c - b) * (c - d) := by
    rw [← axisPolynomial_derivative_eval, factor]
    simp [derivative_mul, derivative_sub]
  have hdDeriv : streamXX (d, 0) = 5 * (d - a) * (d - b) * (d - c) := by
    rw [← axisPolynomial_derivative_eval, factor]
    simp [derivative_mul, derivative_sub]
  have hbXX : 0 < streamXX (b, 0) := by
    rw [hbDeriv]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.mpr hab))
      (sub_neg.mpr hbc)) (sub_neg.mpr (hbc.trans hcd))
  have hcXX : streamXX (c, 0) < 0 := by
    rw [hcDeriv]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) (sub_pos.mpr (hab.trans hbc)))
      (sub_pos.mpr hbc)) (sub_neg.mpr hcd)
  have hdXX : 0 < streamXX (d, 0) := by
    rw [hdDeriv]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr (hab.trans (hbc.trans hcd))))
      (sub_pos.mpr (hbc.trans hcd))) (sub_pos.mpr hcd)
  have hnum {x : ℝ} (inside : x ∈ Ioo (-1 : ℝ) 1) : -((1 - x ^ 2) ^ 2) < 0 :=
    neg_neg_of_pos (pow_pos (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr inside))) 2)
  have hcPositive : 0 < c := by linarith [hc.1]
  have hdPositive : 0 < d := by linarith [hd.1]
  have hbYY : 0 < streamYY (b, 0) := by
    rw [streamYY_axis hb.2.ne ((roots_iff b).mpr (Or.inr (Or.inl rfl)))]
    exact div_pos_of_neg_of_neg (hnum hbInside) hb.2
  have hcYY : streamYY (c, 0) < 0 := by
    rw [streamYY_axis hcPositive.ne' ((roots_iff c).mpr (Or.inr (Or.inr (Or.inl rfl))))]
    exact div_neg_of_neg_of_pos (hnum hcInside) hcPositive
  have hdYY : streamYY (d, 0) < 0 := by
    rw [streamYY_axis hdPositive.ne' ((roots_iff d).mpr (Or.inr (Or.inr (Or.inr rfl))))]
    exact div_neg_of_neg_of_pos (hnum hdInside) hdPositive
  refine ⟨b, c, d, hb, hc, hd, hzeros, ?_, ?_, ?_⟩
  · rw [perturbedVelocity_jacobianDet_axis]
    exact mul_pos hbXX hbYY
  · rw [perturbedVelocity_jacobianDet_axis]
    exact mul_pos_of_neg_of_neg hcXX hcYY
  · rw [perturbedVelocity_jacobianDet_axis]
    exact mul_neg_of_pos_of_neg hdXX hdYY

theorem base_interior_zeros_finite : (interiorZeros baseVelocity).Finite := by
  rw [base_interior_zeros]
  simp

theorem perturbed_interior_zeros_finite : (interiorZeros perturbedVelocity).Finite := by
  obtain ⟨b, c, d, _, _, _, hzeros, _, _, _⟩ := perturbed_interior_zeros_and_signs
  rw [hzeros]
  simp

/-- Every member of a finite interior zero set is isolated among all zeros of the field. -/
theorem interior_zero_is_isolated {v : Plane → Plane} (finiteZeros : (interiorZeros v).Finite)
    {p : Plane} (hp : p ∈ interiorZeros v) :
    ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, v q = 0 → q = p := by
  let U : Set Plane := {q | radiusSq q < 1} \ (interiorZeros v \ {p})
  have hOpenDisk : IsOpen {q : Plane | radiusSq q < 1} :=
    isOpen_lt (by unfold radiusSq; fun_prop) continuous_const
  have hclosed : IsClosed (interiorZeros v \ {p}) := (finiteZeros.subset sdiff_subset).isClosed
  refine ⟨U, hOpenDisk.sdiff hclosed, ⟨hp.1, by simp⟩, ?_⟩
  intro q hq hv
  by_contra hne
  exact hq.2 ⟨⟨hq.1, hv⟩, hne⟩

def determinantSign (d : ℝ) : ℤ := if 0 < d then 1 else if d < 0 then -1 else 0

/-- Sum the Jacobian determinant signs on the finite interior zero set. -/
def interiorDeterminantSignSum (v : Plane → Plane) (finiteZeros : (interiorZeros v).Finite) : ℤ :=
  ∑ p ∈ finiteZeros.toFinset, determinantSign (jacobianDet v p)

/-- A common sign on a cover of the interior zeros makes the finite signed sum the
common sign times the unsigned count. -/
theorem interior_signed_sum_of_uniform_sign {v : Plane → Plane}
    (finiteZeros : (interiorZeros v).Finite) {cover : Set Plane}
    (covers : interiorZeros v ⊆ cover) {sign : ℤ}
    (uniform : ∀ p ∈ cover, determinantSign (jacobianDet v p) = sign) :
    interiorDeterminantSignSum v finiteZeros = sign * (interiorZeros v).ncard := by
  rw [interiorDeterminantSignSum, Set.ncard_eq_toFinset_card _ finiteZeros]
  calc
    ∑ p ∈ finiteZeros.toFinset, determinantSign (jacobianDet v p) =
        ∑ _p ∈ finiteZeros.toFinset, sign := by
      apply Finset.sum_congr rfl
      intro p hp
      exact uniform p (covers (finiteZeros.mem_toFinset.mp hp))
    _ = _ := by simp [mul_comm]

theorem interior_count_eq_signed_sum_of_positive {v : Plane → Plane}
    (finiteZeros : (interiorZeros v).Finite) {cover : Set Plane}
    (covers : interiorZeros v ⊆ cover) (positive : ∀ p ∈ cover, 0 < jacobianDet v p) :
    (interiorZeros v).ncard = interiorDeterminantSignSum v finiteZeros := by
  simpa using (interior_signed_sum_of_uniform_sign finiteZeros covers (sign := 1)
    (fun p hp => by simp [determinantSign, positive p hp])).symm

/-- Equal boundary velocities and equal finite signed sums can accompany distinct
unsigned interior stagnation counts. -/
theorem same_boundary_different_interior_counts :
    (∀ p, radiusSq p = 1 → baseVelocity p = perturbedVelocity p) ∧
      (interiorZeros baseVelocity).ncard = 1 ∧ (interiorZeros perturbedVelocity).ncard = 3 ∧
      interiorDeterminantSignSum baseVelocity base_interior_zeros_finite = 1 ∧
      interiorDeterminantSignSum perturbedVelocity perturbed_interior_zeros_finite = 1 := by
  classical
  obtain ⟨b, c, d, hb, hc, hd, hzeros, hbDet, hcDet, hdDet⟩ := perturbed_interior_zeros_and_signs
  have hbc : b < c := hb.2.trans (by linarith [hc.1])
  have hcd := hc.2.trans hd.1
  have hbNotMem : (b, 0) ∉ ({(c, 0), (d, 0)} : Finset Plane) := by
    simp [hbc.ne, (hbc.trans hcd).ne]
  have hcNotMem : (c, 0) ∉ ({(d, 0)} : Finset Plane) := by simp [hcd.ne]
  have hBase : base_interior_zeros_finite.toFinset = {(0, 0)} := by
    ext p
    rw [base_interior_zeros_finite.mem_toFinset, base_interior_zeros]
    simp only [Set.mem_singleton_iff, Finset.mem_singleton]
  have hPerturbed : perturbed_interior_zeros_finite.toFinset = {(b, 0), (c, 0), (d, 0)} := by
    ext p
    simp [hzeros]
  refine ⟨boundary_velocity_eq, by simp [base_interior_zeros], ?_, ?_, ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ perturbed_interior_zeros_finite, hPerturbed,
      Finset.card_insert_of_notMem hbNotMem, Finset.card_insert_of_notMem hcNotMem,
      Finset.card_singleton]
  · norm_num [interiorDeterminantSignSum, hBase, determinantSign, baseVelocity_jacobianDet]
  · rw [interiorDeterminantSignSum, hPerturbed, Finset.sum_insert hbNotMem,
      Finset.sum_insert hcNotMem, Finset.sum_singleton]
    norm_num [determinantSign, hbDet, hcDet, hdDet, not_lt_of_gt hdDet]

end
end Navier.ObservationCertificates.Stagnation
