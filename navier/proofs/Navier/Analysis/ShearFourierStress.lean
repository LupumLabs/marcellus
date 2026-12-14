import Navier.Analysis.ShearFourierConvection

/-!
# Sector stress on the full energy space

The test field lives on the streamwise-independent lattice. The competitor
has three frequency coordinates. Shifting by a test frequency preserves each
streamwise slice and permutes the full energy sum.
-/

namespace Navier.Shear.Nonlinear.Fourier

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T : ℝ}

/-- Weak convection with the derivative on the test field. The sign comes
from skew symmetry of the forward convection form. -/
def stressTerm (x : ℤ × ℤ × ℤ → Vec) (y : Series T) (t : Set.Icc (0 : ℝ) T)
    (k : K) (l : ℤ × ℤ × ℤ) : ℂ :=
  ⟪x (l + (0,k)), (Complex.I * pair (freq k) (x l)) • coeff k y t⟫_ℂ

/-- The factor one half matches the energy normalization of signed modes. -/
def stress (x : ℤ × ℤ × ℤ → Vec) (y : Series T) (t : Set.Icc (0 : ℝ) T) : ℝ :=
  (∑' k, ∑' l, stressTerm x y t k l).re / 2

private def major (x : ℤ × ℤ × ℤ → Vec) (y : Series T) (k : K) (l : ℤ × ℤ × ℤ) : ℝ :=
  ‖y k‖ * ((‖x (l + (0,k))‖^2 + ‖x l‖^2) / 2)

/-- A time-independent bound. The two translated square sums have equal mass. -/
private theorem term_bound (x : ℤ × ℤ × ℤ → Vec) (y : Series T)
    (t : Set.Icc (0 : ℝ) T) (k : K) (l : ℤ × ℤ × ℤ) :
    ‖stressTerm x y t k l‖ ≤ major x y k l := by
  unfold stressTerm major
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul]
  calc
    _ ≤ ‖x (l + (0,k))‖ * ((wt k * ‖x l‖) * ‖coeff k y‖) := by
      have := wt_pos k
      gcongr
      · exact (pair_le _ _).trans (mul_le_mul_of_nonneg_right (freq_le k) (norm_nonneg _))
      · exact ContinuousMap.norm_coe_le_norm _ _
    _ = ‖y k‖ * (‖x (l + (0,k))‖ * ‖x l‖) := by rw [← coeff_norm]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      nlinarith only [sq_nonneg (‖x (l + (0,k))‖ - ‖x l‖)]

private theorem major_row (x : ℤ × ℤ × ℤ → Vec) (hx : Summable fun l => ‖x l‖^2)
    (y : Series T) (k : K) : Summable (major x y k) ∧
    ∑' l, major x y k l = ‖y k‖ * (∑' l, ‖x l‖^2) := by
  let e := Equiv.addRight ((0,k) : ℤ × ℤ × ℤ)
  have hs : Summable fun l => ‖x (l + (0,k))‖^2 :=
    (e.summable_iff (f := fun l => ‖x l‖^2)).mpr hx
  have he : (∑' l, ‖x (l + (0,k))‖^2) = ∑' l, ‖x l‖^2 :=
    e.tsum_eq (fun l => ‖x l‖^2)
  have hadd := (hs.add hx).div_const 2
  refine ⟨hadd.mul_left _, ?_⟩
  unfold major
  rw [hadd.tsum_mul_left, tsum_div_const, hs.tsum_add hx, he]
  ring

theorem stress_row_absolute (x : ℤ × ℤ × ℤ → Vec) (hx : Summable fun l => ‖x l‖^2)
    (y : Series T) (t : Set.Icc (0 : ℝ) T) (k : K) :
    Summable (fun l => ‖stressTerm x y t k l‖) ∧
    (∑' l, ‖stressTerm x y t k l‖) ≤ ‖y k‖ * (∑' l, ‖x l‖^2) := by
  obtain ⟨hs, he⟩ := major_row x hx y k
  have ha := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound x y t k) hs
  exact ⟨ha, (ha.tsum_le_tsum (term_bound x y t k) hs).trans_eq he⟩

theorem stress_row_le (x : ℤ × ℤ × ℤ → Vec) (hx : Summable fun l => ‖x l‖^2)
    (y : Series T) (t : Set.Icc (0 : ℝ) T) (k : K) :
    |(∑' l, stressTerm x y t k l).re / 2| ≤ ‖y k‖ * ((∑' l, ‖x l‖^2) / 2) := by
  obtain ⟨hs, hb⟩ := stress_row_absolute x hx y t k
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hs).trans hb)

private theorem major_sum (x : ℤ × ℤ × ℤ → Vec) (hx : Summable fun l => ‖x l‖^2)
    (y : Series T) :
    Summable (fun r : K × (ℤ × ℤ × ℤ) => major x y r.1 r.2) ∧
    ∑' r : K × (ℤ × ℤ × ℤ), major x y r.1 r.2 = ‖y‖ * (∑' l, ‖x l‖^2) := by
  have hrow := major_row x hx y
  have hs : Summable (fun r : K × (ℤ × ℤ × ℤ) => major x y r.1 r.2) := by
    refine (summable_prod_of_nonneg ?_).mpr ⟨fun k => (hrow k).1, ?_⟩
    · intro r
      change 0 ≤ major x y r.1 r.2
      unfold major
      positivity
    · change Summable fun k => ∑' l, major x y k l
      simp_rw [fun k => (hrow k).2]
      exact (series_summable y).mul_right _
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod]
  change (∑' k, ∑' l, major x y k l) = _
  simp_rw [fun k => (hrow k).2]
  rw [(series_summable y).tsum_mul_right, tsum_norm]

/-- The full signed interaction is absolutely summable, including all
transverse competitor modes. -/
theorem stress_absolute (x : ℤ × ℤ × ℤ → Vec) (hx : Summable fun l => ‖x l‖^2)
    (y : Series T) (t : Set.Icc (0 : ℝ) T) :
    Summable (fun r : K × (ℤ × ℤ × ℤ) => ‖stressTerm x y t r.1 r.2‖) ∧
    (∑' r : K × (ℤ × ℤ × ℤ), ‖stressTerm x y t r.1 r.2‖) ≤ ‖y‖ * (∑' l, ‖x l‖^2) := by
  obtain ⟨hs, he⟩ := major_sum x hx y
  have hb (r : K × (ℤ × ℤ × ℤ)) :
      ‖stressTerm x y t r.1 r.2‖ ≤ major x y r.1 r.2 :=
    term_bound x y t _ _
  have ha := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs
  exact ⟨ha, (ha.tsum_le_tsum hb hs).trans_eq he⟩

theorem stress_rows_summable (x : ℤ × ℤ × ℤ → Vec) (hx : Summable fun l => ‖x l‖^2)
    (y : Series T) (t : Set.Icc (0 : ℝ) T) :
    Summable fun k => (∑' l, stressTerm x y t k l).re / 2 := by
  have hs : Summable (fun r : K × (ℤ × ℤ × ℤ) => stressTerm x y t r.1 r.2) :=
    (stress_absolute x hx y t).1.of_norm
  exact (hs.prod.mapL Complex.reCLM).div_const 2

theorem stress_eq_tsum (x : ℤ × ℤ × ℤ → Vec) (hx : Summable fun l => ‖x l‖^2)
    (y : Series T) (t : Set.Icc (0 : ℝ) T) :
    stress x y t = ∑' k, (∑' l, stressTerm x y t k l).re / 2 := by
  have hs : Summable (fun r : K × (ℤ × ℤ × ℤ) => stressTerm x y t r.1 r.2) :=
    (stress_absolute x hx y t).1.of_norm
  rw [stress, Complex.re_tsum hs.prod, tsum_div_const]

theorem stress_le (x : ℤ × ℤ × ℤ → Vec) (hx : Summable fun l => ‖x l‖^2)
    (y : Series T) (t : Set.Icc (0 : ℝ) T) :
    |stress x y t| ≤ ‖y‖ * ((∑' l, ‖x l‖^2) / 2) := by
  obtain ⟨hs, hb⟩ := stress_absolute x hx y t
  have ha : Summable (fun r : K × (ℤ × ℤ × ℤ) => stressTerm x y t r.1 r.2) := hs.of_norm
  unfold stress
  rw [← ha.tsum_prod, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hs).trans hb)

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.stress_row_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.stress_row_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.stress_absolute' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.stress_absolute

/-- info: 'Navier.Shear.Nonlinear.Fourier.stress_rows_summable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.stress_rows_summable

/-- info: 'Navier.Shear.Nonlinear.Fourier.stress_eq_tsum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.stress_eq_tsum

/-- info: 'Navier.Shear.Nonlinear.Fourier.stress_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.stress_le
