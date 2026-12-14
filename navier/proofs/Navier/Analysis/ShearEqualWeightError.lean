import Navier.Analysis.ShearEqualWeight

/-!
#. A small absolute error can move the threshold arbitrarily far

Perturb any bounded output set containing the pure real output (0, ε).
One new point suffices. This is a geometric example about support data,
with no claim that the perturbed set consists of PDE outputs.
-/

namespace Navier.Shear.Nonlinear.Crossover.EqualWeight

open Real Set Support

set_option autoImplicit false
noncomputable section

variable {P : Set (ℂ × ℂ)} {V r ε : ℝ} {y : ℂ × ℂ}

/-- Adjoining an output strictly below the second-energy cap updates
the threshold by taking a maximum with its primal quotient. -/
theorem insert_threshold (m : MixingThreshold (pairs P) V r) (below : ‖y.2‖^2 < V) :
    MixingThreshold (pairs (insert y P)) V (max r (‖y.1‖^2/(V-‖y.2‖^2))) := by
  have pos := sub_pos.mpr below
  have eq : pairs (insert y P) = insert (‖y.1‖^2, ‖y.2‖^2) (pairs P) := by
    simp only [pairs, image_insert_eq]
  rw [eq]
  refine ⟨⟨Or.inr m.pure, ?_, m.nonneg.trans (le_max_left _ _), ?_⟩, ?_⟩
  · rintro z (rfl | hz)
    · exact ⟨sq_nonneg _, sq_nonneg _, below.le⟩
    exact m.energy z hz
  · rintro z (rfl | hz)
    · exact (div_le_iff₀ pos).mp (le_max_right _ _)
    exact (m.cap z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sub_nonneg.mpr (m.energy z hz).2.2))
  intro u hu
  rcases lt_max_iff.mp hu.2 with low | high
  · obtain ⟨z, hz, win⟩ := m.sharp u ⟨hu.1, low⟩
    exact ⟨z, Or.inr hz, win⟩
  exact ⟨_, Or.inl rfl, (lt_div_iff₀ pos).mp high⟩

private theorem unit_re {A D : ℂ} (unit : ‖A‖^2 + ‖D‖^2 = 1) : |A.re| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  nlinarith only [unit, sq_nonneg ‖D‖, sq_nonneg (‖A‖-1)]

private theorem insert_error {δ : ℝ} (g : Bounds P 1) (hδ : 0 ≤ δ)
    (bigger : Bounds (insert y P) 1)
    (near : ∀ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 → readout 1 A D y ≤ value P 1 A D + δ)
    (A D : ℂ) (unit : ‖A‖^2 + ‖D‖^2 = 1) :
    squared (insert y P) 1 A D - squared P 1 A D ∈
      Icc 0 (2*√(peak P 1)*δ + δ^2) := by
  have low : value P 1 A D ≤ value (insert y P) 1 A D := by
    refine csSup_le (g.nonempty.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact bigger.le_value unit (Or.inr hz)
  have high : value (insert y P) 1 A D ≤ value P 1 A D + δ := by
    refine csSup_le (bigger.nonempty.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with rfl | hz
    · exact near _ _ unit
    exact (g.le_value unit hz).trans (le_add_of_nonneg_right hδ)
  have clipped : max 0 (value (insert y P) 1 A D) ≤ max 0 (value P 1 A D) + δ :=
    max_le (add_nonneg (le_max_left _ _) hδ)
      (high.trans (add_le_add_left (le_max_right _ _) _))
  unfold squared
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max_left _ low) 2), ?_⟩
  have cap := max_le (sqrt_nonneg _) (g.value_le unit)
  linarith only [pow_le_pow_left₀ (le_max_left _ _) clipped 2,
    mul_le_mul_of_nonneg_right cap hδ]

/-- The old endpoint and all support terms through order three survive.
The new point has first energy ε⁶ but second-energy deficit only ε⁸. -/
theorem absolute_error (he : ε ∈ Ioc (0 : ℝ) 1) (g : Bounds P 1)
    (m : MixingThreshold (pairs P) (ε^2) r)
    (pure : (0, (ε : ℂ)) ∈ P) (size : peak P 1 ≤ 4*ε^2) :
    ∃ Q : Set (ℂ × ℂ), P ⊆ Q ∧ Bounds Q 1 ∧
      MixingThreshold (pairs Q) (ε^2) (max r (1/ε^2)) ∧
      (ε^6, ε^2-ε^8) ∈ pairs Q ∧
      ∀ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 →
        squared Q 1 A D - squared P 1 A D ∈ Icc 0 (12*ε^4) := by
  have hp := he.1
  have pow {j k : ℕ} (h : j ≤ k) : ε^k ≤ ε^j :=
    pow_le_pow_of_le_one hp.le he.2 h
  have rad : 0 ≤ ε^2-ε^8 := sub_nonneg.mpr (pow (by decide))
  let y : ℂ × ℂ := (↑(ε^3), ↑(√(ε^2-ε^8)))
  have x : ‖y.1‖^2 = ε^6 := by
    simp only [y, Complex.norm_of_nonneg (pow_pos hp 3).le]
    ring
  have z : ‖y.2‖^2 = ε^2-ε^8 := by
    simp only [y, Complex.norm_of_nonneg (sqrt_nonneg _), sq_sqrt rad]
  have below : ‖y.2‖^2 < ε^2 := by rw [z]; exact sub_lt_self _ (pow_pos hp 8)
  have slope : ‖y.1‖^2/(ε^2-‖y.2‖^2) = 1/ε^2 := by
    rw [x, z, sub_sub_cancel]
    field_simp
  have th := insert_threshold m below
  rw [slope] at th
  have bigger : Bounds (insert y P) 1 :=
    ⟨zero_le_one, ⟨y, Or.inl rfl⟩, th.bdd 1⟩
  refine ⟨insert y P, subset_insert _ _, bigger, th, ⟨y, Or.inl rfl, Prod.ext x z⟩, ?_⟩
  have hi : √(ε^2-ε^8) ≤ ε := (sqrt_le_left hp.le).mpr (sub_le_self _ (pow_pos hp 8).le)
  have lo : ε-ε^3 ≤ √(ε^2-ε^8) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [pow (show 4 ≤ 8 by decide), pow (show 4 ≤ 6 by decide)]
  have near (A D : ℂ) (unit : ‖A‖^2 + ‖D‖^2 = 1) :
      readout 1 A D y ≤ value P 1 A D + 2*ε^3 := by
    have hA := (abs_le.mp (unit_re unit)).2
    have hD := (abs_le.mp (unit_re ((add_comm _ _).trans unit))).1
    refine le_trans ?_ (add_le_add_left (g.le_value unit pure) _)
    simp only [y, readout, dot, output, sqrt_one, Complex.ofReal_one, one_mul,
      mul_zero, zero_add, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, Complex.conj_re]
    linarith only [lo, mul_le_mul_of_nonneg_right hA (pow_pos hp 3).le,
      mul_le_mul_of_nonneg_right hD (sub_nonneg.mpr hi)]
  intro A D unit
  have result := insert_error g (by positivity) bigger near A D unit
  have cap : √(peak P 1) ≤ 2*ε := (sqrt_le_left (by positivity)).mpr (by
    linarith only [size])
  refine ⟨result.1, result.2.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_right cap (pow_pos hp 3).le, pow (show 4 ≤ 6 by decide)]


/-- A concrete finite baseline containing zero and both pure readings.
The perturbed threshold diverges even though the absolute score error
is uniformly bounded by 12 ε⁴ and the second-channel cap is unchanged. -/
theorem two_pure_perturbation (he : ε ∈ Ioo (0 : ℝ) 1) :
    let P : Set (ℂ × ℂ) := {(0,0), (0,↑ε), (↑ε,0)}
    MixingThreshold (pairs P) (ε^2) 1 ∧
      ∃ Q : Set (ℂ × ℂ), P ⊆ Q ∧ Bounds Q 1 ∧
        MixingThreshold (pairs Q) (ε^2) (1/ε^2) ∧
        (ε^6, ε^2-ε^8) ∈ pairs Q ∧
        ∀ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 →
          squared Q 1 A D - squared P 1 A D ∈ Icc 0 (12*ε^4) := by
  intro P
  have hp := he.1
  have ep := pow_pos hp 2
  have eq : pairs P = {(0,0), (0,ε^2), (ε^2,0)} := by
    simp only [P, pairs, image_insert_eq, image_singleton, Complex.norm_of_nonneg hp.le,
      norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have m : MixingThreshold (pairs P) (ε^2) 1 := by
    rw [eq]
    refine ⟨⟨by simp, ?_, zero_le_one, ?_⟩, ?_⟩
    · simp [ep.le]
    · simp [ep.le]
    · intro u hu
      refine ⟨(ε^2,0), by simp, ?_⟩
      simpa using mul_lt_mul_of_pos_right hu.2 ep
  have g : Bounds P 1 := ⟨zero_le_one, ⟨(0,0), by simp [P]⟩, m.bdd 1⟩
  have size : peak P 1 ≤ 4*ε^2 := by
    have hit : peak P 1 = 1*ε^2 := (m.switch zero_le_one).1.mpr le_rfl
    linarith only [hit, ep]
  have result := absolute_error ⟨hp, he.2.le⟩ g m (by simp [P]) size
  have large : 1 ≤ 1/ε^2 := by
    rw [le_div_iff₀ ep, one_mul]
    exact pow_le_one₀ hp.le he.2.le
  rw [max_eq_right large] at result
  exact ⟨m, result⟩

end
end Navier.Shear.Nonlinear.Crossover.EqualWeight

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.insert_threshold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.insert_threshold

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.absolute_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.absolute_error

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.two_pure_perturbation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.two_pure_perturbation
