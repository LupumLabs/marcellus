import Navier.Stokes3Analytic.Observation.HeatMixed

/-! Finite input coverage and the complete restricted output bound for the
positive mixed transport coefficient. -/

namespace Navier.Stokes3Analytic.Observation.HeatMixedBounds

open Set Bilinear Mild HeatMixed

/-- A restricted complete multiplier, with an inclusive physical threshold. -/
def RestrictedMultiplierBound (Λ : AddSubgroup Mode) (L : Lengths) (a : Coeff)
    (ρ nu lag cutoff : ℝ) (p : ℕ) (M : ℝ) : Prop :=
  ∀ l ∈ Λ, l ≠ 0 → cutoff ≤ ‖kappa L l‖ →
    ‖leray L l (a l)‖ * ‖kappa L l‖ ^ p * heat nu lag L l ≤ M * weight ρ L l

/-- A bound checked at a lower threshold remains valid for fewer outputs. -/
theorem RestrictedMultiplierBound.restrict {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag lower cutoff M : ℝ} {p : ℕ} (lo : lower ≤ cutoff)
    (bound : RestrictedMultiplierBound Λ L a ρ nu lag lower p M) :
    RestrictedMultiplierBound Λ L a ρ nu lag cutoff p M :=
  fun l member nonzero eligible => bound l member nonzero (lo.trans eligible)

/-- Possible output radii of an exterior input shifted by one reference mode. -/
noncomputable def shiftedCut (L : Lengths) (K : ℝ) (m : Mode) : ℝ :=
  max 0 (K - ‖kappa L m‖)

/-- An upper radius of the shift gives a safe lower eligibility cutoff. -/
theorem lower_le_shiftedCut {L : Lengths} {K lower hi : ℝ} {m : Mode}
    (radiusHi : ‖kappa L m‖ ≤ hi) (threshold : lower ≤ max 0 (K - hi)) :
    lower ≤ shiftedCut L K m :=
  threshold.trans (max_le_max le_rfl (sub_le_sub_left radiusHi K))

private theorem shiftedCut_le {L : Lengths} {K : ℝ} {j m : Mode}
    (outside : K ≤ ‖kappa L j‖) : shiftedCut L K m ≤ ‖kappa L (j + m)‖ := by
  have tri := norm_kappa_add_le L (j + m) (-m)
  rw [add_neg_cancel_right, kappa_neg, norm_neg] at tri
  exact max_le (norm_nonneg _) (sub_le_iff_le_add.mpr (outside.trans tri))

/-- Bound for all exterior error inputs obtained by retaining each shift's
own eligible output frequencies. -/
noncomputable def exteriorBound (L : Lengths) (ρ : ℝ) (amp K₀ K₁ : Mode → ℝ)
    (J : Finset Mode) : ℝ :=
  ∑ m ∈ J, amp m * weight ρ L m * (K₁ m + ‖kappa L m‖ * K₀ m)

/-- The estimate groups the finite selected shifts at one input. Outside the
input table, the triangle inequality restricts each output independently. -/
theorem inputCoeff_le_exteriorBound {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag K : ℝ} {amp K₀ K₁ : Mode → ℝ} {J : Finset Mode} {j : Mode}
    (radius : 0 ≤ ρ) (member : j ∈ Λ) (outside : K ≤ ‖kappa L j‖)
    (support : ∀ m ∈ J, m ∈ Λ) (nonneg : ∀ m ∈ J, 0 ≤ amp m)
    (nonneg₀ : ∀ m ∈ J, 0 ≤ K₀ m) (nonneg₁ : ∀ m ∈ J, 0 ≤ K₁ m)
    (check₀ : ∀ m ∈ J, RestrictedMultiplierBound Λ L a ρ nu lag (shiftedCut L K m) 0 (K₀ m))
    (check₁ : ∀ m ∈ J, RestrictedMultiplierBound Λ L a ρ nu lag (shiftedCut L K m) 1 (K₁ m)) :
    shiftMixedCoeff Λ L a ρ nu lag amp J j ≤ exteriorBound L ρ amp K₀ K₁ J := by
  classical
  unfold shiftMixedCoeff shiftMixedTerm exteriorBound
  refine Finset.sum_le_sum fun m hm => ?_
  have jl : j + m ∈ Λ := Λ.add_mem member (support m hm)
  rw [HeatRow.rowWeight, Set.indicator_of_mem jl]
  by_cases zero : j + m = 0
  · simp only [zero, leray, if_true, norm_zero, mul_zero, zero_mul]
    positivity [nonneg m hm, nonneg₀ m hm, nonneg₁ m hm, weight_pos ρ L m]
  have eligible := shiftedCut_le (m := m) outside
  have c₀ := check₀ m hm _ jl zero eligible
  have c₁ := check₁ m hm _ jl zero eligible
  simp only [pow_zero, mul_one] at c₀
  simp only [pow_one] at c₁
  have heat₀ := (heat_pos nu lag L (j + m)).le
  have out₀ := norm_nonneg (leray L (j + m) (a (j + m)))
  have reference₀ := norm_nonneg (kappa L m)
  let factor := amp m * (weight ρ L j)⁻¹
  have factor₀ : 0 ≤ factor :=
    mul_nonneg (nonneg m hm) (inv_nonneg.mpr (weight_pos ρ L j).le)
  calc
    _ ≤ factor * (‖leray L (j + m) (a (j + m))‖ * heat nu lag L (j + m)) *
        (‖kappa L (j + m)‖ + ‖kappa L m‖) := by
      rw [← mul_assoc factor]
      exact mul_le_mul_of_nonneg_left (add_le_add (min_le_right _ _) le_rfl)
        (mul_nonneg (mul_nonneg factor₀ out₀) heat₀)
    _ = factor * (‖leray L (j + m) (a (j + m))‖ * ‖kappa L (j + m)‖ * heat nu lag L (j + m) +
        ‖kappa L m‖ * (‖leray L (j + m) (a (j + m))‖ * heat nu lag L (j + m))) := by ring
    _ ≤ factor * (K₁ m * weight ρ L (j + m) + ‖kappa L m‖ * (K₀ m * weight ρ L (j + m))) :=
      mul_le_mul_of_nonneg_left (add_le_add c₁ (mul_le_mul_of_nonneg_left c₀ reference₀)) factor₀
    _ = factor * ((K₁ m + ‖kappa L m‖ * K₀ m) * weight ρ L (j + m)) := by ring
    _ ≤ factor * ((K₁ m + ‖kappa L m‖ * K₀ m) * (weight ρ L j * weight ρ L m)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (weight_add_le radius L j m) (by positivity [nonneg₀ m hm, nonneg₁ m hm]))
        factor₀
    _ = _ := by
      dsimp only [factor]
      field_simp [(weight_pos ρ L j).ne']

/-- A conservative input table includes every input with radius below the
cutoff. Entries outside the table use the same total error mass. -/
theorem bound_of_input_table {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag K A : ℝ} {amp K₀ K₁ : Mode → ℝ} {J : Finset Mode} (inputs : Finset Mode)
    (radius : 0 ≤ ρ) (support : ∀ m ∈ J, m ∈ Λ) (nonneg : ∀ m ∈ J, 0 ≤ amp m)
    (nonneg₀ : ∀ m ∈ J, 0 ≤ K₀ m) (nonneg₁ : ∀ m ∈ J, 0 ≤ K₁ m)
    (covers : ∀ j ∈ Λ, j ≠ 0 → ‖kappa L j‖ < K → j ∈ inputs)
    (finite : ∀ j ∈ inputs, shiftMixedCoeff Λ L a ρ nu lag amp J j ≤ A)
    (check₀ : ∀ m ∈ J, RestrictedMultiplierBound Λ L a ρ nu lag (shiftedCut L K m) 0 (K₀ m))
    (check₁ : ∀ m ∈ J, RestrictedMultiplierBound Λ L a ρ nu lag (shiftedCut L K m) 1 (K₁ m)) :
    0 ≤ max A (exteriorBound L ρ amp K₀ K₁ J) ∧
      ∀ j ∈ Λ, j ≠ 0 →
        shiftMixedCoeff Λ L a ρ nu lag amp J j ≤ max A (exteriorBound L ρ amp K₀ K₁ J) := by
  have extNonneg : 0 ≤ exteriorBound L ρ amp K₀ K₁ J := by
    refine Finset.sum_nonneg fun m hm => ?_
    positivity [nonneg m hm, nonneg₀ m hm, nonneg₁ m hm, weight_pos ρ L m]
  refine ⟨extNonneg.trans (le_max_right _ _), ?_⟩
  intro j member nonzero
  by_cases stored : j ∈ inputs
  · exact (finite j stored).trans (le_max_left _ _)
  · have outside : K ≤ ‖kappa L j‖ :=
      le_of_not_gt (fun near => stored (covers j member nonzero near))
    exact (inputCoeff_le_exteriorBound radius member outside support nonneg nonneg₀ nonneg₁
      check₀ check₁).trans (le_max_right _ _)

/-- A symmetric list of selected modes gives the same coefficient for
the two signs of an error input. -/
theorem inputCoeff_neg {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag : ℝ} {amp : Mode → ℝ} {J : Finset Mode}
    (signed : ∀ m ∈ J, -m ∈ J) (amplitude : ∀ m ∈ J, amp (-m) = amp m)
    (row_even : ∀ l, HeatRow.rowWeight Λ L a (-l) = HeatRow.rowWeight Λ L a l) (j : Mode) :
    shiftMixedCoeff Λ L a ρ nu lag amp J (-j) = shiftMixedCoeff Λ L a ρ nu lag amp J j := by
  unfold shiftMixedCoeff shiftMixedTerm
  refine Finset.sum_nbij' (fun m : Mode => -m) (fun m : Mode => -m) signed signed
    (fun m _ => neg_neg m) (fun m _ => neg_neg m) ?_
  intro m hm
  rw [show -j + m = -(j + (-m)) by simp [add_comm], row_even, heat_neg, weight_neg, amplitude m hm]
  simp only [kappa_neg, norm_neg]

/-- The lattice indicator preserves evenness of the projected row norm. -/
theorem rowWeight_neg_of_projected_norm {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    (even : ∀ l, ‖leray L (-l) (a (-l))‖ = ‖leray L l (a l)‖) (l : Mode) :
    HeatRow.rowWeight Λ L a (-l) = HeatRow.rowWeight Λ L a l := by
  classical
  by_cases member : l ∈ Λ
  · simp only [HeatRow.rowWeight, Set.indicator_of_mem member, Set.indicator_of_mem (Λ.neg_mem member)]
    exact even l
  · have negative : -l ∉ Λ := fun h => member (by simpa only [neg_neg] using Λ.neg_mem h)
    simp only [HeatRow.rowWeight, Set.indicator_of_notMem member, Set.indicator_of_notMem negative]

/-- A positive representative suffices for each finite input pair. The
exterior still covers all inputs, and the maximum needs no doubling. -/
theorem bound_of_representatives {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag K A : ℝ} {amp K₀ K₁ : Mode → ℝ} {J : Finset Mode} (inputs : Finset Mode)
    (radius : 0 ≤ ρ) (support : ∀ m ∈ J, m ∈ Λ) (nonneg : ∀ m ∈ J, 0 ≤ amp m)
    (nonneg₀ : ∀ m ∈ J, 0 ≤ K₀ m) (nonneg₁ : ∀ m ∈ J, 0 ≤ K₁ m)
    (covers : ∀ j ∈ Λ, j ≠ 0 → ‖kappa L j‖ < K → j ∈ inputs ∨ -j ∈ inputs)
    (finite : ∀ j ∈ inputs, shiftMixedCoeff Λ L a ρ nu lag amp J j ≤ A)
    (even : ∀ j, shiftMixedCoeff Λ L a ρ nu lag amp J (-j) = shiftMixedCoeff Λ L a ρ nu lag amp J j)
    (check₀ : ∀ m ∈ J, RestrictedMultiplierBound Λ L a ρ nu lag (shiftedCut L K m) 0 (K₀ m))
    (check₁ : ∀ m ∈ J, RestrictedMultiplierBound Λ L a ρ nu lag (shiftedCut L K m) 1 (K₁ m)) :
    0 ≤ max A (exteriorBound L ρ amp K₀ K₁ J) ∧
      ∀ j ∈ Λ, j ≠ 0 →
        shiftMixedCoeff Λ L a ρ nu lag amp J j ≤ max A (exteriorBound L ρ amp K₀ K₁ J) := by
  classical
  let reflected := inputs.image (fun j : Mode => -j)
  refine bound_of_input_table (inputs ∪ reflected) radius support nonneg nonneg₀ nonneg₁ ?_ ?_ check₀ check₁
  · intro j member nonzero near
    rcases covers j member nonzero near with positive | negative
    · exact Finset.mem_union_left _ positive
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-j, negative, neg_neg j⟩)
  · intro j stored
    rcases Finset.mem_union.mp stored with positive | negative
    · exact finite j positive
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp negative
      rw [even]
      exact finite i hi

/-- At a fixed amplitude envelope, evaluating at the smallest lag is outward. -/
theorem inputCoeff_anti {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag lag' : ℝ} {amp : Mode → ℝ} {J : Finset Mode} {j : Mode}
    (amplitude : ∀ m ∈ J, 0 ≤ amp m) (viscosity : 0 ≤ nu) (time : lag ≤ lag') :
    shiftMixedCoeff Λ L a ρ nu lag' amp J j ≤ shiftMixedCoeff Λ L a ρ nu lag amp J j := by
  unfold shiftMixedCoeff shiftMixedTerm
  refine Finset.sum_le_sum fun m hm => ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine mul_le_mul_of_nonneg_left (heat_anti viscosity time L _) ?_
  positivity [amplitude m hm, weight_pos ρ L j, HeatRow.rowWeight_nonneg Λ L a (j + m)]

private theorem heat_le_at_radius {L : Lengths} {nu lag b : ℝ} {l : Mode}
    (viscosity : 0 ≤ nu) (time : 0 ≤ lag) (b₀ : 0 ≤ b) (le : b ≤ ‖kappa L l‖) :
    heat nu lag L l ≤ Real.exp (-(nu * lag * b ^ 2)) := by
  rw [heat, Real.exp_le_exp, neg_le_neg_iff, mul_right_comm nu _ lag]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b₀ le 2) (mul_nonneg viscosity time)

/-- Independently outward finite-grid words enclose each exact shift. -/
theorem finite_term_le {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag amp ji jo mr W A E lo : ℝ} {j m : Mode}
    (viscosity : 0 ≤ nu) (time : 0 ≤ lag) (amplitude : 0 ≤ amp)
    (input : ‖kappa L j‖ ≤ ji) (output : ‖kappa L (j + m)‖ ≤ jo)
    (shift : ‖kappa L m‖ ≤ mr) (row_bound : HeatRow.rowWeight Λ L a (j + m) ≤ W)
    (analytic_weight : (weight ρ L j)⁻¹ ≤ A)
    (lo_nonneg : 0 ≤ lo) (lower : lo ≤ ‖kappa L (j + m)‖)
    (decay : Real.exp (-(nu * lag * lo ^ 2)) ≤ E) :
    amp * (weight ρ L j)⁻¹ * HeatRow.rowWeight Λ L a (j + m) * heat nu lag L (j + m) *
        (min ‖kappa L j‖ ‖kappa L (j + m)‖ + ‖kappa L m‖) ≤
      amp * A * W * E * (min ji jo + mr) := by
  apply mul_le_mul
  · apply mul_le_mul
    · exact mul_le_mul (mul_le_mul_of_nonneg_left analytic_weight amplitude) row_bound
        (HeatRow.rowWeight_nonneg Λ L a (j + m))
        (mul_nonneg amplitude ((inv_nonneg.mpr (weight_pos ρ L j).le).trans analytic_weight))
    · exact (heat_le_at_radius viscosity time lo_nonneg lower).trans decay
    · exact (heat_pos nu lag L (j + m)).le
    · exact mul_nonneg
        (mul_nonneg amplitude ((inv_nonneg.mpr (weight_pos ρ L j).le).trans analytic_weight))
        ((HeatRow.rowWeight_nonneg Λ L a (j + m)).trans row_bound)
  · exact add_le_add (min_le_min input output) shift
  · exact add_nonneg (le_min (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  · exact mul_nonneg
      (mul_nonneg
        (mul_nonneg amplitude ((inv_nonneg.mpr (weight_pos ρ L j).le).trans analytic_weight))
        ((HeatRow.rowWeight_nonneg Λ L a (j + m)).trans row_bound)) ((Real.exp_pos _).le.trans decay)

/-- A lower input radius is sufficient to evaluate its inverse analytic weight. -/
theorem inv_weight_le_of_lower {ρ lo : ℝ} {L : Lengths} {j : Mode}
    (radius : 0 ≤ ρ) (lower : lo ≤ ‖kappa L j‖) :
    (weight ρ L j)⁻¹ ≤ Real.exp (-(ρ * lo)) := by
  rw [weight, ← Real.exp_neg, Real.exp_le_exp]
  exact neg_le_neg (mul_le_mul_of_nonneg_left lower radius)

private theorem pow_le_at_radius {L : Lengths} {ρ b : ℝ} {p : ℕ} {l : Mode}
    (order : p ≤ 1) (radius : 0 < ρ) (large : 1 / ρ ≤ b) (le : b ≤ ‖kappa L l‖) :
    ‖kappa L l‖ ^ p ≤ (b ^ p * Real.exp (-(ρ * b))) * weight ρ L l := by
  interval_cases p
  · rw [pow_zero, pow_zero, one_mul, weight, ← Real.exp_add]
    apply Real.one_le_exp
    linarith only [mul_le_mul_of_nonneg_left le radius.le]
  · simpa only [pow_one, weight] using le_mul_exp radius large le

/-- A covered finite table of restricted outputs and a global unweighted
row complement supply the restricted multiplier. The tail starts at the
larger of the output-table cutoff and the requested output threshold. -/
theorem restrictedMultiplierBound_of_bins {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag cutoff K Ctail M : ℝ} {p B : ℕ}
    (outputs : Finset Mode) (bin : Mode → Fin B) {lo W E : Fin B → ℝ}
    (order : p ≤ 1) (radius : 0 < ρ) (viscosity : 0 ≤ nu) (time : 0 ≤ lag)
    (large : 1 / ρ ≤ K)
    (covers : ∀ l ∈ Λ, l ≠ 0 → ‖kappa L l‖ < K → l ∈ outputs)
    (lo_nonneg : ∀ i, 0 ≤ lo i)
    (lo_le : ∀ l ∈ outputs, cutoff ≤ ‖kappa L l‖ → lo (bin l) ≤ ‖kappa L l‖)
    (entries : ∀ l ∈ outputs, cutoff ≤ ‖kappa L l‖ →
      ‖leray L l (a l)‖ * ‖kappa L l‖ ^ p ≤ W (bin l) * weight ρ L l)
    (decay : ∀ i, Real.exp (-(nu * lag * lo i ^ 2)) ≤ E i)
    (bin_upper : ∀ i, W i * E i ≤ M) (tail_nonneg : 0 ≤ Ctail)
    (tail : ∀ l ∈ Λ, l ≠ 0 → K ≤ ‖kappa L l‖ → ‖leray L l (a l)‖ ≤ Ctail)
    (tail_upper : Ctail * (max K cutoff) ^ p *
      Real.exp (-(ρ * max K cutoff) - nu * lag * (max K cutoff) ^ 2) ≤ M) :
    0 ≤ M ∧ RestrictedMultiplierBound Λ L a ρ nu lag cutoff p M := by
  let b := max K cutoff
  have big : 1 / ρ ≤ b := large.trans (le_max_left _ _)
  have b₀ : 0 ≤ b := (div_nonneg zero_le_one radius.le).trans big
  refine ⟨(mul_nonneg (mul_nonneg tail_nonneg (pow_nonneg b₀ _)) (Real.exp_nonneg _)).trans tail_upper, ?_⟩
  intro l member nonzero eligible
  by_cases inside : l ∈ outputs
  · have weighted := entries l inside eligible
    have w₀ : 0 ≤ W (bin l) * weight ρ L l :=
      (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) p)).trans weighted
    have damped := (heat_le_at_radius viscosity time (lo_nonneg _) (lo_le l inside eligible)).trans
      (decay (bin l))
    calc
      _ ≤ (W (bin l) * weight ρ L l) * E (bin l) :=
        mul_le_mul weighted damped (heat_pos _ _ _ _).le w₀
      _ = (W (bin l) * E (bin l)) * weight ρ L l := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (bin_upper _) (weight_pos ρ L l).le
  · have outside : K ≤ ‖kappa L l‖ :=
      le_of_not_gt (fun near => inside (covers l member nonzero near))
    have lower : b ≤ ‖kappa L l‖ := max_le outside eligible
    have power := pow_le_at_radius order radius big lower
    have damped := heat_le_at_radius viscosity time b₀ lower
    have first := mul_le_mul (tail l member nonzero outside) power
      (pow_nonneg (norm_nonneg _) p) tail_nonneg
    calc
      _ ≤ (Ctail * (b ^ p * Real.exp (-(ρ * b)) * weight ρ L l)) * Real.exp (-(nu * lag * b ^ 2)) :=
        mul_le_mul first damped (heat_pos _ _ _ _).le (by positivity [weight_pos ρ L l])
      _ = (Ctail * b ^ p * Real.exp (-(ρ * b) - nu * lag * b ^ 2)) * weight ρ L l := by
        rw [sub_eq_add_neg (-(ρ * b)), Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right tail_upper (weight_pos ρ L l).le

end Navier.Stokes3Analytic.Observation.HeatMixedBounds

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedBounds.inputCoeff_le_exteriorBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedBounds.inputCoeff_le_exteriorBound

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedBounds.bound_of_input_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedBounds.bound_of_input_table

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedBounds.inputCoeff_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedBounds.inputCoeff_neg

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedBounds.rowWeight_neg_of_projected_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedBounds.rowWeight_neg_of_projected_norm

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedBounds.bound_of_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedBounds.bound_of_representatives

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedBounds.inputCoeff_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedBounds.inputCoeff_anti

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedBounds.finite_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedBounds.finite_term_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedBounds.inv_weight_le_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedBounds.inv_weight_le_of_lower

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedBounds.restrictedMultiplierBound_of_bins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedBounds.restrictedMultiplierBound_of_bins
