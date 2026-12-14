import Navier.Stokes3Analytic.Observation.HeatRow

/-! The paired mixed Fourier terms share one error input in the frozen heat row. -/

namespace Navier.Stokes3Analytic.Observation.HeatMixed

open Bilinear Mild HeatRow

/-- The nonnegative bound for one selected reference shift and one error input.
The projected row at the shifted mean mode vanishes. -/
noncomputable def shiftMixedTerm (Λ : AddSubgroup Mode) (L : Lengths) (a : Coeff)
    (ρ nu lag : ℝ) (amp : Mode → ℝ) (j m : Mode) : ℝ :=
  amp m * (weight ρ L j)⁻¹ * rowWeight Λ L a (j + m) * heat nu lag L (j + m) *
    (min ‖kappa L j‖ ‖kappa L (j + m)‖ + ‖kappa L m‖)

/-- Sum the selected shifts at a common error input before taking an upper over inputs. -/
noncomputable def shiftMixedCoeff (Λ : AddSubgroup Mode) (L : Lengths) (a : Coeff)
    (ρ nu lag : ℝ) (amp : Mode → ℝ) (J : Finset Mode) (j : Mode) : ℝ :=
  ∑ m ∈ J, shiftMixedTerm Λ L a ρ nu lag amp j m

private theorem shiftMixedTerm_nonneg (Λ : AddSubgroup Mode) (L : Lengths) (a : Coeff)
    (ρ nu lag : ℝ) (amp : Mode → ℝ) (j m : Mode) (nonneg : 0 ≤ amp m) :
    0 ≤ shiftMixedTerm Λ L a ρ nu lag amp j m := by
  unfold shiftMixedTerm
  positivity [weight_pos ρ L j, rowWeight_nonneg Λ L a (j + m), heat_pos nu lag L (j + m),
    le_min (norm_nonneg (kappa L j)) (norm_nonneg (kappa L (j + m)))]

private theorem norm_term_output_input {L : Lengths} {v e : Coeff}
    (solenoidal : Solenoidal L v) (l j : Mode) :
    ‖term L v e l j‖ ≤ min ‖kappa L j‖ ‖kappa L l‖ * ‖v (l - j)‖ * ‖e j‖ := by
  rw [term, norm_smul, Complex.norm_I, one_mul, norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [min_mul_of_nonneg _ _ (norm_nonneg _)]
  apply le_min_iff.mpr
  constructor
  · exact norm_dot_le L j _
  · rw [dot_output_frequency solenoidal]
    exact norm_dot_le L l _

private theorem convolve_left_eq_sum {L : Lengths} {v e : Coeff} {J : Finset Mode}
    (supported : ∀ m ∉ J, v m = 0) (l : Mode) :
    convolve L v e l = ∑ m ∈ J, term L v e l (l - m) := by
  classical
  unfold convolve
  rw [← (Equiv.subLeft l).tsum_eq (term L v e l)]
  refine tsum_eq_sum fun m hm => ?_
  simp [term, supported m hm, dot]

private theorem mixed_at_output {L : Lengths} {v e : Coeff} {J : Finset Mode}
    {amp : Mode → ℝ} (solenoidal : Solenoidal L v) (bound : ∀ m ∈ J, ‖v m‖ ≤ amp m)
    (supported : ∀ m ∉ J, v m = 0) (l : Mode) :
    ‖(B L v e + B L e v) l‖ ≤
      ∑ m ∈ J, amp m * (min ‖kappa L (l - m)‖ ‖kappa L l‖ + ‖kappa L m‖) * ‖e (l - m)‖ := by
  rw [Pi.add_apply, B, B]
  calc
    _ ≤ ‖convolve L v e l‖ + ‖convolve L e v l‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_leray_le _ _ _) (norm_leray_le _ _ _))
    _ = ‖∑ m ∈ J, term L v e l (l - m)‖ + ‖∑ m ∈ J, term L e v l m‖ := by
      rw [convolve_left_eq_sum supported, Reference.Residual.convolve_eq_sum supported]
    _ ≤ _ := by
      refine (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m hm => ?_
      have left := norm_term_output_input (e := e) solenoidal l (l - m)
      rw [sub_sub_cancel] at left
      have right := norm_term_le L e v l m
      have d₀ := le_min (norm_nonneg (kappa L (l - m))) (norm_nonneg (kappa L l))
      calc
        _ ≤ min ‖kappa L (l - m)‖ ‖kappa L l‖ * ‖v m‖ * ‖e (l - m)‖ +
            ‖kappa L m‖ * ‖e (l - m)‖ * ‖v m‖ := add_le_add left right
        _ = ‖v m‖ * (min ‖kappa L (l - m)‖ ‖kappa L l‖ + ‖kappa L m‖) *
            ‖e (l - m)‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (bound m hm) (add_nonneg d₀ (norm_nonneg _))) (norm_nonneg _)

private theorem summable_finset {J : Finset Mode} {f : Mode → Mode → ℝ}
    (summable : ∀ m ∈ J, Summable (f m)) : Summable (fun l => ∑ m ∈ J, f m l) := by
  classical
  revert summable
  induction J using Finset.induction_on with
  | empty =>
      intro _
      simp
  | insert m J hm ih =>
      intro hs
      simpa only [Finset.sum_insert hm] using (hs m (Finset.mem_insert_self _ _)).add
        (ih fun n hn => hs n (Finset.mem_insert_of_mem hn))

/-- The full frozen row mass of the two selected mixed terms is bounded by one
all-input coefficient times the error's weighted mass. The reference support may
be any finite signed set. The summability conclusion uses the same coefficient bound. -/
theorem selected_mixed_rowMass {Λ : AddSubgroup Mode} {L : Lengths} {a v e : Coeff}
    {ρ nu lag C : ℝ} {amp : Mode → ℝ} {J : Finset Mode}
    (solenoidal : Solenoidal L v) (supported_e : Lattice.Supported Λ e)
    (mean_e : MeanZero e) (finite_e : InX ρ L e)
    (bound : ∀ m ∈ J, ‖v m‖ ≤ amp m) (supported_v : ∀ m ∉ J, v m = 0)
    (nonneg : 0 ≤ C)
    (check : ∀ j ∈ Λ, j ≠ 0 → shiftMixedCoeff Λ L a ρ nu lag amp J j ≤ C) :
    let z := S nu lag L (B L v e + B L e v)
    Summable (fun l => rowWeight Λ L a l * ‖z l‖) ∧
      rowMass Λ L a z ≤ C * normRho ρ L e := by
  classical
  dsimp only
  let w j := weight ρ L j * ‖e j‖
  let g (m j : Mode) := shiftMixedTerm Λ L a ρ nu lag amp j m * w j
  have w₀ (j : Mode) : 0 ≤ w j := term_nonneg ρ L e j
  have g₀ {m : Mode} (hm : m ∈ J) (j : Mode) : 0 ≤ g m j :=
    mul_nonneg (shiftMixedTerm_nonneg Λ L a ρ nu lag amp j m ((norm_nonneg _).trans (bound m hm))) (w₀ j)
  have group (j : Mode) : ∑ m ∈ J, g m j = shiftMixedCoeff Λ L a ρ nu lag amp J j * w j := by
    simp only [g, shiftMixedCoeff, Finset.sum_mul]
  have group_le (j : Mode) : ∑ m ∈ J, g m j ≤ C * w j := by
    rw [group]
    by_cases hj : j ∈ Λ
    · by_cases hz : j = 0
      · subst j
        have zero_w : w 0 = 0 := by simp [w, show e 0 = 0 from mean_e]
        calc
          _ = 0 := by rw [zero_w, mul_zero]
          _ ≤ _ := mul_nonneg nonneg (w₀ 0)
      · exact mul_le_mul_of_nonneg_right (check j hj hz) (w₀ j)
    · have zero_w : w j = 0 := by simp [w, supported_e j hj]
      rw [zero_w, mul_zero, mul_zero]
  have majorant : Summable (fun j => C * w j) := finite_e.mul_left C
  have input (m : Mode) (hm : m ∈ J) : Summable (g m) := by
    refine majorant.of_nonneg_of_le (g₀ hm) fun j => ?_
    exact (Finset.single_le_sum (fun t ht => g₀ ht j) hm).trans (group_le j)
  have shifted (m : Mode) (hm : m ∈ J) : Summable (fun l => g m (l - m)) :=
    (Equiv.subRight m).summable_iff.mpr (input m hm)
  have finite_input : Summable (fun j => ∑ m ∈ J, g m j) :=
    majorant.of_nonneg_of_le (fun j => Finset.sum_nonneg fun _ hm => g₀ hm j) group_le
  have finite_output : Summable (fun l => ∑ m ∈ J, g m (l - m)) :=
    summable_finset shifted
  have reorder : (∑' l, ∑ m ∈ J, g m (l - m)) = ∑' j, ∑ m ∈ J, g m j := by
    rw [Summable.tsum_finsetSum shifted, Summable.tsum_finsetSum input]
    exact Finset.sum_congr rfl fun m _ => (Equiv.subRight m).tsum_eq (g m)
  have at_output (l : Mode) :
      rowWeight Λ L a l * ‖S nu lag L (B L v e + B L e v) l‖ ≤
        ∑ m ∈ J, g m (l - m) := by
    rw [norm_S, ← mul_assoc]
    calc
      _ ≤ (rowWeight Λ L a l * heat nu lag L l) *
          (∑ m ∈ J, amp m * (min ‖kappa L (l - m)‖ ‖kappa L l‖ + ‖kappa L m‖) *
            ‖e (l - m)‖) :=
        mul_le_mul_of_nonneg_left (mixed_at_output solenoidal bound supported_v l)
          (mul_nonneg (rowWeight_nonneg Λ L a l) (heat_pos nu lag L l).le)
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [g, shiftMixedTerm, sub_add_cancel, w]
        field_simp [(weight_pos ρ L (l - m)).ne']
  have member := finite_output.of_nonneg_of_le
    (fun l => mul_nonneg (rowWeight_nonneg Λ L a l) (norm_nonneg _)) at_output
  refine ⟨member, ?_⟩
  calc
    rowMass Λ L a _ ≤ ∑' l, ∑ m ∈ J, g m (l - m) :=
      Summable.tsum_le_tsum at_output member finite_output
    _ = ∑' j, ∑ m ∈ J, g m j := reorder
    _ ≤ ∑' j, C * w j := Summable.tsum_le_tsum group_le finite_input majorant
    _ = C * normRho ρ L e := tsum_mul_left

end Navier.Stokes3Analytic.Observation.HeatMixed

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixed.selected_mixed_rowMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixed.selected_mixed_rowMass
