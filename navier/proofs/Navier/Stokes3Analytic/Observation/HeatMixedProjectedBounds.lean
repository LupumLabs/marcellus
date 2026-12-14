import Navier.Stokes3Analytic.Observation.HeatMixedBounds
import Navier.Stokes3Analytic.Observation.HeatMixedProjected
import Navier.Stokes3Analytic.Observation.HeatRowSigned

/-! Selected mixed heat transport using the projected pair at each output. -/

namespace Navier.Stokes3Analytic.Observation.HeatMixedProjected

open Set Bilinear Mild HeatRow HeatMixedBounds

noncomputable def projectedTerm (Λ : AddSubgroup Mode) (L : Lengths) (a : Coeff)
    (ρ nu lag : ℝ) (amp : Mode → ℝ) (j m : Mode) : ℝ :=
  amp m * (weight ρ L j)⁻¹ * rowWeight Λ L a (j + m) * heat nu lag L (j + m) *
    ‖kappa L (j + m)‖

noncomputable def projectedCoeff (Λ : AddSubgroup Mode) (L : Lengths) (a : Coeff)
    (ρ nu lag : ℝ) (amp : Mode → ℝ) (J : Finset Mode) (j : Mode) : ℝ :=
  ∑ m ∈ J, projectedTerm Λ L a ρ nu lag amp j m

private theorem projectedTerm_nonneg {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag : ℝ} {amp : Mode → ℝ} {j m : Mode} (amplitude : 0 ≤ amp m) :
    0 ≤ projectedTerm Λ L a ρ nu lag amp j m := by
  unfold projectedTerm
  positivity [weight_pos ρ L j, rowWeight_nonneg Λ L a (j + m), heat_pos nu lag L (j + m)]

/-- The finite projected sum aligns both advection summands before bounding each norm. -/
theorem mixed_eq_projected_sum {L : Lengths} {v e : Coeff} {J : Finset Mode}
    (support : ∀ m ∉ J, v m = 0) (l : Mode) :
    (B L v e + B L e v) l =
      ∑ m ∈ J, leray L l (term L v e l (l - m) + term L e v l m) := by
  have left : convolve L v e l = ∑ m ∈ J, term L v e l (l - m) := by
    unfold convolve
    rw [← (Equiv.subLeft l).tsum_eq (term L v e l)]
    exact tsum_eq_sum fun m hm => by simp [term, support m hm, dot]
  rw [Pi.add_apply, B, B, left, Reference.Residual.convolve_eq_sum support, ← leray_add,
    ← Finset.sum_add_distrib]
  by_cases zero : l = 0
  · simp [leray, zero]
  · simp only [leray_eq_starProjection L zero, map_sum]

theorem norm_mixed_le_projected_sum {L : Lengths} {v e : Coeff} {J : Finset Mode}
    {amp : Mode → ℝ} (sv : Solenoidal L v) (se : Solenoidal L e)
    (support : ∀ m ∉ J, v m = 0) (bound : ∀ m ∈ J, ‖v m‖ ≤ amp m) (l : Mode) :
    ‖(B L v e + B L e v) l‖ ≤ ∑ m ∈ J, amp m * ‖kappa L l‖ * ‖e (l - m)‖ := by
  rw [mixed_eq_projected_sum support]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  calc
    _ ≤ ‖kappa L l‖ * ‖v m‖ * ‖e (l - m)‖ := norm_leray_mixed_terms_le sv se l m
    _ = ‖v m‖ * ‖kappa L l‖ * ‖e (l - m)‖ := by rw [mul_comm ‖kappa L l‖]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (bound m hm) (norm_nonneg _)) (norm_nonneg _)

/-- Summable positive input budgets also bound the reindexed output sum. -/
theorem shifted_sum_le {J : Finset Mode} {g : Mode → Mode → ℝ} {f b : Mode → ℝ}
    (g₀ : ∀ m ∈ J, ∀ j, 0 ≤ g m j) (f₀ : ∀ l, 0 ≤ f l) (bfinite : Summable b)
    (input : ∀ j, ∑ m ∈ J, g m j ≤ b j)
    (output : ∀ l, f l ≤ ∑ m ∈ J, g m (l - m)) :
    Summable f ∧ (∑' l, f l) ≤ ∑' j, b j := by
  classical
  let F : Mode × J → ℝ := fun p => g p.2 p.1
  let shift : Mode × J ≃ Mode × J :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have groupInput (j : Mode) : (∑' m : J, F (j, m)) = ∑ m ∈ J, g m j :=
    Finset.tsum_subtype J (fun m => g m j)
  have groupOutput (l : Mode) : (∑' m : J, (F ∘ shift) (l, m)) = ∑ m ∈ J, g m (l - m) :=
    Finset.tsum_subtype J (fun m => g m (l - m))
  have grouped : Summable (fun j => ∑ m ∈ J, g m j) :=
    bfinite.of_nonneg_of_le (fun j => Finset.sum_nonneg fun m hm => g₀ m hm j) input
  have Ffinite : Summable F :=
    (summable_prod_of_nonneg (f := F) (fun p => g₀ p.2 p.2.property p.1)).mpr
      ⟨fun _ => Summable.of_finite, by simpa only [groupInput] using grouped⟩
  have shifted : Summable (F ∘ shift) := shift.summable_iff.mpr Ffinite
  have outside : Summable (fun l => ∑ m ∈ J, g m (l - m)) := by
    simpa only [groupOutput] using shifted.prod
  have total : (∑' l, ∑ m ∈ J, g m (l - m)) = ∑' j, ∑ m ∈ J, g m j := by
    have equal := shift.tsum_eq F
    change (∑' p, (F ∘ shift) p) = ∑' p, F p at equal
    rw [shifted.tsum_prod, Ffinite.tsum_prod] at equal
    simpa only [groupOutput, groupInput] using equal
  have finite := outside.of_nonneg_of_le f₀ output
  exact ⟨finite, (Summable.tsum_le_tsum output finite outside).trans
    (total.le.trans (Summable.tsum_le_tsum input grouped bfinite))⟩

/-- The selected mixed row mass needs only the output derivative in the input budget. -/
theorem selected_projected_rowMass {Λ : AddSubgroup Mode} {L : Lengths} {a v e : Coeff}
    {ρ nu lag C : ℝ} {amp : Mode → ℝ} {J : Finset Mode}
    (sv : Solenoidal L v) (se : Solenoidal L e) (supported_e : Lattice.Supported Λ e)
    (mean_e : MeanZero e) (finite_e : InX ρ L e)
    (bound : ∀ m ∈ J, ‖v m‖ ≤ amp m) (support : ∀ m ∉ J, v m = 0)
    (check : ∀ j ∈ Λ, j ≠ 0 → projectedCoeff Λ L a ρ nu lag amp J j ≤ C) :
    let z := S nu lag L (B L v e + B L e v)
    Summable (fun l => rowWeight Λ L a l * ‖z l‖) ∧ rowMass Λ L a z ≤ C * normRho ρ L e := by
  dsimp only
  let w j := weight ρ L j * ‖e j‖
  let g (m j : Mode) := projectedTerm Λ L a ρ nu lag amp j m * w j
  have input (j : Mode) : ∑ m ∈ J, g m j ≤ C * w j := by
    change (∑ m ∈ J, projectedTerm Λ L a ρ nu lag amp j m * w j) ≤ _
    rw [← Finset.sum_mul, ← projectedCoeff]
    by_cases hj : j ∈ Λ
    · by_cases hz : j = 0
      · simp [w, hz, show e 0 = 0 from mean_e]
      · exact mul_le_mul_of_nonneg_right (check j hj hz) (term_nonneg ρ L e j)
    · simp [w, supported_e j hj]
  have output (l : Mode) :
      rowWeight Λ L a l * ‖S nu lag L (B L v e + B L e v) l‖ ≤ ∑ m ∈ J, g m (l - m) := by
    rw [norm_S, ← mul_assoc]
    calc
      _ ≤ (rowWeight Λ L a l * heat nu lag L l) *
          (∑ m ∈ J, amp m * ‖kappa L l‖ * ‖e (l - m)‖) :=
        mul_le_mul_of_nonneg_left (norm_mixed_le_projected_sum sv se support bound l)
          (mul_nonneg (rowWeight_nonneg Λ L a l) (heat_pos nu lag L l).le)
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [g, projectedTerm, sub_add_cancel, w]
        field_simp [(weight_pos ρ L (l - m)).ne']
  refine (shifted_sum_le (g := g) (b := fun j => C * w j) (fun m hm j => ?_) (fun l => ?_)
    (finite_e.mul_left C) input output).imp id ?_
  · exact mul_nonneg (projectedTerm_nonneg ((norm_nonneg _).trans (bound m hm)))
      (term_nonneg ρ L e j)
  · exact mul_nonneg (rowWeight_nonneg Λ L a l) (norm_nonneg _)
  · rw [tsum_mul_left]
    exact id

/-- The old separated budget dominates the projected budget for identical row data. -/
theorem projectedCoeff_le_separate {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag : ℝ} {amp : Mode → ℝ} {J : Finset Mode} {j : Mode}
    (amplitude : ∀ m ∈ J, 0 ≤ amp m) :
    projectedCoeff Λ L a ρ nu lag amp J j ≤ HeatMixed.shiftMixedCoeff Λ L a ρ nu lag amp J j := by
  refine Finset.sum_le_sum fun m hm => ?_
  unfold projectedTerm HeatMixed.shiftMixedTerm
  exact mul_le_mul_of_nonneg_left (output_le_separate L j m)
    (by positivity [amplitude m hm, weight_pos ρ L j, rowWeight_nonneg Λ L a (j + m),
      heat_pos nu lag L (j + m)])

/-- The same selected amplitudes enclose every longer lag. -/
theorem projectedCoeff_anti {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag lag' : ℝ} {amp : Mode → ℝ} {J : Finset Mode} {j : Mode}
    (amplitude : ∀ m ∈ J, 0 ≤ amp m) (viscosity : 0 ≤ nu) (time : lag ≤ lag') :
    projectedCoeff Λ L a ρ nu lag' amp J j ≤ projectedCoeff Λ L a ρ nu lag amp J j := by
  refine Finset.sum_le_sum fun m hm => ?_
  unfold projectedTerm
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine mul_le_mul_of_nonneg_left (heat_anti viscosity time L _) ?_
  positivity [amplitude m hm, weight_pos ρ L j, rowWeight_nonneg Λ L a (j + m)]

/-- Simultaneously reflect the finite error input and its reference shift. -/
theorem projectedTerm_neg_neg {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag : ℝ} {amp : Mode → ℝ} (j m : Mode) (amplitude : amp (-m) = amp m)
    (row_even : ∀ l, rowWeight Λ L a (-l) = rowWeight Λ L a l) :
    projectedTerm Λ L a ρ nu lag amp (-j) (-m) = projectedTerm Λ L a ρ nu lag amp j m := by
  unfold projectedTerm
  rw [← neg_add, amplitude, weight_neg, row_even, heat_neg, kappa_neg, norm_neg]

/-- Once both reference signs are selected, one error input and its negative
have equal projected coefficients. -/
theorem projectedCoeff_neg {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag : ℝ} {amp : Mode → ℝ} {J : Finset Mode}
    (signed : ∀ m ∈ J, -m ∈ J) (amplitude : ∀ m ∈ J, amp (-m) = amp m)
    (row_even : ∀ l, rowWeight Λ L a (-l) = rowWeight Λ L a l) (j : Mode) :
    projectedCoeff Λ L a ρ nu lag amp J (-j) = projectedCoeff Λ L a ρ nu lag amp J j := by
  unfold projectedCoeff
  refine Finset.sum_nbij' (fun m : Mode => -m) (fun m : Mode => -m) signed signed
    (fun m _ => neg_neg m) (fun m _ => neg_neg m) ?_
  intro m hm
  have reflected := projectedTerm_neg_neg (Λ := Λ) (L := L) (a := a) (ρ := ρ)
    (nu := nu) (lag := lag) j (-m) (amplitude (-m) (signed m hm)) row_even
  simpa only [neg_neg] using reflected

/-- The actual frozen traction row supplies the evenness used by a table of
one representative per error-input pair. -/
theorem projectedCoeff_row_neg {Λ : AddSubgroup Mode} {L : Lengths} {v : Coeff}
    {ρ nu lag : ℝ} {amp : Mode → ℝ} {J : Finset Mode} (P : Trace.Patch) (i : Fin 3)
    (real_v : IsReal v) (finite_v : InX 0 L v)
    (signed : ∀ m ∈ J, -m ∈ J) (amplitude : ∀ m ∈ J, amp (-m) = amp m) (j : Mode) :
    projectedCoeff Λ L (row nu L P v i) ρ nu lag amp J (-j) =
      projectedCoeff Λ L (row nu L P v i) ρ nu lag amp J j :=
  projectedCoeff_neg signed amplitude
    (rowWeight_neg_of_projected_norm (norm_leray_row_neg nu L P real_v finite_v i)) j

/-- A lower-radius filter in the checked box covers one sign of every input
strictly below the input cutoff. The lower words need no sign symmetry. -/
theorem representatives_cover_of_box {Λ : AddSubgroup Mode} {L : Lengths}
    {N : Fin 3 → ℕ} {Krow Kin : ℝ} {lo : Mode → ℝ} {inputs : Finset Mode}
    (cutoffs : Kin ≤ Krow)
    (box : ∀ a, Krow * L.L a < 2 * (157 / 50) * ((N a : ℝ) + 1))
    (lower : ∀ j ∈ Λ, InBox N j → lo j ≤ ‖kappa L j‖)
    (collect : ∀ j ∈ Λ, InBox N j → Reference.Supplier.Positive j → lo j < Kin → j ∈ inputs)
    (j : Mode) (member : j ∈ Λ) (nonzero : j ≠ 0) (near : ‖kappa L j‖ < Kin) :
    j ∈ inputs ∨ -j ∈ inputs := by
  have take {m : Mode} (hm : m ∈ Λ) (positive : Reference.Supplier.Positive m)
      (close : ‖kappa L m‖ < Kin) : m ∈ inputs := by
    have inside : InBox N m := by
      by_contra outside
      exact (close.trans_le cutoffs).not_gt (cutoff_lt_of_not_inBox box outside)
    exact collect m hm inside positive ((lower m hm inside).trans_lt close)
  rcases Reference.Supplier.positive_or_neg nonzero with positive | negative
  · exact Or.inl (take member positive near)
  · exact Or.inr (take (Λ.neg_mem member) negative (by simpa only [kappa_neg, norm_neg] using near))

/-- Reconstruct both finite input-table premises over the virtual sign
closure. The same upper bounds each sign, so the finite maximum stays fixed. -/
theorem projected_input_table_of_representatives {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag K A : ℝ} {amp : Mode → ℝ} {J : Finset Mode} (inputs : Finset Mode)
    (covers : ∀ j ∈ Λ, j ≠ 0 → ‖kappa L j‖ < K → j ∈ inputs ∨ -j ∈ inputs)
    (finite : ∀ j ∈ inputs, projectedCoeff Λ L a ρ nu lag amp J j ≤ A)
    (even : ∀ j, projectedCoeff Λ L a ρ nu lag amp J (-j) =
      projectedCoeff Λ L a ρ nu lag amp J j) :
    let both := inputs ∪ inputs.image Neg.neg
    (∀ j ∈ Λ, j ≠ 0 → ‖kappa L j‖ < K → j ∈ both) ∧
      (∀ j ∈ both, projectedCoeff Λ L a ρ nu lag amp J j ≤ A) := by
  dsimp only
  refine ⟨?_, ?_⟩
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

/-- Directed data for one shifted output, normalized by positive patch
area. The stored row first moment can absorb upward product rounding before
multiplication by the inverse input weight and time-bin factor. -/
theorem projectedTerm_div_area_le {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag area inLo outLo outHi W P U E : ℝ} {amp : Mode → ℝ} {j m : Mode}
    (radius : 0 ≤ ρ) (viscosity : 0 ≤ nu) (time : 0 ≤ lag) (area_pos : 0 < area)
    (amplitude : 0 ≤ amp m) (input_lower : inLo ≤ ‖kappa L j‖)
    (output_lower_nonneg : 0 ≤ outLo) (output_lower : outLo ≤ ‖kappa L (j + m)‖)
    (output_upper : ‖kappa L (j + m)‖ ≤ outHi)
    (row_upper : rowWeight Λ L a (j + m) / area ≤ W)
    (moment_upper : W * outHi ≤ P) (weight_upper : Real.exp (-(ρ * inLo)) ≤ U)
    (decay_upper : Real.exp (-(nu * lag * outLo ^ 2)) ≤ E) :
    projectedTerm Λ L a ρ nu lag amp j m / area ≤ amp m * (U * P) * E := by
  have moment₀ : 0 ≤ rowWeight Λ L a (j + m) / area * ‖kappa L (j + m)‖ :=
    mul_nonneg (div_nonneg (rowWeight_nonneg Λ L a _) area_pos.le) (norm_nonneg _)
  have moment : rowWeight Λ L a (j + m) / area * ‖kappa L (j + m)‖ ≤ P :=
    (mul_le_mul row_upper output_upper (norm_nonneg _)
      ((div_nonneg (rowWeight_nonneg Λ L a _) area_pos.le).trans row_upper)).trans moment_upper
  have inverse := (inv_weight_le_of_lower (j := j) radius input_lower).trans weight_upper
  have damping : heat nu lag L (j + m) ≤ E := by
    refine le_trans ?_ decay_upper
    rw [heat, Real.exp_le_exp, neg_le_neg_iff, mul_right_comm nu _ lag]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ output_lower_nonneg output_lower 2) (mul_nonneg viscosity time)
  have u₀ : 0 ≤ U := (inv_nonneg.mpr (weight_pos ρ L j).le).trans inverse
  calc
    _ = amp m * ((weight ρ L j)⁻¹ *
        (rowWeight Λ L a (j + m) / area * ‖kappa L (j + m)‖)) * heat nu lag L (j + m) := by
      unfold projectedTerm
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul inverse moment moment₀ u₀) amplitude)
      damping (heat_pos nu lag L _).le (mul_nonneg amplitude (mul_nonneg u₀ (moment₀.trans moment)))

/-- The exterior charge is a first moment on each shift's restricted output set. -/
noncomputable def projectedExterior (L : Lengths) (ρ : ℝ)
    (amp K₁ : Mode → ℝ) (J : Finset Mode) : ℝ :=
  ∑ m ∈ J, amp m * weight ρ L m * K₁ m

theorem projectedCoeff_le_exterior {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag K : ℝ} {amp K₁ : Mode → ℝ} {J : Finset Mode} {j : Mode}
    (radius : 0 ≤ ρ) (member : j ∈ Λ) (outside : K ≤ ‖kappa L j‖)
    (support : ∀ m ∈ J, m ∈ Λ) (amplitude : ∀ m ∈ J, 0 ≤ amp m)
    (nonneg : ∀ m ∈ J, 0 ≤ K₁ m)
    (check : ∀ m ∈ J, RestrictedMultiplierBound Λ L a ρ nu lag (shiftedCut L K m) 1 (K₁ m)) :
    projectedCoeff Λ L a ρ nu lag amp J j ≤ projectedExterior L ρ amp K₁ J := by
  unfold projectedCoeff projectedExterior
  refine Finset.sum_le_sum fun m hm => ?_
  have jl : j + m ∈ Λ := Λ.add_mem member (support m hm)
  have c₀ : 0 ≤ amp m * (weight ρ L j)⁻¹ := by positivity [amplitude m hm, weight_pos ρ L j]
  unfold projectedTerm
  rw [rowWeight, Set.indicator_of_mem jl]
  by_cases zero : j + m = 0
  · simp only [zero, leray, if_true, norm_zero, mul_zero, zero_mul]
    positivity [amplitude m hm, nonneg m hm, weight_pos ρ L m]
  have tri := norm_kappa_add_le L (j + m) (-m)
  rw [add_neg_cancel_right, kappa_neg, norm_neg] at tri
  have eligible : shiftedCut L K m ≤ ‖kappa L (j + m)‖ :=
    max_le (norm_nonneg _) (sub_le_iff_le_add.mpr (outside.trans tri))
  have first := check m hm (j + m) jl zero eligible
  simp only [pow_one] at first
  calc
    _ = (amp m * (weight ρ L j)⁻¹) *
        (‖leray L (j + m) (a (j + m))‖ * ‖kappa L (j + m)‖ * heat nu lag L (j + m)) := by ring
    _ ≤ (amp m * (weight ρ L j)⁻¹) * (K₁ m * weight ρ L (j + m)) :=
      mul_le_mul_of_nonneg_left first c₀
    _ ≤ (amp m * (weight ρ L j)⁻¹) * (K₁ m * (weight ρ L j * weight ρ L m)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (weight_add_le radius L j m) (nonneg m hm)) c₀
    _ = _ := by field_simp [(weight_pos ρ L j).ne']

/-- The finite input table and the first-moment exterior cover every supported input. -/
theorem projected_bound_of_input_table {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag K A : ℝ} {amp K₁ : Mode → ℝ} {J : Finset Mode} (inputs : Finset Mode)
    (radius : 0 ≤ ρ) (support : ∀ m ∈ J, m ∈ Λ) (amplitude : ∀ m ∈ J, 0 ≤ amp m)
    (nonneg : ∀ m ∈ J, 0 ≤ K₁ m)
    (covers : ∀ j ∈ Λ, j ≠ 0 → ‖kappa L j‖ < K → j ∈ inputs)
    (finite : ∀ j ∈ inputs, projectedCoeff Λ L a ρ nu lag amp J j ≤ A)
    (check : ∀ m ∈ J, RestrictedMultiplierBound Λ L a ρ nu lag (shiftedCut L K m) 1 (K₁ m)) :
    0 ≤ max A (projectedExterior L ρ amp K₁ J) ∧
      ∀ j ∈ Λ, j ≠ 0 → projectedCoeff Λ L a ρ nu lag amp J j ≤ max A (projectedExterior L ρ amp K₁ J) := by
  have ext₀ : 0 ≤ projectedExterior L ρ amp K₁ J := by
    refine Finset.sum_nonneg fun m hm => ?_
    positivity [amplitude m hm, nonneg m hm, weight_pos ρ L m]
  refine ⟨ext₀.trans (le_max_right _ _), ?_⟩
  intro j member nonzero
  by_cases stored : j ∈ inputs
  · exact (finite j stored).trans (le_max_left _ _)
  · have outside : K ≤ ‖kappa L j‖ := le_of_not_gt fun near => stored (covers j member nonzero near)
    exact (projectedCoeff_le_exterior radius member outside support amplitude nonneg check).trans
      (le_max_right _ _)

end Navier.Stokes3Analytic.Observation.HeatMixedProjected

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedProjected.mixed_eq_projected_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedProjected.mixed_eq_projected_sum

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedProjected.selected_projected_rowMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedProjected.selected_projected_rowMass

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedProjected.projectedCoeff_le_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedProjected.projectedCoeff_le_separate

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedProjected.projectedCoeff_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedProjected.projectedCoeff_anti

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedProjected.projectedTerm_neg_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedProjected.projectedTerm_neg_neg

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedProjected.projectedCoeff_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedProjected.projectedCoeff_neg

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedProjected.projectedCoeff_row_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedProjected.projectedCoeff_row_neg

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedProjected.representatives_cover_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedProjected.representatives_cover_of_box

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedProjected.projected_input_table_of_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedProjected.projected_input_table_of_representatives

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedProjected.projectedTerm_div_area_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedProjected.projectedTerm_div_area_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedProjected.projected_bound_of_input_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedProjected.projected_bound_of_input_table
