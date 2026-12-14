import Max.Remeshing.RemeshingWhitneyWriteHaloStrip

/-! An exact per-field copy test on the assembled Whitney strip. -/

namespace Max.RemeshingAdaptiveHaloStrip

open LinearMap (BilinForm)
open RemeshingWriteHalo (EnergyNonincreasing riesz riesz_apply)
open RemeshingWhitneyWriteHaloStrip

noncomputable section
set_option autoImplicit false

variable {n : ℕ}

/-- The signed energy margin from the five source coefficients, in native orientation. -/
def copyMargin (s : Fin 5 → ℝ) : ℝ :=
  let load := (s 0 + s 1) / 2
  let a := s 2 - load
  let b := (s 3 + s 4) / 2
  (7*a^2 + 10*a*b + 13*b^2)/6 + 2*load*((2/3)*a + (1/3)*b)

/-- The full physical energies cancel outside the split and its assembled load. -/
theorem copyMargin_eq (x : Fine n) : copyMargin (fineSource x) =
    fineMass n x x - coarseMass n (agglomerate n x) (agglomerate n x) := by
  let a := agglomerate n x
  let d := detail n (eta₁ n x) (eta₂ n x)
  calc
    _ = fineMass n (inject n a + d) (inject n a + d) - coarseMass n a a := by
      rw [BilinForm.add_left, BilinForm.add_right, BilinForm.add_right, inject_isometry,
        (fine_metric n).symm.eq d (inject n a)]
      dsimp only [d]
      rw [mixed_detail, detail_pair]
      norm_num [copyMargin, a, load, agglomerate, fineSource, eta₁, eta₂, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four]
      ring
    _ = _ := by rw [← fine_decomposition x]

theorem copyMargin_nonneg_iff (x : Fine n) : 0 ≤ copyMargin (fineSource x) ↔
    coarseMass n (agglomerate n x) (agglomerate n x) ≤ fineMass n x x := by
  rw [copyMargin_eq, sub_nonneg]

/-- Use the signed old-edge integrals whenever they fit the input's physical budget. -/
def remap (n : ℕ) (x : Fine n) : Coarse n :=
  if 0 ≤ copyMargin (fineSource x) then
    agglomerate n x
  else
    project n x

theorem energy_nonincreasing (n : ℕ) : EnergyNonincreasing (coarseMass n) (fineMass n) (remap n) := by
  intro x
  unfold remap
  split
  · exact (copyMargin_nonneg_iff x).mp ‹_›
  · exact electric_contractive n x

theorem reproduces (c : Coarse n) : remap n (inject n c) = c := by
  simp [remap, copyMargin_nonneg_iff, inject_isometry, agglomerate_inject]

theorem curl_remap (x : Fine n) (c : Cell n) :
    curl (remap n x) c = fluxSum n (fineCurl x) c := by
  unfold remap
  split
  · exact curl_agglomerate x c
  · exact curl_project x c

theorem physical_energy (x : Fine n) (b : FineCell n → ℝ) :
    coarseMass n (remap n x) (remap n x) + coarseFluxEnergy (fluxSum n b) ≤
      fineMass n x x + fineFluxEnergy b := by
  linarith only [energy_nonincreasing n x, magnetic_defect b,
    sq_nonneg (b (.inr true) - b (.inr false))]

/-- On a passing field every common coefficient copies, including the far edge. -/
theorem copies_common {x : Fine n}
    (fits : coarseMass n (agglomerate n x) (agglomerate n x) ≤ fineMass n x x) (e : Common n) :
    remap n x (.inl e) = x (.inl e) := by
  rw [remap, if_pos ((copyMargin_nonneg_iff x).mpr fits)]
  rfl

def copyInput (n : ℕ) (a : ℝ) : Fine n := inject n (a • p n) + detail n 1 1

private theorem agglomerate_copyInput (n : ℕ) (a : ℝ) : agglomerate n (copyInput n a) = a • p n := by
  have zero : agglomerate n (detail n 1 1) = 0 := by
    ext e
    cases e with
    | inl j => rfl
    | inr j => simp [agglomerate, detail, Matrix.cons_val_two]
  rw [copyInput, map_add, zero, add_zero, agglomerate_inject]

private theorem project_copyInput (n : ℕ) (a : ℝ) : project n (copyInput n a) = (a + 1) • p n := by
  rw [copyInput, map_add, project_inject, project_detail]
  norm_num
  module

private theorem fine_copyInput (n : ℕ) (a : ℝ) :
    fineMass n (copyInput n a) (copyInput n a) = a^2/2 + a + 5 := by
  rw [copyInput, BilinForm.add_right, BilinForm.add_left, BilinForm.add_left, inject_isometry,
    (fine_metric n).symm.eq (detail n 1 1) (inject n (a • p n)), mass_adjoint, project_detail, detail_pair]
  norm_num [BilinForm.smul_left, BilinForm.smul_right, p_energy]
  ring

theorem margin_copyInput (n : ℕ) (a : ℝ) : copyMargin (fineSource (copyInput n a)) = a + 5 := by
  rw [copyMargin_eq, agglomerate_copyInput, fine_copyInput, BilinForm.smul_left, BilinForm.smul_right,
    p_energy]
  ring

private theorem remap_copyInput (n : ℕ) (a : ℝ) :
    remap n (copyInput n a) = (if 0 ≤ a + 5 then a else a + 1) • p n := by
  unfold remap
  rw [margin_copyInput]
  split
  · exact agglomerate_copyInput n a
  · exact project_copyInput n a

/-- Each strip has a field with a nonzero far coefficient that the adaptive remap copies. -/
theorem copy_control (n : ℕ) :
    fineMass n (copyInput n 1) (copyInput n 1) = 13/2 ∧
    coarseMass n (remap n (copyInput n 1)) (remap n (copyInput n 1)) = 1/2 ∧
    (∀ e : Common n, remap n (copyInput n 1) (.inl e) = copyInput n 1 (.inl e)) ∧
    remap n (copyInput n 1) (.inl (far n)) ≠ 0 ∧
    remap n (copyInput n 1) (.inl (far n)) ≠ project n (copyInput n 1) (.inl (far n)) := by
  have fits := (copyMargin_nonneg_iff (copyInput n 1)).mp (by rw [margin_copyInput]; norm_num)
  have selected : remap n (copyInput n 1) = p n := by rw [remap_copyInput]; norm_num
  refine ⟨by rw [fine_copyInput]; norm_num, ?_, copies_common fits, ?_, ?_⟩
  · rw [selected, p_energy]
  · simpa only [selected] using p_far_ne n
  · rw [selected, project_copyInput]
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    change p n (.inl (far n)) ≠ 2 * p n (.inl (far n))
    have hn := p_far_ne n
    intro eq
    apply hn
    linarith

/-- The fine mass lift of the far row gives an input on which copying is impossible. -/
theorem refuses_far_on_some_input (n : ℕ) : ∃ x : Fine n, ∀ y : Coarse n,
    coarseMass n y y ≤ fineMass n x x → y (.inl (far n)) ≠ x (.inl (far n)) := by
  let a := riesz (coarse_metric n) (coarseFar n)
  let x := riesz (fine_metric n) (fineFar n)
  have gap : fineMass n x x - coarseMass n a a = 13 / (1696 * 4^n) := far_copy_gap n
  have posGap : 0 < (13 : ℝ) / (1696 * 4^n) := by positivity
  have smaller : coarseMass n a a < fineMass n x x := by linarith
  have nonnegA : 0 ≤ coarseMass n a a := by
    by_cases zero : a = 0
    · simp [zero]
    · exact ((coarse_metric n).pos a zero).le
  refine ⟨x, fun y bound same => ?_⟩
  have read : coarseMass n a y = fineMass n x x := by
    rw [riesz_apply, riesz_apply]
    exact same
  have cauchy : coarseMass n a y ^ 2 ≤ coarseMass n a a * coarseMass n y y := by
    apply BilinForm.apply_sq_le_of_symm _ _ _ _ _
    · intro v
      by_cases zero : v = 0
      · simp [zero]
      · exact ((coarse_metric n).pos v zero).le
    · exact (BilinForm.isSymm_iff.mp (coarse_metric n).symm)
  rw [read] at cauchy
  have le := cauchy.trans (mul_le_mul_of_nonneg_left bound nonnegA)
  exact (mul_lt_mul_of_pos_right smaller (nonnegA.trans_lt smaller)).not_ge (by
    simpa only [pow_two] using le)

/-- Exact difference energies across the zero margin of the two-branch remap. -/
theorem difference_control (n : ℕ) (ε : ℝ) (positive : 0 < ε) :
    let x₀ := copyInput n (-5)
    let x₁ := copyInput n (-5-ε)
    fineMass n (x₀-x₁) (x₀-x₁) = ε^2/2 ∧
      coarseMass n (remap n x₀ - remap n x₁) (remap n x₀ - remap n x₁) = (1-ε)^2/2 := by
  dsimp only
  have input : copyInput n (-5) - copyInput n (-5-ε) = inject n (ε • p n) := by
    simp only [copyInput, add_sub_add_right_eq_sub, ← map_sub]
    congr 1
    module
  have output : remap n (copyInput n (-5)) - remap n (copyInput n (-5-ε)) = (ε-1) • p n := by
    rw [remap_copyInput n (-5), if_pos (by norm_num), remap_copyInput n (-5-ε), if_neg (by linarith)]
    module
  constructor
  · rw [input, inject_isometry, BilinForm.smul_left, BilinForm.smul_right, p_energy]
    ring
  · rw [output, BilinForm.smul_left, BilinForm.smul_right, p_energy]
    ring

/-- Switching at the exact copy threshold gives unbounded gain on differences. -/
theorem difference_gain_unbounded (n : ℕ) (g : ℝ) (hg : 0 ≤ g) : ∃ x y : Fine n,
    g * fineMass n (x-y) (x-y) <
      coarseMass n (remap n x - remap n y) (remap n x - remap n y) := by
  have scale : 0 < g + 2 := by linarith
  let ε := (g+2)⁻¹
  have positive : 0 < ε := inv_pos.mpr scale
  have inverse : ε * (g+2) = 1 := inv_mul_cancel₀ scale.ne'
  have remaining : 1 - ε = (g+1) * ε := by nlinarith only [inverse]
  have control := difference_control n ε positive
  refine ⟨copyInput n (-5), copyInput n (-5-ε), ?_⟩
  rw [control.1, control.2]
  calc
    _ < (g+1)^2 * (ε^2/2) := mul_lt_mul_of_pos_right (by nlinarith only [hg, sq_nonneg g])
      (by positivity)
    _ = _ := by rw [remaining, mul_pow]; ring

end
end Max.RemeshingAdaptiveHaloStrip

/-- info: 'Max.RemeshingAdaptiveHaloStrip.copyMargin_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAdaptiveHaloStrip.copyMargin_eq

/-- info: 'Max.RemeshingAdaptiveHaloStrip.copy_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAdaptiveHaloStrip.copy_control

/-- info: 'Max.RemeshingAdaptiveHaloStrip.refuses_far_on_some_input' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAdaptiveHaloStrip.refuses_far_on_some_input

/-- info: 'Max.RemeshingAdaptiveHaloStrip.difference_gain_unbounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAdaptiveHaloStrip.difference_gain_unbounded
