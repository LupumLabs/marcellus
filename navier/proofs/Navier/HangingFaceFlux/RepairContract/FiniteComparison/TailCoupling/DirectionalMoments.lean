import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalSpectralMass

/-! One-action quadratic envelopes for the mass of an exact closed spectral band. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalMoments

noncomputable section

open DirectionalSpectralMass (bandMass bandMass_le_full)
open Module.End SelectedBand

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Pair the three quadratic coefficients with the probe and a stored action. -/
def quadraticMoment (q : Fin 3 → ℝ) (c y : X) : ℝ :=
  q 0 * ‖c‖ ^ 2 + q 1 * inner ℝ c y + q 2 * ‖y‖ ^ 2

/-- Worst-case radius from a norm defect on the stored action. -/
def quadraticRadius (q : Fin 3 → ℝ) (c y : X) (η : ℝ) : ℝ :=
  |q 1| * (η * ‖c‖) + |q 2| * (η * (2 * ‖y‖ + η))

private theorem band_projection_eigenvector [FiniteDimensional ℝ X] (T : X →L[ℝ] X)
    (hT : T.toLinearMap.IsSymmetric) (a b v : ℝ) (x : X) (hx : T x = v • x) :
    (space T a b).starProjection x = (Set.Icc a b).indicator (fun _ => x) v := by
  have he : x ∈ eigenspace T.toLinearMap v := mem_eigenspace_iff.mpr hx
  by_cases hv : v ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hv]
    exact (space T a b).starProjection_eq_self_iff.mpr (eigenspace_le T hv he)
  · rw [Set.indicator_of_notMem hv]
    apply (space T a b).starProjection_apply_eq_zero_iff.mpr
    have ho : space T a b ≤ (eigenspace T.toLinearMap v)ᗮ := by
      apply iSup_le
      intro μ u hu w hw
      exact hT.orthogonalFamily_eigenspaces (i := v) (j := μ.val)
        (fun h => hv (h ▸ μ.property)) ⟨w, hw⟩ ⟨u, hu⟩
    exact (Submodule.orthogonal_le ho) ((eigenspace T.toLinearMap v).le_orthogonal_orthogonal he)

/-- A complete orthonormal eigenbasis charges every closed-band eigendirection. -/
theorem bandMass_coordinates [FiniteDimensional ℝ X] (T : X →L[ℝ] X)
    (hT : T.toLinearMap.IsSymmetric) (a b : ℝ) (c : X) {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ X) (val : Fin n → ℝ) (he : ∀ i, T (e i) = val i • e i) :
    (∑ i, (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (val i) * (inner ℝ (e i) c)^2) =
      bandMass T a b c := by
  rw [bandMass, ← e.sum_sq_norm_inner_right ((space T a b).starProjection c)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (space T a b).inner_starProjection_left_eq_right, band_projection_eigenvector T hT a b _ _ (he i)]
  by_cases hi : val i ∈ Set.Icc a b
  · simp [Set.indicator_of_mem hi, Real.norm_eq_abs]
  · simp [Set.indicator_of_notMem hi]

/-- A pointwise sandwich on `[0,1]` bounds the whole closed band by three exact moments. -/
theorem quadratic_sandwich [FiniteDimensional ℝ X] (T : X →L[ℝ] X)
    (hT : T.toLinearMap.IsSymmetric)
    (hpositive : ∀ x : X, 0 ≤ inner ℝ (T x) x ∧ inner ℝ (T x) x ≤ ‖x‖ ^ 2)
    (a b : ℝ) (l h : Fin 3 → ℝ) (c : X)
    (hl : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      l 0 + l 1 * t + l 2 * t ^ 2 ≤ (Set.Icc a b).indicator (fun _ => (1 : ℝ)) t)
    (hh : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Set.Icc a b).indicator (fun _ => (1 : ℝ)) t ≤ h 0 + h 1 * t + h 2 * t ^ 2) :
    bandMass T a b c ∈ Set.Icc (quadraticMoment l c (T c)) (quadraticMoment h c (T c)) := by
  let n := Module.finrank ℝ X
  let e := hT.eigenvectorBasis (n := n) rfl
  let val := hT.eigenvalues (n := n) rfl
  let weight (i : Fin n) := (inner ℝ (e i) c) ^ 2
  have he (i : Fin n) : T (e i) = val i • e i := hT.apply_eigenvectorBasis rfl i
  have hval (i : Fin n) : val i ∈ Set.Icc (0 : ℝ) 1 := by
    have h' := hpositive (e i)
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq,
      e.orthonormal.norm_eq_one, one_pow, mul_one] at h'
    exact h'
  have hcoord (i : Fin n) : inner ℝ (e i) (T c) = val i * inner ℝ (e i) c := by
    rw [← hT.apply_clm, he, real_inner_smul_left]
  have h0 : ∑ i, weight i = ‖c‖ ^ 2 := by
    simpa only [weight, Real.norm_eq_abs, sq_abs] using e.sum_sq_norm_inner_right c
  have h1 : ∑ i, val i * weight i = inner ℝ c (T c) := by
    rw [← e.sum_inner_mul_inner c (T c)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcoord, show inner ℝ c (e i) = inner ℝ (e i) c from real_inner_comm _ _]
    unfold weight
    ring
  have h2 : ∑ i, val i ^ 2 * weight i = ‖T c‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, hcoord, mul_pow, weight] using e.sum_sq_norm_inner_right (T c)
  have hm : ∑ i, ((Set.Icc a b).indicator (fun _ => (1 : ℝ)) (val i) * weight i) = bandMass T a b c :=
    bandMass_coordinates T hT a b c e val he
  have hmoment (q : Fin 3 → ℝ) :
      (∑ i, ((q 0 + q 1 * val i + q 2 * val i ^ 2) * weight i)) = quadraticMoment q c (T c) := by
    rw [quadraticMoment, ← h0, ← h1, ← h2]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Set.mem_Icc, ← hm, ← hmoment l, ← hmoment h]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl _ (hval i)) (sq_nonneg _),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hh _ (hval i)) (sq_nonneg _)⟩

/-- A single norm defect gives both moment radii without a second action. -/
theorem quadratic_action_error (q : Fin 3 → ℝ) (c x y : X) {η : ℝ} (hη : ‖x - y‖ ≤ η) :
    |quadraticMoment q c x - quadraticMoment q c y| ≤ quadraticRadius q c y η := by
  have hp : |inner ℝ c x - inner ℝ c y| ≤ η * ‖c‖ := by
    rw [← inner_sub_right, mul_comm η]
    exact (abs_real_inner_le_norm c (x - y)).trans (mul_le_mul_of_nonneg_left hη (norm_nonneg _))
  have hnx := (norm_sub_norm_le x y).trans hη
  have hny := norm_sub_norm_le y x
  rw [norm_sub_rev] at hny
  have hd : |‖x‖ - ‖y‖| ≤ η := abs_le.mpr ⟨by linarith only [hη, hny], hnx⟩
  have hs : ‖x‖ + ‖y‖ ≤ 2 * ‖y‖ + η := by linarith only [hnx]
  have hn : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ η * (2 * ‖y‖ + η) := by
    rw [show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul hd hs (add_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans hη)
  have he : quadraticMoment q c x - quadraticMoment q c y =
      q 1 * (inner ℝ c x - inner ℝ c y) + q 2 * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
    unfold quadraticMoment
    ring
  rw [he, quadraticRadius]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hn (abs_nonneg _))

/-- Conservative candidate-data interval, clipped by positivity and the full probe mass. -/
theorem quadratic_sandwich_of_action [FiniteDimensional ℝ X] (T : X →L[ℝ] X)
    (hT : T.toLinearMap.IsSymmetric)
    (hpositive : ∀ x : X, 0 ≤ inner ℝ (T x) x ∧ inner ℝ (T x) x ≤ ‖x‖ ^ 2)
    (a b : ℝ) (l h : Fin 3 → ℝ) (c y : X) {η : ℝ} (hη : ‖T c - y‖ ≤ η)
    (hl : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      l 0 + l 1 * t + l 2 * t ^ 2 ≤ (Set.Icc a b).indicator (fun _ => (1 : ℝ)) t)
    (hh : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Set.Icc a b).indicator (fun _ => (1 : ℝ)) t ≤ h 0 + h 1 * t + h 2 * t ^ 2) :
    bandMass T a b c ∈ Set.Icc
      (max 0 (quadraticMoment l c y - quadraticRadius l c y η))
      (min (‖c‖ ^ 2) (quadraticMoment h c y + quadraticRadius h c y η)) := by
  obtain ⟨hlo, hhi⟩ := quadratic_sandwich T hT hpositive a b l h c hl hh
  have el := (abs_le.mp (quadratic_action_error l c _ y hη)).1
  have eh := (abs_le.mp (quadratic_action_error h c _ y hη)).2
  refine ⟨max_le (sq_nonneg _) ?_, le_min (bandMass_le_full T a b c) ?_⟩
  · linarith only [hlo, el]
  · linarith only [hhi, eh]

/-- Coefficients of the parabola through zero at the two band endpoints with peak one. -/
def starterLower : Fin 3 → ℝ :=
  ![-4 * (1/20) * (2299/10000) / ((2299/10000 - 1/20) ^ 2),
    4 * (1/20 + 2299/10000) / ((2299/10000 - 1/20) ^ 2),
    -4 / ((2299/10000 - 1/20) ^ 2)]

/-- Coefficients of the upper envelope (t(1-t)/(19/400)). -/
def starterUpper : Fin 3 → ℝ := ![0, 400/19, -400/19]

private theorem closed_minorant (a b t : ℝ) (hab : a < b) :
    4 * (t - a) * (b - t) / (b - a) ^ 2 ≤
      (Set.Icc a b).indicator (fun _ => (1 : ℝ)) t := by
  by_cases ht : t ∈ Set.Icc a b
  · rw [Set.indicator_of_mem ht, div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hab))]
    nlinarith only [sq_nonneg (2 * t - a - b)]
  · rw [Set.indicator_of_notMem ht]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have ht' : t < a ∨ b < t := by
      by_contra! h
      exact ht ⟨h.1, h.2⟩
    rcases ht' with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (sub_nonpos.mpr h.le)) (sub_nonneg.mpr (h.trans hab).le)
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num)
        (sub_nonneg.mpr (hab.trans h).le)) (sub_nonpos.mpr h.le)

theorem starter_lower_sign (t : ℝ) :
    starterLower 0 + starterLower 1 * t + starterLower 2 * t ^ 2 ≤
      (Set.Icc (1/20 : ℝ) (2299/10000)).indicator (fun _ => (1 : ℝ)) t := by
  have he : starterLower 0 + starterLower 1 * t + starterLower 2 * t ^ 2 =
      4 * (t - (1/20)) * ((2299/10000) - t) / ((2299/10000 - 1/20) ^ 2) := by
    change -4 * (1/20) * (2299/10000) / ((2299/10000 - 1/20) ^ 2) +
      (4 * (1/20 + 2299/10000) / ((2299/10000 - 1/20) ^ 2)) * t +
      (-4 / ((2299/10000 - 1/20) ^ 2)) * t ^ 2 = _
    ring
  rw [he]
  exact closed_minorant _ _ _ (by norm_num)

theorem starter_upper_sign (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Set.Icc (1/20 : ℝ) (2299/10000)).indicator (fun _ => (1 : ℝ)) t ≤
      starterUpper 0 + starterUpper 1 * t + starterUpper 2 * t ^ 2 := by
  have he : starterUpper 0 + starterUpper 1 * t + starterUpper 2 * t ^ 2 =
      (t - t ^ 2) / (19/400) := by
    change 0 + (400/19) * t + (-400/19) * t ^ 2 = _
    ring
  rw [he]
  by_cases hi : t ∈ Set.Icc (1/20 : ℝ) (2299/10000)
  · rw [Set.indicator_of_mem hi, le_div_iff₀ (by norm_num : (0 : ℝ) < 19/400)]
    have ha : (1/20 : ℝ) ≤ t := hi.1
    have hb : t ≤ (2299/10000 : ℝ) := hi.2
    have hs := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1 - t - (1/20) by linarith only [hb])
    nlinarith only [hs]
  · rw [Set.indicator_of_notMem hi]
    exact div_nonneg (by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]) (by norm_num)

/-- The registered band's checked interval from a single stored action and its norm defect. -/
theorem starter_one_action [FiniteDimensional ℝ X] (T : X →L[ℝ] X)
    (hT : T.toLinearMap.IsSymmetric)
    (hpositive : ∀ x : X, 0 ≤ inner ℝ (T x) x ∧ inner ℝ (T x) x ≤ ‖x‖ ^ 2)
    (c y : X) {η : ℝ} (hη : ‖T c - y‖ ≤ η) :
    bandMass T (1/20) (2299/10000) c ∈ Set.Icc
      (max 0 (quadraticMoment starterLower c y - quadraticRadius starterLower c y η))
      (min (‖c‖ ^ 2) (quadraticMoment starterUpper c y + quadraticRadius starterUpper c y η)) :=
  quadratic_sandwich_of_action T hT hpositive _ _ starterLower starterUpper c y hη
    (fun t _ => starter_lower_sign t) starter_upper_sign

/-- The physical compression supplies symmetry and the form bounds of the starter certificate. -/
theorem physical_starter_one_action (U W : Submodule ℝ X)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] [FiniteDimensional ℝ U]
    (c y : U) {η : ℝ} (hη : ‖physical U W c - y‖ ≤ η) :
    bandMass (physical U W) (1/20) (2299/10000) c ∈ Set.Icc
      (max 0 (quadraticMoment starterLower c y - quadraticRadius starterLower c y η))
      (min (‖c‖ ^ 2) (quadraticMoment starterUpper c y + quadraticRadius starterUpper c y η)) := by
  apply starter_one_action _ (physical_symmetric U W) _ c y hη
  intro u
  rw [physical_energy]
  exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le (u : X)) 2⟩

/-- A probe at the lower endpoint is included with its entire mass. -/
theorem starter_lower_endpoint [FiniteDimensional ℝ X] (T : X →L[ℝ] X) {c : X}
    (hc : T c = (1/20 : ℝ) • c) :
    bandMass T (1/20) (2299/10000) c = ‖c‖ ^ 2 := by
  have h : (1/20 : ℝ) ∈ Set.Icc (1/20 : ℝ) (2299/10000) := by norm_num
  rw [bandMass, (space T _ _).starProjection_eq_self_iff.mpr
    (eigenspace_le T h (mem_eigenspace_iff.mpr hc))]

/-- The starting upper envelope certifies zero overlap for an exact unit-eigenvalue action. -/
theorem starter_zero_overlap [FiniteDimensional ℝ X] (T : X →L[ℝ] X)
    (hT : T.toLinearMap.IsSymmetric)
    (hpositive : ∀ x : X, 0 ≤ inner ℝ (T x) x ∧ inner ℝ (T x) x ≤ ‖x‖ ^ 2)
    {c : X} (hc : T c = c) : bandMass T (1/20) (2299/10000) c = 0 := by
  have hd : ‖T c - c‖ ≤ 0 := by rw [hc, sub_self, norm_zero]
  have h := (starter_one_action T hT hpositive c c hd).2.trans (min_le_right _ _)
  have hq : quadraticMoment starterUpper c c = 0 := by
    change 0 * ‖c‖ ^ 2 + (400/19) * inner ℝ c c + (-400/19) * ‖c‖ ^ 2 = 0
    rw [real_inner_self_eq_norm_sq]
    ring
  rw [hq, show quadraticRadius starterUpper c c 0 = 0 by simp [quadraticRadius], add_zero] at h
  exact le_antisymm h (sq_nonneg _)

section FiveCell

open RangeCertificate
open SelectedBand.FiveCell (operator trial)
open RectangularSweep.RT0Weak (weakKernel)

local instance (k : ℕ) : FiniteDimensional ℝ (trial k) := LinearMap.finiteDimensional_range _
local instance (k : ℕ) : FiniteDimensional ℝ (nativeQuotient k) := Submodule.finiteDimensional_inf_left _ _

/-- Here the `t(1-t)` moment is exactly the physical gradient energy outside the trial. -/
theorem band_mass_le_gradient_tail (k : ℕ) (c : nativeQuotient k) :
    bandMass (operator k) (1/20) (2299/10000) c ≤
      (400/19) * ‖(trial k)ᗮ.starProjection (weakKernelᗮ.starProjection (c : PatchField))‖ ^ 2 := by
  let v := weakKernelᗮ.starProjection (c : PatchField)
  have hproject : ‖operator k c‖ = ‖(trial k).starProjection v‖ := by
    change ‖(nativeQuotient k).starProjection v‖ = _
    rw [DegreeEdgeTransport.quotient_detect (trial k) (nativeSpace k) weakKernelᗮ
      inf_le_left (inf_le_right.trans weakKernel.le_orthogonal_orthogonal)]
  have henergy : inner ℝ c (operator k c) = ‖v‖ ^ 2 := by
    rw [real_inner_comm, show operator k = physical (nativeQuotient k) weakKernelᗮ from rfl,
      physical_energy]
  have h := (physical_starter_one_action (nativeQuotient k) weakKernelᗮ c (operator k c)
    (η := 0) (by change ‖operator k c - operator k c‖ ≤ 0; simp)).2.trans (min_le_right _ _)
  change bandMass (operator k) _ _ c ≤ _ at h
  rw [show quadraticRadius starterUpper c (operator k c) 0 = 0 by simp [quadraticRadius], add_zero] at h
  have heq : quadraticMoment starterUpper c (operator k c) =
      (400/19) * ‖(trial k)ᗮ.starProjection v‖ ^ 2 := by
    change 0 * ‖c‖ ^ 2 + (400/19) * inner ℝ c (operator k c) + (-400/19) * ‖operator k c‖ ^ 2 = _
    rw [hproject, henergy, (trial k).norm_sq_eq_add_norm_sq_starProjection v]
    ring
  rwa [heq] at h

/-- A one-sided certificate can check only the out-of-trial midpoint and the conforming
residual. The tail can be evaluated without a quotient solve for the gradient action. -/
theorem band_mass_le_midpoint_tail (k : ℕ) (c : nativeQuotient k) {s g : PatchField}
    (hs : s ∈ weakKernel) (hg : g ∈ weakKernelᗮ) {d r : ℝ}
    (hd : ‖(c : PatchField) - s - g‖ ≤ d)
    (hr : ‖(trial k)ᗮ.starProjection (DirectionalSpectralMass.midpoint (c : PatchField) s g)‖ ≤ r) :
    bandMass (operator k) (1/20) (2299/10000) c ≤ (400/19) * (r + d/2) ^ 2 := by
  let F := (trial k)ᗮ.starProjection
  let v := weakKernelᗮ.starProjection (c : PatchField)
  let w := DirectionalSpectralMass.midpoint (c : PatchField) s g
  have hdiff : ‖F v - F w‖ ≤ d / 2 := by
    rw [← map_sub]
    refine (((trial k)ᗮ).norm_starProjection_apply_le (v-w)).trans ?_
    rw [DirectionalSpectralMass.midpoint_error weakKernelᗮ (c : PatchField)
      (weakKernel.le_orthogonal_orthogonal hs) hg]
    exact div_le_div_of_nonneg_right hd (by norm_num)
  have ht : ‖F v‖ ≤ ‖F v - F w‖ + ‖F w‖ := by
    simpa only [sub_add_cancel] using norm_add_le (F v - F w) (F w)
  have hb : ‖F v‖ ≤ r + d/2 := by
    change ‖F w‖ ≤ r at hr
    linarith only [ht, hr, hdiff]
  exact (band_mass_le_gradient_tail k c).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by norm_num))

end FiveCell

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalMoments
