import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalMoments

/-! A closed-band quartic upper bound from the norm of a quadratic filter.
The direct norm needs two actions. A monomial evaluation of the quartic
against the probe would use powers through degree four. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalQuartic

noncomputable section

open DirectionalSpectralMass (bandMass bandMass_transfer)
open DirectionalMoments (bandMass_coordinates)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def quadratic (l r t : ℝ) : ℝ := (t - l) * (r - t)

/-- The smaller endpoint value of the quadratic on the registered window. -/
def endpointMin (l a b r : ℝ) : ℝ := min (quadratic l r a) (quadratic l r b)

theorem endpointMin_pos {l a b r : ℝ} (hl : l < a) (hab : a < b) (hr : b < r) :
    0 < endpointMin l a b r := by
  unfold endpointMin quadratic
  exact lt_min (mul_pos (sub_pos.mpr hl) (sub_pos.mpr (hab.trans hr)))
    (mul_pos (sub_pos.mpr (hl.trans hab)) (sub_pos.mpr hr))

/-- The floor holds at every point of the closed interval, including its endpoints. -/
theorem endpointMin_le_quadratic {l a b r t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    endpointMin l a b r ≤ quadratic l r t := by
  have hleft : 0 ≤ t - a := sub_nonneg.mpr ht.1
  have hright : 0 ≤ b - t := sub_nonneg.mpr ht.2
  refine le_of_mul_le_mul_left ?_ (sub_pos.mpr hab)
  calc
    (b - a) * endpointMin l a b r =
        (b - t) * endpointMin l a b r + (t - a) * endpointMin l a b r := by ring
    _ ≤ (b - t) * quadratic l r a + (t - a) * quadratic l r b :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hright)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hleft)
    _ ≤ (b - a) * quadratic l r t := by
      have h : (b - a) * quadratic l r t -
          ((b - t) * quadratic l r a + (t - a) * quadratic l r b) =
          (b - a) * (t - a) * (b - t) := by
        unfold quadratic
        ring
      have hnonneg := mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) hleft) hright
      linarith only [h, hnonneg]

/-- The quadratic action on the probe, evaluated from two stored vectors. -/
def filtered (l r : ℝ) (c y₁ y₂ : X) : X := -y₂ + (l + r) • y₁ - (l * r) • c

/-- The squared filter is a majorant after division by the endpoint floor squared. -/
theorem scaled_bandMass_le_filter [FiniteDimensional ℝ X] (T : X →L[ℝ] X)
    (hsymm : T.toLinearMap.IsSymmetric) {l a b r : ℝ}
    (hl : l < a) (hab : a < b) (hr : b < r) (c : X) :
    endpointMin l a b r ^ 2 * bandMass T a b c ≤ ‖filtered l r c (T c) (T (T c))‖ ^ 2 := by
  let n := Module.finrank ℝ X
  let e := hsymm.eigenvectorBasis (n := n) rfl
  let val := hsymm.eigenvalues (n := n) rfl
  let weight (i : Fin n) := (inner ℝ (e i) c)^2
  let y := filtered l r c (T c) (T (T c))
  have he (i : Fin n) : T (e i) = val i • e i := hsymm.apply_eigenvectorBasis rfl i
  have hcoord (i : Fin n) (x : X) : inner ℝ (e i) (T x) = val i * inner ℝ (e i) x := by
    rw [← hsymm.apply_clm, he, real_inner_smul_left]
  have hy (i : Fin n) : inner ℝ (e i) y = quadratic l r (val i) * inner ℝ (e i) c := by
    simp only [y, filtered, inner_sub_right, inner_add_right, inner_neg_right, real_inner_smul_right,
      hcoord, quadratic]
    ring
  have hynorm : ∑ i, quadratic l r (val i)^2 * weight i = ‖y‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, hy, mul_pow, weight] using e.sum_sq_norm_inner_right y
  change endpointMin l a b r ^ 2 * bandMass T a b c ≤ ‖y‖ ^ 2
  rw [← bandMass_coordinates T hsymm a b c e val he, Finset.mul_sum, ← hynorm]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases hi : val i ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hi, mul_one]
    exact pow_le_pow_left₀ (endpointMin_pos hl hab hr).le (endpointMin_le_quadratic hab hi) 2
  · rw [Set.indicator_of_notMem hi, mul_zero]
    exact sq_nonneg _

/-- The second action defect charges the first through the operator's contraction. -/
theorem filtered_action_error (T : X →L[ℝ] X) (hnorm : ∀ x, ‖T x‖ ≤ ‖x‖)
    (l r : ℝ) (c y₁ y₂ : X) {η₀ η₁ : ℝ}
    (h₀ : ‖T c - y₁‖ ≤ η₀) (h₁ : ‖T y₁ - y₂‖ ≤ η₁) :
    ‖filtered l r c (T c) (T (T c)) - filtered l r c y₁ y₂‖ ≤ (1 + |l + r|) * η₀ + η₁ := by
  have hsecond : ‖T (T c) - y₂‖ ≤ η₀ + η₁ := by
    have htri := dist_triangle (T (T c)) (T y₁) y₂
    simp only [dist_eq_norm, ← map_sub] at htri
    exact htri.trans (add_le_add ((hnorm _).trans h₀) h₁)
  have hdiff : filtered l r c (T c) (T (T c)) - filtered l r c y₁ y₂ =
      -(T (T c) - y₂) + (l + r) • (T c - y₁) := by
    simp only [filtered, smul_sub]
    abel
  rw [hdiff]
  calc
    _ ≤ ‖-(T (T c) - y₂)‖ + ‖(l + r) • (T c - y₁)‖ := norm_add_le _ _
    _ ≤ (η₀ + η₁) + |l + r| * η₀ := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
      exact add_le_add hsecond (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _))
    _ = (1 + |l + r|) * η₀ + η₁ := by ring

/-- Whole-band physical mass upper bound from two action defects and an enclosed probe. -/
theorem two_action_bound [FiniteDimensional ℝ X] (T : X →L[ℝ] X)
    (hsymm : T.toLinearMap.IsSymmetric) (hnorm : ∀ x, ‖T x‖ ≤ ‖x‖)
    {l a b r : ℝ} (hl : l < a) (hab : a < b) (hr : b < r)
    (x c y₁ y₂ : X) {L₀ η₀ η₁ ε : ℝ}
    (h₀ : ‖T c - y₁‖ ≤ η₀) (h₁ : ‖T y₁ - y₂‖ ≤ η₁)
    (hL₀ : ‖filtered l r c y₁ y₂‖ ≤ L₀) (hε : ‖x - c‖ ≤ ε) :
    bandMass T a b x ≤ ((L₀ + (1 + |l + r|) * η₀ + η₁) / endpointMin l a b r + ε)^2 := by
  let L := L₀ + (1 + |l + r|) * η₀ + η₁
  let d := endpointMin l a b r
  have hd : 0 < d := endpointMin_pos hl hab hr
  have hL : ‖filtered l r c (T c) (T (T c))‖ ≤ L := by
    have herr := filtered_action_error T hnorm l r c y₁ y₂ h₀ h₁
    have htri := norm_sub_norm_le (filtered l r c (T c) (T (T c))) (filtered l r c y₁ y₂)
    dsimp only [L]
    linarith only [herr, htri, hL₀]
  have hquot : 0 ≤ L / d := div_nonneg ((norm_nonneg _).trans hL) hd.le
  have hband : bandMass T a b c ≤ (L / d)^2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hd), mul_comm (bandMass T a b c)]
    exact (scaled_bandMass_le_filter T hsymm hl hab hr c).trans
      (pow_le_pow_left₀ (norm_nonneg _) hL 2)
  have htrial : bandMass T a b c ∈ Set.Icc 0 ((L / d)^2) := ⟨sq_nonneg _, hband⟩
  have h := (bandMass_transfer T a b (sq_nonneg _) hε htrial).2
  simpa only [Real.sqrt_sq hquot] using h

/-- Orthogonal physical compression supplies the contraction for the registered band. -/
theorem physical_two_action_bound (U W : Submodule ℝ X)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] [FiniteDimensional ℝ U]
    {l r : ℝ} (hl : l < 1/20) (hr : 2299/10000 < r)
    (x c y₁ y₂ : U) {L₀ η₀ η₁ ε : ℝ}
    (h₀ : ‖SelectedBand.physical U W c - y₁‖ ≤ η₀)
    (h₁ : ‖SelectedBand.physical U W y₁ - y₂‖ ≤ η₁)
    (hL₀ : ‖filtered l r c y₁ y₂‖ ≤ L₀) (hε : ‖x - c‖ ≤ ε) :
    bandMass (SelectedBand.physical U W) (1/20) (2299/10000) x ≤
      ((L₀ + (1 + |l + r|) * η₀ + η₁) / endpointMin l (1/20) (2299/10000) r + ε)^2 := by
  refine two_action_bound _ (SelectedBand.physical_symmetric U W) ?_ hl (by norm_num) hr
    x c y₁ y₂ h₀ h₁ hL₀ hε
  intro v
  change ‖U.starProjection (W.starProjection (v : X))‖ ≤ ‖(v : X)‖
  exact (U.norm_starProjection_apply_le _).trans (W.norm_starProjection_apply_le _)

section FiveCell

open RangeCertificate
open SelectedBand.FiveCell (operator trial)
open RectangularSweep.RT0Weak (weakKernel)
open DirectionalSpectralMass (probe)

local instance (k : ℕ) : FiniteDimensional ℝ (trial k) := LinearMap.finiteDimensional_range _
local instance (k : ℕ) : FiniteDimensional ℝ (nativeQuotient k) :=
  Submodule.finiteDimensional_inf_left _ _

/-- At every order, the input defects concern the actual compression and normalized probe. -/
theorem five_cell_probe_bound (k : ℕ) {l r : ℝ} (hl : l < 1/20) (hr : 2299/10000 < r)
    (c y₁ y₂ : nativeQuotient k) {L₀ η₀ η₁ ε : ℝ}
    (h₀ : ‖operator k c - y₁‖ ≤ η₀) (h₁ : ‖operator k y₁ - y₂‖ ≤ η₁)
    (hL₀ : ‖filtered l r c y₁ y₂‖ ≤ L₀) (hε : ‖probe k - c‖ ≤ ε) :
    bandMass (operator k) (1/20) (2299/10000) (probe k) ≤
      ((L₀ + (1 + |l + r|) * η₀ + η₁) / endpointMin l (1/20) (2299/10000) r + ε)^2 :=
  physical_two_action_bound (nativeQuotient k) weakKernelᗮ hl hr (probe k) c y₁ y₂ h₀ h₁ hL₀ hε

end FiveCell

/-- At the exact lower endpoint the probe contributes its full mass, and the squared
two-action filter recovers this mass with zero defect. -/
theorem lower_endpoint_control :
    let T := (1/20 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    bandMass T (1/20) (2299/10000) 2 = 4 ∧
      (‖filtered 0 1 (2 : ℝ) (T 2) (T (T 2))‖ / endpointMin 0 (1/20) (2299/10000) 1)^2 = 4 := by
  intro T
  constructor
  · rw [DirectionalMoments.starter_lower_endpoint T (by rfl)]
    norm_num [Real.norm_eq_abs]
  · have h₁ : T 2 = 1/10 := by
      change (1/20 : ℝ) * 2 = 1/10
      norm_num
    have h₂ : T (T 2) = 1/200 := by
      rw [h₁]
      change (1/20 : ℝ) * (1/10) = 1/200
      norm_num
    rw [h₂, h₁]
    norm_num [filtered, endpointMin, quadratic, Real.norm_eq_abs, smul_eq_mul, min_def]

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalQuartic
