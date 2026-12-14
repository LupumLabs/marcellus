import Mhd.Hall.HallCorrectionContinuation
import Mhd.Hall.HallTemporalDefect

/-!
# A strong correction enclosure for the native Hall midpoint

The approximate inverse acts only on curl displacements. A diagonal
quadratic bound controls the enclosure. First differences of the weighted
gathered current transfer the directional margin to every point of the
enclosure. The endpoint error uses the cell-volume weighted norm.
-/

namespace Mhd.HallMidpoint

open HallAdjoint (Triple)
open HallGuideCovariance (exactSector)
open HallTerminalObservation (nativeSize)
open HallCurrentStress NativeHallGuide

noncomputable section

variable {Site : Type*} (grid : Grid Site) (k : Site → ℝ) (guide : Triple) (h : ℝ)
  (x₀ c : Density Site)

/-- The native Hall rate with its codomain restricted to curl displacements. -/
def correctionRate : Density Site →ₗ[ℝ] Density Site →ₗ[ℝ] exactSector grid :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟨bilinearRate grid k u v, bilinearRate_in_range grid k u v⟩)
    (by intros; apply Subtype.ext; simp [bilinearRate, bilinearElectric_add_left, add_comm])
    (by intros; apply Subtype.ext; simp [bilinearRate, bilinearElectric_smul_left])
    (by intros; apply Subtype.ext; simp [bilinearRate, bilinearElectric_add_right, add_comm])
    (by intros; apply Subtype.ext; simp [bilinearRate, bilinearElectric_smul_right])

/-- Linearization at the trial, including its guide. -/
def correctionLinear : Module.End ℝ (exactSector grid) :=
  LinearMap.id - (h / 2) •
    ((correctionRate grid k c + (correctionRate grid k).flip (c + constant guide)).comp
      (exactSector grid).subtype)

def correctionResidual (hc : c - x₀ ∈ exactSector grid) : exactSector grid :=
  ⟨midpointResidual grid k guide h x₀ c, (exactSector grid).sub_mem hc
    ((exactSector grid).smul_mem _ (rate_in_range grid k _))⟩

private theorem correction_expand (e : exactSector grid) :
    midpointResidual grid k guide h x₀ (c + e) =
      midpointResidual grid k guide h x₀ c +
        ↑(correctionLinear grid k guide h c e - (h / 2) • correctionRate grid k e e) := by
  have he (z : Density Site) :
      rate grid k (z + constant guide) = bilinearRate grid k z (z + constant guide) := by
    rw [← bilinearRate_self]
    simp only [bilinearRate, bilinearElectric_add_left, bilinearElectric_constant_left, add_zero]
  change _ = _ + ((e : Density Site) - (h / 2) •
    (bilinearRate grid k c e + bilinearRate grid k e (c + constant guide)) -
    (h / 2) • bilinearRate grid k e e)
  rw [midpointResidual, midpointResidual, he, he, add_right_comm c (e : Density Site)]
  simp only [bilinearRate, bilinearElectric_add_left, bilinearElectric_add_right,
    map_add, neg_add, smul_add]
  abel

private theorem correction_derivative (e d : exactSector grid) :
    correctionLinear grid k guide h c d -
        (h / 2) • (correctionRate grid k e d + correctionRate grid k d e) =
      correctionLinear grid k guide h (c + e) d := by
  let B := correctionRate grid k
  change d - (h / 2) • (B c d + B d (c + constant guide)) -
    (h / 2) • (B e d + B d e) =
      d - (h / 2) • (B (c + (e : Density Site)) d + B d (c + (e : Density Site) + constant guide))
  simp only [map_add, LinearMap.add_apply, smul_add]
  abel

variable [Fintype Site]

/-- All analytic inputs to the scalar check, independent of a radius or an
exact solution. The current-difference bounds may depend on the correction. -/
structure CorrectionBounds (X : AddGroupNorm (exactSector grid))
    (R : Module.End ℝ (exactSector grid)) (α η ε b σ EX : ℝ) : Prop where
  homogeneous : ∀ (a : ℝ) e, X (a • e) = |a| * X e
  sector : c - x₀ ∈ exactSector grid
  coercive : DirectionalCoercive grid k h c α
  margin_pos : 0 < α
  residual_nonneg : 0 ≤ η
  defect_nonneg : 0 ≤ ε
  quadratic_nonneg : 0 ≤ b
  stress_nonneg : 0 ≤ σ
  embedding_nonneg : 0 ≤ EX
  residual : X (R (correctionResidual grid k guide h x₀ c sector)) ≤ η
  defect : ∀ e, X (e - R (correctionLinear grid k guide h c e)) ≤ ε * X e
  quadratic : ∀ e : exactSector grid, X (R (correctionRate grid k e e)) ≤ b * X e ^ 2
  stress : ∀ e : exactSector grid, ∃ D,
    CurrentDifferenceBound grid k e D ∧ currentStressCap grid D ≤ σ * X e
  embedding : ∀ e : exactSector grid, nativeSize grid e ≤ EX * X e

variable {grid k guide h x₀ c} {X : AddGroupNorm (exactSector grid)}
  {R : Module.End ℝ (exactSector grid)} {α η ε b σ EX r : ℝ}

/-- The closed ball is invariant even at equality in the radius test.
This estimate does not require a strict margin at the corrected point. -/
theorem CorrectionBounds.self_map
    (cert : CorrectionBounds grid k guide h x₀ c X R α η ε b σ EX)
    (hself : η + ε * r + |h / 2| * b * r ^ 2 ≤ r) (e : exactSector grid) (he : X e ≤ r) :
    X (-R (correctionResidual grid k guide h x₀ c cert.sector) +
      (e - R (correctionLinear grid k guide h c e)) +
      (h / 2) • R (correctionRate grid k e e)) ≤ r := by
  let B := (correctionRate grid k).compl₁₂ (exactSector grid).subtype (exactSector grid).subtype
  have hbound := quadratic_correction_bound X cert.homogeneous
    (correctionLinear grid k guide h c) R B (correctionResidual grid k guide h x₀ c cert.sector)
    (t := h / 2) cert.defect_nonneg cert.quadratic_nonneg cert.residual cert.defect cert.quadratic
    zero_le_one e he
  rw [one_smul, one_mul] at hbound
  exact hbound.trans hself

theorem CorrectionBounds.transfer (cert : CorrectionBounds grid k guide h x₀ c X R α η ε b σ EX)
    (e : exactSector grid) (he : X e ≤ r) :
    DirectionalCoercive grid k h (c + e) (α - |h / 2| * σ * r / 2) := by
  obtain ⟨D, hD, hcap⟩ := cert.stress e
  have hle := hcap.trans (mul_le_mul_of_nonneg_left he cert.stress_nonneg)
  intro d hd
  have hshift := HallCurrentStress.directionalCoercive hD h d hd
  have hscale := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle (abs_nonneg h)) (sq_nonneg (nativeSize grid d))
  rw [metricPair_add_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [cert.coercive d hd, hshift, hscale]

private theorem correction_regular (guide : Triple) (hα : 0 < α)
    (hc : DirectionalCoercive grid k h c α) (d : exactSector grid)
    (hd : correctionLinear grid k guide h c d = 0) : d = 0 := by
  have hz : metricPair grid d (bilinearRate grid k d (c + constant guide)) = 0 := by
    linarith only [bilinearRate_skew grid k d d (c + constant guide)]
  have hw : metricPair grid d (correctionLinear grid k guide h c d) =
      nativeSize grid d ^ 2 + (h / 2) * metricPair grid c (rate grid k d) := by
    change metricPair grid d ((d : Density Site) - (h / 2) •
      (bilinearRate grid k c d + bilinearRate grid k d (c + constant guide))) = _
    rw [metricPair_sub_right, metricPair_smul_right, metricPair_add_right, hz,
      bilinearRate_skew grid k d c d, bilinearRate_self, nativeSize_sq]
    ring
  have hl := (hc d d.property).trans_eq hw.symm
  rw [hd, Submodule.coe_zero, show metricPair grid d 0 = 0 by
    simp [metricPair, HallAdjoint.Periodic.pair, HallAdjoint.dot]] at hl
  apply Subtype.ext
  apply (nativeSize_eq_zero_iff grid _).mp
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hl hα) (sq_nonneg _))

/-- A single affine-sector trial controls the error to every exact root.
No range hypothesis on the initial field is needed. -/
theorem midpoint_affine_error {m : Density Site} (hα : 0 < α)
    (hc : c - x₀ ∈ exactSector grid) (hcoerc : DirectionalCoercive grid k h c α)
    (hm : midpointResidual grid k guide h x₀ m = 0) :
    nativeSize grid (m - c) ≤ nativeSize grid (midpointResidual grid k guide h x₀ c) / α := by
  have hd : m - c ∈ exactSector grid := by
    rw [← sub_sub_sub_cancel_right m c x₀, sub_eq_zero.mp hm]
    exact (exactSector grid).sub_mem
      ((exactSector grid).smul_mem _ (rate_in_range grid k _)) hc
  have hw := midpointResidual_directional_work grid k guide h x₀ c (m - c)
  rw [add_sub_cancel, hm, zero_sub, ← neg_one_smul ℝ, metricPair_smul_right, neg_one_mul] at hw
  have hs := (neg_le_abs _).trans (abs_metricPair_le grid (m - c)
    (midpointResidual grid k guide h x₀ c))
  rw [le_div_iff₀ hα]
  rcases (nativeSize_nonneg grid (m - c)).eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    exact nativeSize_nonneg grid _
  apply le_of_mul_le_mul_left _ hp
  linarith only [hw, hcoerc _ hd, hs]

/-- Positive directional margin at one root excludes all competing fields. -/
theorem midpoint_unique_of_root_margin {m v : Density Site} (hα : 0 < α)
    (hcoerc : DirectionalCoercive grid k h m α)
    (hm : midpointResidual grid k guide h x₀ m = 0)
    (hv : midpointResidual grid k guide h x₀ v = 0) : v = m := by
  have hs : m - x₀ ∈ exactSector grid := by
    rw [sub_eq_zero.mp hm]
    exact (exactSector grid).smul_mem _ (rate_in_range grid k _)
  have hl := midpoint_affine_error hα hs hcoerc hv
  rw [hm, nativeSize_zero, zero_div] at hl
  exact sub_eq_zero.mp ((nativeSize_eq_zero_iff grid _).mp
    (le_antisymm hl (nativeSize_nonneg grid _)))

/-- The exact correction lies in the certified strong-norm ball. -/
theorem correction_enclosure_root
    (cert : CorrectionBounds grid k guide h x₀ c X R α η ε b σ EX)
    (hr : 0 < r) (hlt : ε < 1) (hself : η + ε * r + |h / 2| * b * r ^ 2 ≤ r)
    (hmargin : 0 < α - |h / 2| * σ * r / 2) :
    ∃ e : exactSector grid, X e ≤ r ∧ midpointResidual grid k guide h x₀ (c + e) = 0 := by
  let B := (correctionRate grid k).compl₁₂ (exactSector grid).subtype (exactSector grid).subtype
  have hreg (e : exactSector grid) (he : X e ≤ r) (d : exactSector grid)
      (hd : correctionLinear grid k guide h c d - (h / 2) • (B e d + B d e) = 0) : d = 0 :=
    correction_regular guide hmargin (cert.transfer e he) d
      ((correction_derivative grid k guide h c e d).symm.trans hd)
  obtain ⟨e, he, hf⟩ := quadratic_correction_exists X cert.homogeneous
    (correctionLinear grid k guide h c) R B (correctionResidual grid k guide h x₀ c cert.sector)
    hr cert.defect_nonneg cert.quadratic_nonneg cert.residual cert.defect cert.quadratic
    hlt hself hreg
  refine ⟨e, he, ?_⟩
  rw [correction_expand]
  exact congrArg Subtype.val hf

/-- The strong radius and the all-root physical error both apply. -/
theorem correction_enclosure_midpoint
    (cert : CorrectionBounds grid k guide h x₀ c X R α η ε b σ EX)
    (hr : 0 < r) (hlt : ε < 1) (hself : η + ε * r + |h / 2| * b * r ^ 2 ≤ r)
    (hmargin : 0 < α - |h / 2| * σ * r / 2) :
    ∃ m, midpointResidual grid k guide h x₀ m = 0 ∧
      nativeSize grid (m - c) ≤ min (EX * r)
        (nativeSize grid (midpointResidual grid k guide h x₀ c) / α) ∧
      ∀ v, midpointResidual grid k guide h x₀ v = 0 → v = m := by
  obtain ⟨e, he, hm⟩ := correction_enclosure_root cert hr hlt hself hmargin
  refine ⟨c + e, hm, le_min ?_ (midpoint_affine_error cert.margin_pos cert.sector
    cert.coercive hm), fun _ hv ↦ midpoint_unique_of_root_margin hmargin (cert.transfer e he) hm hv⟩
  rw [add_sub_cancel_left]
  exact (cert.embedding e).trans (mul_le_mul_of_nonneg_left he cert.embedding_nonneg)

/-- Global uniqueness and endpoint error for the total field, with no
contraction assumption and no restrictions on competitors. -/
theorem correction_enclosure (cert : CorrectionBounds grid k guide h x₀ c X R α η ε b σ EX)
    (hr : 0 < r) (hlt : ε < 1) (hself : η + ε * r + |h / 2| * b * r ^ 2 ≤ r)
    (hmargin : 0 < α - |h / 2| * σ * r / 2) :
    ∃ y, faradayResidual grid k h (x₀ + constant guide) y = 0 ∧
      nativeSize grid (y - ((2 : ℝ) • c - x₀ + constant guide)) ≤
        2 * min (EX * r) (nativeSize grid (midpointResidual grid k guide h x₀ c) / α) ∧
      ∀ v, faradayResidual grid k h (x₀ + constant guide) v = 0 → v = y := by
  obtain ⟨m, hm, he, hu⟩ := correction_enclosure_midpoint cert hr hlt hself hmargin
  refine ⟨(2 : ℝ) • m - x₀ + constant guide, ?_, ?_, ?_⟩
  · have hmid : midpoint x₀ ((2 : ℝ) • m - x₀) = m := by unfold NativeHallGuide.midpoint; module
    rw [faradayResidual_eq_two_smul, hmid, hm, smul_zero]
  · rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, ← smul_sub,
      nativeSize_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  · intro v hv
    rw [← sub_add_cancel v (constant guide), faradayResidual_eq_two_smul] at hv
    have hmid := hu _ ((smul_eq_zero.mp hv).resolve_left (by norm_num))
    rw [← hmid]
    unfold NativeHallGuide.midpoint
    module

/-- info: 'Mhd.HallMidpoint.CorrectionBounds.self_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CorrectionBounds.self_map

/-- info: 'Mhd.HallMidpoint.midpoint_affine_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_affine_error

/-- info: 'Mhd.HallMidpoint.midpoint_unique_of_root_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_unique_of_root_margin

/-- info: 'Mhd.HallMidpoint.correction_enclosure_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correction_enclosure_root

/-- info: 'Mhd.HallMidpoint.correction_enclosure_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correction_enclosure_midpoint

/-- info: 'Mhd.HallMidpoint.correction_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correction_enclosure

end

end Mhd.HallMidpoint
