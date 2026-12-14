import Max.Frontiers.QuadraticHeightMidpoint

/-! Replay of a cut on the 256 grid using an independently supplied crossing
bracket on the 1024 grid. Physical owners are slices of the common domain. -/

namespace Max.QuadraticHeightReplayGeometry

open MeasureTheory Set Max.MixedPairing
open Max.IndependentSlabGeometry (Point currentChart referenceCell)
open Max.NearTangentSlabGeometry (intersection gap delta gap_continuous gap_strictMono fieldChart)
open Max.QuadraticHeightMidpointGeometry (splitWork fullWork jumpDensity jump_density_continuous
  split_work_eq full_work_eq)
open Max.NearTangentSlabBounds (currentMetric)
open Max.QuadraticHeightMidpointMetrics (volumeMetric volume_metric_ge_sq)

set_option autoImplicit false

noncomputable section

private theorem grid_gap (t : ℝ) : gap (t / 1024) = (t^3 - 6144) / 2^31 := by
  unfold gap delta
  ring

private theorem cubic_bound {root x u : ℝ} (hzero : gap root = 0)
    (hr : root ∈ Icc 0 u) (hx : x ∈ Icc 0 u) :
    |gap x| ≤ ((3 / 2) * u^2) * |x - root| := by
  have xx := pow_le_pow_left₀ hx.1 hx.2 2
  have xr := mul_le_mul hx.2 hr.2 hr.1 (hx.1.trans hx.2)
  have rr := pow_le_pow_left₀ hr.1 hr.2 2
  have factor : gap x = (x^2 + x * root + root^2) / 2 * (x - root) := by
    calc
      gap x = gap x - gap root := by rw [hzero, sub_zero]
      _ = _ := by unfold gap; ring
  have factorNonneg : 0 ≤ (x^2 + x * root + root^2) / 2 := by
    have := hx.1
    have := hr.1
    positivity
  rw [factor, abs_mul, abs_of_nonneg factorNonneg]
  exact mul_le_mul_of_nonneg_right (by linarith only [xx, xr, rr]) (abs_nonneg _)

/-- The bracket signs certify the physical crossing. Its largest possible
distance from the stored cut determines the outward work debit. -/
theorem split_work_certificate (lower cut upper : ℝ) (h0 : 0 ≤ lower)
    (hl : lower ≤ 4 * cut) (hu : 4 * cut ≤ upper) (hU : upper ≤ 512)
    (hlg : lower^3 < 6144) (hug : 6144 < upper^3) :
    ∃ root ∈ Ioo (lower / 1024) (upper / 1024), gap root = 0 ∧
      (∀ x, gap x = 0 → x = root) ∧ ∀ i e,
      (splitWork i e (cut / 256) - fullWork i e =
        ∫ x in root..(cut / 256), 2 * gap x * jumpDensity i e x) ∧
      (splitWork i e (cut / 256) - fullWork i e)^2 ≤
        (3 * upper^2 * (max (4 * cut - lower) (upper - 4 * cut))^2 / 2^41)^2 *
          energy currentMetric i * energy volumeMetric e := by
  have signs : gap (lower / 1024) < 0 ∧ 0 < gap (upper / 1024) := by
    rw [grid_gap, grid_gap]
    exact ⟨div_neg_of_neg_of_pos (sub_neg.mpr hlg) (by positivity),
      div_pos (sub_pos.mpr hug) (by positivity)⟩
  obtain ⟨root, bracket, hzero⟩ := intermediate_value_Ioo
    (show lower / 1024 ≤ upper / 1024 by linarith only [hl, hu]) gap_continuous.continuousOn signs
  have hroot : root ∈ Icc 0 (upper / 1024) :=
    ⟨by linarith only [h0, bracket.1], bracket.2.le⟩
  have hcut : cut / 256 ∈ Icc 0 (upper / 1024) := by
    constructor <;> linarith only [h0, hl, hu]
  have inside {x : ℝ} (hx : x ∈ uIcc root (cut / 256)) : x ∈ Icc 0 (upper / 1024) :=
    ⟨(le_min hroot.1 hcut.1).trans hx.1, hx.2.trans (max_le hroot.2 hcut.2)⟩
  have left : -1 ≤ root := by linarith only [hroot.1]
  have right : root ≤ 1 := by linarith only [hroot.2, hU]
  let radius := max (4 * cut - lower) (upper - 4 * cut)
  have dist : |cut / 256 - root| ≤ radius / 1024 := by
    have lo : 4 * cut - lower ≤ radius := le_max_left _ _
    have hi : upper - 4 * cut ≤ radius := le_max_right _ _
    exact abs_le.mpr ⟨by linarith only [hi, bracket.2], by linarith only [lo, bracket.1]⟩
  refine ⟨root, bracket, hzero, fun x hx => gap_strictMono.injective (hx.trans hzero.symm), ?_⟩
  intro i e
  have work : splitWork i e (cut / 256) - fullWork i e =
      HeightOrdering.splitWork gap (jumpDensity i e) (-1) 1 (cut / 256) -
        HeightOrdering.exactWork gap (jumpDensity i e) (-1) 1 := by
    rw [split_work_eq, full_work_eq, add_sub_add_left_eq_sub]
  refine ⟨work.trans (HeightOrdering.splitWork_sub_exactWork gap_continuous
    (jump_density_continuous i e) gap_strictMono.monotone hzero left right), ?_⟩
  let amplitude := |i 0| * (|e 0| + |e 1|)
  have amp : 0 ≤ amplitude := by dsimp [amplitude]; positivity
  have bound := HeightOrdering.abs_splitWork_sub_exactWork_le (cut := cut / 256)
    (M := (3 / 2) * (upper / 1024)^2) gap_continuous (jump_density_continuous i e)
    gap_strictMono.monotone hzero left right (by positivity) amp
    (fun _ hx => cubic_bound hzero hroot (inside hx))
    (fun _ hx => QuadraticHeightMidpoint.jump_density_bound i e
      ⟨(inside hx).1, (inside hx).2.trans (by linarith only [hU])⟩)
  have absBound : |splitWork i e (cut / 256) - fullWork i e| ≤
      (3 * upper^2 * radius^2 / 2^41) * amplitude := by
    rw [work]
    calc
      _ ≤ _ := bound
      _ ≤ (3 / 2) * (upper / 1024)^2 * amplitude * (radius / 1024)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) dist 2) (by positivity)
      _ = _ := by ring
  have square := pow_le_pow_left₀ (abs_nonneg _) absBound 2
  rw [sq_abs, mul_pow] at square
  exact square.trans ((mul_le_mul_of_nonneg_left
    (NearTangentSlabMidpoint.amplitude_sq_le_energy_product i e (volume_metric_ge_sq e))
    (sq_nonneg (3 * upper^2 * radius^2 / 2^41))).trans_eq (by ring))

def physicalLeft (cut : ℝ) : Set Point := intersection ∩ Prod.fst ⁻¹' Ioc (-1 : ℝ) (cut / 256)
def physicalRight (cut : ℝ) : Set Point := intersection ∩ Prod.fst ⁻¹' Ioc (cut / 256) (1 : ℝ)

/-- An actual overlap point belongs to precisely one half-open horizontal owner. -/
theorem physical_partition (cut : ℝ) :
    intersection = physicalLeft cut ∪ physicalRight cut ∧ Disjoint (physicalLeft cut) (physicalRight cut) := by
  constructor
  · ext p
    constructor
    · intro hp
      have axis := ((Max.IndependentSlabGeometry.mem_currentDomain p).mp hp.1).1
      by_cases left : p.1 ≤ cut / 256
      · exact Or.inl ⟨hp, axis.1, left⟩
      · exact Or.inr ⟨hp, lt_of_not_ge left, axis.2⟩
    · rintro (h | h) <;> exact h.1
  · exact Set.disjoint_left.mpr (fun _ l r => (not_lt_of_ge l.2.2) r.2.1)

/-- Both reconstructions at a physical overlap point have an admitted inverse
in their own parent, and each forward map returns that same physical point. -/
theorem overlap_inverses {p : Point} (hp : p ∈ intersection) :
    currentChart.symm p ∈ referenceCell ∧ fieldChart.symm p ∈ referenceCell ∧
      currentChart (currentChart.symm p) = p ∧ fieldChart (fieldChart.symm p) = p := by
  obtain ⟨q, hq, heq⟩ := hp.1
  obtain ⟨r, hr, her⟩ := hp.2
  exact ⟨by rw [← heq, MeasurableEquiv.symm_apply_apply]; exact hq,
    by rw [← her, MeasurableEquiv.symm_apply_apply]; exact hr,
    currentChart.apply_symm_apply p, fieldChart.apply_symm_apply p⟩

end

end Max.QuadraticHeightReplayGeometry

/-- info: 'Max.QuadraticHeightReplayGeometry.split_work_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightReplayGeometry.split_work_certificate

/-- info: 'Max.QuadraticHeightReplayGeometry.physical_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightReplayGeometry.physical_partition

/-- info: 'Max.QuadraticHeightReplayGeometry.overlap_inverses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightReplayGeometry.overlap_inverses
