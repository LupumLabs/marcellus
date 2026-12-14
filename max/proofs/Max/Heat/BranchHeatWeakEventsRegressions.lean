import Max.Heat.BranchHeatWeakEvents

/-! # Exact controls for weak branch-heat events -/

namespace Max.BranchHeatWeakEvents.Controls

open BranchHeatProjection (Endpoints HeatScale)
open BranchHeatRealProjection
open Set

set_option autoImplicit false

noncomputable section

private def unitScale : HeatScale := ⟨1, by norm_num⟩

private def closedBand (x lo hi : ℚ) (edit : -1 < x) (order : lo ≤ hi) : Reading :=
  ⟨x, edit, lo, hi, .closed, .closed, order⟩

/-- The upper tag at edit one is the only varying datum. -/
def frontierData (tag : Endpoints) : Transcript 1 where
  scale := unitScale
  reading := ![closedBand 0 0 1 (by norm_num) (by norm_num),
    ⟨1, by norm_num, 0, 1/2, .closed, tag,
      by cases tag <;> norm_num [Endpoints.allows, Endpoints.pair]⟩]
  baseline := rfl
  edited := by intro i; fin_cases i; norm_num

private theorem cap_compare (tag : Endpoints) {z : ℝ} (hz : z < 1) :
    tag.allows (z + z ^ 2 / (2-z)) (1/2) ↔ tag.allows z (2/5) := by
  have d : 0 < 2-z := by linarith
  rw [show z + z ^ 2 / (2-z) = 2*z/(2-z) by field_simp [d.ne']; ring]
  cases tag
  · change _ ≤ _ ↔ _ ≤ _
    rw [div_le_iff₀ d]; constructor <;> intro h <;> linarith only [h]
  · change _ < _ ↔ _ < _
    rw [div_lt_iff₀ d]; constructor <;> intro h <;> linarith only [h]

/-- This computes the whole real drop projection for either upper tag. -/
theorem frontierData_drops (tag : Endpoints) (z : ℝ) :
    z ∈ drops (frontierData tag) ↔ 0 ≤ z ∧ tag.allows z (2/5) := by
  rw [mem_drops_iff]
  constructor
  · rintro ⟨a, b, dom, fit⟩
    have ha := dom.positiveCompliance
    have hz := dom.nonnegativeDrop
    have cap := dom.cap
    have zlt : z < 1 := by linarith
    have base := fit.1
    norm_num [frontierData, floorPower, unitScale] at base
    have zle : z ≤ b := by
      have f := (div_le_iff₀ ha).mp base
      by_contra! short
      nlinarith only [f, mul_nonneg hz (show 0 ≤ 1-z-a by linarith only [cap]),
        mul_pos (sub_pos.mpr short) ha]
    have minRead : z + z^2/(2-z) ≤ b + z^2/(1+a) := add_le_add zle
      (div_le_div_of_nonneg_left (sq_nonneg z) (by linarith only [ha]) (by linarith only [cap]))
    have upper := (fit.2 1).2
    change tag.allows (b + rise unitScale a z _) ((1/2 : ℚ) : ℝ) at upper
    norm_num [rise, heat, unitScale, denominator, frontierData] at upper
    refine ⟨hz, (cap_compare tag zlt).mp ?_⟩
    cases tag
    · exact minRead.trans upper
    · exact minRead.trans_lt upper
  · rintro ⟨hz, upper⟩
    have zle := Endpoints.allows_le upper
    have zlt : z < 1 := by linarith only [zle]
    have da : 0 < 1-z := sub_pos.mpr zlt
    refine ⟨1-z, z, ⟨da, hz, by linarith⟩, ?_, ?_⟩
    · simp [frontierData, floorPower, unitScale, da.ne']
    · intro i
      fin_cases i
      · simpa [frontierData, closedBand, rise, heat, denominator, unitScale, Endpoints.allows]
          using And.intro hz zlt.le
      · have edited := (cap_compare tag zlt).mpr upper
        have den : 1 + (1 - z) = 2 - z := by ring
        simpa [frontierData, rise, heat, denominator, unitScale, Endpoints.allows, den] using
          And.intro (add_nonneg hz (div_nonneg (sq_nonneg z) (by linarith only [zlt] : 0 ≤ 2-z)))
            edited

/-- Removing the empty section at 2/5 would put feasible and infeasible drops
in the same interval. Both the cap and the edited floor are active at its weak limit. -/
theorem empty_section_is_frontier :
    let t := frontierData .openInterval
    (2/5 : ℝ) ∈ frontier (drops t) ∧ (2/5 : ℝ) ∉ drops t ∧
      WeakPoint t (3/5) (2/5) ∧ (3/5 : ℝ) + 2/5 = 1 ∧
      floorResidual t.scale (3/5) (2/5) (t.reading 1) = 0 := by
  dsimp only
  have shape : drops (frontierData .openInterval) = Ico 0 (2/5 : ℝ) := by
    ext z; exact frontierData_drops _ _
  rw [shape, frontier_Ico (by norm_num : (0 : ℝ) < 2/5)]
  refine ⟨by simp, by simp, ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩, by norm_num, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [frontierData, pairResidual, denominator, heat, unitScale, closedBand]
  · intro j
    fin_cases j <;> norm_num [frontierData, floorResidual, denominator, heat, unitScale, closedBand]
  · norm_num [frontierData, floorResidual, denominator, heat, unitScale]

private def floorPair : Transcript 2 where
  scale := unitScale
  reading := ![closedBand 0 (255/512) (255/512) (by norm_num) le_rfl,
    closedBand (-3/4) (15/64) (15/64) (by norm_num) le_rfl,
    closedBand (-1/2) (45/128) (45/128) (by norm_num) le_rfl]
  baseline := rfl
  edited := by decide +kernel

/-- Two distinct negative edits admit simultaneous physical floor contacts with
zero interpolation divisor. Their remaining affine equation has a unique drop. -/
theorem zero_divisor_floor_contact :
    let i := floorPair.reading 1
    let j := floorPair.reading 2
    let a : ℝ := 1/2
    let z : ℝ := 15/32
    let b : ℝ := 255/512
    Domain a z ∧ floorPair.Fits a z b ∧ floorPower floorPair.scale a z = b ∧
      floorResidual floorPair.scale a z i = 0 ∧ floorResidual floorPair.scale a z j = 0 ∧
      i.upper * i.change - j.upper * j.change = 0 ∧
      (∀ w : ℝ, (floorPair.scale.value : ℝ) * ((i.change : ℝ) - j.change) * w -
        ((i.upper : ℝ) - j.upper) = 0 ↔ w = z) := by
  dsimp only
  refine ⟨by constructor <;> norm_num, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [floorPair, floorPower, unitScale]
  · intro i
    fin_cases i <;> norm_num [floorPair, closedBand, Endpoints.allows, rise, heat, denominator, unitScale]
  · norm_num [floorPair, floorPower, unitScale]
  · norm_num [floorPair, floorResidual, heat, denominator, unitScale, closedBand]
  · norm_num [floorPair, floorResidual, heat, denominator, unitScale, closedBand,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · norm_num [floorPair, closedBand, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · intro w
    norm_num [floorPair, closedBand, unitScale, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    constructor <;> intro h <;> linarith only [h]

/-- These particular emitted columns have exactly the two claimed boundary roots. -/
theorem control_columns :
    Emitted (frontierData .openInterval) (capFloorColumn 1 1 (1/2)) ∧
    Emitted floorPair (twoFloorColumn 1 (-3/4) (-1/2) (15/64) (45/128)) ∧
    capFloorColumn 1 1 (1/2) = Polynomial.C (5/2 : ℚ)*Polynomial.X - 1 ∧
    twoFloorColumn 1 (-3/4) (-1/2) (15/64) (45/128) =
      Polynomial.C (-1/4 : ℚ)*Polynomial.X + Polynomial.C (15/128 : ℚ) := by
  refine ⟨.capFloor 1, .atFloor 1 2 (by decide) _ _ (.inr rfl) (.inr rfl), ?_, ?_⟩
  · change Polynomial.C 0 * Polynomial.X^2 + Polynomial.C (1*(1+1)+(1/2:ℚ)*1) * Polynomial.X +
      Polynomial.C (-(1/2 : ℚ)*(1+1)) = _
    norm_num
    ring
  · have zero : (15/64 : ℚ)*(-3/4)-(45/128)*(-1/2) = 0 := by norm_num
    simp only [twoFloorColumn, zero, if_true]
    change Polynomial.C 0 * Polynomial.X^2 + Polynomial.C (1*((-3/4 : ℚ)-(-1/2)))*Polynomial.X +
      Polynomial.C (-((15/64 : ℚ)-(45/128))) = _
    norm_num

end

end Max.BranchHeatWeakEvents.Controls

/-- info: 'Max.BranchHeatWeakEvents.Controls.frontierData_drops' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatWeakEvents.Controls.frontierData_drops

/-- info: 'Max.BranchHeatWeakEvents.Controls.empty_section_is_frontier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatWeakEvents.Controls.empty_section_is_frontier

/-- info: 'Max.BranchHeatWeakEvents.Controls.zero_divisor_floor_contact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatWeakEvents.Controls.zero_divisor_floor_contact

/-- info: 'Max.BranchHeatWeakEvents.Controls.control_columns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatWeakEvents.Controls.control_columns
