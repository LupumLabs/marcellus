import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An abstract two-coordinate control for bubble elimination. Both scalar actions have zero
direct border load. The second action is driven by the actual first output, and its
induced border energy stays positive as its raw bubble energy tends to zero. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur
namespace BorderedResponseControl

set_option autoImplicit false

noncomputable section

def gram (e : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + z.2, z.1 + (1 + e ^ 2) * z.2)

theorem gram_energy (e : ℝ) (z : ℝ × ℝ) :
    z.1 * (gram e z).1 + z.2 * (gram e z).2 = (z.1 + z.2) ^ 2 + e ^ 2 * z.2 ^ 2 := by
  dsimp [gram]
  ring

theorem gram_positive {e : ℝ} (he : 0 < e) {z : ℝ × ℝ} (hz : z ≠ (0, 0)) :
    0 < z.1 * (gram e z).1 + z.2 * (gram e z).2 := by
  rw [gram_energy]
  by_cases hv : z.2 = 0
  · have hu : z.1 ≠ 0 := fun h => hz (Prod.ext h hv)
    simpa [hv] using sq_pos_of_ne_zero hu
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (sq_pos_of_ne_zero he.ne') (sq_pos_of_ne_zero hv))

def bubbleLoadResponse (e h : ℝ) : ℝ × ℝ :=
  ((1 + (e ^ 2)⁻¹) * h, -(e ^ 2)⁻¹ * h)

theorem gram_solve_bubble_load_iff {e : ℝ} (he : e ≠ 0) (h : ℝ) (z : ℝ × ℝ) :
    gram e z = (h, 0) ↔ z = bubbleLoadResponse e h := by
  have hresponse : gram e (bubbleLoadResponse e h) = (h, 0) := by
    apply Prod.ext <;> dsimp [gram, bubbleLoadResponse] <;> field_simp [he] <;> ring
  refine ⟨?_, fun hz => hz.symm ▸ hresponse⟩
  intro hz
  have hfirst := congrArg Prod.fst (hz.trans hresponse.symm)
  have hsecond := congrArg Prod.snd (hz.trans hresponse.symm)
  simp only [gram] at hfirst hsecond
  have hedge : z.2 = (bubbleLoadResponse e h).2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 he)
    linarith only [hfirst, hsecond]
  exact Prod.ext (by linarith only [hfirst, hedge]) hedge

def inverseEnergy (e h : ℝ) : ℝ :=
  h * (bubbleLoadResponse e h).1

/-- The effective border right-hand side is `-h` and the border Schur coefficient is `e ^ 2`. -/
def inducedBorderEnergy (e h : ℝ) : ℝ :=
  (-h) * (bubbleLoadResponse e h).2

theorem inverse_energy_split (e h : ℝ) :
    inverseEnergy e h = h ^ 2 + inducedBorderEnergy e h := by
  dsimp [inverseEnergy, inducedBorderEnergy, bubbleLoadResponse]
  ring

def eliminatedLoad (e u : ℝ) : ℝ × ℝ :=
  ((3 * e / 5) * u, 0)

def firstLoad (e : ℝ) : ℝ × ℝ :=
  eliminatedLoad e (1 / 2)

theorem combined_load_eq (e u t : ℝ) :
    eliminatedLoad e u + t • firstLoad e = eliminatedLoad e (u + t / 2) := by
  apply Prod.ext
  · simp only [eliminatedLoad, firstLoad, Prod.fst_add, Prod.smul_mk, smul_eq_mul]
    ring
  · simp [eliminatedLoad, firstLoad]

def projectionEnergy (e u t : ℝ) : ℝ :=
  inverseEnergy e ((eliminatedLoad e u + t • firstLoad e).1)

theorem projection_energy_eq {e : ℝ} (he : e ≠ 0) (u t : ℝ) :
    projectionEnergy e u t = (9 / 25) * (1 + e ^ 2) * (u + t / 2) ^ 2 := by
  rw [projectionEnergy, combined_load_eq]
  dsimp [inverseEnergy, bubbleLoadResponse, eliminatedLoad]
  field_simp [he]
  ring

private theorem parameter_sq_le_one {e : ℝ} (he : 0 < e) (hE : e ≤ 1) : e ^ 2 ≤ 1 := by
  simpa using (sq_le_sq₀ he.le zero_le_one).mpr hE

/-- The full projection is a positive contraction and its eliminated block has floor `11/40`.
The energy in both statements uses the exact scalar inverse. -/
theorem admissible_projection_bounds {e : ℝ} (he : 0 < e) (hE : e ≤ 1) (u t : ℝ) :
    0 ≤ projectionEnergy e u t ∧ projectionEnergy e u t ≤ u ^ 2 + t ^ 2 ∧
      (11 / 40) * u ^ 2 ≤ projectionEnergy e u 0 := by
  rw [projection_energy_eq he.ne' u t, projection_energy_eq he.ne' u 0]
  have hCoeff : (9 / 25 : ℝ) * (1 + e ^ 2) ≤ 18 / 25 := by
    linarith only [parameter_sq_le_one he hE]
  have hMix : (u + t / 2) ^ 2 ≤ (5 / 4 : ℝ) * (u ^ 2 + t ^ 2) := by
    nlinarith only [sq_nonneg (u / 2 - t)]
  refine ⟨by positivity, ?_, ?_⟩
  · calc
      _ ≤ (18 / 25) * (u + t / 2) ^ 2 := mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _)
      _ ≤ (18 / 25) * ((5 / 4) * (u ^ 2 + t ^ 2)) :=
        mul_le_mul_of_nonneg_left hMix (by norm_num)
      _ ≤ u ^ 2 + t ^ 2 := by linarith only [sq_nonneg u, sq_nonneg t]
  · simp only [zero_div, add_zero]
    have hFloor : (11 / 40 : ℝ) ≤ (9 / 25) * (1 + e ^ 2) := by
      linarith only [sq_nonneg e]
    exact mul_le_mul_of_nonneg_right hFloor (sq_nonneg u)

def firstOutput (e : ℝ) : ℝ :=
  (eliminatedLoad e 1).1 * (bubbleLoadResponse e (firstLoad e).1).1

def secondLoad (e : ℝ) : ℝ × ℝ :=
  eliminatedLoad e (firstOutput e)

theorem first_output_eq {e : ℝ} (he : e ≠ 0) :
    firstOutput e = (9 / 50) * (1 + e ^ 2) := by
  dsimp [firstOutput, eliminatedLoad, bubbleLoadResponse, firstLoad]
  field_simp [he]
  ring

theorem raw_border_loads_eq_zero (e : ℝ) :
    (firstLoad e).2 = 0 ∧ (secondLoad e).2 = 0 :=
  ⟨rfl, rfl⟩

theorem second_load_bubble_bound {e : ℝ} (he : 0 < e) (hE : e ≤ 1) :
    0 ≤ (secondLoad e).1 ∧ (secondLoad e).1 ≤ 27 * e / 125 := by
  have hOutput : firstOutput e ≤ 9 / 25 := by
    rw [first_output_eq he.ne']
    linarith only [parameter_sq_le_one he hE]
  change 0 ≤ (3 * e / 5) * firstOutput e ∧ (3 * e / 5) * firstOutput e ≤ 27 * e / 125
  constructor
  · rw [first_output_eq he.ne']
    positivity
  · calc
      _ ≤ (3 * e / 5) * (9 / 25) := mul_le_mul_of_nonneg_left hOutput (by positivity)
      _ = _ := by ring

theorem second_load_induced_border_energy {e : ℝ} (he : 0 < e) :
    inducedBorderEnergy e (secondLoad e).1 = (3 / 5) ^ 2 * (firstOutput e) ^ 2 ∧
      729 / 62500 ≤ inducedBorderEnergy e (secondLoad e).1 := by
  have hEnergy :
      inducedBorderEnergy e (secondLoad e).1 = (3 / 5) ^ 2 * (firstOutput e) ^ 2 := by
    dsimp [inducedBorderEnergy, bubbleLoadResponse, secondLoad, eliminatedLoad]
    field_simp [he.ne']
  refine ⟨hEnergy, ?_⟩
  have hOutput : (9 / 50 : ℝ) ≤ firstOutput e := by
    rw [first_output_eq he.ne']
    linarith only [sq_nonneg e]
  have hSquare : (9 / 50 : ℝ) ^ 2 ≤ (firstOutput e) ^ 2 :=
    (sq_le_sq₀ (by norm_num) (le_trans (by norm_num) hOutput)).mpr hOutput
  rw [hEnergy]
  linarith only [hSquare]

/-- The actual second load can have arbitrarily small raw bubble coefficient and
energy, even with zero raw border coefficients for both actions and a uniformly
positive induced border energy. -/
theorem raw_border_load_does_not_control_induced_energy {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧
      (∀ u t : ℝ, 0 ≤ projectionEnergy e u t ∧ projectionEnergy e u t ≤ u ^ 2 + t ^ 2 ∧
        (11 / 40) * u ^ 2 ≤ projectionEnergy e u 0) ∧
      (firstLoad e).2 = 0 ∧ (secondLoad e).2 = 0 ∧
      |(secondLoad e).1| < δ ∧ (secondLoad e).1 ^ 2 < δ ∧
        729 / 62500 ≤ inducedBorderEnergy e (secondLoad e).1 := by
  let e := min 1 δ
  have he : 0 < e := lt_min (by norm_num) hδ
  have hE : e ≤ 1 := min_le_left _ _
  obtain ⟨hRawNonneg, hRawBound⟩ := second_load_bubble_bound he hE
  have hRawLT : (secondLoad e).1 < e := by linarith only [hRawBound, he]
  have hRawLEOne : (secondLoad e).1 ≤ 1 := hRawLT.le.trans hE
  have hRawSq : (secondLoad e).1 ^ 2 ≤ (secondLoad e).1 := by
    nlinarith only [mul_nonneg hRawNonneg (sub_nonneg.mpr hRawLEOne)]
  have hRawSmall : (secondLoad e).1 < δ := hRawLT.trans_le (min_le_right _ _)
  obtain ⟨hFirst, hSecond⟩ := raw_border_loads_eq_zero e
  exact ⟨e, he, hE, admissible_projection_bounds he hE, hFirst, hSecond,
    (abs_of_nonneg hRawNonneg).symm ▸ hRawSmall, hRawSq.trans_lt hRawSmall,
    (second_load_induced_border_energy he).2⟩

end

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.BorderedResponseControl.gram_solve_bubble_load_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gram_solve_bubble_load_iff

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.BorderedResponseControl.admissible_projection_bounds' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admissible_projection_bounds

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.BorderedResponseControl.raw_border_load_does_not_control_induced_energy' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms raw_border_load_does_not_control_induced_energy

end BorderedResponseControl
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur
