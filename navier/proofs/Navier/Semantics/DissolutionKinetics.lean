import Navier.Semantics.CoupledAmount
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Positive-stock constants for saturated diffusion-limited feedback. -/

namespace Navier.Semantics.DissolutionKinetics

open Set
open scoped NNReal

noncomputable section

structure StockRange where
  floor : {s : ℝ // 0 < s}
  upper : ℝ≥0
  ordered : (floor : ℝ) ≤ upper

def StockRange.Contains (r : StockRange) (s : ℝ) : Prop :=
  (r.floor : ℝ) ≤ s ∧ s ≤ r.upper

structure Law where
  coefficient : ℝ≥0
  saturation : ℝ≥0

def Law.rate (p : Law) (stock concentration : ℝ) : ℝ :=
  p.coefficient * stock ^ (1 / 3 : ℝ) * max ((p.saturation : ℝ) - concentration) 0

def Law.sampleLip (p : Law) (r : StockRange) : ℝ≥0 :=
  ⟨p.coefficient * (r.upper : ℝ) ^ (1 / 3 : ℝ), by positivity⟩

def Law.stockLip (p : Law) (r : StockRange) : ℝ≥0 :=
  ⟨p.coefficient * p.saturation * (1 / 3 : ℝ) * (r.floor : ℝ) ^ (-(2 / 3) : ℝ),
    by
      have hf := r.floor.property.le
      positivity⟩

def Law.rateCap (p : Law) (r : StockRange) : ℝ≥0 := p.sampleLip r * p.saturation

theorem Law.coupled_rate (p : Law) {cells : ℕ} {Grain : Type*} [Fintype Grain]
    (m : CoupledAmount.Model cells Grain) (i : Grain)
    (saturation : m.saturation = p.saturation)
    (conductance : ∀ s, m.conductance i s = p.coefficient * s ^ (1 / 3 : ℝ))
    (x : CoupledAmount.State cells Grain) :
    m.rate x i = p.rate (x (.inr i)) (m.sample x i) := by
  simp only [CoupledAmount.Model.rate, Law.rate, conductance, saturation]

theorem root_lipschitz {floor x y : ℝ} (positive : 0 < floor)
    (hx : floor ≤ x) (hy : floor ≤ y) :
    |x ^ (1 / 3 : ℝ) - y ^ (1 / 3 : ℝ)| ≤
      (1 / 3 : ℝ) * floor ^ (-(2 / 3) : ℝ) * |x - y| := by
  have derivative (s : ℝ) (hs : s ∈ Ici floor) :
      HasDerivWithinAt (fun u : ℝ => u ^ (1 / 3 : ℝ))
        ((1 / 3 : ℝ) * s ^ (-(2 / 3) : ℝ)) (Ici floor) s := by
    have h := (hasDerivAt_id s).rpow_const (p := (1 / 3 : ℝ))
      (Or.inl (positive.trans_le hs).ne')
    norm_num at h
    exact h.hasDerivWithinAt
  have bound (s : ℝ) (hs : s ∈ Ici floor) :
      ‖(1 / 3 : ℝ) * s ^ (-(2 / 3) : ℝ)‖ ≤
        (1 / 3 : ℝ) * floor ^ (-(2 / 3) : ℝ) := by
    have positive_s := positive.trans_le hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos positive hs (by norm_num)) (by norm_num)
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le derivative bound (convex_Ici floor) hy hx

theorem Law.rate_nonnegative (p : Law) {s c : ℝ} (hs : 0 ≤ s) : 0 ≤ p.rate s c := by
  unfold rate
  exact mul_nonneg (mul_nonneg p.coefficient.coe_nonneg (Real.rpow_nonneg hs _))
    (le_max_right _ _)

theorem Law.rate_zero_of_saturated (p : Law) (s : ℝ) {c : ℝ}
    (saturated : (p.saturation : ℝ) ≤ c) : p.rate s c = 0 := by
  simp [rate, max_eq_right (sub_nonpos.mpr saturated)]

theorem Law.rate_bound (p : Law) (r : StockRange) {s c : ℝ}
    (stock : r.Contains s) (concentration : 0 ≤ c) : |p.rate s c| ≤ p.rateCap r := by
  have positive := r.floor.property.trans_le stock.1
  rw [abs_of_nonneg (p.rate_nonnegative positive.le)]
  unfold rate rateCap sampleLip
  change (p.coefficient : ℝ) * s ^ (1 / 3 : ℝ) * max ((p.saturation : ℝ) - c) 0 ≤
    (p.coefficient : ℝ) * (r.upper : ℝ) ^ (1 / 3 : ℝ) * p.saturation
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow positive.le stock.2 (by norm_num)) p.coefficient.coe_nonneg)
    (max_le (by linarith) p.saturation.coe_nonneg) (le_max_right _ _) (by positivity)

/-- The positive part is Lipschitz across saturation; no derivative at the kink is used. -/
theorem Law.rate_lipschitz (p : Law) (r : StockRange) {s t c d : ℝ}
    (hs : r.Contains s) (ht : r.Contains t) (concentration : 0 ≤ d) :
    |p.rate s c - p.rate t d| ≤ p.stockLip r * |s - t| + p.sampleLip r * |c - d| := by
  have sp := r.floor.property.trans_le hs.1
  have fp := r.floor.property
  have roots := root_lipschitz r.floor.property hs.1 ht.1
  have gap := abs_max_sub_max_le_abs ((p.saturation : ℝ) - c) ((p.saturation : ℝ) - d) 0
  rw [sub_sub_sub_cancel_left, abs_sub_comm d c] at gap
  have gap_cap : max ((p.saturation : ℝ) - d) 0 ≤ p.saturation :=
    max_le (by linarith) p.saturation.coe_nonneg
  have upper := Real.rpow_le_rpow sp.le hs.2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  unfold rate
  rw [show (p.coefficient : ℝ) * s ^ (1 / 3 : ℝ) * max ((p.saturation : ℝ) - c) 0 -
      p.coefficient * t ^ (1 / 3 : ℝ) * max ((p.saturation : ℝ) - d) 0 =
      p.coefficient * (s ^ (1 / 3 : ℝ) - t ^ (1 / 3 : ℝ)) * max ((p.saturation : ℝ) - d) 0 +
      p.coefficient * s ^ (1 / 3 : ℝ) *
        (max ((p.saturation : ℝ) - c) 0 - max ((p.saturation : ℝ) - d) 0) by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul, abs_of_nonneg p.coefficient.coe_nonneg,
    abs_of_nonneg (Real.rpow_nonneg sp.le _), abs_of_nonneg (le_max_right ((p.saturation : ℝ) - d) 0)]
  have first := mul_le_mul
    (mul_le_mul_of_nonneg_left roots p.coefficient.coe_nonneg) gap_cap
    (le_max_right _ _) (by positivity)
  have second := mul_le_mul
    (mul_le_mul_of_nonneg_left upper p.coefficient.coe_nonneg) gap
    (abs_nonneg _) (by positivity)
  have combined := add_le_add first second
  change _ ≤ ((p.coefficient : ℝ) * p.saturation * (1 / 3 : ℝ) *
      (r.floor : ℝ) ^ (-(2 / 3) : ℝ)) * |s - t| +
      ((p.coefficient : ℝ) * (r.upper : ℝ) ^ (1 / 3 : ℝ)) * |c - d|
  simpa only [mul_assoc, mul_left_comm, mul_comm] using combined

end
end Navier.Semantics.DissolutionKinetics

/-- info: 'Navier.Semantics.DissolutionKinetics.Law.coupled_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.DissolutionKinetics.Law.coupled_rate

/-- info: 'Navier.Semantics.DissolutionKinetics.root_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.DissolutionKinetics.root_lipschitz

/-- info: 'Navier.Semantics.DissolutionKinetics.Law.rate_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.DissolutionKinetics.Law.rate_nonnegative

/-- info: 'Navier.Semantics.DissolutionKinetics.Law.rate_zero_of_saturated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.DissolutionKinetics.Law.rate_zero_of_saturated

/-- info: 'Navier.Semantics.DissolutionKinetics.Law.rate_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.DissolutionKinetics.Law.rate_bound

/-- info: 'Navier.Semantics.DissolutionKinetics.Law.rate_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.DissolutionKinetics.Law.rate_lipschitz
