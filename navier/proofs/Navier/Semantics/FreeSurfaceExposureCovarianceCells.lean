import Navier.Semantics.FreeSurfaceExposureCovariance

/-! S4: the law of total covariance over cells. The exposure change is the mass-weighted
average of cell changes plus a between-cell term that a cell average drops.
Zero-mass cells contribute nothing; no division by a zero mass is used. -/

namespace Navier.Semantics.FreeSurfaceExposureCovariance

open scoped BigOperators

set_option autoImplicit false

noncomputable section

namespace Weights

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ] (w : Weights ι) (cell : ι → κ)

def cellMass (c : κ) : ℝ := ∑ i ∈ Finset.univ with cell i = c, w.p i

def cellMean (c : κ) (f : ι → ℝ) : ℝ :=
  (w.cellMass cell c)⁻¹ * ∑ i ∈ Finset.univ with cell i = c, w.p i * f i

def cellCov (c : κ) (f g : ι → ℝ) : ℝ :=
  (w.cellMass cell c)⁻¹ * ∑ i ∈ Finset.univ with cell i = c,
    w.p i * ((f i - w.cellMean cell c f) * (g i - w.cellMean cell c g))

def cellChange (c : κ) (r s : ι → ℝ) : ℝ := 2 * w.cellCov cell c r s + w.cellCov cell c s s

variable {w cell}

theorem cell_sum_zero_of_mass_zero {c : κ} (h : w.cellMass cell c = 0) (g : ι → ℝ) :
    ∑ i ∈ Finset.univ with cell i = c, w.p i * g i = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => w.nonneg i).mp h
  exact Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]

theorem mass_mul_inv_mul {c : κ} (g : ι → ℝ) :
    w.cellMass cell c * ((w.cellMass cell c)⁻¹ * ∑ i ∈ Finset.univ with cell i = c, w.p i * g i) =
      ∑ i ∈ Finset.univ with cell i = c, w.p i * g i := by
  by_cases h : w.cellMass cell c = 0
  · rw [h, zero_mul, cell_sum_zero_of_mass_zero h]
  · rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

theorem cell_centered_sum (c : κ) (f : ι → ℝ) :
    ∑ i ∈ Finset.univ with cell i = c, w.p i * (f i - w.cellMean cell c f) = 0 := by
  have expand : ∀ i, w.p i * (f i - w.cellMean cell c f) =
      w.p i * f i - w.cellMean cell c f * w.p i := fun i => by ring
  simp only [expand, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hm := mass_mul_inv_mul (w := w) (cell := cell) (c := c) f
  rw [cellMean, mul_comm, ← cellMass, hm, sub_self]

theorem cell_split (c : κ) (f g : ι → ℝ) :
    ∑ i ∈ Finset.univ with cell i = c, w.p i * ((f i - w.mean f) * (g i - w.mean g)) =
      w.cellMass cell c * w.cellCov cell c f g + w.cellMass cell c *
        ((w.cellMean cell c f - w.mean f) * (w.cellMean cell c g - w.mean g)) := by
  have expand : ∀ i, w.p i * ((f i - w.mean f) * (g i - w.mean g)) =
      w.p i * ((f i - w.cellMean cell c f) * (g i - w.cellMean cell c g)) +
        (w.cellMean cell c g - w.mean g) * (w.p i * (f i - w.cellMean cell c f)) +
        (w.cellMean cell c f - w.mean f) * (w.p i * (g i - w.cellMean cell c g)) +
        (w.cellMean cell c f - w.mean f) * (w.cellMean cell c g - w.mean g) * w.p i :=
    fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => expand i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    cell_centered_sum, cell_centered_sum, cellCov, mass_mul_inv_mul, cellMass]
  ring

/-- The law of total covariance with cell masses. -/
theorem total_covariance [Fintype κ] (f g : ι → ℝ) :
    w.cov f g = ∑ c, w.cellMass cell c * w.cellCov cell c f g +
      ∑ c, w.cellMass cell c *
        ((w.cellMean cell c f - w.mean f) * (w.cellMean cell c g - w.mean g)) := by
  rw [cov_eq_centered, ← Finset.sum_fiberwise Finset.univ cell, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => cell_split c f g

/-- S4: `ΔV = Σ p_c ΔV_c + Σ p_c (2 δr_c δs_c + δs_c²)`. -/
theorem total_change [Fintype κ] (r s : ι → ℝ) :
    w.change r s = ∑ c, w.cellMass cell c * w.cellChange cell c r s +
      ∑ c, w.cellMass cell c * (2 * (w.cellMean cell c r - w.mean r) *
        (w.cellMean cell c s - w.mean s) + (w.cellMean cell c s - w.mean s) ^ 2) := by
  rw [change, total_covariance (cell := cell) r s, total_covariance (cell := cell) s s]
  simp only [cellChange, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [← Finset.mul_sum, sq]
  have h1 : ∀ c, w.cellMass cell c * (2 * w.cellCov cell c r s) =
      2 * (w.cellMass cell c * w.cellCov cell c r s) := fun c => by ring
  have h2 : ∀ c, w.cellMass cell c * (2 * (w.cellMean cell c r - w.mean r) *
      (w.cellMean cell c s - w.mean s)) = 2 * (w.cellMass cell c *
      ((w.cellMean cell c r - w.mean r) * (w.cellMean cell c s - w.mean s))) := fun c => by ring
  simp only [h1, h2, ← Finset.mul_sum]
  ring

/-- The conditional weights of a cell with positive mass. -/
def condition (c : κ) (hc : 0 < w.cellMass cell c) : Weights ι where
  p i := if cell i = c then w.p i / w.cellMass cell c else 0
  nonneg i := by
    split_ifs
    · exact div_nonneg (w.nonneg i) hc.le
    · exact le_rfl
  total := by
    rw [← Finset.sum_filter, ← Finset.sum_div, ← cellMass, div_self hc.ne']

theorem condition_mean (c : κ) (hc : 0 < w.cellMass cell c) (f : ι → ℝ) :
    (w.condition c hc).mean f = w.cellMean cell c f := by
  simp only [mean, condition, ite_mul, zero_mul]
  rw [← Finset.sum_filter, cellMean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `ΔV_c` is the exposure change of the conditional cell space. -/
theorem condition_change (c : κ) (hc : 0 < w.cellMass cell c) (r s : ι → ℝ) :
    (w.condition c hc).change r s = w.cellChange cell c r s := by
  have hcov (f g : ι → ℝ) : (w.condition c hc).cov f g = w.cellCov cell c f g := by
    rw [cov_eq_centered, condition_mean, condition_mean, cellCov]
    simp only [condition, ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [change, cellChange, hcov, hcov]

end Weights

end
end Navier.Semantics.FreeSurfaceExposureCovariance

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.cell_sum_zero_of_mass_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.cell_sum_zero_of_mass_zero

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.mass_mul_inv_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.mass_mul_inv_mul

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.cell_centered_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.cell_centered_sum

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.cell_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.cell_split

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.total_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.total_covariance

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.total_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.total_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.condition_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.condition_mean

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.condition_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.condition_change
