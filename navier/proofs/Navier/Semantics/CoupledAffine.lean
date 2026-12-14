import Navier.Semantics.AffineField
import Navier.Semantics.CoupledCurvature

/-! Affine-rate reconstruction with derived concentration derivatives. -/

namespace Navier.Semantics.CoupledAmount

open Finset HybridModel FieldSampling
open scoped NNReal

noncomputable section

variable {cells : ℕ} {Grain : Type*} [Fintype Grain]

structure AffineData (m : Model cells Grain) where
  initialField : Field cells
  initialStock : Grain → ℝ
  left : Grain → ℝ
  slope : Grain → ℝ

namespace AffineData

variable {m : Model cells Grain}

def field (d : AffineData m) : AffineField cells where
  transport := m.transport
  initial := d.initialField
  constant j := ∑ i, m.weight j i * d.left i
  slope j := ∑ i, m.weight j i * d.slope i

def reconstruction (d : AffineData m) (h : ℝ) : Reconstruction m h where
  initialStock := d.initialStock
  left := d.left
  slope := d.slope
  field := d.field.value
  field_continuous j := continuous_iff_continuousAt.mpr (fun t =>
    ((ContinuousLinearMap.proj j).hasFDerivAt.comp_hasDerivAt t
      (d.field.value_derivative t)).continuousAt) |>.continuousOn
  field_derivative t _ j := by
    have derivative := ((ContinuousLinearMap.proj j).hasFDerivAt.comp_hasDerivAt t
      (d.field.value_derivative t)).hasDerivWithinAt (s := Set.Ici t)
    rw [d.field.first_eq_rhs] at derivative
    convert! derivative using 1
    simp only [ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      field, mul_add, sum_add_distrib, mul_sum]
    rw [← add_assoc]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

theorem initial (d : AffineData m) (h : ℝ) :
    (d.reconstruction h).state 0 =
      (fun p => Sum.elim d.initialField d.initialStock p) := by
  ext (j | i)
  · exact congrFun d.field.value_zero j
  · simp [Reconstruction.state, reconstruction]

def concentrationFirst (d : AffineData m) (t : ℝ) (i : Grain) : ℝ :=
  m.inverseVolume * sample (fun j => m.weight j i) (d.field.first t)

def concentrationSecond (d : AffineData m) (t : ℝ) (i : Grain) : ℝ :=
  m.inverseVolume * sample (fun j => m.weight j i) (d.field.second t)

theorem sampled_derivative (d : AffineData m) (h t : ℝ) (i : Grain) :
    HasDerivAt (fun u => m.sample ((d.reconstruction h).state u) i)
      (d.concentrationFirst t i) t := by
  simpa [Model.sample, Reconstruction.state, reconstruction, concentrationFirst, sample] using
    (d.field.sample_derivative (fun j => m.weight j i) t).const_mul (m.inverseVolume : ℝ)

theorem sampled_second (d : AffineData m) (t : ℝ) (i : Grain) :
    HasDerivAt (fun u => d.concentrationFirst u i) (d.concentrationSecond t i) t :=
  (d.field.sample_second (fun j => m.weight j i) t).const_mul (m.inverseVolume : ℝ)

def firstCap (d : AffineData m) (h : ℝ≥0) : ℝ≥0 :=
  ⟨m.inverseVolume, m.inverseVolume.property.le⟩ *
    (‖d.field.initialDerivative‖₊ + h * ‖d.field.slope‖₊)

def secondCap (d : AffineData m) : ℝ≥0 :=
  ⟨m.inverseVolume, m.inverseVolume.property.le⟩ * ‖d.field.initialSecond‖₊

theorem first_bound (d : AffineData m) (h : ℝ≥0) {t : ℝ} (time : t ∈ Set.Icc 0 (h : ℝ))
    (i : Grain) : |d.concentrationFirst t i| ≤ d.firstCap h := by
  unfold concentrationFirst
  rw [abs_mul, abs_of_nonneg m.inverseVolume.property.le]
  exact mul_le_mul_of_nonneg_left
    (d.field.sample_first_bound (fun j => m.weight_nonneg j i) (m.weight_sum i) time)
    m.inverseVolume.property.le

theorem second_bound (d : AffineData m) {t : ℝ} (time : 0 ≤ t) (i : Grain) :
    |d.concentrationSecond t i| ≤ d.secondCap := by
  unfold concentrationSecond
  rw [abs_mul, abs_of_nonneg m.inverseVolume.property.le]
  exact mul_le_mul_of_nonneg_left
    (d.field.sample_second_bound (fun j => m.weight_nonneg j i) (m.weight_sum i) time)
    m.inverseVolume.property.le

def rateCap (d : AffineData m) (h : ℝ≥0) (i : Grain) : ℝ≥0 :=
  max ‖d.left i‖₊ ‖d.left i + (h : ℝ) * d.slope i‖₊

theorem rate_bound (d : AffineData m) (h : ℝ≥0) {t : ℝ} (time : t ∈ Set.Icc 0 (h : ℝ))
    (i : Grain) : |d.left i + t * d.slope i| ≤ d.rateCap h i := by
  have left : |d.left i| ≤ (d.rateCap h i : ℝ) := le_max_left _ _
  have right : |d.left i + (h : ℝ) * d.slope i| ≤ (d.rateCap h i : ℝ) := le_max_right _ _
  rcases abs_le.mp left with ⟨ll, lu⟩
  rcases abs_le.mp right with ⟨rl, ru⟩
  apply abs_le.mpr
  by_cases slope : 0 ≤ d.slope i
  · have lo := mul_nonneg time.1 slope
    have hi := mul_le_mul_of_nonneg_right time.2 slope
    constructor <;> linarith
  · have lo := mul_nonpos_of_nonneg_of_nonpos time.1 (le_of_not_ge slope)
    have hi := mul_le_mul_of_nonpos_right time.2 (le_of_not_ge slope)
    constructor <;> linarith

/-- Range admission is separate from the linear field and sampling identities. -/
structure Admissible (d : AffineData m) (h : ℝ≥0) where
  coefficient : Grain → ℝ≥0
  law : ∀ i s, m.conductance i s = coefficient i * s ^ (1 / 3 : ℝ)
  floor : Grain → {s : ℝ // 0 < s}
  upper : Grain → ℝ≥0
  stocks : ∀ i t, t ∈ Set.Icc 0 (h : ℝ) →
    (floor i : ℝ) ≤ (d.reconstruction h).state t (.inr i) ∧
      (d.reconstruction h).state t (.inr i) ≤ upper i
  gap : ∀ i t, t ∈ Set.Icc 0 (h : ℝ) →
    0 ≤ m.saturation - m.sample ((d.reconstruction h).state t) i ∧
      m.saturation - m.sample ((d.reconstruction h).state t) i ≤ 1

def Admissible.diffusionBounds {d : AffineData m} {h : ℝ≥0} (a : d.Admissible h) :
    (d.reconstruction h).DiffusionBounds where
  coefficient := a.coefficient
  law := a.law
  floor := a.floor
  upper := a.upper
  rhoMax := d.rateCap h
  cFirst := d.concentrationFirst
  cSecond := d.concentrationSecond
  firstMax _ := d.firstCap h
  secondMax _ := d.secondCap
  stocks := a.stocks
  gap := a.gap
  sampled_derivative i t _ := d.sampled_derivative h t i
  sampled_second i t _ := d.sampled_second t i
  rho_bound i _ ht := d.rate_bound h ⟨ht.1.le, ht.2.le⟩ i
  first_bound i _ ht := d.first_bound h ⟨ht.1.le, ht.2.le⟩ i
  second_bound i _ ht := d.second_bound ht.1.le i

end AffineData
end
end Navier.Semantics.CoupledAmount

/-- info: 'Navier.Semantics.CoupledAmount.AffineData.reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.AffineData.reconstruction

/-- info: 'Navier.Semantics.CoupledAmount.AffineData.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.AffineData.initial

/-- info: 'Navier.Semantics.CoupledAmount.AffineData.sampled_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.AffineData.sampled_derivative

/-- info: 'Navier.Semantics.CoupledAmount.AffineData.sampled_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.AffineData.sampled_second

/-- info: 'Navier.Semantics.CoupledAmount.AffineData.first_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.AffineData.first_bound

/-- info: 'Navier.Semantics.CoupledAmount.AffineData.second_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.AffineData.second_bound

/-- info: 'Navier.Semantics.CoupledAmount.AffineData.rate_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.AffineData.rate_bound

/-- info: 'Navier.Semantics.CoupledAmount.AffineData.Admissible.diffusionBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.AffineData.Admissible.diffusionBounds
