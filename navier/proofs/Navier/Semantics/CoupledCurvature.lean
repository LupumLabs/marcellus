import Navier.Semantics.CoupledResidual
import Navier.Semantics.DissolutionCurvature

/-! Diffusion-limited curvature evidence for an affine-source reconstruction. -/

namespace Navier.Semantics.CoupledAmount.Reconstruction

open scoped NNReal
open Finset

noncomputable section

variable {cells : ℕ} {Grain : Type*} [Fintype Grain] {m : Model cells Grain} {h : ℝ}

theorem stock_derivative (r : Reconstruction m h) (i : Grain) (t : ℝ) :
    HasDerivAt (fun u => r.state u (.inr i)) (-(r.left i + t * r.slope i)) t := by
  convert! (((hasDerivAt_id t).mul_const (r.left i)).const_sub (r.initialStock i)).sub
    ((((hasDerivAt_id t).pow 2).div_const 2).mul_const (r.slope i)) using 1
  simp
  ring

/-- The unit undersaturation cap is explicit; dimensional rescaling belongs to the model boundary. -/
structure DiffusionBounds (r : Reconstruction m h) where
  coefficient : Grain → ℝ≥0
  law : ∀ i s, m.conductance i s = coefficient i * s ^ (1 / 3 : ℝ)
  floor : Grain → {s : ℝ // 0 < s}
  upper : Grain → ℝ≥0
  rhoMax : Grain → ℝ≥0
  cFirst : ℝ → Grain → ℝ
  cSecond : ℝ → Grain → ℝ
  firstMax : Grain → ℝ≥0
  secondMax : Grain → ℝ≥0
  stocks : ∀ i t, t ∈ Set.Icc 0 h →
    (floor i : ℝ) ≤ r.state t (.inr i) ∧ r.state t (.inr i) ≤ upper i
  gap : ∀ i t, t ∈ Set.Icc 0 h →
    0 ≤ m.saturation - m.sample (r.state t) i ∧ m.saturation - m.sample (r.state t) i ≤ 1
  sampled_derivative : ∀ i t, t ∈ Set.Ioo 0 h →
    HasDerivAt (fun u => m.sample (r.state u) i) (cFirst t i) t
  sampled_second : ∀ i t, t ∈ Set.Ioo 0 h →
    HasDerivAt (fun u => cFirst u i) (cSecond t i) t
  rho_bound : ∀ i t, t ∈ Set.Ioo 0 h → |r.left i + t * r.slope i| ≤ rhoMax i
  first_bound : ∀ i t, t ∈ Set.Ioo 0 h → |cFirst t i| ≤ firstMax i
  second_bound : ∀ i t, t ∈ Set.Ioo 0 h → |cSecond t i| ≤ secondMax i

def DiffusionBounds.cap {r : Reconstruction m h} (b : r.DiffusionBounds) (i : Grain) : ℝ≥0 :=
  ⟨b.coefficient i *
    ((2 / 9 : ℝ) * (b.floor i : ℝ) ^ (-(5 / 3) : ℝ) * (b.rhoMax i : ℝ) ^ 2 +
      (1 / 3 : ℝ) * (b.floor i : ℝ) ^ (-(2 / 3) : ℝ) * |r.slope i| +
      (2 / 3 : ℝ) * (b.floor i : ℝ) ^ (-(2 / 3) : ℝ) * b.rhoMax i * b.firstMax i +
      (b.upper i : ℝ) ^ (1 / 3 : ℝ) * b.secondMax i), by
    have := (b.floor i).property.le
    positivity⟩

private theorem DiffusionBounds.rate_eq {r : Reconstruction m h} (b : r.DiffusionBounds)
    (i : Grain) {t : ℝ} (time : t ∈ Set.Icc 0 h) :
    m.rate (r.state t) i = DissolutionCurvature.rate (b.coefficient i) m.saturation
      (fun u => r.state u (.inr i)) (fun u => m.sample (r.state u) i) t := by
  simp only [Model.rate, b.law, max_eq_left (b.gap i t time).1, DissolutionCurvature.rate]

/-- Supplied concentration-derivative bounds now discharge the residual's curvature premise. -/
def DiffusionBounds.curvature {r : Reconstruction m h} (b : r.DiffusionBounds) : r.Curvature where
  first t i := DissolutionCurvature.first (b.coefficient i) m.saturation
    (fun u => r.state u (.inr i)) (fun u => m.sample (r.state u) i)
    (fun u => r.left i + u * r.slope i) (fun u => b.cFirst u i) t
  second t i := DissolutionCurvature.second (b.coefficient i) m.saturation
    (fun u => r.state u (.inr i)) (fun u => m.sample (r.state u) i)
    (fun u => r.left i + u * r.slope i) (fun _ => r.slope i)
    (fun u => b.cFirst u i) (fun u => b.cSecond u i) t
  cap := b.cap
  continuous i := by
    have stock := (r.state_continuous (.inr i)).rpow_const
      (fun _ _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 3))
    have sample : ContinuousOn (fun t => m.sample (r.state t) i) (Set.Icc 0 h) :=
      (continuousOn_finsetSum _ fun j _ => (r.field_continuous j).const_mul (m.weight j i)).const_mul _
    exact ((stock.const_mul (b.coefficient i)).mul (continuousOn_const.sub sample)).congr
      (fun t ht => b.rate_eq i ht)
  derivative i t ht := by
    have positive := (b.floor i).property.trans_le (b.stocks i t ⟨ht.1.le, ht.2.le⟩).1
    have derivative := DissolutionCurvature.derivative
      (stock := fun u => r.state u (.inr i)) (rho := fun u => r.left i + u * r.slope i)
      (concentration := fun u => m.sample (r.state u) i) (t := t)
      (b.coefficient i) m.saturation positive
      (r.stock_derivative i t) (b.sampled_derivative i t ht)
    apply derivative.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact b.rate_eq i ⟨hu.1.le, hu.2.le⟩
  derivative_second i t ht := by
    have positive := (b.floor i).property.trans_le (b.stocks i t ⟨ht.1.le, ht.2.le⟩).1
    apply DissolutionCurvature.derivative_second
      (stock := fun u => r.state u (.inr i)) (rho := fun u => r.left i + u * r.slope i)
      (rho' := fun _ => r.slope i) (concentration := fun u => m.sample (r.state u) i)
      (c' := fun u => b.cFirst u i) (c'' := fun u => b.cSecond u i) (t := t)
      (b.coefficient i) m.saturation positive
      (r.stock_derivative i t) (b.sampled_derivative i t ht)
      (by simpa using ((hasDerivAt_id t).mul_const (r.slope i)).const_add (r.left i))
      (b.sampled_second i t ht)
  bound i t ht := DissolutionCurvature.second_bound (b.coefficient i).property
    (b.floor i).property (b.stocks i t ⟨ht.1.le, ht.2.le⟩) (b.gap i t ⟨ht.1.le, ht.2.le⟩)
    (b.rho_bound i t ht) le_rfl (b.first_bound i t ht) (b.second_bound i t ht)

end
end Navier.Semantics.CoupledAmount.Reconstruction

/-- info: 'Navier.Semantics.CoupledAmount.Reconstruction.stock_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Reconstruction.stock_derivative

/-- info: 'Navier.Semantics.CoupledAmount.Reconstruction.DiffusionBounds.curvature' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Reconstruction.DiffusionBounds.curvature
