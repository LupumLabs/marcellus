import Navier.Analysis.ShearAnchorResidual
import Navier.HomPolyCapture.Meaning.ShearResidual

/-! # From checked scalar slabs to weak residual energy -/

namespace Navier.HomPolyCapture.Meaning.ShearResidual

open Navier.Shear.Nonlinear MeasureTheory Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {q : ℝ → ι → ℝ} {a b t m n : ℝ}

def power (q : ℝ → ι → ℝ) (s : ℝ) : ℝ := ∑ i, q s i ^ 2

/-- Exact integral over a contiguous time span. -/
structure Budget (q : ℝ → ι → ℝ) (a b m : ℝ) : Prop where
  ordered : a ≤ b
  integrable : IntervalIntegrable (power q) volume a b
  exact_mass : (∫ s in a..b, power q s) = m

theorem Budget.append (left : Budget q a t m) (right : Budget q t b n) :
    Budget q a b (m + n) where
  ordered := left.ordered.trans right.ordered
  integrable := left.integrable.trans right.integrable
  exact_mass := by
    rw [← intervalIntegral.integral_add_adjacent_intervals left.integrable right.integrable,
      left.exact_mass, right.exact_mass]

/-- Scales decode physical amplitudes. Knot values can use either neighboring derivative. -/
theorem slab (hab : a < b) (c : ι → Channel) (scale : ι → ℝ)
    (checked : ∀ i, (c i).Accepted)
    (represents : ∀ s ∈ Ioo a b, ∀ i, q s i = scale i * (c i).defect ((s-a)/(b-a))) :
    Budget q a b ((b-a) * ∑ i, scale i ^ 2 * (c i).mass) := by
  let f : ℝ → ℝ := fun s => ∑ i, scale i ^ 2 * (c i).defect ((s-a)/(b-a)) ^ 2
  have hf : Continuous f := by
    unfold f
    refine continuous_finsetSum _ (fun i _ => ?_)
    exact continuous_const.mul (((c i).continuous_defect.comp
      ((continuous_id.sub continuous_const).div_const _)).pow 2)
  have eq : EqOn f (power q) (Ioo a b) := by
    intro s hs
    simp only [power, f, represents s hs, mul_pow]
  refine ⟨hab.le, (hf.intervalIntegrable a b).congr_uIoo (by rwa [uIoo_of_le hab.le]), ?_⟩
  rw [← intervalIntegral.integral_congr_Ioo_of_le hab.le eq]
  have substitution := intervalIntegral.smul_integral_comp_mul_add
    (a := (0 : ℝ)) (b := 1) f (b-a) a
  rw [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at substitution
  rw [← substitution]
  congr 1
  have hu (u : ℝ) : ((b-a)*u+a-a)/(b-a) = u := by
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (sub_pos.mpr hab).ne']
  simp only [f, hu]
  rw [intervalIntegral.integral_finsetSum (f := fun i u => scale i ^ 2 * (c i).defect u ^ 2) (fun i _ =>
    (continuous_const.mul ((c i).continuous_defect.pow 2)).intervalIntegrable _ _)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [intervalIntegral.integral_const_mul, (checked i).unit]

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Reconstruction includes exterior channels. A Bessel bound allows a redundant frame. -/
theorem Budget.residual {P : EnergyForms V H} {r : ℝ → V →ₗ[ℝ] ℝ} {T D : ℝ}
    (h : Budget q 0 T m) (cap : m ≤ D ^ 2) (frame : V → ι → ℝ)
    (bessel : ∀ x, ∑ i, frame x i ^ 2 ≤ ‖P.lift x‖ ^ 2)
    (complete : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x, r s x = ∑ i, q s i * frame x i) :
    ResidualEnergy P r T D := by
  refine ⟨power q, h.integrable, h.exact_mass.le.trans cap, ?_⟩
  filter_upwards [complete] with s hs
  have nonneg : 0 ≤ power q s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨nonneg, fun x => ?_⟩
  rw [hs]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ (q s) (frame x)).trans
    (mul_le_mul_of_nonneg_left (bessel x) nonneg)

open scoped InnerProductSpace

/-- Polarize before integration. Two more squared channels per product
recover the signed short-interval correction without a quadrature rule. -/
theorem centerGain_eq {P : EnergyForms V H} {w p : MovingTest V H} {U T : ℝ}
    {left right : ℝ → ι → ℝ}
    (rate : ∀ s ∈ Ioo U T, p.rate P s (w.form s) = ∑ i, left s i * right s i)
    (plus : Budget (fun s i => left s i + right s i) U T m)
    (minus : Budget (fun s i => left s i - right s i) U T n) :
    centerGain P w p U T =
      ⟪p.trace T - p.trace U, w.trace U⟫_ℝ - (m - n) / 4 := by
  unfold centerGain
  rw [← plus.exact_mass, ← minus.exact_mass,
    ← intervalIntegral.integral_sub plus.integrable minus.integrable,
    ← intervalIntegral.integral_div]
  congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le plus.ordered (fun s hs => ?_)
  rw [rate s hs]
  unfold power
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

end
end Navier.HomPolyCapture.Meaning.ShearResidual

/-- info: 'Navier.HomPolyCapture.Meaning.ShearResidual.slab' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearResidual.slab

/-- info: 'Navier.HomPolyCapture.Meaning.ShearResidual.Budget.append' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearResidual.Budget.append

/-- info: 'Navier.HomPolyCapture.Meaning.ShearResidual.Budget.residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearResidual.Budget.residual

/-- info: 'Navier.HomPolyCapture.Meaning.ShearResidual.centerGain_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearResidual.centerGain_eq
