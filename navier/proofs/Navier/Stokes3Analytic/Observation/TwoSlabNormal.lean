import Navier.Stokes3Analytic.Observation.TwoSlab
import Navier.Stokes3Analytic.Observation.FinitePolynomialNormal
import Navier.Stokes3Analytic.Reference.FinitePressureNormal

/-! Signed physical normal traction at the end of two polynomial reference slabs. -/

namespace Navier.Stokes3Analytic.Observation.TwoSlabNormal

open Set MeasureTheory Bilinear Mild Local Pressure Trace
open Reference FinitePath PhysicalTimePolynomial TwoSlab FinitePolynomialNormal UnweightedNormal
open scoped ENNReal

set_option autoImplicit false

/-- The exact oriented reference row sums viscous traction and both pressures on the full signed
carrier. The inner pressure sum uses the same velocity carrier on both sides of each pair. -/
noncomputable def referenceNormal (nu : ℝ) (L : Lengths) (P : Patch) (S F : Finset Mode)
    (z : Coeff) (f : Scalar) : ℝ :=
  ∑ l ∈ S ∪ Residual.sumCarrier S S ∪ F,
    (patchIntegral L P l * P.sign *
      (2 * (nu : ℂ) * Complex.I * (kappa L l P.axis : ℂ) * z l P.axis +
        (∑ m ∈ S, pair L z z l m) / ((‖kappa L l‖ ^ 2 : ℝ) : ℂ) - f l)).re

theorem referenceNormal_eq {S F : Finset Mode} {z : Coeff} {f : Scalar}
    (velocity : OnCarrier S z) (forcing : ∀ l ∉ F, f l = 0)
    (nu : ℝ) (L : Lengths) (P : Patch) :
    normalTraction nu L P z f = referenceNormal nu L P S F z f := by
  rw [normalTraction, FinitePressureNormal.physical_normal_eq_signed_sum velocity forcing, referenceNormal]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [FinitePressureNormal.pressure_eq_sum velocity, neg_div, sub_neg_eq_add]

/-- The supplied bounds enclose the exact signed reference row. Widen them using the actual
second-slab error of the original mild solution at the sum of the two slab lengths. Both
tractions use the same oriented rectangle and prescribed pressure in the zero-mean gauge. -/
theorem terminal_normal_enclosure {nu G₀ D₀ r₀ η G₁ D₁ r₁ J M lower upper : ℝ} {L : Lengths}
    {U : Coeff} {F Fp : Finset Mode} {u : ℝ → Coeff} {f : Scalar}
    (P : Patch) (first next : Slab) (viscous : 0 < nu)
    (force_support : OnCarrier F U) (initial : first.coeff 0 = U)
    (first_caps : first.Caps nu L U F) (next_caps : next.Caps nu L U F)
    (first_check : first.Check nu 0 G₀ D₀ r₀) (next_check : next.Check nu η G₁ D₁ r₁)
    (jump : (∑ l ∈ first.carrier ∪ next.carrier, ‖first.value first.duration l - next.coeff 0 l‖) ≤ J)
    (carry : r₀ + J ≤ η)
    (path : PathIn 0 L (first.duration + next.duration) u)
    (solenoidal : ∀ t ∈ Icc 0 (first.duration + next.duration), Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 (first.duration + next.duration),
      u t = mild nu L U (Residual.forcing nu L U) u t)
    (dissipation : (∫⁻ t in Ioc 0 (first.duration + next.duration), Dissipation.dissipation 0 L (u t)) ≠ ∞)
    (terminal_moment : InH 0 L (u (first.duration + next.duration)))
    (mass : (∑ l ∈ next.carrier, ‖next.value next.duration l‖) ≤ M)
    (prescribed : ∀ l ∉ Fp, f l = 0) (gauge : f 0 = 0)
    (signed : referenceNormal nu L P next.carrier Fp (next.value next.duration) f ∈ Icc lower upper) :
    let T := first.duration + next.duration
    let W := (viscousConstant nu P + 2 * P.area * M) * r₁ + P.area * r₁ ^ 2
    (pressure L (u T) (u T) + f) 0 = 0 ∧
      normRho 0 L (u T - next.value next.duration) ≤ r₁ ∧
      normalTraction nu L P (u T) f ∈ Icc (lower - W) (upper + W) := by
  let T := first.duration + next.duration
  let z := next.value next.duration
  dsimp only
  have global_end : T ∈ Icc 0 T := ⟨add_nonneg first_caps.time.le next_caps.time.le, le_rfl⟩
  have local_end : next.duration ∈ Icc 0 next.duration := ⟨next_caps.time.le, le_rfl⟩
  have support : OnCarrier next.carrier z := by
    rw [show z = Residual.polynomial next.coeff next.duration from value_eq _ _]
    exact Residual.polynomial_onCarrier next_caps.finite _
  have facts := supplies_reference (U := next.coeff 0) rfl next_caps.finite nu L next.duration
    next_caps.solenoidal
  have size : normRho 0 L z ≤ M := by
    simpa only [normRho_eq_sum support, weight_zero, one_mul] using mass
  have forcing : InS 0 L f :=
    (hasSum_sum_of_ne_finset_zero (s := Fp) fun l outside => by simp [prescribed l outside]).summable
  have endpoint := (two_slab_error first next viscous force_support initial first_caps next_caps
    first_check next_check jump carry path solenoidal evolution dissipation).2.2.2.2
  have traction := physical_traction_le P viscous.le (path.inX global_end) (inX support 0 L)
    terminal_moment (facts.firstMoment _ local_end) (solenoidal _ global_end)
    (facts.solenoidal _ local_end) forcing size endpoint
  have ref : normalTraction nu L P z f ∈ Icc lower upper := by
    rw [referenceNormal_eq support prescribed]
    exact signed
  refine ⟨by simp [pressure_zero, gauge], endpoint, mem_interval_of_error ref ?_⟩
  simpa only [normalTraction, PiLp.sub_apply, Complex.sub_re] using
    (Complex.abs_re_le_norm
      ((Physical.physicalTrue nu L P (u T) (pressure L (u T) (u T) + f) -
        Physical.physicalTrue nu L P z (pressure L z z + f)) P.axis)).trans traction

end Navier.Stokes3Analytic.Observation.TwoSlabNormal

/-- info: 'Navier.Stokes3Analytic.Observation.TwoSlabNormal.referenceNormal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.TwoSlabNormal.referenceNormal_eq

/-- info: 'Navier.Stokes3Analytic.Observation.TwoSlabNormal.terminal_normal_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.TwoSlabNormal.terminal_normal_enclosure
