import Navier.Stokes3Analytic.Observation.PolynomialNormal
import Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial

/-! Terminal normal traction from one finite polynomial in physical time and a stationary
force. The finite carrier is only for the reference and its complete residual. -/

namespace Navier.Stokes3Analytic.Observation.FinitePolynomialNormal

open Set MeasureTheory Bilinear Mild Regularity Pressure Trace
open Reference FinitePath PhysicalTimePolynomial PolynomialBarrier UnweightedNormal
open scoped ENNReal

/-- Sum of the per-power caps at the terminal time. -/
noncomputable def horizonCap (A : Fin 4 → ℝ) (T : ℝ) : ℝ :=
  ∑ j : Fin 4, A j * T ^ (j : ℕ)

/-- Real normal component of the oriented physical patch traction. -/
noncomputable def normalTraction (nu : ℝ) (L : Lengths) (P : Patch) (z : Coeff) (f : Scalar) : ℝ :=
  (Physical.physicalTrue nu L P z (pressure L z z + f) P.axis).re

/-- The four coefficient fields determine the reference path, its initial value, and the
stationary force. The seven residual caps cover every mode in the original carrier and its
sum carrier. The strict rational barrier controls the trajectory and its endpoint traction. -/
theorem normal_traction_le {nu T b : ℝ} {L : Lengths} {S : Finset Mode}
    {c : Fin 4 → Coeff} {A G : Fin 4 → ℝ} {δ : ℕ → ℝ} {u : ℝ → Coeff} {f : Scalar}
    (P : Patch) (viscous : 0 < nu) (time : 0 ≤ T)
    (finite : ∀ j, OnCarrier S (c j)) (solenoidal : ∀ j, Solenoidal L (c j))
    (mass : ∀ j, (∑ l ∈ S, ‖c j l‖) ≤ A j)
    (gradient : ∀ j, (∑ l ∈ S, ‖kappa L l‖ * ‖c j l‖) ≤ G j)
    (defects : ∀ j : Fin 7, (∑ l ∈ S ∪ Residual.sumCarrier S S,
      ‖Residual.residualCoefficients nu L 2 (c 0) c j l‖) ≤ δ j)
    (pu : PathIn 0 L T u) (su : ∀ t ∈ Icc 0 T, Solenoidal L (u t))
    (eu : ∀ t ∈ Icc 0 T, u t = Local.mild nu L (c 0) (Residual.forcing nu L (c 0)) u t)
    (finite_u : ∫⁻ t in Ioc 0 T, Dissipation.dissipation 0 L (u t) ≠ ∞)
    (hu : InH 0 L (u T)) (forcing : InS 0 L f)
    (denominators : ∀ q ∈ Finset.range 7,
      0 < 1 - Continuation.rate nu (horizonCap G T) (horizonCap A T) b * T / ((q : ℝ) + 2))
    (check : envelope (Continuation.rate nu (horizonCap G T) (horizonCap A T) b)
      (Finset.range 7) δ T < b) :
    let V := horizonCap A T
    let E := envelope (Continuation.rate nu (horizonCap G T) V b) (Finset.range 7) δ
    let v := value c
    (∀ t ∈ Icc 0 T, normRho 0 L (u t - v t) ≤ E t ∧ normRho 0 L (u t - v t) < b) ∧
    |normalTraction nu L P (u T) f - normalTraction nu L P (v T) f| ≤
      (viscousConstant nu P + 2 * P.area * V) * E T + P.area * (E T) ^ 2 := by
  have facts := supplies_reference (U := c 0) rfl finite nu L T solenoidal
  have shared_initial : u 0 = value c 0 :=
    (eu 0 ⟨le_rfl, time⟩).trans
      ((Gluing.mild_zero nu L (c 0) (Residual.forcing nu L (c 0)) u).trans facts.atZero.symm)
  have mass_le (j : Fin 4) : normRho 0 L (c j) ≤ A j := by
    simpa only [normRho_eq_sum (finite j) 0 L, weight_zero, one_mul] using mass j
  have gradient_le (j : Fin 4) : H 0 L (c j) ≤ G j := by
    simpa only [H_eq_sum (finite j) 0 L, weight_zero, one_mul] using gradient j
  have caps (t : ℝ) (ht : t ∈ Icc 0 T) :
      normRho 0 L (value c t) ≤ horizonCap A T ∧ H 0 L (value c t) ≤ horizonCap G T :=
    value_caps finite L mass_le gradient_le ht
  have defect_le (j : Fin 7) : normRho 0 L (Residual.residualCoefficients nu L 2 (c 0) c j) ≤ δ j :=
    (defect_coefficient_norm_eq_sum rfl finite nu L j).le.trans (defects j)
  have defect_nonneg (q : ℕ) (hq : q ∈ Finset.range 7) : 0 ≤ δ q :=
    (normRho_nonneg 0 L _).trans (defect_le ⟨q, Finset.mem_range.mp hq⟩)
  have stationary (l : Mode) : ContinuousOn (fun t => Residual.forcing nu L (c 0) t l) (Icc 0 T) :=
    continuousOn_const
  obtain ⟨trajectory, traction⟩ := PolynomialNormal.physical_traction_le_of_mild P viscous time
    shared_initial pu facts.path su facts.solenoidal stationary eu facts.continuousDefect facts.finiteDefect
    facts.duhamel (fun t ht => (caps t ht).1) facts.firstMoment (fun t ht => (caps t ht).2)
    (fun _ ht => defect_norm_le rfl finite nu L δ defect_le ht.1) finite_u facts.finiteDissipation
    defect_nonneg denominators check le_rfl hu forcing (caps T ⟨time, le_rfl⟩).1
  refine ⟨trajectory, ?_⟩
  have real_part := Complex.abs_re_le_norm
    ((Physical.physicalTrue nu L P (u T) (pressure L (u T) (u T) + f) -
      Physical.physicalTrue nu L P (value c T) (pressure L (value c T) (value c T) + f)) P.axis)
  simpa only [normalTraction, PiLp.sub_apply, Complex.sub_re] using real_part.trans traction

/-- Expand a signed reference interval by the radius of the physical error. -/
theorem mem_interval_of_error {truth reference lower upper radius : ℝ}
    (enclosure : reference ∈ Icc lower upper) (error : |truth - reference| ≤ radius) :
    truth ∈ Icc (lower - radius) (upper + radius) := by
  obtain ⟨below, above⟩ := abs_le.mp error
  exact ⟨by linarith [enclosure.1], by linarith [enclosure.2]⟩

end Navier.Stokes3Analytic.Observation.FinitePolynomialNormal

/-- info: 'Navier.Stokes3Analytic.Observation.FinitePolynomialNormal.normal_traction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.FinitePolynomialNormal.normal_traction_le

/-- info: 'Navier.Stokes3Analytic.Observation.FinitePolynomialNormal.mem_interval_of_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.FinitePolynomialNormal.mem_interval_of_error
