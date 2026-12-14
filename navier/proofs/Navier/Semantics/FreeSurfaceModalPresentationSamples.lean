import Navier.Semantics.FreeSurfaceModalPresentationCore

/-! Finite-sample transport retains the original mass in the denominator.
The covered fraction is never silently normalized to one. -/

namespace Navier.Semantics.FreeSurfaceModalPresentationSamples

open Set FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeIndex FreeSurfaceHorizontalRealization
  FreeSurfaceModalPresentation
open scoped Topology ENNReal RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

def coverage {ι : Type*} [Fintype ι] (weight : ι → ℝ) (originalMass : ℝ) : ℝ :=
  (∑ i, weight i) / originalMass

def e1 {ι : Type*} [Fintype ι] (weight error : ι → ℝ) (originalMass : ℝ) : ℝ :=
  (∑ i, weight i * error i) / originalMass

def e2 {ι : Type*} [Fintype ι] (weight error : ι → ℝ) (originalMass : ℝ) : ℝ :=
  (∑ i, weight i * error i ^ 2) / originalMass

theorem cauchy {ι : Type*} [Fintype ι] (weight error : ι → ℝ) (originalMass : ℝ)
    (mass : 0 < originalMass) (weights : ∀ i, 0 ≤ weight i) :
    e1 weight error originalMass ^ 2 ≤ coverage weight originalMass * e2 weight error originalMass := by
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r := fun i => weight i * error i)
    (f := weight) (g := fun i => weight i * error i ^ 2) Finset.univ
    (fun i _ => weights i) (fun i _ => mul_nonneg (weights i) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))
  unfold e1 coverage e2
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right cs (sq_pos_of_pos mass).le

theorem transport {ι : Type*} [Fintype ι] (weight error : ι → ℝ) (originalMass radius : ℝ)
    (mass : 0 < originalMass) (weights : ∀ i, 0 ≤ weight i)
    (errors : ∀ i, 0 ≤ error i ∧ error i ≤ radius) (nonnegative : 0 ≤ radius) :
    e1 weight error originalMass ≤ coverage weight originalMass * radius ∧
    e2 weight error originalMass ≤ coverage weight originalMass * radius ^ 2 := by
  constructor
  · unfold e1 coverage
    have sum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (errors i).2 (weights i))
    rw [← Finset.sum_mul] at sum
    exact (div_le_div_of_nonneg_right sum mass.le).trans_eq (by ring)
  · unfold e2 coverage
    have sum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (errors i).1 nonnegative).2 (errors i).2) (weights i))
    rw [← Finset.sum_mul] at sum
    exact (div_le_div_of_nonneg_right sum mass.le).trans_eq (by ring)

theorem finite_field_transport {ι : Type*} [Fintype ι] {p : Point} {modes : Finset Index} {a b : ℝ}
    (family : Family p modes a b) (time : ι → ℝ) (position : ι → Horizontal)
    (inside : ∀ i, time i ∈ Icc a b) (weight : ι → ℝ) (originalMass : ℝ)
    (mass : 0 < originalMass) (weights : ∀ i, 0 ≤ weight i)
    (covered : (∑ i, weight i) ≤ originalMass) :
    0 ≤ coverage weight originalMass ∧ coverage weight originalMass ≤ 1 ∧
    (e1 weight (fun i => |family.referenceHeight (time i) (position i) - family.candidateHeight (time i) (position i)|) originalMass ≤
      coverage weight originalMass * family.heightRadius) ∧
    (e2 weight (fun i => |family.referenceHeight (time i) (position i) - family.candidateHeight (time i) (position i)|) originalMass ≤
      coverage weight originalMass * family.heightRadius ^ 2) ∧
    (e1 weight (fun i => ‖family.referenceGradient (time i) (position i) - family.candidateGradient (time i) (position i)‖) originalMass ≤
      coverage weight originalMass * family.slopeRadius) ∧
    (e2 weight (fun i => ‖family.referenceGradient (time i) (position i) - family.candidateGradient (time i) (position i)‖) originalMass ≤
      coverage weight originalMass * family.slopeRadius ^ 2) ∧
    (e1 weight (fun i => |family.referenceHeight (time i) (position i) - family.candidateHeight (time i) (position i)|) originalMass ^ 2 ≤
      coverage weight originalMass *
        e2 weight (fun i => |family.referenceHeight (time i) (position i) - family.candidateHeight (time i) (position i)|) originalMass) ∧
    (e1 weight (fun i => ‖family.referenceGradient (time i) (position i) - family.candidateGradient (time i) (position i)‖) originalMass ^ 2 ≤
      coverage weight originalMass *
        e2 weight (fun i => ‖family.referenceGradient (time i) (position i) - family.candidateGradient (time i) (position i)‖) originalMass) := by
  have nonnegativeHeight : 0 ≤ family.heightRadius := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (heightFactor_pos _ _).le ((family.tracks i).radius_nonneg family.domain))
  have nonnegativeSlope : 0 ≤ family.slopeRadius := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (FreeSurfaceModalCandidatePhysical.slopeFactor_pos _ _).le ((family.tracks i).radius_nonneg family.domain))
  have heightResult := transport weight _ originalMass family.heightRadius mass weights
    (fun i => ⟨abs_nonneg _, (family.uniform_error (inside i) (position i)).1⟩) nonnegativeHeight
  have slopeResult := transport weight _ originalMass family.slopeRadius mass weights
    (fun i => ⟨norm_nonneg _, (family.uniform_error (inside i) (position i)).2⟩) nonnegativeSlope
  exact ⟨div_nonneg (Finset.sum_nonneg (fun i _ => weights i)) mass.le, (div_le_one mass).2 covered,
    heightResult.1, heightResult.2, slopeResult.1, slopeResult.2,
    cauchy weight _ originalMass mass weights, cauchy weight _ originalMass mass weights⟩

end
end Navier.Semantics.FreeSurfaceModalPresentationSamples
