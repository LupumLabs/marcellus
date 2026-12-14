import Max.Contact.UnilateralWrenchTransferGeometry
import Mathlib.Tactic.Linarith

/-! Exact controls on the signed bounded replay, force-line geometry and oblique normals. -/

namespace Max.UnilateralWrenchTransfer.Regressions

open Matrix TransferRigidMotion
open scoped BigOperators

set_option autoImplicit false

private def contact (p : ℤ) : Sample ℤ := ⟨![p, 0, 0], 1, false⟩
private def sourceSamples (i : Fin 2) := contact (i.val : ℤ)
private def targetSamples (_ : Fin 1) := contact 2

private def extrapolation : SparseRows 2 1 :=
  ⟨fun _ => 2, fun _ i => i, fun _ => ![-1, 2]⟩

/-- All six signed probes pass. The transpose returns a tensile reaction, and a
separating rigid twist rules out every other unilateral matrix for the same geometry. -/
theorem signed_extrapolation :
    extrapolation.checkBounded 1 sourceSamples targetSamples = true ∧
    (extrapolation.interpolation 1)ᵀ *ᵥ ![(1 : ℚ)] = ![-1, 2] ∧
    ¬∃ scatter : Matrix (Fin 2) (Fin 1) ℚ, PreservesUnilateral scatter ∧
      PreservesWrench 0 (fun i => ContactRay.ofSample (sourceSamples i).toRat)
        (fun j => ContactRay.ofSample (targetSamples j).toRat) scatter := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [exists_transfer_iff]
  intro all
  exact not_mem_wrenchCone_of_separating_twist _ _ _
    (Sum.elim ![0, 1, 0] ![0, 0, -1]) (by decide +kernel) (by decide +kernel) (all 0)

private def duplicate : SparseRows 1 1 :=
  ⟨fun _ => 2, fun _ _ => 0, fun _ => ![-1, 2]⟩

/-- A negative stored term can be legitimate when its duplicate addresses the same
source. Positivity is a property of the assembled column. -/
theorem duplicate_terms_assemble_positive :
    let s : Fin 1 → Sample ℤ := fun _ => contact 0
    duplicate.weight 0 ⟨0, by decide +kernel⟩ = -1 ∧ duplicate.interpolation 1 0 0 = 1 ∧
      duplicate.checkBounded 1 s s = true ∧
      PreservesUnilateral (duplicate.interpolation 1)ᵀ ∧
      PreservesWrench 0 (fun i => ContactRay.ofSample (s i).toRat)
        (fun i => ContactRay.ofSample (s i).toRat) (duplicate.interpolation 1)ᵀ := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  apply (bounded_transfer_iff _ _ (by decide) _ _ (by decide +kernel)).2
  decide +kernel

private def yRay (p : Vec3 ℚ) : ContactRay :=
  ContactRay.atPoint ![0, 1, 0] (by decide +kernel) p

private def segment : Fin 2 → Vec3 ℚ := ![![0, 0, 0], ![1, 0, 0]]
private def shifted : Vec3 ℚ := ![1/2, 9, 0]

private theorem half_nonnegative : NonnegativeLoad ![(1/2 : ℚ), 1/2] := by
  unfold NonnegativeLoad
  decide +kernel

/-- A target nine units along the normal from the segment midpoint sits outside
the spatial source hull and is attained with equal positive weights. -/
theorem shifted_midpoint :
    shifted ∉ convexHull ℚ (Set.range segment) ∧
      NonnegativeLoad (![(1/2 : ℚ), 1/2]) ∧
      wrenchRows 0 (fun i => yRay (segment i)) *ᵥ ![(1/2 : ℚ), 1/2] = (yRay shifted).wrench 0 := by
  refine ⟨?_, half_nonnegative, by decide +kernel⟩
  intro inside
  obtain ⟨c, _, _, fits⟩ := (mem_convexHull_range_iff segment shifted).mp inside
  have y := congrFun fits 1
  norm_num [Fin.sum_univ_two, segment, shifted] at y

private def oblique : Fin 2 → ContactRay :=
  ![ContactRay.atPoint ![0, 1, 1] (by decide +kernel) ![-1, 0, 0],
    ContactRay.atPoint ![0, -2, 1] (by decide +kernel) ![1, 0, 0]]

private def central : ContactRay :=
  ContactRay.atPoint ![0, 0, 1] (by decide +kernel) ![0, 0, 0]

private def forceWeights : Fin 2 → ℚ := ![2/3, 1/3]

/-- With the oblique normals, matching just the force uniquely fixes both amplitudes. -/
theorem oblique_force_weights_unique (c : Fin 2 → ℚ)
    (force : ∀ k, (wrenchRows 0 oblique *ᵥ c) (.inl k) = central.normal k) :
    c = forceWeights := by
  have hy := force 1
  have hz := force 2
  norm_num [wrenchRows, mulVec, dotProduct, Fin.sum_univ_two, ContactRay.wrench, oblique,
    ContactRay.atPoint, central] at hy hz
  change 1 * c 0 + 1 * c 1 = 1 at hz
  funext i
  fin_cases i <;> norm_num [forceWeights] <;> linarith

/-- The target is the positional midpoint. The unique force-matching weights are
strictly positive, but they produce torque (0, 1/3, −4/3) about the target. -/
theorem oblique_hull_and_force_insufficient :
    central.position ∈ convexHull ℚ (Set.range fun i => (oblique i).position) ∧
      (∀ i, 0 < forceWeights i) ∧
      (∀ k, (wrenchRows 0 oblique *ᵥ forceWeights) (.inl k) = central.normal k) ∧
      (fun k => (wrenchRows 0 oblique *ᵥ forceWeights) (.inr k)) = ![0, 1/3, -4/3] ∧
      central.wrench 0 ∉ wrenchCone 0 oblique := by
  refine ⟨(mem_convexHull_range_iff _ _).2 ⟨![(1/2 : ℚ), 1/2], half_nonnegative,
    by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  exact not_mem_wrenchCone_of_separating_twist _ _ _
    (Sum.elim ![0, 0, -3] ![0, 1, -2]) (by decide +kernel) (by decide +kernel)

/-- This twist annihilates even the signed source span and reads −3 on the target.
Consequently negative coefficients cannot repair the missing torque in this control. -/
theorem oblique_signed_impossibility :
    let twist : Probe → ℚ := Sum.elim ![0, 0, -3] ![0, 1, -2]
    (∀ i, (oblique i).wrench 0 ⬝ᵥ twist = 0) ∧ central.wrench 0 ⬝ᵥ twist = -3 ∧
      ∀ c : Fin 2 → ℚ, wrenchRows 0 oblique *ᵥ c ≠ central.wrench 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c heq
  have unique := oblique_force_weights_unique c (fun k => congrFun heq (.inl k))
  rw [unique] at heq
  exact (by decide +kernel : wrenchRows 0 oblique *ᵥ forceWeights ≠ central.wrench 0) heq

end Max.UnilateralWrenchTransfer.Regressions
