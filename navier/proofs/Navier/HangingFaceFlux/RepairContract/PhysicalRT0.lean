import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Minima
import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.MomentBinding
import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Parent

/-! A physical fixed-order comparison on four half-squares with all exterior normals frozen. -/

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRT0

open TargetGap (Field)

noncomputable section

/-- Actual measured minima for independently specified source and normal data. The
represented target differs from an already feasible discrete anchor by a broken RT₀ field. -/
theorem physical_comparison {d : Data} {a : Coeff} (ha : Admits d a) {q : Field}
    (hq : q-fluxField a ∈ brokenSpace) :
    Minimizes (DiscreteFeasible d) q (discreteMin a q) ∧
    Minimizes (ContinuousFeasible d) q (continuousMin a q) ∧
    ‖q-discreteMin a q‖ ≤ Real.sqrt 2 * ‖q-continuousMin a q‖ ∧
    (‖q-discreteMin a q‖ = 0 ↔ ‖q-continuousMin a q‖ = 0) := by
  obtain ⟨hd,hc⟩ := attained_minima ha q
  exact ⟨hd, hc, FiniteComparison.SplitRT0.comparison fluxBasis testGrad realizesMoments continuousSpace
    nested hq (fun _ ht i => test_agreement ht i)⟩

/-- On this split, intersecting the physical weak homogeneous space with broken
RT₀ gives exactly the subspace cut out by the classical coefficient constraints. -/
theorem broken_inf_continuous : brokenSpace ⊓ continuousSpace = discreteSpace := by
  apply le_antisymm _ (le_inf (FiniteComparison.SplitRT0.homogeneousSpace_le_brokenSpace _) nested)
  intro v hv
  have htarget : v-(0:Field) ∈ brokenSpace := by simpa using hv.1
  have heq := (FiniteComparison.SplitRT0.comparison fluxBasis testGrad realizesMoments continuousSpace
    nested htarget (fun _ ht i => test_agreement ht i)).2
  simpa only [FiniteComparison.minimumError_eq_zero_iff, sub_zero] using heq.mpr
    ((FiniteComparison.minimumError_eq_zero_iff _).2 (by simpa using hv.2))

/-- A coarse parent satisfying the supplied data gives the comparison after subdivision. -/
theorem inherited_comparison (p : ParentRT0) {d : Data} (hp : p.Admitted d) {q : Field}
    (hq : q-fluxField p.restrict ∈ brokenSpace) :
    Minimizes (DiscreteFeasible d) q (discreteMin p.restrict q) ∧
    Minimizes (ContinuousFeasible d) q (continuousMin p.restrict q) ∧
    ‖q-discreteMin p.restrict q‖ ≤ Real.sqrt 2 * ‖q-continuousMin p.restrict q‖ ∧
    (‖q-discreteMin p.restrict q‖ = 0 ↔ ‖q-continuousMin p.restrict q‖ = 0) :=
  physical_comparison (p.restriction_admits hp) hq

/-- For an arbitrary target, a certified distance to a represented target gives
the additive `(√2+1)δ` term for the two actual minimum errors. -/
theorem physical_target_allowance {d : Data} {a : Coeff} (ha : Admits d a) {q qRep : Field}
    (represented : qRep-fluxField a ∈ brokenSpace) {δ : ℝ} (hδ : ‖q-qRep‖ ≤ δ) :
    ‖q-discreteMin a q‖ ≤ Real.sqrt 2 * ‖q-continuousMin a q‖ + (Real.sqrt 2+1)*δ :=
  FiniteComparison.comparison_with_target_error discreteSpace continuousSpace (Real.sqrt_nonneg _) hδ
    (physical_comparison ha represented).2.2.1

end
end Navier.HangingFaceFlux.RepairContract.PhysicalRT0
