import Navier.Semantics.FreeSurfaceSourceStateCertificate
import Navier.Semantics.FreeSurfaceSourceJoin

/-! Two linked cells with one explicitly compatible continuous reference. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceTwoCellCertificate

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceCellCertificate
  FreeSurfaceTimeRegularization FreeSurfaceTimeCertificate FreeSurfaceSourceCell FreeSurfaceSourceDual
  FreeSurfaceSourceReconstruction FreeSurfaceSourceJoin FreeSurfaceSourceStateCertificate

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem transported_error_norm {first second : Point} (same : first = second)
    (reference : X second) (source : X first) :
    ‖(stateTransport same).symm reference - source‖ = ‖reference - stateTransport same source‖ := by
  calc
    _ = ‖stateTransport same ((stateTransport same).symm reference - source)‖ :=
      ((stateTransport same).norm_map _).symm
    _ = _ := by rw [map_sub, LinearIsometryEquiv.apply_symm_apply]

theorem two_cell_radius (initial firstResidual secondResidual firstKinematic : ℝ)
    (firstNonnegative : 0 ≤ firstResidual) (secondNonnegative : 0 ≤ secondResidual)
    (kinematicNonnegative : 0 ≤ firstKinematic) :
    Real.sqrt ((Real.sqrt (initial ^ 2 + firstResidual) + firstKinematic) ^ 2 + secondResidual) ≤
      Real.sqrt (initial ^ 2 + firstResidual + secondResidual) + firstKinematic := by
  calc
    _ ≤ Real.sqrt ((Real.sqrt (initial ^ 2 + firstResidual)) ^ 2 + secondResidual) + firstKinematic :=
      radius_add_bound kinematicNonnegative secondNonnegative
    _ = _ := by rw [Real.sq_sqrt (add_nonneg (sq_nonneg initial) firstNonnegative)]

theorem receipt_two_cell_state (owner middle after : free_surface.Producer)
    (firstBytes secondBytes : Slice Std.U8)
    (firstBudget secondBudget firstDebited secondDebited : free_surface.UpdateBudget)
    (first second : free_surface.CellReceipt)
    (firstInvariant : Success.OwnerInvariant owner) (secondInvariant : Success.OwnerInvariant middle)
    (firstAdmitted : Admission.PacketAdmitted firstBytes owner.sequence owner.current.force)
    (secondAdmitted : Admission.PacketAdmitted secondBytes middle.sequence middle.current.force)
    (firstCall : free_surface.commit.Producer.advance owner firstBytes firstBudget =
      ok (.Ok first, middle, firstDebited))
    (secondCall : free_surface.commit.Producer.advance middle secondBytes secondBudget =
      ok (.Ok second, after, secondDebited))
    (firstMeaning : Success.ReceiptMeaning owner firstBytes first)
    (secondMeaning : Success.ReceiptMeaning middle secondBytes second) (start : ℝ) :
    let firstParameters := (receipt_bounds owner firstBytes first firstInvariant firstAdmitted firstMeaning).parameters
    let secondParameters := (receipt_bounds middle secondBytes second secondInvariant secondAdmitted secondMeaning).parameters
    let p₁ := actualPhysicalPoint first.reconstruction firstParameters
    let p₂ := actualPhysicalPoint second.reconstruction secondParameters
    ∃ same : p₁ = p₂,
      ∀ (reference₁ : ℝ → W p₁) (reference₂ : ℝ → W p₂) (U : ℝ → X p₂),
        MemLp reference₁ 2 (cellMeasure start) → MemLp reference₂ 2 (cellMeasure (start + step)) →
        HasWeakTimeDerivative p₁ start (start + step) reference₁
          (fun t => -coupledForm p₁ (reference₁ t) +
            momentumInsert p₁ (announcedForceDual first.reconstruction firstParameters start t)) →
        HasWeakTimeDerivative p₂ (start + step) (start + step + step) reference₂
          (fun t => -coupledForm p₂ (reference₂ t) +
            momentumInsert p₂ (announcedForceDual second.reconstruction secondParameters (start + step) t)) →
        ContinuousOn U (Icc start (start + step + step)) →
        (U =ᵐ[cellMeasure start] fun t => stateTransport same (stateInclusion p₁ (reference₁ t))) →
        (U =ᵐ[cellMeasure (start + step)] fun t => stateInclusion p₂ (reference₂ t)) →
        ∀ t ∈ Icc (start + step) (start + step + step),
          ‖U t - sourceState second.reconstruction secondParameters (start + step) t‖ ≤
            Real.sqrt (‖U start - stateTransport same (sourceState first.reconstruction firstParameters start start)‖ ^ 2 +
              ((first.charge.residual_squared.val : ℝ) + (second.charge.residual_squared.val : ℝ)) / 2 ^ 81) +
                ((first.charge.kinematic.val : ℝ) + (second.charge.kinematic.val : ℝ) +
                  (second.charge.jump.val : ℝ)) / 2 ^ 64 := by
  dsimp only
  let firstParameters := (receipt_bounds owner firstBytes first firstInvariant firstAdmitted firstMeaning).parameters
  let secondParameters := (receipt_bounds middle secondBytes second secondInvariant secondAdmitted secondMeaning).parameters
  let p₁ := actualPhysicalPoint first.reconstruction firstParameters
  let p₂ := actualPhysicalPoint second.reconstruction secondParameters
  obtain ⟨same, joined, _, _, _, _⟩ := consecutive_source_join owner middle after firstBytes secondBytes
    firstBudget secondBudget firstDebited secondDebited first second firstInvariant secondInvariant
      firstAdmitted secondAdmitted firstCall secondCall firstMeaning secondMeaning start
  refine ⟨same, ?_⟩
  intro reference₁ reference₂ U firstLp secondLp firstWeak secondWeak continuousU firstAE secondAE t inside
  let T := stateTransport same
  have firstOrder : start ≤ start + step := by norm_num [step]
  have secondOrder : start + step ≤ start + step + step := by norm_num [step]
  have firstContinuous : ContinuousOn (fun t => T.symm (U t)) (Icc start (start + step)) :=
    T.symm.continuous.comp_continuousOn (continuousU.mono (fun _ h => ⟨h.1, h.2.trans secondOrder⟩))
  have firstRepresents : (fun t => T.symm (U t)) =ᵐ[cellMeasure start] fun t => stateInclusion p₁ (reference₁ t) := by
    filter_upwards [firstAE] with x hx
    rw [hx]
    exact T.symm_apply_apply _
  obtain ⟨U₁, _, _, firstBound, firstUnique⟩ := receipt_exact_load_state owner firstBytes first firstInvariant
    firstAdmitted firstMeaning start reference₁ firstLp firstWeak
  have firstIdentity := firstUnique (fun t => T.symm (U t)) firstContinuous firstRepresents
  have firstAt (x : ℝ) (hx : x ∈ Icc start (start + step)) : T.symm (U x) = U₁ x := firstIdentity hx
  have firstEnd := firstBound (start + step) ⟨firstOrder, le_rfl⟩
  rw [← firstAt _ ⟨firstOrder, le_rfl⟩, ← firstAt _ ⟨le_rfl, firstOrder⟩] at firstEnd
  dsimp only [T] at firstEnd
  simp only [transported_error_norm] at firstEnd
  have secondContinuous : ContinuousOn U (Icc (start + step) (start + step + step)) :=
    continuousU.mono (fun _ h => ⟨firstOrder.trans h.1, h.2⟩)
  obtain ⟨U₂, _, _, secondBound, secondUnique⟩ := receipt_pre_remap_state middle secondBytes second secondInvariant
    secondAdmitted secondMeaning (start + step) reference₂ secondLp secondWeak
  have secondIdentity := secondUnique U secondContinuous secondAE
  have secondAt (x : ℝ) (hx : x ∈ Icc (start + step) (start + step + step)) : U x = U₂ x := secondIdentity hx
  have prefixBound := secondBound t inside
  rw [← secondAt t inside, ← secondAt _ ⟨le_rfl, secondOrder⟩, ← joined] at prefixBound
  have firstResidual : 0 ≤ (first.charge.residual_squared.val : ℝ) / 2 ^ 81 := by positivity
  have secondResidual : 0 ≤ (second.charge.residual_squared.val : ℝ) / 2 ^ 81 := by positivity
  have firstKinematic : 0 ≤ (first.charge.kinematic.val : ℝ) / 2 ^ 64 := by positivity
  have square := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (Real.sqrt_nonneg _) firstKinematic)).2 firstEnd
  have radius := (Real.sqrt_le_sqrt (add_le_add square le_rfl)).trans
    (two_cell_radius _ _ _ _ firstResidual secondResidual firstKinematic)
  have combined := prefixBound.trans (add_le_add radius le_rfl)
  have residualSum (initial : ℝ) : initial ^ 2 + (first.charge.residual_squared.val : ℝ) / 2 ^ 81 +
      (second.charge.residual_squared.val : ℝ) / 2 ^ 81 = initial ^ 2 +
        ((first.charge.residual_squared.val : ℝ) + (second.charge.residual_squared.val : ℝ)) / 2 ^ 81 := by ring
  have kinematicSum (value : ℝ) : value + (first.charge.kinematic.val : ℝ) / 2 ^ 64 +
      ((second.charge.kinematic.val : ℝ) + (second.charge.jump.val : ℝ)) / 2 ^ 64 = value +
        ((first.charge.kinematic.val : ℝ) + (second.charge.kinematic.val : ℝ) +
          (second.charge.jump.val : ℝ)) / 2 ^ 64 := by ring
  rw [residualSum, kinematicSum] at combined
  exact combined

theorem receipt_two_cell_pre_first_remap (owner middle after : free_surface.Producer)
    (firstBytes secondBytes : Slice Std.U8)
    (firstBudget secondBudget firstDebited secondDebited : free_surface.UpdateBudget)
    (first second : free_surface.CellReceipt)
    (firstInvariant : Success.OwnerInvariant owner) (secondInvariant : Success.OwnerInvariant middle)
    (firstAdmitted : Admission.PacketAdmitted firstBytes owner.sequence owner.current.force)
    (secondAdmitted : Admission.PacketAdmitted secondBytes middle.sequence middle.current.force)
    (firstCall : free_surface.commit.Producer.advance owner firstBytes firstBudget =
      ok (.Ok first, middle, firstDebited))
    (secondCall : free_surface.commit.Producer.advance middle secondBytes secondBudget =
      ok (.Ok second, after, secondDebited))
    (firstMeaning : Success.ReceiptMeaning owner firstBytes first)
    (secondMeaning : Success.ReceiptMeaning middle secondBytes second) (start : ℝ) :
    let firstParameters := (receipt_bounds owner firstBytes first firstInvariant firstAdmitted firstMeaning).parameters
    let secondParameters := (receipt_bounds middle secondBytes second secondInvariant secondAdmitted secondMeaning).parameters
    let p₁ := actualPhysicalPoint first.reconstruction firstParameters
    let p₂ := actualPhysicalPoint second.reconstruction secondParameters
    ∃ same : p₁ = p₂,
      ∀ (reference₁ : ℝ → W p₁) (reference₂ : ℝ → W p₂) (U : ℝ → X p₂),
        MemLp reference₁ 2 (cellMeasure start) → MemLp reference₂ 2 (cellMeasure (start + step)) →
        HasWeakTimeDerivative p₁ start (start + step) reference₁
          (fun t => -coupledForm p₁ (reference₁ t) +
            momentumInsert p₁ (announcedForceDual first.reconstruction firstParameters start t)) →
        HasWeakTimeDerivative p₂ (start + step) (start + step + step) reference₂
          (fun t => -coupledForm p₂ (reference₂ t) +
            momentumInsert p₂ (announcedForceDual second.reconstruction secondParameters (start + step) t)) →
        ContinuousOn U (Icc start (start + step + step)) →
        (U =ᵐ[cellMeasure start] fun t => stateTransport same (stateInclusion p₁ (reference₁ t))) →
        (U =ᵐ[cellMeasure (start + step)] fun t => stateInclusion p₂ (reference₂ t)) →
        ∀ t ∈ Icc (start + step) (start + step + step),
          ‖U t - sourceState second.reconstruction secondParameters (start + step) t‖ ≤
            Real.sqrt (‖U start - stateTransport same
                (boundaryX first.reconstruction firstParameters first.reconstruction.old_chart)‖ ^ 2 +
              ((first.charge.residual_squared.val : ℝ) + (second.charge.residual_squared.val : ℝ)) / 2 ^ 81) +
                ((first.charge.kinematic.val : ℝ) + (second.charge.kinematic.val : ℝ) +
                  (first.charge.jump.val : ℝ) + (second.charge.jump.val : ℝ)) / 2 ^ 64 := by
  dsimp only
  let firstParameters := (receipt_bounds owner firstBytes first firstInvariant firstAdmitted firstMeaning).parameters
  let secondParameters := (receipt_bounds middle secondBytes second secondInvariant secondAdmitted secondMeaning).parameters
  obtain ⟨same, bound⟩ := receipt_two_cell_state owner middle after firstBytes secondBytes
    firstBudget secondBudget firstDebited secondDebited first second firstInvariant secondInvariant
      firstAdmitted secondAdmitted firstCall secondCall firstMeaning secondMeaning start
  refine ⟨same, ?_⟩
  intro reference₁ reference₂ U firstLp secondLp firstWeak secondWeak continuousU firstAE secondAE t inside
  have post := bound reference₁ reference₂ U firstLp secondLp firstWeak secondWeak continuousU firstAE secondAE t inside
  let T := stateTransport same
  have jumpCap := receipt_boundaryX_jump_bound owner firstBytes first firstInvariant firstAdmitted firstMeaning
  have transportedJump : ‖T (boundaryX first.reconstruction firstParameters first.reconstruction.chart) -
      T (boundaryX first.reconstruction firstParameters first.reconstruction.old_chart)‖ ≤
        (first.charge.jump.val : ℝ) / 2 ^ 64 := by
    rw [← map_sub, T.norm_map]
    exact jumpCap
  have initialBound : ‖U start - T (sourceState first.reconstruction firstParameters start start)‖ ≤
      ‖U start - T (boundaryX first.reconstruction firstParameters first.reconstruction.old_chart)‖ +
        (first.charge.jump.val : ℝ) / 2 ^ 64 := by
    rw [sourceState_cell_start]
    exact (FreeSurfaceWeakStability.same_reference_jump_bound _ (U start)
      (T (boundaryX first.reconstruction firstParameters first.reconstruction.old_chart))
      (T (boundaryX first.reconstruction firstParameters first.reconstruction.chart))).trans
        (add_le_add le_rfl transportedJump)
  have jumpNonnegative : 0 ≤ (first.charge.jump.val : ℝ) / 2 ^ 64 := by positivity
  have residualNonnegative : 0 ≤
      ((first.charge.residual_squared.val : ℝ) + (second.charge.residual_squared.val : ℝ)) / 2 ^ 81 := by positivity
  have square := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) jumpNonnegative)).2 initialBound
  have radius := (Real.sqrt_le_sqrt (add_le_add square le_rfl)).trans
    (radius_add_bound jumpNonnegative residualNonnegative)
  have combined := post.trans (add_le_add radius le_rfl)
  have chargeSum (value : ℝ) : value + (first.charge.jump.val : ℝ) / 2 ^ 64 +
      ((first.charge.kinematic.val : ℝ) + (second.charge.kinematic.val : ℝ) +
        (second.charge.jump.val : ℝ)) / 2 ^ 64 = value +
          ((first.charge.kinematic.val : ℝ) + (second.charge.kinematic.val : ℝ) +
            (first.charge.jump.val : ℝ) + (second.charge.jump.val : ℝ)) / 2 ^ 64 := by ring
  rw [chargeSum] at combined
  exact combined

end
end Navier.Semantics.FreeSurfaceSourceTwoCellCertificate
