import Navier.FreeSurfaceResponseCurl.MovingWetStage.Residual

/-! Incoming-state sensitivity of the moving and frozen wet Radau rows. -/

namespace Navier.FreeSurfaceResponseCurl.MovingWetStage

open ReciprocalGraph (EnergyState inverseTableau inverseTableau_source)
open NonlinearWetStage (WeightedStages)
open NavierReciprocalGraphDecisionSource (inverseCoefficient inverse_words)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

/-- Row sums of the captured inverse Radau tableau. -/
def sourceCoefficient (j : Fin 2) : ℝ := ∑ k, inverseCoefficient j k

@[simp] theorem sourceCoefficient_zero : sourceCoefficient 0 = 2 := by
  norm_num [sourceCoefficient, Fin.sum_univ_two, inverse_words.1, inverse_words.2.1]

@[simp] theorem sourceCoefficient_one : sourceCoefficient 1 = -2 := by
  norm_num [sourceCoefficient, Fin.sum_univ_two, inverse_words.2.2.1, inverse_words.2.2.2]

namespace System

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "Z" => EnergyState V H
local notation "X" => WeightedStages Z

variable (s : System V H)

/-- Change the complete incoming velocity and height by the same perturbation
in the two charts being compared. -/
def shiftSource (d : Z) : System V H := { s with source := s.source + d }

omit [CompleteSpace V] [CompleteSpace H] in
private theorem time_shift (initial d : Z) (stages : Fin 2 → Z) (j : Fin 2) :
    inverseTableau (fun k => stages k - (initial + d)) j =
      inverseTableau (fun k => stages k - initial) j - sourceCoefficient j • d := by
  simp only [inverseTableau_source, sub_add_eq_sub_sub, smul_sub, Finset.sum_sub_distrib,
    sourceCoefficient, Finset.sum_smul]

/-- The change of source enters both raw rows through the inverse tableau.
The mass still uses the unknown height of this stage. -/
theorem rawRow_shiftSource (d : Z) (stages : Fin 2 → Z) (j : Fin 2) :
    (s.shiftSource d).rawRow stages j - s.rawRow stages j =
      (-sourceCoefficient j) • (s.mass (stages j).snd d.fst, d.snd) := by
  have shift := time_shift s.source d stages j
  unfold rawRow shiftSource
  simp only
  rw [shift]
  apply Prod.ext
  · simp only [Prod.fst_sub, Prod.smul_fst, WithLp.sub_fst, WithLp.smul_fst, map_sub, map_smul]
    module
  · simp only [Prod.snd_sub, Prod.smul_snd, WithLp.sub_snd, WithLp.smul_snd]
    module

/-- The source forcing in the same fixed dual coordinates as the
nominal moving residual. -/
def sourceForcing (σ : StageMetric V H) (x : X) (d : Z) : X :=
  rowsToResidual σ (fun j => (-sourceCoefficient j) • (s.mass (heightAt σ j x) d.fst, d.snd))

theorem residual_shiftSource (σ : StageMetric V H) (x : X) (d : Z) :
    (s.shiftSource d).residual σ x - s.residual σ x = s.sourceForcing σ x d := by
  rw [residual, residual, ← map_sub]
  congr 1
  funext j
  simpa only [Pi.sub_apply, heightAt_apply] using s.rawRow_shiftSource d (rawStages σ x) j

/-- Only the mass contributes to the derivative in the unknown stage
coordinates of the change caused by a fixed source perturbation. -/
def sourceJacobian (σ : StageMetric V H) (x : X) (d : Z)
    (shape : ∀ j, s.ShapeAt (heightAt σ j x)) : X →L[ℝ] X :=
  (rowsToResidual σ).comp (ContinuousLinearMap.pi fun j =>
    (-sourceCoefficient j) • (((shape j).dMass.comp (heightAt σ j)).flip d.fst).prod 0)

omit [CompleteSpace H] in
theorem sourceForcing_hasFDerivAt (σ : StageMetric V H) (x : X) (d : Z)
    (shape : ∀ j, s.ShapeAt (heightAt σ j x)) :
    HasFDerivAt (fun y => s.sourceForcing σ y d) (s.sourceJacobian σ x d shape) x := by
  apply (rowsToResidual σ).hasFDerivAt.comp
  apply hasFDerivAt_pi.mpr
  intro j
  have mass := (shape j).massDeriv.comp x (heightAt σ j).hasFDerivAt
  have test := mass.clm_apply (hasFDerivAt_const d.fst x)
  have pair := (test.prodMk (hasFDerivAt_const d.snd x)).const_smul (-sourceCoefficient j)
  change HasFDerivAt (fun y => (-sourceCoefficient j) • (s.mass (heightAt σ j y) d.fst, d.snd)) _ x at pair
  simpa only [ContinuousLinearMap.comp_zero, zero_add] using pair

def ShapeAt.shiftSource {h : H} (shape : s.ShapeAt h) (d : Z) : (s.shiftSource d).ShapeAt h :=
  ⟨shape.dMass, shape.dStrain, shape.dTrace, shape.dConvection,
    shape.massDeriv, shape.strainDeriv, shape.traceDeriv, shape.convectionDeriv⟩

/-- The mixed derivative here is part of the actual perturbed residual,
with all shapes and the two charts still free to move. -/
theorem shiftSource_residual_hasFDerivAt (σ : StageMetric V H) (x : X) (d : Z)
    (shape : ∀ j, s.ShapeAt (heightAt σ j x)) :
    HasFDerivAt ((s.shiftSource d).residual σ) (s.jacobian σ x shape + s.sourceJacobian σ x d shape) x := by
  have rows : (s.shiftSource d).residual σ = fun y => s.residual σ y + s.sourceForcing σ y d := by
    funext y
    rw [← s.residual_shiftSource σ y d]
    abel
  rw [rows]
  exact (s.residual_hasFDerivAt σ x shape).add (s.sourceForcing_hasFDerivAt σ x d shape)

theorem jacobian_shiftSource (σ : StageMetric V H) (x : X) (d : Z)
    (shape : ∀ j, s.ShapeAt (heightAt σ j x)) :
    (s.shiftSource d).jacobian σ x (fun j => (shape j).shiftSource s d) - s.jacobian σ x shape =
      s.sourceJacobian σ x d shape := by
  rw [((s.shiftSource d).residual_hasFDerivAt σ x (fun j => (shape j).shiftSource s d)).unique
    (s.shiftSource_residual_hasFDerivAt σ x d shape)]
  abel

/-- Hold the four spatial operators at one chart for the duration of a cell.
The restoring height in the momentum row remains a stage unknown. -/
def freezeAt (h : H) : System V H :=
  { s with
    mass := fun _ => s.mass h
    strain := fun _ => s.strain h
    trace := fun _ => s.trace h
    convection := fun _ => s.convection h }

def freezeIncoming : System V H := s.freezeAt s.source.snd

def freezeShape (h atHeight : H) : (s.freezeAt h).ShapeAt atHeight where
  dMass := 0
  dStrain := 0
  dTrace := 0
  dConvection := 0
  massDeriv := hasFDerivAt_const _ _
  strainDeriv := hasFDerivAt_const _ _
  traceDeriv := hasFDerivAt_const _ _
  convectionDeriv := hasFDerivAt_const _ _

/-- For each source, the frozen branch assembles on its own incoming chart.
The first terms shift the source in the Radau rates. The remaining terms
come from the changes to mass, strain, projected trace and convection. -/
theorem rawRow_shiftFrozenSource (d : Z) (stages : Fin 2 → Z) (j : Fin 2) :
    let old := s.source.snd
    let new := (s.shiftSource d).source.snd
    let a := inverseTableau (fun k => stages k - s.source) j
    let v := (stages j).fst
    let h := (stages j).snd
    (s.shiftSource d).freezeIncoming.rawRow stages j - s.freezeIncoming.rawRow stages j =
      ((-sourceCoefficient j) • s.mass new d.fst + (s.mass new - s.mass old) a.fst +
        s.duration • ((s.strain new - s.strain old) v +
          ((s.trace new).adjoint - (s.trace old).adjoint) (s.stiffness h) +
          (s.convection new - s.convection old) v v),
        (-sourceCoefficient j) • d.snd - s.duration • (s.trace new - s.trace old) v) := by
  dsimp only
  unfold freezeIncoming rawRow freezeAt shiftSource
  simp only
  rw [time_shift]
  apply Prod.ext
  · simp only [Prod.fst_sub, WithLp.sub_fst, WithLp.smul_fst, map_sub, map_smul,
      sub_apply]
    module
  · simp only [Prod.snd_sub, WithLp.sub_snd, WithLp.smul_snd, sub_apply]
    module

/-- The derivative in the stage variables has no stage shape direction when
the incoming graph is held. Its coefficients still depend on that graph. -/
theorem frozen_jacobian_apply (h : H) (σ : StageMetric V H) (x dx : X) :
    (s.freezeAt h).jacobian σ x (fun j => s.freezeShape h (heightAt σ j x)) dx =
      rowsToResidual σ (fun j =>
        let v := velocityAt σ j x
        let dv := velocityAt σ j dx
        let dh := heightAt σ j dx
        (s.mass h (velocityTime σ j dx) +
          s.duration • (s.strain h dv + (s.trace h).adjoint (s.stiffness dh) +
            (s.convection h v dv + s.convection h dv v)),
          heightTime σ j dx - s.duration • s.trace h dv)) := by
  simp [jacobian, momentumJacobian, kinematicJacobian, freezeAt, freezeShape]

/-- The exact frozen Jacobian difference differentiates all four changed
operators at fixed incoming state and fixed reference coordinates. -/
theorem frozen_sourceJacobian_apply (d : Z) (σ : StageMetric V H) (x dx : X) :
    let old := s.source.snd
    let new := (s.shiftSource d).source.snd
    ((s.shiftSource d).freezeIncoming.jacobian σ x
        (fun j => (s.shiftSource d).freezeShape new (heightAt σ j x)) -
      s.freezeIncoming.jacobian σ x (fun j => s.freezeShape old (heightAt σ j x))) dx =
      rowsToResidual σ (fun j =>
        let v := velocityAt σ j x
        let dv := velocityAt σ j dx
        let dh := heightAt σ j dx
        ((s.mass new - s.mass old) (velocityTime σ j dx) +
          s.duration • ((s.strain new - s.strain old) dv +
            ((s.trace new).adjoint - (s.trace old).adjoint) (s.stiffness dh) +
            ((s.convection new - s.convection old) v dv + (s.convection new - s.convection old) dv v)),
          -s.duration • (s.trace new - s.trace old) dv)) := by
  simp only [freezeIncoming, sub_apply, frozen_jacobian_apply, ← map_sub]
  congr 1
  funext j
  apply Prod.ext
  · simp only [shiftSource, Pi.sub_apply, Prod.fst_sub, map_sub, sub_apply]
    module
  · simp only [shiftSource, Pi.sub_apply, Prod.snd_sub]
    module

end System

end
end Navier.FreeSurfaceResponseCurl.MovingWetStage
