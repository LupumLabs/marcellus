import Navier.Semantics.FreeSurfaceModeTraction
import Navier.Semantics.FreeSurfaceModeStateSpaceRegressions

/-! Both physical phases, primitive top velocities, and nonunit depth/frequency controls. -/

namespace Navier.Semantics.FreeSurfaceModeTractionRegressions

open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfacePhysical FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceModeFamilyRegressions FreeSurfaceModeStateSpace FreeSurfaceModeStateSpaceRegressions
open FreeSurfaceModeTraction
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def cosinePhase : PhaseVector := WithLp.toLp 2 ![(1 : ℝ), 0]
def sinePhase : PhaseVector := WithLp.toLp 2 ![(0 : ℝ), 1]

theorem both_phase_basis_signs :
    phaseTurn cosinePhase = -sinePhase ∧ phaseTurn sinePhase = cosinePhase ∧
      phaseTurn (-cosinePhase) = sinePhase ∧ phaseTurn (-sinePhase) = -cosinePhase := by
  have first : phaseTurn cosinePhase = -sinePhase := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [phaseTurn_apply, cosinePhase, sinePhase]
  have second : phaseTurn sinePhase = cosinePhase := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [phaseTurn_apply, cosinePhase, sinePhase]
  exact ⟨first, second, by rw [map_neg, first, neg_neg], by rw [map_neg, second]⟩

theorem quarter_turn_inverse_and_skew (a b : PhaseVector) :
    phaseTurn (-phaseTurn a) = a ∧ -phaseTurn (phaseTurn a) = a ∧
      inner ℝ (phaseTurn a) b = -inner ℝ a (phaseTurn b) := by
  refine ⟨by rw [map_neg, phaseTurn_turn, neg_neg], by rw [phaseTurn_turn, neg_neg], ?_⟩
  have same := phaseTurn_inner a (phaseTurn b)
  rw [phaseTurn_turn, inner_neg_right] at same
  linarith

theorem quarter_turn_adjoint_has_negative_sign : phaseTurn.adjoint = -phaseTurn := by
  apply ContinuousLinearMap.ext
  intro a
  apply ext_inner_right ℝ
  intro b
  rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
  linarith [(quarter_turn_inverse_and_skew a b).2.2]

private theorem trace_K_one : trace (K one) = 1 / 2 := by
  have balance := primitive_inner_balance one one
  rw [real_inner_comm one (K one), trace_one] at balance
  change trace (K one) + trace (K one) = 1 * 1 at balance
  linarith

def nonunitDepthPoint : Point := ⟨⟨201 / 200, 1, 1, 1, 1⟩, by
  constructor <;> norm_num⟩

/-- Actual form-space data with primitive vertical and transverse profiles in both phases. -/
def primitiveVelocity (p : Point) (k : Frequency) (a b : PhaseVector) : V p k :=
  WithLp.toLp 2 (fun i => strainCoordinates p k (WithLp.toLp 2 ![a i • one, b i • one]))

theorem primitiveVelocity_coordinates (p : Point) (k : Frequency) (a b : PhaseVector) (i : Fin 2) :
    (strainCoordinates p k).symm (primitiveVelocity p k a b i) =
      WithLp.toLp 2 ![a i • one, b i • one] :=
  (strainCoordinates p k).symm_apply_apply _

theorem primitiveVelocity_normal_trace (p : Point) (k : Frequency) (a b : PhaseVector) :
    normalVelocityTrace p k (primitiveVelocity p k a b) = (1 / 2 : ℝ) • a := by
  apply PiLp.ext
  intro i
  rw [normalVelocityTrace_apply, primitiveVelocity_coordinates]
  change trace (K (a i • one)) = (1 / 2 : ℝ) * a i
  simp only [map_smul, smul_eq_mul, trace_K_one]
  ring

theorem primitiveVelocity_potential_trace (p : Point) (k : Frequency) (a b : PhaseVector) :
    longitudinalPotentialTrace p k (primitiveVelocity p k a b) =
      (waveNumber k * p.1.depth)⁻¹ • a := by
  apply PiLp.ext
  intro i
  rw [longitudinalPotentialTrace_apply, primitiveVelocity_coordinates]
  change trace (a i • one) / (waveNumber k * p.1.depth) = (waveNumber k * p.1.depth)⁻¹ * a i
  simp only [map_smul, smul_eq_mul, trace_one, mul_one, div_eq_mul_inv]
  ring

theorem primitiveVelocity_longitudinal_trace (p : Point) (k : Frequency) (a b : PhaseVector) :
    longitudinalVelocityTrace p k (primitiveVelocity p k a b) =
      phaseTurn ((waveNumber k * p.1.depth)⁻¹ • a) := by
  rw [longitudinalVelocityTrace_apply, primitiveVelocity_potential_trace]

theorem primitiveVelocity_transverse_trace (p : Point) (k : Frequency) (a b : PhaseVector) :
    transverseVelocityTrace p k (primitiveVelocity p k a b) = b := by
  apply PiLp.ext
  intro i
  rw [transverseVelocityTrace_apply, primitiveVelocity_coordinates]
  change trace (b i • one) = b i
  simp only [map_smul, smul_eq_mul, trace_one, mul_one]

def verticalPhases : PhaseVector := WithLp.toLp 2 ![(2 : ℝ), -4]
def transversePhases : PhaseVector := WithLp.toLp 2 ![(3 : ℝ), -5]

private theorem doubleX_waveNumber : waveNumber doubleX = 2 := by
  nlinarith [doubleX_waveSquare, waveNumber_pos doubleX]

theorem nonunit_primitive_physical_traces :
    nonunitDepthPoint.1.depth = 201 / 200 ∧ waveNumber doubleX = 2 ∧
      normalVelocityTrace nonunitDepthPoint doubleX
        (primitiveVelocity nonunitDepthPoint doubleX verticalPhases transversePhases) =
          WithLp.toLp 2 ![(1 : ℝ), -2] ∧
      longitudinalPotentialTrace nonunitDepthPoint doubleX
        (primitiveVelocity nonunitDepthPoint doubleX verticalPhases transversePhases) =
          WithLp.toLp 2 ![(200 / 201 : ℝ), -400 / 201] ∧
      longitudinalVelocityTrace nonunitDepthPoint doubleX
        (primitiveVelocity nonunitDepthPoint doubleX verticalPhases transversePhases) =
          WithLp.toLp 2 ![(-400 / 201 : ℝ), -200 / 201] ∧
      transverseVelocityTrace nonunitDepthPoint doubleX
        (primitiveVelocity nonunitDepthPoint doubleX verticalPhases transversePhases) =
          WithLp.toLp 2 ![(3 : ℝ), -5] := by
  refine ⟨rfl, doubleX_waveNumber, ?_, ?_, ?_, ?_⟩
  · rw [primitiveVelocity_normal_trace]
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [verticalPhases]
  · rw [primitiveVelocity_potential_trace, doubleX_waveNumber]
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [verticalPhases, nonunitDepthPoint]
  · rw [primitiveVelocity_longitudinal_trace, doubleX_waveNumber]
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [phaseTurn_apply, verticalPhases, nonunitDepthPoint]
  · exact primitiveVelocity_transverse_trace _ _ _ _

theorem physical_shear_and_scalar_potential_are_distinct :
    let v := primitiveVelocity nonunitDepthPoint doubleX verticalPhases transversePhases
    longitudinalLoad nonunitDepthPoint doubleX cosinePhase v = -400 / 201 ∧
      longitudinalLoad nonunitDepthPoint doubleX sinePhase v = -200 / 201 ∧
      longitudinalPotentialLoad nonunitDepthPoint doubleX cosinePhase v = 200 / 201 ∧
      longitudinalPotentialLoad nonunitDepthPoint doubleX sinePhase v = -400 / 201 := by
  dsimp only
  simp only [longitudinalLoad_apply, longitudinalPotentialLoad_apply,
    nonunit_primitive_physical_traces.2.2.2.2.1, nonunit_primitive_physical_traces.2.2.2.1,
    PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, cosinePhase, sinePhase]
  norm_num

theorem combined_physical_channel_work :
    let v := primitiveVelocity nonunitDepthPoint doubleX verticalPhases transversePhases
    tractionLoad nonunitDepthPoint doubleX
      (WithLp.toLp 2 ![(7 : ℝ), -11]) (WithLp.toLp 2 ![(13 : ℝ), -17])
      (WithLp.toLp 2 ![(19 : ℝ), -23]) v = 12867 / 67 ∧
      momentumLoad nonunitDepthPoint doubleX
        (WithLp.toLp 2 ![(7 : ℝ), -11]) (WithLp.toLp 2 ![(13 : ℝ), -17])
        (WithLp.toLp 2 ![(19 : ℝ), -23]) (encodeForm nonunitDepthPoint doubleX v 0) = 12867 / 67 := by
  dsimp only
  have work : tractionLoad nonunitDepthPoint doubleX
      (WithLp.toLp 2 ![(7 : ℝ), -11]) (WithLp.toLp 2 ![(13 : ℝ), -17])
      (WithLp.toLp 2 ![(19 : ℝ), -23])
      (primitiveVelocity nonunitDepthPoint doubleX verticalPhases transversePhases) = 12867 / 67 := by
    rw [tractionLoad_apply, nonunit_primitive_physical_traces.2.2.1,
      nonunit_primitive_physical_traces.2.2.2.2.1, nonunit_primitive_physical_traces.2.2.2.2.2]
    norm_num [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  refine ⟨work, ?_⟩
  change tractionLoad nonunitDepthPoint doubleX _ _ _
    (formVelocity nonunitDepthPoint doubleX (encodeForm nonunitDepthPoint doubleX _ 0)) = _
  rw [encodeForm_velocity]
  exact work

theorem combined_physical_dual_budget :
    ‖tractionLoad nonunitDepthPoint doubleX
      (WithLp.toLp 2 ![(7 : ℝ), -11]) (WithLp.toLp 2 ![(13 : ℝ), -17])
      (WithLp.toLp 2 ![(19 : ℝ), -23])‖ ^ 2 ≤ 602 ∧
      ‖momentumLoad nonunitDepthPoint doubleX
        (WithLp.toLp 2 ![(7 : ℝ), -11]) (WithLp.toLp 2 ![(13 : ℝ), -17])
        (WithLp.toLp 2 ![(19 : ℝ), -23])‖ ^ 2 ≤ 602 := by
  constructor
  · have bound := tractionLoad_norm_sq_le nonunitDepthPoint doubleX
      (WithLp.toLp 2 ![(7 : ℝ), -11]) (WithLp.toLp 2 ![(13 : ℝ), -17])
      (WithLp.toLp 2 ![(19 : ℝ), -23])
    norm_num [nonunitDepthPoint, doubleX_waveNumber, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_two] at bound
    exact bound
  · have bound := momentumLoad_norm_sq_le nonunitDepthPoint doubleX
      (WithLp.toLp 2 ![(7 : ℝ), -11]) (WithLp.toLp 2 ![(13 : ℝ), -17])
      (WithLp.toLp 2 ![(19 : ℝ), -23])
    norm_num [nonunitDepthPoint, doubleX_waveNumber, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_two] at bound
    exact bound

section PublicValueGuards

example (a : PhaseVector) : phaseTurn a = WithLp.toLp 2 ![a 1, -a 0] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

example (p : Point) (k : Frequency) (v : V p k) :
    normalVelocityTrace p k v = normalTrace p k (inclusion p k v) := rfl

example (p : Point) (k : Frequency) (v : V p k) (i : Fin 2) :
    longitudinalPotentialTrace p k v i =
      (waveNumber k * p.1.depth)⁻¹ * trace ((strainCoordinates p k).symm (v i) 0) := rfl

example (p : Point) (k : Frequency) (v : V p k) :
    longitudinalVelocityTrace p k v = phaseTurn (longitudinalPotentialTrace p k v) := rfl

example (p : Point) (k : Frequency) (v : V p k) (i : Fin 2) :
    transverseVelocityTrace p k v i = trace ((strainCoordinates p k).symm (v i) 1) := rfl

example (p : Point) (k : Frequency) (f : L2) :
    normalLongitudinalDissipation p k f =
      (4 * p.1.viscosity / p.1.depth) * ‖K f‖ ^ 2 +
        (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)) *
          ‖f + (waveNumber k * p.1.depth) ^ 2 • K (K f)‖ ^ 2 := rfl

example (p : Point) (k : Frequency) (f : L2) :
    transverseDissipation p k f = (p.1.viscosity / p.1.depth) * ‖f‖ ^ 2 +
      (p.1.viscosity * waveNumber k ^ 2 * p.1.depth) * ‖K f‖ ^ 2 := rfl

example (p : Point) (k : Frequency) (n : PhaseVector) (v : V p k) :
    normalLoad p k n v = inner ℝ n (normalVelocityTrace p k v) := rfl

example (p : Point) (k : Frequency) (l : PhaseVector) (v : V p k) :
    longitudinalLoad p k l v = inner ℝ l (longitudinalVelocityTrace p k v) := rfl

example (p : Point) (k : Frequency) (t : PhaseVector) (v : V p k) :
    transverseLoad p k t v = inner ℝ t (transverseVelocityTrace p k v) := rfl

example (p : Point) (k : Frequency) (a : PhaseVector) :
    longitudinalPotentialLoad p k a = longitudinalLoad p k (phaseTurn a) := rfl

example (p : Point) (k : Frequency) (n l t : PhaseVector) :
    tractionLoad p k n l t = normalLoad p k n + longitudinalLoad p k l + transverseLoad p k t := rfl

example (p : Point) (k : Frequency) (n : PhaseVector) :
    normalKineticInsert p k n = (normalTrace p k).adjoint n := rfl

example (p : Point) (k : Frequency) (n l t : PhaseVector) (w : W p k) :
    momentumLoad p k n l t w = tractionLoad p k n l t (formVelocity p k w) := rfl

example : cosinePhase = WithLp.toLp 2 ![(1 : ℝ), 0] := rfl
example : sinePhase = WithLp.toLp 2 ![(0 : ℝ), 1] := rfl
example : nonunitDepthPoint.1 = FreeSurfacePhysical.Parameters.mk (201 / 200) 1 1 1 1 := rfl
example : verticalPhases = WithLp.toLp 2 ![(2 : ℝ), -4] := rfl
example : transversePhases = WithLp.toLp 2 ![(3 : ℝ), -5] := rfl

example (p : Point) (k : Frequency) (a b : PhaseVector) (i : Fin 2) :
    primitiveVelocity p k a b i = strainCoordinates p k (WithLp.toLp 2 ![a i • one, b i • one]) := rfl

end PublicValueGuards




section PublicStatementGuards

example :
    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →L[ℝ] Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeTraction.phaseTurn

example :
    ∀ (a : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
            Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          a =
        WithLp.toLp (2 : ENNReal) ![a.ofLp (1 : Fin (2 : ℕ)), -a.ofLp (0 : Fin (2 : ℕ))] :=
  @Navier.Semantics.FreeSurfaceModeTraction.phaseTurn_apply

example :
    ∀ (a : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      ‖(Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
            a‖ =
        ‖a‖ :=
  @Navier.Semantics.FreeSurfaceModeTraction.phaseTurn_norm

example :
    ∀ (a : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
            Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          ((Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
            a) =
        -a :=
  @Navier.Semantics.FreeSurfaceModeTraction.phaseTurn_turn

example :
    ∀ (a b : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      Inner.inner ℝ
          ((Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
            a)
          ((Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
            b) =
        Inner.inner ℝ a b :=
  @Navier.Semantics.FreeSurfaceModeTraction.phaseTurn_inner

example :
    ∀ (a : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
            Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          a =
        Navier.Semantics.FreeSurfaceHorizontalRealization.rotate a :=
  @Navier.Semantics.FreeSurfaceModeTraction.phaseTurn_eq_rotate

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceModeFamily.V p k →L[ℝ] Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceModeFamily.V p k →L[ℝ] Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialTrace

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceModeFamily.V p k →L[ℝ] Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceModeFamily.V p k →L[ℝ] Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k) (i : Fin (2 : ℕ)),
      ((Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace p k :
                Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              v).ofLp
          i =
        (Navier.Semantics.FreeSurfacePrimitive.trace : ↥Navier.Semantics.FreeSurfaceVertical.L2 → ℝ)
          ((Navier.Semantics.FreeSurfacePrimitive.K :
              ↥Navier.Semantics.FreeSurfaceVertical.L2 → ↥Navier.Semantics.FreeSurfaceVertical.L2)
            ((((Navier.Semantics.FreeSurfaceModeFamily.strainCoordinates p k).symm :
                    ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k) → Navier.Semantics.FreeSurfaceModeFamily.Data)
                  (v.ofLp i)).ofLp
              (0 : Fin (2 : ℕ)))) :=
  @Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace_apply

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      (Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          v =
        (Navier.Semantics.FreeSurfaceModeFamily.normalTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          ((Navier.Semantics.FreeSurfaceModeFamily.inclusion p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
            v) :=
  @Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace_inclusion

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k) (i : Fin (2 : ℕ)),
      ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialTrace p k :
                Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              v).ofLp
          i =
        (Navier.Semantics.FreeSurfacePrimitive.trace : ↥Navier.Semantics.FreeSurfaceVertical.L2 → ℝ)
            ((((Navier.Semantics.FreeSurfaceModeFamily.strainCoordinates p k).symm :
                    ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k) → Navier.Semantics.FreeSurfaceModeFamily.Data)
                  (v.ofLp i)).ofLp
              (0 : Fin (2 : ℕ))) /
          (Navier.Semantics.FreeSurfaceModeFamily.waveNumber k *
            (↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).depth) :=
  @Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialTrace_apply

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      (Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          v =
        (Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
            Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialTrace p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
            v) :=
  @Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace_apply

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k) (i : Fin (2 : ℕ)),
      ((Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace p k :
                Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              v).ofLp
          i =
        (Navier.Semantics.FreeSurfacePrimitive.trace : ↥Navier.Semantics.FreeSurfaceVertical.L2 → ℝ)
          ((((Navier.Semantics.FreeSurfaceModeFamily.strainCoordinates p k).symm :
                  ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k) → Navier.Semantics.FreeSurfaceModeFamily.Data)
                (v.ofLp i)).ofLp
            (1 : Fin (2 : ℕ))) :=
  @Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace_apply

example :
    ∀ (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency),
      (Navier.Semantics.FreeSurfaceHorizontalRealization.directionFactor k.wavevector fun (i : Fin (2 : ℕ)) =>
          (↑(k.wavevector i) : ℝ) / Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) =
        Navier.Semantics.FreeSurfaceModeFamily.waveNumber k :=
  @Navier.Semantics.FreeSurfaceModeTraction.frequency_directionFactor

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k) (x : Navier.Semantics.FreeSurfaceHorizontalRealization.Horizontal),
      Navier.Semantics.FreeSurfaceHorizontalRealization.slope k.wavevector
          ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
            v)
          (fun (i : Fin (2 : ℕ)) => (↑(k.wavevector i) : ℝ) / Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) x =
        -Navier.Semantics.FreeSurfaceModeFamily.waveNumber k *
          Navier.Semantics.FreeSurfaceHorizontalRealization.height k.wavevector
            ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialTrace p k :
                Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              v)
            x :=
  @Navier.Semantics.FreeSurfaceModeTraction.longitudinal_phase_derivative

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k) (x : Navier.Semantics.FreeSurfaceHorizontalRealization.Horizontal),
      HasDerivAt
        (fun (s : ℝ) =>
          Navier.Semantics.FreeSurfaceHorizontalRealization.height k.wavevector
            ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace p k :
                Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              v)
            (x +
              s • fun (i : Fin (2 : ℕ)) => (↑(k.wavevector i) : ℝ) / Navier.Semantics.FreeSurfaceModeFamily.waveNumber k))
        (-Navier.Semantics.FreeSurfaceModeFamily.waveNumber k *
          Navier.Semantics.FreeSurfaceHorizontalRealization.height k.wavevector
            ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialTrace p k :
                Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              v)
            x)
        (0 : ℝ) :=
  @Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocity_hasDerivAt

example :
    ∀ (α : ℝ) (f : ↥Navier.Semantics.FreeSurfaceVertical.L2),
      ‖f +
                α ^ (2 : ℕ) •
                  (Navier.Semantics.FreeSurfacePrimitive.K :
                      ↥Navier.Semantics.FreeSurfaceVertical.L2 → ↥Navier.Semantics.FreeSurfaceVertical.L2)
                    ((Navier.Semantics.FreeSurfacePrimitive.K :
                        ↥Navier.Semantics.FreeSurfaceVertical.L2 → ↥Navier.Semantics.FreeSurfaceVertical.L2)
                      f)‖ ^
            (2 : ℕ) +
          (4 : ℝ) * α ^ (2 : ℕ) *
            ‖(Navier.Semantics.FreeSurfacePrimitive.K :
                    ↥Navier.Semantics.FreeSurfaceVertical.L2 → ↥Navier.Semantics.FreeSurfaceVertical.L2)
                  f‖ ^
              (2 : ℕ) =
        ‖f +
                  α ^ (2 : ℕ) •
                    (Navier.Semantics.FreeSurfacePrimitive.K :
                        ↥Navier.Semantics.FreeSurfaceVertical.L2 → ↥Navier.Semantics.FreeSurfaceVertical.L2)
                      ((Navier.Semantics.FreeSurfacePrimitive.K :
                          ↥Navier.Semantics.FreeSurfaceVertical.L2 → ↥Navier.Semantics.FreeSurfaceVertical.L2)
                        f) -
                ((2 : ℝ) * α) •
                  (Navier.Semantics.FreeSurfacePrimitive.K :
                      ↥Navier.Semantics.FreeSurfaceVertical.L2 → ↥Navier.Semantics.FreeSurfaceVertical.L2)
                    f‖ ^
            (2 : ℕ) +
          (2 : ℝ) * α *
            ((Navier.Semantics.FreeSurfacePrimitive.trace : ↥Navier.Semantics.FreeSurfaceVertical.L2 → ℝ) f ^ (2 : ℕ) +
              α ^ (2 : ℕ) *
                (Navier.Semantics.FreeSurfacePrimitive.trace : ↥Navier.Semantics.FreeSurfaceVertical.L2 → ℝ)
                    ((Navier.Semantics.FreeSurfacePrimitive.K :
                        ↥Navier.Semantics.FreeSurfaceVertical.L2 → ↥Navier.Semantics.FreeSurfaceVertical.L2)
                      f) ^
                  (2 : ℕ)) :=
  @Navier.Semantics.FreeSurfaceModeTraction.primitive_longitudinal_square

example :
    ∀ (α : ℝ) (f : ↥Navier.Semantics.FreeSurfaceVertical.L2),
      ‖f‖ ^ (2 : ℕ) +
          α ^ (2 : ℕ) *
            ‖(Navier.Semantics.FreeSurfacePrimitive.K :
                    ↥Navier.Semantics.FreeSurfaceVertical.L2 → ↥Navier.Semantics.FreeSurfaceVertical.L2)
                  f‖ ^
              (2 : ℕ) =
        ‖f -
                α •
                  (Navier.Semantics.FreeSurfacePrimitive.K :
                      ↥Navier.Semantics.FreeSurfaceVertical.L2 → ↥Navier.Semantics.FreeSurfaceVertical.L2)
                    f‖ ^
            (2 : ℕ) +
          α * (Navier.Semantics.FreeSurfacePrimitive.trace : ↥Navier.Semantics.FreeSurfaceVertical.L2 → ℝ) f ^ (2 : ℕ) :=
  @Navier.Semantics.FreeSurfaceModeTraction.primitive_transverse_square

example :
    Navier.Semantics.FreeSurfaceModeFamily.Point →
      Navier.Semantics.FreeSurfaceModeFamily.Frequency → ↥Navier.Semantics.FreeSurfaceVertical.L2 → ℝ :=
  @Navier.Semantics.FreeSurfaceModeTraction.normalLongitudinalDissipation

example :
    Navier.Semantics.FreeSurfaceModeFamily.Point →
      Navier.Semantics.FreeSurfaceModeFamily.Frequency → ↥Navier.Semantics.FreeSurfaceVertical.L2 → ℝ :=
  @Navier.Semantics.FreeSurfaceModeTraction.transverseDissipation

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (f : ↥Navier.Semantics.FreeSurfaceVertical.L2),
      (2 : ℝ) * (↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
            Navier.Semantics.FreeSurfaceModeFamily.waveNumber k *
          (((Navier.Semantics.FreeSurfacePrimitive.trace : ↥Navier.Semantics.FreeSurfaceVertical.L2 → ℝ) f /
                (Navier.Semantics.FreeSurfaceModeFamily.waveNumber k *
                  (↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).depth)) ^
              (2 : ℕ) +
            (Navier.Semantics.FreeSurfacePrimitive.trace : ↥Navier.Semantics.FreeSurfaceVertical.L2 → ℝ)
                ((Navier.Semantics.FreeSurfacePrimitive.K :
                    ↥Navier.Semantics.FreeSurfaceVertical.L2 → ↥Navier.Semantics.FreeSurfaceVertical.L2)
                  f) ^
              (2 : ℕ)) ≤
        Navier.Semantics.FreeSurfaceModeTraction.normalLongitudinalDissipation p k f :=
  @Navier.Semantics.FreeSurfaceModeTraction.normalLongitudinal_trace_bound

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (f : ↥Navier.Semantics.FreeSurfaceVertical.L2),
      (↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
            Navier.Semantics.FreeSurfaceModeFamily.waveNumber k *
          (Navier.Semantics.FreeSurfacePrimitive.trace : ↥Navier.Semantics.FreeSurfaceVertical.L2 → ℝ) f ^ (2 : ℕ) ≤
        Navier.Semantics.FreeSurfaceModeTraction.transverseDissipation p k f :=
  @Navier.Semantics.FreeSurfaceModeTraction.transverse_trace_bound

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      ‖v‖ ^ (2 : ℕ) =
        ∑ i : Fin (2 : ℕ),
          (Navier.Semantics.FreeSurfaceModeTraction.normalLongitudinalDissipation p k
              ((((Navier.Semantics.FreeSurfaceModeFamily.strainCoordinates p k).symm :
                      ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k) → Navier.Semantics.FreeSurfaceModeFamily.Data)
                    (v.ofLp i)).ofLp
                (0 : Fin (2 : ℕ))) +
            Navier.Semantics.FreeSurfaceModeTraction.transverseDissipation p k
              ((((Navier.Semantics.FreeSurfaceModeFamily.strainCoordinates p k).symm :
                      ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k) → Navier.Semantics.FreeSurfaceModeFamily.Data)
                    (v.ofLp i)).ofLp
                (1 : Fin (2 : ℕ)))) :=
  @Navier.Semantics.FreeSurfaceModeTraction.form_dissipation

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      (2 : ℝ) * (↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
              Navier.Semantics.FreeSurfaceModeFamily.waveNumber k *
            (‖(Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace p k :
                      Navier.Semantics.FreeSurfaceModeFamily.V p k →
                        Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                    v‖ ^
                (2 : ℕ) +
              ‖(Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace p k :
                      Navier.Semantics.FreeSurfaceModeFamily.V p k →
                        Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                    v‖ ^
                (2 : ℕ)) +
          (↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
              Navier.Semantics.FreeSurfaceModeFamily.waveNumber k *
            ‖(Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace p k :
                    Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                  v‖ ^
              (2 : ℕ) ≤
        ‖v‖ ^ (2 : ℕ) :=
  @Navier.Semantics.FreeSurfaceModeTraction.velocity_trace_bound

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →L[ℝ]
          StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) :=
  @Navier.Semantics.FreeSurfaceModeTraction.normalLoad

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →L[ℝ]
          StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) :=
  @Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →L[ℝ]
          StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) :=
  @Navier.Semantics.FreeSurfaceModeTraction.transverseLoad

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (n : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      ((Navier.Semantics.FreeSurfaceModeTraction.normalLoad p k :
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
              n :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → ℝ)
          v =
        Inner.inner ℝ n
          ((Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
            v) :=
  @Navier.Semantics.FreeSurfaceModeTraction.normalLoad_apply

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (l : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad p k :
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
              l :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → ℝ)
          v =
        Inner.inner ℝ l
          ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
            v) :=
  @Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad_apply

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (t : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      ((Navier.Semantics.FreeSurfaceModeTraction.transverseLoad p k :
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
              t :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → ℝ)
          v =
        Inner.inner ℝ t
          ((Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
            v) :=
  @Navier.Semantics.FreeSurfaceModeTraction.transverseLoad_apply

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →L[ℝ]
          StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) :=
  @Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (a : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad p k :
            Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
              StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
          a =
        (Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad p k :
            Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
              StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
          ((Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
            a) :=
  @Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad_physical

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (a : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad p k :
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
              a :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → ℝ)
          v =
        Inner.inner ℝ a
          ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialTrace p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
            v) :=
  @Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad_apply

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
          Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
            Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
              StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) :=
  @Navier.Semantics.FreeSurfaceModeTraction.tractionLoad

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (n l t : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      (Navier.Semantics.FreeSurfaceModeTraction.tractionLoad p k n l t : Navier.Semantics.FreeSurfaceModeFamily.V p k → ℝ)
          v =
        Inner.inner ℝ n
              ((Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace p k :
                  Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                v) +
            Inner.inner ℝ l
              ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace p k :
                  Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                v) +
          Inner.inner ℝ t
            ((Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace p k :
                Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              v) :=
  @Navier.Semantics.FreeSurfaceModeTraction.tractionLoad_apply

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (n l t : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      ‖Navier.Semantics.FreeSurfaceModeTraction.tractionLoad p k n l t‖ ^ (2 : ℕ) ≤
        (‖n‖ ^ (2 : ℕ) + ‖l‖ ^ (2 : ℕ)) /
            ((2 : ℝ) * (↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
              Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) +
          ‖t‖ ^ (2 : ℕ) /
            ((↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
              Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) :=
  @Navier.Semantics.FreeSurfaceModeTraction.tractionLoad_norm_sq_le

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (n l : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      ‖(Navier.Semantics.FreeSurfaceModeTraction.normalLoad p k :
                  Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                    StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
                n +
              (Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad p k :
                  Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                    StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
                l‖ ^
          (2 : ℕ) ≤
        (‖n‖ ^ (2 : ℕ) + ‖l‖ ^ (2 : ℕ)) /
          ((2 : ℝ) * (↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
            Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) :=
  @Navier.Semantics.FreeSurfaceModeTraction.normalLongitudinalLoad_norm_sq_le

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (n : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      ‖(Navier.Semantics.FreeSurfaceModeTraction.normalLoad p k :
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
              n‖ ^
          (2 : ℕ) ≤
        ‖n‖ ^ (2 : ℕ) /
          ((2 : ℝ) * (↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
            Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) :=
  @Navier.Semantics.FreeSurfaceModeTraction.normalLoad_norm_sq_le

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (l : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      ‖(Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad p k :
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
              l‖ ^
          (2 : ℕ) ≤
        ‖l‖ ^ (2 : ℕ) /
          ((2 : ℝ) * (↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
            Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) :=
  @Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad_norm_sq_le

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (t : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      ‖(Navier.Semantics.FreeSurfaceModeTraction.transverseLoad p k :
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
              t‖ ^
          (2 : ℕ) ≤
        ‖t‖ ^ (2 : ℕ) /
          ((↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
            Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) :=
  @Navier.Semantics.FreeSurfaceModeTraction.transverseLoad_norm_sq_le

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (a : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      ‖(Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad p k :
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
              a‖ ^
          (2 : ℕ) ≤
        ‖a‖ ^ (2 : ℕ) /
          ((2 : ℝ) * (↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
            Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) :=
  @Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad_norm_sq_le

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →L[ℝ] Navier.Semantics.FreeSurfaceModeFamily.H p k :=
  @Navier.Semantics.FreeSurfaceModeTraction.normalKineticInsert

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (n : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      ((Navier.Semantics.FreeSurfaceModeTraction.normalLoad p k :
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
              n :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → ℝ)
          v =
        Inner.inner ℝ
          ((Navier.Semantics.FreeSurfaceModeTraction.normalKineticInsert p k :
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector → Navier.Semantics.FreeSurfaceModeFamily.H p k)
            n)
          ((Navier.Semantics.FreeSurfaceModeFamily.inclusion p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
            v) :=
  @Navier.Semantics.FreeSurfaceModeTraction.normalLoad_kinetic_apply

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
          Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
            Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
              StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k) :=
  @Navier.Semantics.FreeSurfaceModeTraction.momentumLoad

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (n l t : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
      (w : Navier.Semantics.FreeSurfaceModeStateSpace.W p k),
      (Navier.Semantics.FreeSurfaceModeTraction.momentumLoad p k n l t :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → ℝ)
          w =
        Inner.inner ℝ n
              ((Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace p k :
                  Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                ((Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity p k :
                    Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
                  w)) +
            Inner.inner ℝ l
              ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace p k :
                  Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                ((Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity p k :
                    Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
                  w)) +
          Inner.inner ℝ t
            ((Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace p k :
                Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              ((Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity p k :
                  Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
                w)) :=
  @Navier.Semantics.FreeSurfaceModeTraction.momentumLoad_apply

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (n l t : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      ‖Navier.Semantics.FreeSurfaceModeTraction.momentumLoad p k n l t‖ ^ (2 : ℕ) ≤
        (‖n‖ ^ (2 : ℕ) + ‖l‖ ^ (2 : ℕ)) /
            ((2 : ℝ) * (↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
              Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) +
          ‖t‖ ^ (2 : ℕ) /
            ((↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
              Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) :=
  @Navier.Semantics.FreeSurfaceModeTraction.momentumLoad_norm_sq_le

example :
    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.cosinePhase

example :
    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.sinePhase

example :
    (Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
            Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          Navier.Semantics.FreeSurfaceModeTractionRegressions.cosinePhase =
        -Navier.Semantics.FreeSurfaceModeTractionRegressions.sinePhase ∧
      (Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
            Navier.Semantics.FreeSurfaceModeTractionRegressions.sinePhase =
          Navier.Semantics.FreeSurfaceModeTractionRegressions.cosinePhase ∧
        (Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                  Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              (-Navier.Semantics.FreeSurfaceModeTractionRegressions.cosinePhase) =
            Navier.Semantics.FreeSurfaceModeTractionRegressions.sinePhase ∧
          (Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                  Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              (-Navier.Semantics.FreeSurfaceModeTractionRegressions.sinePhase) =
            -Navier.Semantics.FreeSurfaceModeTractionRegressions.cosinePhase :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.both_phase_basis_signs

example :
    ∀ (a b : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
            (-(Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
                  Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                a) =
          a ∧
        -(Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
                  Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                ((Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
                    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                      Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                  a) =
            a ∧
          Inner.inner ℝ
              ((Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
                  Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                a)
              b =
            -Inner.inner ℝ a
                ((Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
                    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                      Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                  b) :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.quarter_turn_inverse_and_skew

example :
    (ContinuousLinearMap.adjoint :
          (Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →L[ℝ]
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) →
            Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →L[ℝ]
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
        Navier.Semantics.FreeSurfaceModeTraction.phaseTurn =
      -Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.quarter_turn_adjoint_has_negative_sign

example :
    Navier.Semantics.FreeSurfaceModeFamily.Point :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
          Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector → Navier.Semantics.FreeSurfaceModeFamily.V p k :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (a b : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) (i : Fin (2 : ℕ)),
      ((Navier.Semantics.FreeSurfaceModeFamily.strainCoordinates p k).symm :
            ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k) → Navier.Semantics.FreeSurfaceModeFamily.Data)
          ((Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity p k a b).ofLp i) =
        WithLp.toLp (2 : ENNReal)
          ![a.ofLp i • Navier.Semantics.FreeSurfacePrimitive.one, b.ofLp i • Navier.Semantics.FreeSurfacePrimitive.one] :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity_coordinates

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (a b : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          (Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity p k a b) =
        (1 / 2 : ℝ) • a :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity_normal_trace

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (a b : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          (Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity p k a b) =
        (Navier.Semantics.FreeSurfaceModeFamily.waveNumber k *
              (↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).depth)⁻¹ •
          a :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity_potential_trace

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (a b : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          (Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity p k a b) =
        (Navier.Semantics.FreeSurfaceModeTraction.phaseTurn :
            Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          ((Navier.Semantics.FreeSurfaceModeFamily.waveNumber k *
                (↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).depth)⁻¹ •
            a) :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity_longitudinal_trace

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (a b : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          (Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity p k a b) =
        b :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity_transverse_trace

example :
    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.verticalPhases

example :
    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.transversePhases

example :
    (↑Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint :
            Navier.Semantics.FreeSurfacePhysical.Parameters).depth =
        (201 / 200 : ℝ) ∧
      Navier.Semantics.FreeSurfaceModeFamily.waveNumber Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX =
          (2 : ℝ) ∧
        (Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace
                  Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                Navier.Semantics.FreeSurfaceModeFamily.V
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
                  Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              (Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity
                Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
                Navier.Semantics.FreeSurfaceModeTractionRegressions.verticalPhases
                Navier.Semantics.FreeSurfaceModeTractionRegressions.transversePhases) =
            WithLp.toLp (2 : ENNReal) ![(1 : ℝ), (-2 : ℝ)] ∧
          (Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialTrace
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                  Navier.Semantics.FreeSurfaceModeFamily.V
                      Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                      Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
                    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                (Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity
                  Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
                  Navier.Semantics.FreeSurfaceModeTractionRegressions.verticalPhases
                  Navier.Semantics.FreeSurfaceModeTractionRegressions.transversePhases) =
              WithLp.toLp (2 : ENNReal) ![(200 / 201 : ℝ), (-400 / 201 : ℝ)] ∧
            (Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace
                      Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                      Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                    Navier.Semantics.FreeSurfaceModeFamily.V
                        Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                        Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
                      Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                  (Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.verticalPhases
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.transversePhases) =
                WithLp.toLp (2 : ENNReal) ![(-400 / 201 : ℝ), (-200 / 201 : ℝ)] ∧
              (Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace
                      Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                      Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                    Navier.Semantics.FreeSurfaceModeFamily.V
                        Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                        Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
                      Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                  (Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.verticalPhases
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.transversePhases) =
                WithLp.toLp (2 : ENNReal) ![(3 : ℝ), (-5 : ℝ)] :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunit_primitive_physical_traces

example :
    have v :=
      Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity
        Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
        Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
        Navier.Semantics.FreeSurfaceModeTractionRegressions.verticalPhases
        Navier.Semantics.FreeSurfaceModeTractionRegressions.transversePhases;
    ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad
                  Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                  StrongDual ℝ
                    (Navier.Semantics.FreeSurfaceModeFamily.V
                      Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                      Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX))
              Navier.Semantics.FreeSurfaceModeTractionRegressions.cosinePhase :
            Navier.Semantics.FreeSurfaceModeFamily.V Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
              ℝ)
          v =
        (-400 / 201 : ℝ) ∧
      ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                  Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                    StrongDual ℝ
                      (Navier.Semantics.FreeSurfaceModeFamily.V
                        Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                        Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX))
                Navier.Semantics.FreeSurfaceModeTractionRegressions.sinePhase :
              Navier.Semantics.FreeSurfaceModeFamily.V Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
                ℝ)
            v =
          (-200 / 201 : ℝ) ∧
        ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad
                      Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                      Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                      StrongDual ℝ
                        (Navier.Semantics.FreeSurfaceModeFamily.V
                          Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                          Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX))
                  Navier.Semantics.FreeSurfaceModeTractionRegressions.cosinePhase :
                Navier.Semantics.FreeSurfaceModeFamily.V
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
                  ℝ)
              v =
            (200 / 201 : ℝ) ∧
          ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad
                      Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                      Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                      StrongDual ℝ
                        (Navier.Semantics.FreeSurfaceModeFamily.V
                          Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                          Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX))
                  Navier.Semantics.FreeSurfaceModeTractionRegressions.sinePhase :
                Navier.Semantics.FreeSurfaceModeFamily.V
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
                  ℝ)
              v =
            (-400 / 201 : ℝ) :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.physical_shear_and_scalar_potential_are_distinct

example :
    have v :=
      Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity
        Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
        Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
        Navier.Semantics.FreeSurfaceModeTractionRegressions.verticalPhases
        Navier.Semantics.FreeSurfaceModeTractionRegressions.transversePhases;
    (Navier.Semantics.FreeSurfaceModeTraction.tractionLoad
              Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX (WithLp.toLp (2 : ENNReal) ![(7 : ℝ), (-11 : ℝ)])
              (WithLp.toLp (2 : ENNReal) ![(13 : ℝ), (-17 : ℝ)]) (WithLp.toLp (2 : ENNReal) ![(19 : ℝ), (-23 : ℝ)]) :
            Navier.Semantics.FreeSurfaceModeFamily.V Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
              ℝ)
          v =
        (12867 / 67 : ℝ) ∧
      (Navier.Semantics.FreeSurfaceModeTraction.momentumLoad
              Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX (WithLp.toLp (2 : ENNReal) ![(7 : ℝ), (-11 : ℝ)])
              (WithLp.toLp (2 : ENNReal) ![(13 : ℝ), (-17 : ℝ)]) (WithLp.toLp (2 : ENNReal) ![(19 : ℝ), (-23 : ℝ)]) :
            Navier.Semantics.FreeSurfaceModeStateSpace.W
                Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
              ℝ)
          (Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm
            Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
            Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX v
            (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)) =
        (12867 / 67 : ℝ) :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.combined_physical_channel_work

example :
    ‖Navier.Semantics.FreeSurfaceModeTraction.tractionLoad
              Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX (WithLp.toLp (2 : ENNReal) ![(7 : ℝ), (-11 : ℝ)])
              (WithLp.toLp (2 : ENNReal) ![(13 : ℝ), (-17 : ℝ)]) (WithLp.toLp (2 : ENNReal) ![(19 : ℝ), (-23 : ℝ)])‖ ^
          (2 : ℕ) ≤
        (602 : ℝ) ∧
      ‖Navier.Semantics.FreeSurfaceModeTraction.momentumLoad
              Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX (WithLp.toLp (2 : ENNReal) ![(7 : ℝ), (-11 : ℝ)])
              (WithLp.toLp (2 : ENNReal) ![(13 : ℝ), (-17 : ℝ)]) (WithLp.toLp (2 : ENNReal) ![(19 : ℝ), (-23 : ℝ)])‖ ^
          (2 : ℕ) ≤
        (602 : ℝ) :=
  @Navier.Semantics.FreeSurfaceModeTractionRegressions.combined_physical_dual_budget

end PublicStatementGuards

section PublicAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.phaseTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.phaseTurn

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.phaseTurn_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.phaseTurn_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.phaseTurn_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.phaseTurn_norm

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.phaseTurn_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.phaseTurn_turn

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.phaseTurn_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.phaseTurn_inner

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.phaseTurn_eq_rotate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.phaseTurn_eq_rotate

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialTrace

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace_inclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace_inclusion

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialTrace_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialTrace_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.frequency_directionFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.frequency_directionFactor

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.longitudinal_phase_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.longitudinal_phase_derivative

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocity_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocity_hasDerivAt

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.primitive_longitudinal_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.primitive_longitudinal_square

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.primitive_transverse_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.primitive_transverse_square

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.normalLongitudinalDissipation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.normalLongitudinalDissipation

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.transverseDissipation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.transverseDissipation

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.normalLongitudinal_trace_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.normalLongitudinal_trace_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.transverse_trace_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.transverse_trace_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.form_dissipation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.form_dissipation

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.velocity_trace_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.velocity_trace_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.normalLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.normalLoad

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.transverseLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.transverseLoad

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.normalLoad_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.normalLoad_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.transverseLoad_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.transverseLoad_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad_physical

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.tractionLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.tractionLoad

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.tractionLoad_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.tractionLoad_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.tractionLoad_norm_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.tractionLoad_norm_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.normalLongitudinalLoad_norm_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.normalLongitudinalLoad_norm_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.normalLoad_norm_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.normalLoad_norm_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad_norm_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad_norm_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.transverseLoad_norm_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.transverseLoad_norm_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad_norm_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialLoad_norm_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.normalKineticInsert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.normalKineticInsert

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.normalLoad_kinetic_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.normalLoad_kinetic_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.momentumLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.momentumLoad

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.momentumLoad_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.momentumLoad_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.momentumLoad_norm_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.momentumLoad_norm_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.cosinePhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.cosinePhase

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.sinePhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.sinePhase

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.both_phase_basis_signs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.both_phase_basis_signs

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.quarter_turn_inverse_and_skew' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.quarter_turn_inverse_and_skew

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.quarter_turn_adjoint_has_negative_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.quarter_turn_adjoint_has_negative_sign

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity_coordinates

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity_normal_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity_normal_trace

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity_potential_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity_potential_trace

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity_longitudinal_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity_longitudinal_trace

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity_transverse_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.primitiveVelocity_transverse_trace

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.verticalPhases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.verticalPhases

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.transversePhases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.transversePhases

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunit_primitive_physical_traces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunit_primitive_physical_traces

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.physical_shear_and_scalar_potential_are_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.physical_shear_and_scalar_potential_are_distinct

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.combined_physical_channel_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.combined_physical_channel_work

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionRegressions.combined_physical_dual_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionRegressions.combined_physical_dual_budget

end PublicAxiomGuards

end
end Navier.Semantics.FreeSurfaceModeTractionRegressions
