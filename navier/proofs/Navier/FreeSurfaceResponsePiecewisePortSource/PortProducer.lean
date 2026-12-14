import Navier.FreeSurfaceResponsePiecewisePortSource.PortMeaning
import Navier.FreeSurfaceResponsePiecewiseChargeSource.Producer
import Navier.FreeSurface.PiecewiseCharge.WindEnvelope

/-! End-to-end port step. The base lane's successful cell call fixes the cell
data and its charges; the port lane's successful radius call supplies every
inequality of `WindEnvelope.wind_outward_cell_bound`. The response corners,
the solution and the normal defect are premises about the actual flow. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewisePortSource

namespace Navier.FreeSurfaceResponsePiecewisePortSource.PortProducer

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeTraction
open Navier.Semantics.FreeSurfaceModeKineticTrace
open Navier.Semantics.FreeSurfaceModePortStability
open Navier.Semantics.FreeSurfaceModalPortStability
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.FreeSurface.PiecewiseCharge
open TensorCell PhysicalModeAdapter ModalCandidate ModalBounds ModalMoments EnergyHistory
open Navier.FreeSurfaceResponsePiecewiseChargeSource
open Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusMeaning (radiusReal radius_real_nonnegative)
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- Kernel trace constant of mode `m`: the checked wave-number word over rho. -/
def portTrace (c : CellData) (corners : Array PortCalls.Corner 3#usize) (m : Fin 3) : ℝ :=
  radiusReal (PortCalls.corner corners m).wave_number/(c.parameters 1 : ℝ)

theorem entry_word {n : Usize} (v : Array U64 n) (i : Fin n.val) :
    Navier.FreeSurfaceResponseDetailSource.ArrayFacts.entry v i=v.val[i.val]! := by
  unfold Navier.FreeSurfaceResponseDetailSource.ArrayFacts.entry
  exact (getElem!_pos v.val i.val _).symm

theorem cell_parameter (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords) (i : ℕ) (inside : i<6) :
    (OriginalWords.cellData packet dual).parameters ⟨i,inside⟩=PortCalls.parameterValue packet.«parameters» i :=
  congrArg OriginalWords.wordRational (entry_word packet.«parameters» ⟨i,inside⟩)

theorem waveSquare_frequency (m : Fin 3) : waveSquare (frequency m)=(PortCalls.waveCount m : ℝ) := by
  fin_cases m <;> norm_num [waveSquare,frequency,waveX,waveY,PortCalls.waveCount]

theorem restoring_count (c : CellData) (hc : c.Valid) (m : Fin 3) :
    restoringWeight (point c hc) (frequency m)=(c.parameters 1 : ℝ)*(c.parameters 3 : ℝ)+
      (c.parameters 4 : ℝ)*((c.parameters 5 : ℝ)^2*(PortCalls.waveCount m : ℝ)) := by
  have count : ((waveX m : ℚ)^2+(waveY m : ℚ)^2)=PortCalls.waveCount m := by
    fin_cases m <;> norm_num [waveX,waveY,PortCalls.waveCount]
  rw [restoring_parameter]
  simp only [parameterScales,count]
  push_cast
  ring

/-- The scaled point's trace constant `k0 * waveNumber / rho` is below the
kernel's `q / rho` once `k0^2 * waveCount <= q^2`. -/
theorem port_trace (c : CellData) (hc : c.Valid) (m : Fin 3) {q : ℝ} (nonnegative : 0≤q)
    (wave : (c.parameters 5 : ℝ)^2*(PortCalls.waveCount m : ℝ)≤q^2)
    (v : H (point c hc) (frequency m)) :
    ‖normalTrace (point c hc) (frequency m) v‖^2≤q/(c.parameters 1 : ℝ)*‖v‖^2 := by
  have rho : (0 : ℝ)<c.parameters 1 := by exact_mod_cast hc.1 1
  have k0 : (0 : ℝ)<c.parameters 5 := by exact_mod_cast hc.1 5
  have base := normalTrace_norm_sq_le (point c hc) (frequency m) v
  have density : (point c hc).1.density=(c.parameters 1 : ℝ)/(c.parameters 5 : ℝ) := rfl
  have number := waveNumber_pos (frequency m)
  have square : (c.parameters 5 : ℝ)^2*(PortCalls.waveCount m : ℝ)=
      ((c.parameters 5 : ℝ)*waveNumber (frequency m))^2 := by
    rw [mul_pow,waveNumber_sq,waveSquare_frequency]
  rw [square] at wave
  have scaled : (c.parameters 5 : ℝ)*waveNumber (frequency m)≤q :=
    (pow_le_pow_iff_left₀ (mul_pos k0 number).le nonnegative (by norm_num)).mp wave
  have constant : waveNumber (frequency m)/(point c hc).1.density≤q/(c.parameters 1 : ℝ) := by
    rw [density,div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ rho.le
    linarith
  exact base.trans (mul_le_mul_of_nonneg_right constant (sq_nonneg _))

/-- The kernel's rate inequality, divided by rho and with the velocity corner
below `β`, is the check of `windRate_le_of_check` at `C = q / rho`. -/
theorem port_rate (c : CellData) (hc : c.Valid) (m : Fin 3) {Hc G β Z q κ lower : ℝ}
    (response : Hc^2+G^2≤Z^2) (rate : 0≤κ) (lowerNonnegative : 0≤lower) (velocity : lower≤β)
    (positive : 0<q)
    (check : Z^2*q≤4*κ*(κ*(c.parameters 1 : ℝ)+lower*q)*
      ((c.parameters 1 : ℝ)*(c.parameters 3 : ℝ)+(c.parameters 4 : ℝ)*((c.parameters 5 : ℝ)^2*(PortCalls.waveCount m : ℝ)))) :
    windRate (point c hc) (frequency m) (q/(c.parameters 1 : ℝ)) Hc G β≤κ := by
  have rho : (0 : ℝ)<c.parameters 1 := by exact_mod_cast hc.1 1
  have constant : 0<q/(c.parameters 1 : ℝ) := div_pos positive rho
  apply windRate_le_of_check (point c hc) (frequency m) constant response rate (lowerNonnegative.trans velocity)
  have weight := (restoringWeight_pos (point c hc) (frequency m)).le
  rw [restoring_count] at weight ⊢
  set R := (c.parameters 1 : ℝ)*(c.parameters 3 : ℝ)+
    (c.parameters 4 : ℝ)*((c.parameters 5 : ℝ)^2*(PortCalls.waveCount m : ℝ))
  have scaled : Z^2*(q/(c.parameters 1 : ℝ))≤4*κ*(κ+lower*(q/(c.parameters 1 : ℝ)))*R := by
    have left : Z^2*(q/(c.parameters 1 : ℝ))=Z^2*q/(c.parameters 1 : ℝ) := by ring
    have right : 4*κ*(κ+lower*(q/(c.parameters 1 : ℝ)))*R=
        4*κ*(κ*(c.parameters 1 : ℝ)+lower*q)*R/(c.parameters 1 : ℝ) := by
      field_simp
    rw [left,right]
    exact div_le_div_of_nonneg_right check rho.le
  have damping : lower*(q/(c.parameters 1 : ℝ))≤β*(q/(c.parameters 1 : ℝ)) :=
    mul_le_mul_of_nonneg_right velocity constant.le
  have monotone : 4*κ*(κ+lower*(q/(c.parameters 1 : ℝ)))*R≤4*κ*(κ+β*(q/(c.parameters 1 : ℝ)))*R :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) weight
  exact scaled.trans monotone

/-- One accepted cell: the base cell call and the port radius call bound the
joint reference error of the actual wind-coupled solution on the whole cell.
`c` is the cell data of the original words; `hc` is supplied by
`Producer.original_cell_valid`. -/
theorem port_cell_successful (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (cell : ExactCellCharge)
    (cellCall : NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.evaluate_cell
      packet dual=ok (.Ok cell))
    (c : CellData) (cellData : c=OriginalWords.cellData packet dual) (hc : c.Valid)
    (prior : radius.DimensionalRadius) (corners : Array PortCalls.Corner 3#usize)
    (allowance : radius.DimensionalRadius) (candidates : PortCalls.Candidates) (output : PortCalls.Assessment)
    (portCall : radius.kernel.port.evaluate_port_radius prior packet.«parameters» packet.duration cell corners
      allowance candidates=ok (.Ok output))
    (Hc G β : Fin 3 → ℝ)
    (response : ∀ m,Hc m^2+G m^2≤radiusReal (PortCalls.corner corners m).height_response^2)
    (velocity : ∀ m,radiusReal (PortCalls.corner corners m).velocity_response≤β m)
    (start : ℝ)
    (L : (m : Fin 3) → ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (n : Fin 3 → ℝ → PhaseVector) (continuousN : ∀ m,Continuous (n m))
    (defect : ∀ m t,L m t+
        windLoad (point c hc) (frequency m) (Hc m) (G m) (β m) (form c hc m start t)=
      load c hc m start t+normalLoad (point c hc) (frequency m) (n m t))
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m,MemLp (u m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m,HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u m)
      (evolutionRhs _ _
        (fun t => L m t+windLoad (point c hc) (frequency m) (Hc m) (G m) (β m) (u m t)) (u m)))
    (hU : ∀ m,ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m,U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (allowanceOf : Fin 3 → ℝ)
    (allowed : ∀ m,Real.sqrt (portTrace c corners m)*∫ x in start..start+(c.duration : ℝ),‖n m x‖≤
      allowanceOf m)
    (allowanceBound : Real.sqrt (∑ m,allowanceOf m^2)/Real.sqrt 2≤radiusReal allowance.words)
    (initial : jointErrorRoot c hc start U start≤radiusReal prior.words) :
    ∀ t ∈ Icc start (start+(c.duration : ℝ)),jointErrorRoot c hc start U t≤radiusReal output.radius.words := by
  intro t ht
  subst cellData
  have charges := Producer.original_words_successful packet dual cell cellCall
  have real := PortMeaning.evaluate_port_radius_real prior packet.«parameters» packet.duration cell corners
    allowance candidates output portCall
  have p1 : (OriginalWords.cellData packet dual).parameters 1=PortCalls.parameterValue packet.«parameters» 1 :=
    cell_parameter packet dual 1 (by norm_num)
  have p3 : (OriginalWords.cellData packet dual).parameters 3=PortCalls.parameterValue packet.«parameters» 3 :=
    cell_parameter packet dual 3 (by norm_num)
  have p4 : (OriginalWords.cellData packet dual).parameters 4=PortCalls.parameterValue packet.«parameters» 4 :=
    cell_parameter packet dual 4 (by norm_num)
  have p5 : (OriginalWords.cellData packet dual).parameters 5=PortCalls.parameterValue packet.«parameters» 5 :=
    cell_parameter packet dual 5 (by norm_num)
  have momentum : OriginalWords.quotient cell.momentum=(OriginalWords.cellData packet dual).I := charges.2.2.2.1
  have kinematic : OriginalWords.quotient cell.kinematic=(OriginalWords.cellData packet dual).K := charges.2.2.2.2.1
  have rho : (0 : ℝ)<(OriginalWords.cellData packet dual).parameters 1 := by exact_mod_cast hc.1 1
  have positive (m : Fin 3) : 0<portTrace (OriginalWords.cellData packet dual) corners m :=
    div_pos (real.wave_positive m) rho
  have trace (m : Fin 3) (v : H (point (OriginalWords.cellData packet dual) hc) (frequency m)) :
      ‖normalTrace (point (OriginalWords.cellData packet dual) hc) (frequency m) v‖^2≤
        portTrace (OriginalWords.cellData packet dual) corners m*‖v‖^2 := by
    have wave := real.wave_real m
    rw [←p5] at wave
    exact port_trace _ hc m (radius_real_nonnegative _) wave v
  have rate (m : Fin 3) : windRate (point (OriginalWords.cellData packet dual) hc) (frequency m)
      (portTrace (OriginalWords.cellData packet dual) corners m) (Hc m) (G m) (β m)≤
        radiusReal candidates.rate := by
    have check := real.rate_real m
    rw [←p1,←p3,←p4,←p5] at check
    exact port_rate _ hc m (response m) real.rate_nonnegative (real.velocity_nonnegative m) (velocity m)
      (real.wave_positive m) check
  have combined : Real.sqrt (radiusReal prior.words^2+((OriginalWords.cellData packet dual).I : ℝ)/4)≤
      radiusReal candidates.combined_root := by
    rw [←momentum]
    exact real.combined_root
  have kinematicRoot : Real.sqrt (((OriginalWords.cellData packet dual).duration : ℝ)*
      ((OriginalWords.cellData packet dual).K : ℝ)/2)≤radiusReal candidates.kinematic_root := by
    rw [←kinematic]
    exact real.kinematic_root
  exact WindEnvelope.wind_outward_cell_bound (OriginalWords.cellData packet dual) hc start
    (portTrace (OriginalWords.cellData packet dual) corners) Hc G β positive trace L n continuousN defect
    u U hu weak hU aeU (radiusReal candidates.rate) real.rate_nonnegative rate allowanceOf allowed
    (radiusReal prior.words) (radiusReal candidates.combined_root) (radiusReal candidates.kinematic_root)
    (radiusReal allowance.words) (radiusReal candidates.growth) (radiusReal output.radius.words)
    initial combined kinematicRoot allowanceBound real.range_real real.growth_real real.step_real t ht

end
end Navier.FreeSurfaceResponsePiecewisePortSource.PortProducer

/-- info: 'Navier.FreeSurfaceResponsePiecewisePortSource.PortProducer.port_cell_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewisePortSource.PortProducer.port_cell_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewisePortSource.PortMeaning.evaluate_port_radius_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewisePortSource.PortMeaning.evaluate_port_radius_real
