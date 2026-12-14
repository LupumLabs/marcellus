import Max.Heat.SteadyResistanceUpdate
import Mathlib.Tactic.FieldSimp

/-!
# Steady heat under a one-face conductance increase

The original unit face response determines a common denominator for all
conductance increases on the same face. Its existence uses the finite circuit
solve, so floating components can retain their potential gauges.
-/

namespace Max.SteadyConductanceProbe

open Max.CurrentCertificate (Circuit)
open Max.SteadyResistanceUpdate (Edit UnitFaceResponse resistance unitFaceResponse_exists
  withResistance)

set_option autoImplicit false

variable {cells electrodes faces : Nat} (c : Circuit cells electrodes faces)

/-- Increase the conductance of one ordered face, preserving the topology and every drive. -/
def increaseConductance (e : Fin faces) (t : Rat) (ht : 0 ≤ t) : Circuit cells electrodes faces :=
  { c with
    conductance := fun f => c.conductance f + if f = e then t else 0
    conductance_pos := fun f =>
      add_pos_of_pos_of_nonneg (c.conductance_pos f) (by split <;> simp only [ht, le_refl]) }

/-- Ohmic heat on a replay face is its conductance times its squared total voltage drop. -/
theorem faceHeat_eq_conductance_mul_drop_sq (p : Fin cells → Rat) (e : Fin faces) :
    c.faceHeat (c.replay p) e = c.conductance e * (c.gradient p e + c.offset e) ^ 2 := by
  rw [Circuit.faceHeat, Circuit.replay]
  apply (div_eq_iff (ne_of_gt (c.conductance_pos e))).mpr
  ring

/-- Replace one face conductance by a positive value, retaining the ordered circuit and drive. -/
def conductanceEdit (e : Fin faces) (replacement : Rat) (positive : 0 < replacement) : Edit c where
  face := e
  delta := replacement⁻¹ - resistance c e
  positive := by
    rw [add_sub_cancel]
    exact inv_pos.mpr positive

private theorem resistanceEdit_circuit (e : Fin faces) (t : Rat) (ht : 0 ≤ t) :
    (conductanceEdit c e (c.conductance e + t)
      (add_pos_of_pos_of_nonneg (c.conductance_pos e) ht)).circuit =
        increaseConductance c e t ht := by
  let edit := conductanceEdit c e (c.conductance e + t)
    (add_pos_of_pos_of_nonneg (c.conductance_pos e) ht)
  have hConductance : (fun f => (edit.newResistance f)⁻¹) =
      fun f => c.conductance f + (if f = e then t else 0) := by
    funext f
    by_cases hf : f = e
    · subst f
      simp [edit, Edit.newResistance, conductanceEdit]
    · simp [edit, Edit.newResistance, conductanceEdit, resistance, hf]
  change edit.circuit = _
  unfold Edit.circuit withResistance increaseConductance
  congr 1

/-- The old unit response determines both the resistance update and the voltage drop. -/
theorem conductanceEdit_drop {e : Fin faces} {gNew : Rat} (positive : 0 < gNew)
    {u : Fin faces → Rat} (response : UnitFaceResponse c e u)
    {p0 : Fin cells → Rat} (steady : c.Steady p0)
    {p1 : Fin cells → Rat} (editedSteady : (conductanceEdit c e gNew positive).circuit.Steady p1) :
    let edited := (conductanceEdit c e gNew positive).circuit
    let rho := (c.conductance e - u e) / c.conductance e ^ 2
    0 < 1 + (gNew - c.conductance e) * rho ∧
    (1 + (gNew - c.conductance e) * rho) * (edited.gradient p1 e + edited.offset e) =
      c.gradient p0 e + c.offset e := by
  let edit := conductanceEdit c e gNew positive
  let g := c.conductance e
  let rho := (g - u e) / g ^ 2
  have hg : 0 < g := c.conductance_pos e
  have margin := edit.margin_pos response
  have physicalMargin : g * (1 + (gNew - g) * rho) = gNew * edit.margin u := by
    change g * (1 + (gNew - g) * ((g - u e) / g ^ 2)) =
      gNew * (1 + (gNew⁻¹ - g⁻¹) * u e)
    field_simp [hg.ne', positive.ne']
    ring
  have marginPositive : 0 < 1 + (gNew - g) * rho := by
    apply pos_of_mul_pos_left _ hg.le
    rw [mul_comm (1 + (gNew - g) * rho) g, physicalMargin]
    exact mul_pos positive margin
  have replacement : edit.circuit.conductance e = gNew := by
    simp [edit, Edit.circuit, withResistance, Edit.newResistance, conductanceEdit]
  have current := edit.steady_face_current response steady editedSteady
  change edit.circuit.replay p1 e = c.replay p0 e / edit.margin u at current
  rw [Circuit.replay, Circuit.replay, replacement] at current
  have relation := (eq_div_iff margin.ne').mp current
  refine ⟨marginPositive, ?_⟩
  apply mul_left_cancel₀ hg.ne'
  calc
    g * ((1 + (gNew - g) * rho) * (edit.circuit.gradient p1 e + edit.circuit.offset e)) =
        gNew * (edit.circuit.gradient p1 e + edit.circuit.offset e) * edit.margin u := by
      rw [← mul_assoc, physicalMargin]
      ring
    _ = _ := relation

/-- All increases use the compliance from the submitted response witness. -/
theorem zeroPort_steadyHeat_increaseConductance_of_response {e : Fin faces} {u : Fin faces → Rat}
    (hResponse : UnitFaceResponse c e u) {p0 : Fin cells → Rat}
    (h0 : c.Steady p0) (hPorts : ∀ v, c.portInflow v = 0) :
    let rho := (c.conductance e - u e) / c.conductance e ^ 2
    0 ≤ rho ∧ c.conductance e * rho ≤ 1 ∧ ∀ (t : Rat) (ht : 0 ≤ t),
      (increaseConductance c e t ht).IsSteadyHeat
        (c.heat (c.replay p0) + t * (c.gradient p0 e + c.offset e) ^ 2 / (1 + t * rho)) := by
  let g := c.conductance e
  let rho := (g - u e) / g ^ 2
  have hg : 0 < g := c.conductance_pos e
  have hRho : 0 ≤ rho := div_nonneg (sub_nonneg.mpr hResponse.le_conductance) (sq_nonneg _)
  have hScaled : g * rho ≤ 1 := by
    have scalar : g * rho = (g - u e) / g := by
      dsimp [rho]
      field_simp [hg.ne']
    rw [scalar]
    exact (div_le_iff₀ hg).mpr (by linarith only [hResponse.nonneg])
  refine ⟨hRho, hScaled, fun t ht => ?_⟩
  have hNew : 0 < g + t := add_pos_of_pos_of_nonneg hg ht
  let edit := conductanceEdit c e (g + t) hNew
  have hResp : UnitFaceResponse c edit.face u := hResponse
  rw [← resistanceEdit_circuit]
  obtain ⟨p1, h1⟩ := edit.steady_exists h0
  refine ⟨p1, h1, ?_⟩
  have hDen : 0 < 1 + t * rho := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht hRho)
  have hScalar : -(edit.delta * (c.replay p0 e) ^ 2 / edit.margin u) =
      t * (c.gradient p0 e + c.offset e) ^ 2 / (1 + t * rho) := by
    rw [← neg_div]
    apply (div_eq_div_iff (edit.margin_pos hResp).ne' hDen.ne').mpr
    let d := c.gradient p0 e + c.offset e
    change -(((g + t)⁻¹ - g⁻¹) * (g * d) ^ 2) * (1 + t * ((g - u e) / g ^ 2)) =
      t * d ^ 2 * (1 + ((g + t)⁻¹ - g⁻¹) * u e)
    field_simp [hg.ne', hNew.ne']
    ring
  have hChange := edit.zeroPort_heat_change hResp h0 h1 hPorts
  rw [show edit.face = e from rfl, hScalar] at hChange
  exact (sub_eq_iff_eq_add.mp hChange).trans (add_comm _ _)

/-- The common response coefficient times the original conductance lies in `[0, 1]`. -/
theorem zeroPort_steadyHeat_increaseConductance_bounded (e : Fin faces) {p0 : Fin cells → Rat}
    (h0 : c.Steady p0) (hPorts : ∀ v, c.portInflow v = 0) :
    ∃ rho : Rat, 0 ≤ rho ∧ c.conductance e * rho ≤ 1 ∧ ∀ (t : Rat) (ht : 0 ≤ t),
      (increaseConductance c e t ht).IsSteadyHeat
        (c.heat (c.replay p0) + t * (c.gradient p0 e + c.offset e) ^ 2 / (1 + t * rho)) := by
  obtain ⟨u, response⟩ := unitFaceResponse_exists c e
  exact ⟨_, zeroPort_steadyHeat_increaseConductance_of_response c response h0 hPorts⟩

/-- At fixed drive with zero ideal ports, all increases on the marked face share one
nonnegative response coefficient and the same baseline squared voltage drop. -/
theorem zeroPort_steadyHeat_increaseConductance (e : Fin faces) {p0 : Fin cells → Rat}
    (h0 : c.Steady p0) (hPorts : ∀ v, c.portInflow v = 0) :
    ∃ rho : Rat, 0 ≤ rho ∧ ∀ (t : Rat) (ht : 0 ≤ t),
      (increaseConductance c e t ht).IsSteadyHeat
        (c.heat (c.replay p0) + t * (c.gradient p0 e + c.offset e) ^ 2 / (1 + t * rho)) := by
  obtain ⟨rho, nonneg, _, increase⟩ := zeroPort_steadyHeat_increaseConductance_bounded c e h0 hPorts
  exact ⟨rho, nonneg, increase⟩

end Max.SteadyConductanceProbe

/--
info: 'Max.SteadyConductanceProbe.faceHeat_eq_conductance_mul_drop_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyConductanceProbe.faceHeat_eq_conductance_mul_drop_sq

/--
info: 'Max.SteadyConductanceProbe.zeroPort_steadyHeat_increaseConductance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyConductanceProbe.zeroPort_steadyHeat_increaseConductance
