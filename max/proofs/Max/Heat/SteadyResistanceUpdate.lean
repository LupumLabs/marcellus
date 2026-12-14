import Max.Heat.SteadyDriveResponse
import Mathlib.Tactic.LinearCombination

/-!
# Steady response to a change of face resistance

The circuit keeps its ordered faces, prescribed electrode and motional voltages,
and ideal-port inflows. A unit face voltage on the old circuit gives the
resistance-weighted representer of that face current on balanced directions.
A positive replacement resistance permits an exact replay and heat update.
-/

namespace Max.SteadyResistanceUpdate

open Max.CurrentCertificate (Circuit finiteSum)
open Max.SteadyDriveResponse (Balanced currentChange currentChange_balanced
  currentChange_work_of_balanced driveChange driveWork withDrive)
open scoped BigOperators

set_option autoImplicit false

variable {cells electrodes faces : Nat} {c : Circuit cells electrodes faces}

private theorem finiteSum_eq_sum {n : Nat} (f : Fin n → Rat) :
    finiteSum f = ∑ i, f i := List.sum_ofFn

/-- The reciprocal of the conductance on an original face. -/
def resistance (c : Circuit cells electrodes faces) (f : Fin faces) : Rat :=
  (c.conductance f)⁻¹

theorem resistance_pos (c : Circuit cells electrodes faces) (f : Fin faces) :
    0 < resistance c f := inv_pos.mpr (c.conductance_pos f)

/-- Replace the positive face resistances, keeping the full ordered circuit and its loads. -/
def withResistance (c : Circuit cells electrodes faces) (r : Fin faces → Rat)
    (h : ∀ f, 0 < r f) : Circuit cells electrodes faces :=
  { c with conductance := fun f => (r f)⁻¹, conductance_pos := fun f => inv_pos.mpr (h f) }

theorem resistance_withResistance (c : Circuit cells electrodes faces) (r : Fin faces → Rat)
    (h : ∀ f, 0 < r f) (f : Fin faces) : resistance (withResistance c r h) f = r f :=
  inv_inv (r f)

/-- The metric change is the sum of the resistance increments against the face products. -/
theorem weightedInner_withResistance (c : Circuit cells electrodes faces) (r : Fin faces → Rat)
    (h : ∀ f, 0 < r f) (i j : Fin faces → Rat) :
    (withResistance c r h).weightedInner i j =
      c.weightedInner i j + finiteSum (fun f => (r f - resistance c f) * i f * j f) := by
  simp only [Circuit.weightedInner, finiteSum_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  simp only [div_eq_mul_inv]
  change i f * j f * resistance (withResistance c r h) f =
    i f * j f * resistance c f + (r f - resistance c f) * i f * j f
  rw [resistance_withResistance]
  ring

/-- Constitutive voltage drop in terms of the exact face resistance. -/
theorem resistance_mul_replay (c : Circuit cells electrodes faces) (p : Fin cells → Rat)
    (f : Fin faces) : resistance c f * c.replay p f = c.gradient p f + c.offset f := by
  rw [resistance, Circuit.replay, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (c.conductance_pos f)),
    one_mul]

theorem gradient_sub_smul (c : Circuit cells electrodes faces) (p q : Fin cells → Rat)
    (a : Rat) : c.gradient (p - a • q) = c.gradient p - a • c.gradient q := by
  funext f
  simp only [c.gradient_eq_incidence_sum, finiteSum_eq_sum, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

theorem outflow_smul (c : Circuit cells electrodes faces) (a : Rat) (i : Fin faces → Rat) :
    c.outflow (a • i) = a • c.outflow i := by
  funext v
  simp only [Circuit.outflow, finiteSum_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun f _ => mul_left_comm _ _ _)

theorem weightedInner_self_eq_heat (c : Circuit cells electrodes faces) (i : Fin faces → Rat) :
    c.weightedInner i i = c.heat i := by
  apply congrArg finiteSum
  funext f
  change i f * i f / c.conductance f = i f ^ 2 / c.conductance f
  rw [pow_two]

theorem weightedInner_sub_left (c : Circuit cells electrodes faces) (i j k : Fin faces → Rat) :
    c.weightedInner (i - j) k = c.weightedInner i k - c.weightedInner j k := by
  simp only [Circuit.weightedInner, finiteSum_eq_sum, Pi.sub_apply, sub_mul, sub_div,
    Finset.sum_sub_distrib]

theorem weightedInner_smul_left (c : Circuit cells electrodes faces) (a : Rat)
    (i j : Fin faces → Rat) :
    c.weightedInner (a • i) j = a * c.weightedInner i j := by
  simp only [Circuit.weightedInner, finiteSum_eq_sum, Pi.smul_apply, smul_eq_mul, mul_assoc,
    mul_div_assoc, Finset.mul_sum]

/-- The strict positivity of the face resistances makes zero heat detect the zero current. -/
theorem heat_eq_zero_iff (c : Circuit cells electrodes faces) (i : Fin faces → Rat) :
    c.heat i = 0 ↔ i = 0 := by
  constructor
  · intro h
    have hSum : ∑ f, c.faceHeat i f = 0 := by simpa only [Circuit.heat, finiteSum_eq_sum] using h
    have hTerms := (Finset.sum_eq_zero_iff_of_nonneg (fun f _ => c.faceHeat_nonneg i f)).mp hSum
    funext f
    have hFace : i f ^ 2 / c.conductance f = 0 := hTerms f (Finset.mem_univ f)
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hFace).resolve_right
      (ne_of_gt (c.conductance_pos f)))
  · rintro rfl
    simp [Circuit.heat, Circuit.faceHeat, finiteSum_eq_sum]

/-- On every balanced test current, constitutive replay pairs with the prescribed voltage offset. -/
theorem weightedInner_replay_of_balanced (c : Circuit cells electrodes faces) (p : Fin cells → Rat)
    {i : Fin faces → Rat} (h : Balanced c i) :
    c.weightedInner (c.replay p) i = driveWork c.offset i := by
  have hGreen : finiteSum (fun f => c.gradient p f * i f) = 0 := by
    rw [c.green p i]
    have hRow (v : Fin cells) : c.outflow i v = 0 := h v
    simp only [hRow, mul_zero, finiteSum_eq_sum, Finset.sum_const_zero]
  calc
    c.weightedInner (c.replay p) i =
        finiteSum (fun f => c.gradient p f * i f) + driveWork c.offset i := by
      simp only [Circuit.weightedInner, driveWork, finiteSum_eq_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro f _
      rw [div_eq_mul_inv, ← resistance, mul_comm (c.replay p f * i f), ← mul_assoc,
        resistance_mul_replay, add_mul]
    _ = driveWork c.offset i := by rw [hGreen, zero_add]

/-- The balanced tests and all original outflow rows determine the steady current. -/
theorem steadyReplay_eq_of_feasible_pair (c : Circuit cells electrodes faces)
    {p : Fin cells → Rat} {i : Fin faces → Rat} (hp : c.Steady p) (hi : c.Feasible i)
    (hPair : ∀ j, Balanced c j → c.weightedInner i j = driveWork c.offset j) :
    c.replay p = i := by
  let d := c.replay p - i
  have hBalanced : Balanced c d := by
    intro v
    change c.outflow (c.replay p - i) v = 0
    rw [c.outflow_sub_current, Pi.sub_apply, hp v, hi v, sub_self]
  have hZero : c.heat d = 0 := by
    rw [← weightedInner_self_eq_heat]
    change c.weightedInner (c.replay p - i) d = 0
    rw [weightedInner_sub_left, weightedInner_replay_of_balanced c p hBalanced, hPair d hBalanced,
      sub_self]
  exact sub_eq_zero.mp ((heat_eq_zero_iff c d).mp hZero)

/-- Unit oriented voltage on one face, with zero voltage on the other faces. -/
def unitVoltage (e : Fin faces) (f : Fin faces) : Rat := if f = e then 1 else 0

/-- Add the unit face voltage to the original circuit without changing the ports. -/
def unitDrive (c : Circuit cells electrodes faces) (e : Fin faces) :
    Circuit cells electrodes faces := withDrive c (c.motionalVoltage + unitVoltage e)

/-- Difference between the unit-drive replay and the original replay on the old metric. -/
def unitResponse (c : Circuit cells electrodes faces) (e : Fin faces)
    (p0 pUnit : Fin cells → Rat) : Fin faces → Rat :=
  currentChange c p0 (c.motionalVoltage + unitVoltage e) pUnit

/-- The unit-drive replay difference obeys the old constitutive law with the unit face voltage. -/
theorem resistance_mul_unitResponse (c : Circuit cells electrodes faces) (e : Fin faces)
    (p0 pUnit : Fin cells → Rat) (f : Fin faces) :
    resistance c f * unitResponse c e p0 pUnit f =
      c.gradient (pUnit - p0) f + unitVoltage e f := by
  have hUnit : resistance c f * (unitDrive c e).replay pUnit f =
      c.gradient pUnit f + (c.offset f + unitVoltage e f) := by
    have hOffset : (unitDrive c e).offset f = c.offset f + unitVoltage e f := by
      simp only [unitDrive, withDrive, Circuit.offset, Pi.add_apply]
      ring
    have hLaw := resistance_mul_replay (unitDrive c e) pUnit f
    rw [hOffset] at hLaw
    exact hLaw
  have hGrad : c.gradient (pUnit - p0) f = c.gradient pUnit f - c.gradient p0 f := by
    have h := congrFun (gradient_sub_smul c pUnit p0 1) f
    simpa only [one_smul, Pi.sub_apply] using h
  change resistance c f * ((unitDrive c e).replay pUnit f - c.replay p0 f) = _
  rw [mul_sub, hUnit, resistance_mul_replay, hGrad]
  ring

/-- A current representing evaluation at the given face on all balanced directions. -/
structure UnitFaceResponse (c : Circuit cells electrodes faces) (e : Fin faces)
    (u : Fin faces → Rat) : Prop where
  balanced : Balanced c u
  pair : ∀ j, Balanced c j → c.weightedInner u j = j e

/-- Two exact steady replays at the same ideal-port load give a verified face response. -/
theorem unitFaceResponse_of_steady (c : Circuit cells electrodes faces) (e : Fin faces)
    {p0 pUnit : Fin cells → Rat} (h0 : c.Steady p0) (hUnit : (unitDrive c e).Steady pUnit) :
    UnitFaceResponse c e (unitResponse c e p0 pUnit) := by
  refine ⟨currentChange_balanced c h0 hUnit, ?_⟩
  intro j h
  have hDrive : driveChange c (c.motionalVoltage + unitVoltage e) = unitVoltage e :=
    add_sub_cancel_left _ _
  rw [unitResponse, currentChange_work_of_balanced c p0 _ pUnit h, hDrive]
  simp only [driveWork, unitVoltage, finiteSum_eq_sum, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Finite exact checks on the two potential replays verify the response on all balanced currents. -/
theorem unitFaceResponse_of_check (c : Circuit cells electrodes faces) (e : Fin faces)
    {p0 pUnit : Fin cells → Rat} (h0 : c.checkFeasible (c.replay p0) = true)
    (hUnit : (unitDrive c e).checkFeasible ((unitDrive c e).replay pUnit) = true) :
    UnitFaceResponse c e (unitResponse c e p0 pUnit) :=
  unitFaceResponse_of_steady c e ((c.checkFeasible_iff _).mp h0)
    (((unitDrive c e).checkFeasible_iff _).mp hUnit)

/-- The unit-drive solve has the same full set of feasible flows as the original solve. -/
theorem unitDrive_steady_exists (c : Circuit cells electrodes faces) (e : Fin faces)
    {i : Fin faces → Rat} (hi : c.Feasible i) : ∃ p, (unitDrive c e).Steady p :=
  (unitDrive c e).steady_exists_of_feasible hi

/-- The unit response also exists independently of any load on the original circuit. -/
theorem unitFaceResponse_exists (c : Circuit cells electrodes faces) (e : Fin faces) :
    ∃ u, UnitFaceResponse c e u := by
  let base := c.responseOperator
  obtain ⟨p0, h0⟩ := base.zeroPort_steady_exists (fun _ => rfl)
  obtain ⟨pUnit, hUnit⟩ := unitDrive_steady_exists base e h0
  have h := unitFaceResponse_of_steady base e h0 hUnit
  exact ⟨_, h.balanced, h.pair⟩

namespace UnitFaceResponse

variable {e : Fin faces} {u : Fin faces → Rat} (response : UnitFaceResponse c e u)

include response

/-- The response's own face current equals its squared resistance norm. -/
theorem heat : c.heat u = u e :=
  (weightedInner_self_eq_heat c u).symm.trans (response.pair u response.balanced)

theorem nonneg : 0 ≤ u e := response.heat ▸ c.heat_nonneg u

/-- Bounding the response energy below by its one face term bounds its leverage. -/
theorem le_conductance : u e ≤ c.conductance e := by
  have hFace : c.faceHeat u e ≤ c.heat u := by
    simpa only [Circuit.heat, finiteSum_eq_sum] using
      (Finset.single_le_sum (fun f _ => c.faceHeat_nonneg u f) (Finset.mem_univ e))
  rw [response.heat, Circuit.faceHeat] at hFace
  rcases response.nonneg.eq_or_lt with hZero | hPos
  · rw [← hZero]
    exact (c.conductance_pos e).le
  · have h := (div_le_iff₀ (c.conductance_pos e)).mp hFace
    rw [pow_two] at h
    exact (mul_le_mul_iff_right₀ hPos).mp h

end UnitFaceResponse

/-- A signed change to one face resistance with a strictly positive replacement value. -/
structure Edit (c : Circuit cells electrodes faces) where
  face : Fin faces
  delta : Rat
  positive : 0 < resistance c face + delta

namespace Edit

variable (edit : Edit c)

/-- The new resistance on every original face. -/
def newResistance (f : Fin faces) : Rat :=
  resistance c f + if f = edit.face then edit.delta else 0

theorem newResistance_pos (f : Fin faces) : 0 < edit.newResistance f := by
  by_cases h : f = edit.face
  · subst f
    simpa only [newResistance, if_true] using edit.positive
  · simpa only [newResistance, h, if_false, add_zero] using resistance_pos c f

/-- The edited circuit preserves every original affine datum and free incidence row. -/
def circuit : Circuit cells electrodes faces :=
  withResistance c edit.newResistance edit.newResistance_pos

theorem resistance_circuit (f : Fin faces) : resistance edit.circuit f = edit.newResistance f :=
  resistance_withResistance c edit.newResistance edit.newResistance_pos f

theorem weightedInner_metric_change (i j : Fin faces → Rat) :
    edit.circuit.weightedInner i j =
      c.weightedInner i j + edit.delta * i edit.face * j edit.face := by
  rw [circuit, weightedInner_withResistance]
  simp only [newResistance, add_sub_cancel_left, finiteSum_eq_sum, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem heat_metric_change (i : Fin faces → Rat) :
    edit.circuit.heat i = c.heat i + edit.delta * i edit.face ^ 2 := by
  simpa only [weightedInner_self_eq_heat, pow_two, mul_assoc] using edit.weightedInner_metric_change i i

/-- Denominator of the response, equal to one plus the signed edit times the face leverage. -/
def margin (u : Fin faces → Rat) : Rat := 1 + edit.delta * u edit.face

theorem margin_pos {u : Fin faces → Rat} (response : UnitFaceResponse c edit.face u) :
    0 < edit.margin u := by
  rcases le_or_gt 0 edit.delta with h | h
  · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h response.nonneg)
  · have hPos : 0 < 1 + edit.delta * c.conductance edit.face := by
      simpa only [resistance, add_mul, inv_mul_cancel₀ (ne_of_gt (c.conductance_pos edit.face))]
        using mul_pos edit.positive (c.conductance_pos edit.face)
    exact hPos.trans_le (add_le_add le_rfl (mul_le_mul_of_nonpos_left response.le_conductance h.le))

/-- The amplitude of the old unit response to subtract from the original current. -/
def coefficient (i u : Fin faces → Rat) : Rat := edit.delta * i edit.face / edit.margin u

theorem coefficient_mul_margin (i : Fin faces → Rat) {u : Fin faces → Rat}
    (response : UnitFaceResponse c edit.face u) :
    edit.coefficient i u * edit.margin u = edit.delta * i edit.face :=
  div_mul_cancel₀ _ (ne_of_gt (edit.margin_pos response))

private theorem coefficient_eq_delta_mul_newFace (i : Fin faces → Rat) {u : Fin faces → Rat}
    (response : UnitFaceResponse c edit.face u) :
    edit.coefficient i u = edit.delta * (i - edit.coefficient i u • u) edit.face := by
  have h := edit.coefficient_mul_margin i response
  unfold margin at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination h

private theorem current_formula_feasible {i u : Fin faces → Rat} (hi : c.Feasible i)
    (hu : Balanced c u) : edit.circuit.Feasible (i - edit.coefficient i u • u) := by
  intro v
  change c.outflow (i - edit.coefficient i u • u) v = c.portInflow v
  rw [c.outflow_sub_current, Pi.sub_apply, outflow_smul, Pi.smul_apply, smul_eq_mul,
    hi v, hu v, mul_zero, sub_zero]

/-- Every edited steady solve has the same rank-one current replay. -/
theorem steady_current {p0 p1 : Fin cells → Rat} {u : Fin faces → Rat}
    (response : UnitFaceResponse c edit.face u) (h0 : c.Steady p0)
    (h1 : edit.circuit.Steady p1) :
    edit.circuit.replay p1 = c.replay p0 - edit.coefficient (c.replay p0) u • u := by
  apply steadyReplay_eq_of_feasible_pair edit.circuit h1
    (edit.current_formula_feasible h0 response.balanced)
  intro j hj
  change Balanced c j at hj
  have hOffset : edit.circuit.offset = c.offset := rfl
  rw [hOffset, edit.weightedInner_metric_change, weightedInner_sub_left, weightedInner_smul_left,
    weightedInner_replay_of_balanced c p0 hj, response.pair j hj,
    ← edit.coefficient_eq_delta_mul_newFace (c.replay p0) response]
  ring

/-- Every original feasible load still admits an exact edited steady potential. -/
theorem steady_exists {i : Fin faces → Rat} (hi : c.Feasible i) :
    ∃ p, edit.circuit.Steady p :=
  edit.circuit.steady_exists_of_feasible hi

/-- The edited current on the selected face has an exact scalar update. -/
theorem steady_face_current {p0 p1 : Fin cells → Rat} {u : Fin faces → Rat}
    (response : UnitFaceResponse c edit.face u) (h0 : c.Steady p0)
    (h1 : edit.circuit.Steady p1) :
    edit.circuit.replay p1 edit.face = c.replay p0 edit.face / edit.margin u := by
  apply (eq_div_iff (ne_of_gt (edit.margin_pos response))).mpr
  rw [edit.steady_current response h0 h1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h := edit.coefficient_mul_margin (c.replay p0) response
  unfold margin at h ⊢
  linear_combination (-u edit.face) * h

/-- Combine the original and unit-drive potentials to replay the edited current. -/
def updatedPotential (p0 pUnit : Fin cells → Rat) : Fin cells → Rat :=
  p0 - edit.coefficient (c.replay p0) (unitResponse c edit.face p0 pUnit) • (pUnit - p0)

theorem updatedPotential_replay {p0 pUnit : Fin cells → Rat} (h0 : c.Steady p0)
    (hUnit : (unitDrive c edit.face).Steady pUnit) :
    let u := unitResponse c edit.face p0 pUnit
    edit.circuit.replay (edit.updatedPotential p0 pUnit) =
      c.replay p0 - edit.coefficient (c.replay p0) u • u := by
  let u := unitResponse c edit.face p0 pUnit
  let a := edit.coefficient (c.replay p0) u
  change edit.circuit.replay (p0 - a • (pUnit - p0)) = c.replay p0 - a • u
  funext f
  apply mul_left_cancel₀ (ne_of_gt (resistance_pos edit.circuit f))
  rw [resistance_mul_replay]
  change c.gradient (p0 - a • (pUnit - p0)) f + c.offset f =
    resistance edit.circuit f * (c.replay p0 - a • u) f
  simp only [gradient_sub_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, resistance_circuit,
    newResistance]
  rw [add_mul, mul_sub (resistance c f), mul_left_comm (resistance c f) a,
    resistance_mul_replay, resistance_mul_unitResponse c edit.face p0 pUnit f]
  by_cases hf : f = edit.face
  · subst f
    simp only [unitVoltage, if_true]
    have hCoeff := edit.coefficient_eq_delta_mul_newFace (c.replay p0)
      (unitFaceResponse_of_steady c edit.face h0 hUnit)
    change a = edit.delta * (c.replay p0 edit.face - a * u edit.face) at hCoeff
    rw [← hCoeff]
    ring
  · simp only [unitVoltage, hf, if_false, zero_mul, add_zero]
    ring

/-- The explicitly updated potential satisfies all original ideal-port rows. -/
theorem updatedPotential_steady {p0 pUnit : Fin cells → Rat} (h0 : c.Steady p0)
    (hUnit : (unitDrive c edit.face).Steady pUnit) :
    edit.circuit.Steady (edit.updatedPotential p0 pUnit) := by
  rw [Circuit.Steady, edit.updatedPotential_replay h0 hUnit]
  exact edit.current_formula_feasible h0 (unitFaceResponse_of_steady c edit.face h0 hUnit).balanced

private theorem heat_smul (c : Circuit cells electrodes faces) (a : Rat) (i : Fin faces → Rat) :
    c.heat (a • i) = a ^ 2 * c.heat i := by
  rw [← weightedInner_self_eq_heat, weightedInner_smul_left, c.weightedInner_comm i (a • i),
    weightedInner_smul_left, weightedInner_self_eq_heat, pow_two, mul_assoc]

private theorem heat_sub_smul (c : Circuit cells electrodes faces) (i u : Fin faces → Rat)
    (a : Rat) :
    c.heat (i - a • u) = c.heat i + a ^ 2 * c.heat u - 2 * a * c.weightedInner i u := by
  rw [sub_eq_add_neg i, ← neg_smul, c.heat_add_current, heat_smul,
    c.weightedInner_comm i ((-a) • u), weightedInner_smul_left, c.weightedInner_comm u i]
  ring

/-- The signed change in physical steady heat includes the old current-response cross term. -/
theorem steady_heat_change {p0 p1 : Fin cells → Rat} {u : Fin faces → Rat}
    (response : UnitFaceResponse c edit.face u) (h0 : c.Steady p0) (h1 : edit.circuit.Steady p1) :
    edit.circuit.heat (edit.circuit.replay p1) - c.heat (c.replay p0) =
      edit.delta * (c.replay p0 edit.face) ^ 2 / edit.margin u -
        2 * edit.coefficient (c.replay p0) u * c.weightedInner (c.replay p0) u := by
  let i := c.replay p0
  let a := edit.coefficient i u
  let x := i - a • u
  have hReplay : edit.circuit.replay p1 = x := edit.steady_current response h0 h1
  have hCoeff : a = edit.delta * x edit.face := edit.coefficient_eq_delta_mul_newFace i response
  have hEnergy :
      a ^ 2 * u edit.face + edit.delta * x edit.face ^ 2 =
        edit.delta * i edit.face ^ 2 / edit.margin u := by
    calc
      _ = a * (a * u edit.face) + (edit.delta * x edit.face) * x edit.face := by ring
      _ = a * i edit.face := by
        rw [← hCoeff]
        simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := by simp only [a, coefficient, div_eq_mul_inv]; ring
  change edit.circuit.heat (edit.circuit.replay p1) - c.heat i =
    edit.delta * i edit.face ^ 2 / edit.margin u - 2 * a * c.weightedInner i u
  rw [hReplay, edit.heat_metric_change]
  change c.heat (i - a • u) + edit.delta * x edit.face ^ 2 - c.heat i = _
  rw [heat_sub_smul, response.heat]
  linear_combination hEnergy

/-- The heat of the current difference uses the edited resistance norm. -/
theorem steady_current_change_heat {p0 p1 : Fin cells → Rat} {u : Fin faces → Rat}
    (response : UnitFaceResponse c edit.face u) (h0 : c.Steady p0) (h1 : edit.circuit.Steady p1) :
    edit.circuit.heat (edit.circuit.replay p1 - c.replay p0) =
      edit.delta ^ 2 * (c.replay p0 edit.face) ^ 2 * u edit.face / edit.margin u := by
  let i := c.replay p0
  let a := edit.coefficient i u
  have hDiff : (i - a • u) - i = (-a) • u := by
    funext f
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [edit.steady_current response h0 h1]
  change edit.circuit.heat (i - a • u - i) = _
  rw [hDiff, heat_smul, neg_sq, edit.heat_metric_change, response.heat]
  calc
    _ = a * (a * edit.margin u) * u edit.face := by simp only [margin]; ring
    _ = _ := by
      rw [edit.coefficient_mul_margin i response]
      simp only [a, coefficient, i, div_eq_mul_inv]
      ring

/-- The exact update gives an observation at the edited circuit's physical steady heat. -/
theorem isSteadyHeat_update {p0 : Fin cells → Rat} {u : Fin faces → Rat}
    (response : UnitFaceResponse c edit.face u) (h0 : c.Steady p0) :
    edit.circuit.IsSteadyHeat
      (c.heat (c.replay p0) + edit.delta * (c.replay p0 edit.face) ^ 2 / edit.margin u -
        2 * edit.coefficient (c.replay p0) u * c.weightedInner (c.replay p0) u) := by
  obtain ⟨p1, h1⟩ := edit.steady_exists h0
  refine ⟨p1, h1, ?_⟩
  linear_combination edit.steady_heat_change response h0 h1

/-- With zero ideal-port inflows the heat change has the opposite sign to the resistance change. -/
theorem zeroPort_heat_change {p0 p1 : Fin cells → Rat} {u : Fin faces → Rat}
    (response : UnitFaceResponse c edit.face u) (h0 : c.Steady p0) (h1 : edit.circuit.Steady p1)
    (hPorts : ∀ v, c.portInflow v = 0) :
    edit.circuit.heat (edit.circuit.replay p1) - c.heat (c.replay p0) =
      -(edit.delta * (c.replay p0 edit.face) ^ 2 / edit.margin u) := by
  have hBalanced : Balanced c (c.replay p0) := fun v => (h0 v).trans (hPorts v)
  rw [edit.steady_heat_change response h0 h1, c.weightedInner_comm (c.replay p0) u,
    response.pair (c.replay p0) hBalanced]
  simp only [coefficient, div_eq_mul_inv]
  ring

/-- With zero fixed face voltage offset, only port work feeds the heat.
Its change has the same sign as the resistance change. -/
theorem zeroOffset_heat_change {p0 p1 : Fin cells → Rat} {u : Fin faces → Rat}
    (response : UnitFaceResponse c edit.face u) (h0 : c.Steady p0) (h1 : edit.circuit.Steady p1)
    (hOffset : ∀ f, c.offset f = 0) :
    edit.circuit.heat (edit.circuit.replay p1) - c.heat (c.replay p0) =
      edit.delta * (c.replay p0 edit.face) ^ 2 / edit.margin u := by
  rw [edit.steady_heat_change response h0 h1, weightedInner_replay_of_balanced c p0 response.balanced]
  simp only [driveWork, hOffset, zero_mul, finiteSum_eq_sum, Finset.sum_const_zero, mul_zero, sub_zero]

private theorem scaledHeatTerm_nonneg (i : Fin faces → Rat) {u : Fin faces → Rat}
    (response : UnitFaceResponse c edit.face u) :
    0 ≤ edit.delta * (edit.delta * i edit.face ^ 2 / edit.margin u) := by
  rw [← mul_div_assoc, ← mul_assoc, ← pow_two]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (edit.margin_pos response).le

theorem zeroPort_heat_change_sign {p0 p1 : Fin cells → Rat} {u : Fin faces → Rat}
    (response : UnitFaceResponse c edit.face u) (h0 : c.Steady p0) (h1 : edit.circuit.Steady p1)
    (hPorts : ∀ v, c.portInflow v = 0) :
    edit.delta * (edit.circuit.heat (edit.circuit.replay p1) - c.heat (c.replay p0)) ≤ 0 := by
  rw [edit.zeroPort_heat_change response h0 h1 hPorts, mul_neg, neg_nonpos]
  exact edit.scaledHeatTerm_nonneg (c.replay p0) response

theorem zeroOffset_heat_change_sign {p0 p1 : Fin cells → Rat} {u : Fin faces → Rat}
    (response : UnitFaceResponse c edit.face u) (h0 : c.Steady p0) (h1 : edit.circuit.Steady p1)
    (hOffset : ∀ f, c.offset f = 0) :
    0 ≤ edit.delta * (edit.circuit.heat (edit.circuit.replay p1) - c.heat (c.replay p0)) := by
  rw [edit.zeroOffset_heat_change response h0 h1 hOffset]
  exact edit.scaledHeatTerm_nonneg (c.replay p0) response

end Edit

end Max.SteadyResistanceUpdate

/--
info: 'Max.SteadyResistanceUpdate.weightedInner_withResistance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdate.weightedInner_withResistance

/--
info: 'Max.SteadyResistanceUpdate.resistance_mul_unitResponse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdate.resistance_mul_unitResponse

/--
info: 'Max.SteadyResistanceUpdate.unitFaceResponse_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdate.unitFaceResponse_of_check

/--
info: 'Max.SteadyResistanceUpdate.unitFaceResponse_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdate.unitFaceResponse_exists

/--
info: 'Max.SteadyResistanceUpdate.UnitFaceResponse.le_conductance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdate.UnitFaceResponse.le_conductance

/--
info: 'Max.SteadyResistanceUpdate.Edit.margin_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdate.Edit.margin_pos

/--
info: 'Max.SteadyResistanceUpdate.Edit.steady_current' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdate.Edit.steady_current

/--
info: 'Max.SteadyResistanceUpdate.Edit.updatedPotential_steady' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdate.Edit.updatedPotential_steady

/--
info: 'Max.SteadyResistanceUpdate.Edit.steady_heat_change' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdate.Edit.steady_heat_change

/--
info: 'Max.SteadyResistanceUpdate.Edit.steady_current_change_heat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdate.Edit.steady_current_change_heat

/--
info: 'Max.SteadyResistanceUpdate.Edit.isSteadyHeat_update' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdate.Edit.isSteadyHeat_update

/--
info: 'Max.SteadyResistanceUpdate.Edit.zeroPort_heat_change_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdate.Edit.zeroPort_heat_change_sign

/--
info: 'Max.SteadyResistanceUpdate.Edit.zeroOffset_heat_change_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdate.Edit.zeroOffset_heat_change_sign
