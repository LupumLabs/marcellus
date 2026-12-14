import Max.Heat.SteadyResistanceUpdate

/-!
# Sparse simultaneous resistance edits

The old unit-drive solves bind the reduced system to the original faces.
Its unknowns are the new currents on the edited faces. A checked solution
reconstructs one steady potential and its complete constitutive replay.
-/

namespace Max.SteadyResistancePatch

open CurrentCertificate (Circuit finiteSum)
open SteadyDriveResponse (Balanced)
open SteadyResistanceUpdate
  (resistance resistance_pos withResistance resistance_withResistance unitVoltage unitDrive unitResponse
    unitFaceResponse_of_steady resistance_mul_replay resistance_mul_unitResponse
    weightedInner_withResistance weightedInner_self_eq_heat heat_eq_zero_iff)
open scoped BigOperators

set_option autoImplicit false

variable {cells electrodes faces k : ℕ}
variable {c : Circuit cells electrodes faces}

/-- The embedding identifies the edits with distinct original face coordinates. -/
structure Patch (c : Circuit cells electrodes faces) (k : ℕ) where
  index : Fin k ↪ Fin faces
  delta : Fin k → ℚ
  positive : ∀ i, 0 < resistance c (index i) + delta i

namespace Patch

variable (patch : Patch c k)

def changeAt (f : Fin faces) : ℚ := ∑ i, if f = patch.index i then patch.delta i else 0

theorem changeAt_index (i : Fin k) : patch.changeAt (patch.index i) = patch.delta i := by
  unfold changeAt
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact if_neg (fun h => hji (patch.index.injective h).symm)
  · simp

def resistanceAt (f : Fin faces) : ℚ := resistance c f + patch.changeAt f

theorem resistanceAt_pos (f : Fin faces) : 0 < patch.resistanceAt f := by
  by_cases occurs : ∃ i, patch.index i = f
  · obtain ⟨i, rfl⟩ := occurs
    simpa only [resistanceAt, changeAt_index] using patch.positive i
  · have h (i : Fin k) : f ≠ patch.index i := fun eq => occurs ⟨i, eq.symm⟩
    simpa [resistanceAt, changeAt, h] using resistance_pos c f

def circuit : Circuit cells electrodes faces := withResistance c patch.resistanceAt patch.resistanceAt_pos

def columnCircuit (i : Fin k) : Circuit cells electrodes faces :=
  unitDrive c (patch.index i)

private abbrev Potentials (cells : ℕ) := Fin cells → ℚ
private abbrev Columns (cells k : ℕ) := Fin k → (Fin cells → ℚ)

/-- The reduced action is `I + L D`, with the diagonal edits on the source columns. -/
def systemAction (base : Potentials cells) (column : Columns cells k) (x : Fin k → ℚ) (row : Fin k) : ℚ :=
  x row + ∑ i, (patch.delta i * x i) *
    unitResponse c (patch.index i) base (column i) (patch.index row)

def systemRhs (base : Potentials cells) (row : Fin k) : ℚ := c.replay base (patch.index row)

def potential (base : Potentials cells) (column : Columns cells k) (x : Fin k → ℚ) : Potentials cells :=
  base - ∑ i, (patch.delta i * x i) • (column i - base)

def current (base : Potentials cells) (column : Columns cells k) (x : Fin k → ℚ) : Fin faces → ℚ :=
  c.replay base - ∑ i, (patch.delta i * x i) • unitResponse c (patch.index i) base (column i)

theorem current_at_edit {base : Potentials cells} {column : Columns cells k} {x : Fin k → ℚ}
    (system : patch.systemAction base column x = patch.systemRhs base) (i : Fin k) :
    patch.current base column x (patch.index i) = x i := by
  have hi := congrFun system i
  simp only [systemAction, systemRhs] at hi
  simp only [current, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [hi]

private theorem gradient_sub_sum (base : Potentials cells) (q : Columns cells k) (a : Fin k → ℚ) (f : Fin faces) :
    c.gradient (base - ∑ i, a i • q i) f =
      c.gradient base f - ∑ i, a i * c.gradient (q i) f := by
  simp only [Circuit.gradient_eq_incidence_sum, finiteSum, List.sum_ofFn, Pi.sub_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

private theorem outflow_sum (q : Fin k → (Fin faces → ℚ))
    (a : Fin k → ℚ) (v : Fin cells) :
    c.outflow (∑ i, a i • q i) v = ∑ i, a i * c.outflow (q i) v := by
  simp only [Circuit.outflow, finiteSum, List.sum_ofFn, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ => by ring

private theorem inner_sum (q : Fin k → (Fin faces → ℚ)) (a : Fin k → ℚ) (j : Fin faces → ℚ) :
    c.weightedInner (∑ i, a i • q i) j = ∑ i, a i * c.weightedInner (q i) j := by
  simp only [Circuit.weightedInner, finiteSum, List.sum_ofFn, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ => by ring

private theorem edited_pair (i j : Fin faces → ℚ) :
    patch.circuit.weightedInner i j = c.weightedInner i j +
      ∑ a, patch.delta a * i (patch.index a) * j (patch.index a) := by
  rw [circuit, weightedInner_withResistance]
  congr 1
  simp only [resistanceAt, add_sub_cancel_left, changeAt, finiteSum, List.sum_ofFn, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private def systemMap (base : Potentials cells) (column : Columns cells k) :
    (Fin k → ℚ) →ₗ[ℚ] (Fin k → ℚ) where
  toFun := patch.systemAction base column
  map_add' x y := by
    funext i
    simp only [systemAction, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' a x := by
    funext i
    simp only [systemAction, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Positive updated resistances make the joint small system bijective, even with dependent responses. -/
theorem system_bijective {base : Potentials cells} {column : Columns cells k}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i)) :
    Function.Bijective (patch.systemAction base column) := by
  let A := patch.systemMap base column
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun x hx => ?_
    let a (i : Fin k) := patch.delta i * x i
    let u (i : Fin k) := unitResponse c (patch.index i) base (column i)
    let z : Fin faces → ℚ := ∑ i, a i • u i
    have responses (i : Fin k) := unitFaceResponse_of_steady c (patch.index i) hbase (hcolumn i)
    have hz (i : Fin k) : z (patch.index i) = -x i := by
      have row := congrFun hx i
      change patch.systemAction base column x i = 0 at row
      simp only [systemAction] at row
      simp only [z, a, u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      linarith only [row]
    have hzBalanced : Balanced c z := by
      intro v
      change c.outflow (∑ i, a i • u i) v = 0
      rw [outflow_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [(responses i).balanced v, mul_zero]
    have basePair : c.weightedInner z z = ∑ i, a i * z (patch.index i) := by
      change c.weightedInner (∑ i, a i • u i) z = _
      rw [inner_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [(responses i).pair z hzBalanced]
    have hZero : patch.circuit.heat z = 0 := by
      rw [← weightedInner_self_eq_heat, patch.edited_pair, basePair, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [hz]; dsimp only [a]; ring
    have zero := (heat_eq_zero_iff patch.circuit z).mp hZero
    funext i
    have h := hz i
    rw [zero, Pi.zero_apply] at h
    exact neg_eq_zero.mp h.symm
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private theorem changed_work (base : Potentials cells) (column : Columns cells k) (x : Fin k → ℚ)
    (system : patch.systemAction base column x = patch.systemRhs base) (f : Fin faces) :
    patch.changeAt f * patch.current base column x f =
      ∑ i, (patch.delta i * x i) * unitVoltage (patch.index i) f := by
  rw [changeAt, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f = patch.index i
  · subst f
    simp [patch.current_at_edit system, unitVoltage]
  · simp [unitVoltage, h]

private theorem constitutive (base : Potentials cells) (column : Columns cells k) (x : Fin k → ℚ)
    (system : patch.systemAction base column x = patch.systemRhs base) (f : Fin faces) :
    patch.resistanceAt f * patch.current base column x f =
      c.gradient (patch.potential base column x) f + c.offset f := by
  let a (i : Fin k) := patch.delta i * x i
  have old :
      resistance c f * patch.current base column x f =
        c.gradient base f + c.offset f -
          ∑ i, a i * (c.gradient (column i - base) f + unitVoltage (patch.index i) f) := by
    simp only [current, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_sub, Finset.mul_sum, resistance_mul_replay]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [← resistance_mul_unitResponse c (patch.index i) base (column i) f]
      dsimp only [a]
      ring
  rw [resistanceAt, add_mul, old, patch.changed_work base column x system f]
  simp only [potential, gradient_sub_sum, mul_add, Finset.sum_add_distrib, a]
  ring

/-- The reduced solution reconstructs both the steady potential and its exact face currents. -/
theorem replay_from_system {base : Potentials cells} {column : Columns cells k} {x : Fin k → ℚ}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i))
    (system : patch.systemAction base column x = patch.systemRhs base) :
    patch.circuit.Steady (patch.potential base column x) ∧
      patch.circuit.replay (patch.potential base column x) = patch.current base column x := by
  have replay : patch.circuit.replay (patch.potential base column x) =
      patch.current base column x := by
    funext f
    have baseWeighted := resistance_mul_replay patch.circuit (patch.potential base column x) f
    have changed : resistance patch.circuit f = patch.resistanceAt f :=
      resistance_withResistance c patch.resistanceAt patch.resistanceAt_pos f
    rw [changed] at baseWeighted
    apply mul_left_cancel₀ (ne_of_gt (patch.resistanceAt_pos f))
    exact baseWeighted.trans (patch.constitutive base column x system f).symm
  refine ⟨fun v => ?_, replay⟩
  rw [replay]
  change c.outflow (patch.current base column x) v = c.portInflow v
  have balanced (i : Fin k) :
      c.outflow (unitResponse c (patch.index i) base (column i)) v = 0 :=
    (unitFaceResponse_of_steady c (patch.index i) hbase (hcolumn i)).balanced v
  simp only [current, c.outflow_sub_current, Pi.sub_apply, outflow_sum, hbase v, balanced, mul_zero,
    Finset.sum_const_zero, sub_zero]

/-- Check every old cell equation before accepting the small system in the original face frame. -/
def verify (base : Potentials cells) (column : Columns cells k) (x : Fin k → ℚ) : Bool :=
  c.checkFeasible (c.replay base) &&
    (List.ofFn (fun i => (patch.columnCircuit i).checkFeasible ((patch.columnCircuit i).replay (column i)))).all id &&
    decide (patch.systemAction base column x = patch.systemRhs base)

theorem verify_iff {base : Potentials cells} {column : Columns cells k} {x : Fin k → ℚ} :
    patch.verify base column x = true ↔
      c.Steady base ∧ (∀ i, (patch.columnCircuit i).Steady (column i)) ∧
      patch.systemAction base column x = patch.systemRhs base := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨old, columns⟩, system⟩
    refine ⟨(c.checkFeasible_iff _).mp old, fun i => ?_, system⟩
    apply ((patch.columnCircuit i).checkFeasible_iff _).mp
    exact List.all_eq_true.mp columns _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · rintro ⟨old, columns, system⟩
    refine ⟨⟨(c.checkFeasible_iff _).mpr old, List.all_eq_true.mpr ?_⟩, system⟩
    intro accepted mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact ((patch.columnCircuit i).checkFeasible_iff _).mpr (columns i)

/-- Verified old replays admit exactly one accepted vector of edited-face currents. -/
theorem verify_existsUnique {base : Potentials cells} {column : Columns cells k}
    (old : c.Steady base) (columns : ∀ i, (patch.columnCircuit i).Steady (column i)) :
    ∃! x, patch.verify base column x = true := by
  obtain ⟨oneToOne, onto⟩ := patch.system_bijective old columns
  obtain ⟨x, h⟩ := onto (patch.systemRhs base)
  refine ⟨x, patch.verify_iff.mpr ⟨old, columns, h⟩, fun y hy => ?_⟩
  exact oneToOne ((patch.verify_iff.mp hy).2.2.trans h.symm)

theorem verify_sound {base : Potentials cells} {column : Columns cells k} {x : Fin k → ℚ}
    (accepted : patch.verify base column x = true) :
    patch.circuit.Steady (patch.potential base column x) ∧
    patch.circuit.replay (patch.potential base column x) = patch.current base column x ∧
    ∀ i, patch.circuit.replay (patch.potential base column x) (patch.index i) = x i := by
  obtain ⟨old, columns, system⟩ := patch.verify_iff.mp accepted
  obtain ⟨steady, replay⟩ := patch.replay_from_system old columns system
  exact ⟨steady, replay, fun i => by rw [replay, patch.current_at_edit system]⟩

end Patch

end Max.SteadyResistancePatch

/-- info: 'Max.SteadyResistancePatch.Patch.system_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistancePatch.Patch.system_bijective

/-- info: 'Max.SteadyResistancePatch.Patch.verify_existsUnique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistancePatch.Patch.verify_existsUnique

/-- info: 'Max.SteadyResistancePatch.Patch.verify_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistancePatch.Patch.verify_sound
