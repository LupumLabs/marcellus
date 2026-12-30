import Std

set_option autoImplicit false

/-!
RQ1 exclusion at one fixed cut, in exact integer-scaled coordinates. A successful
command has three active input slots and then a prescribed zero input. Its
judged trace includes the sample produced by that switch-off. In the two-tap
fixture all subsequent samples vanish. A different voice needs its own horizon.

Replay with `elan run leanprover/lean4:v4.31.0 lean -DwarningAsError=true AccentExclusion.lean`.
-/

namespace Helena.AccentExclusion

structure Active (α : Type) where
  t0 : α
  t1 : α
  t2 : α
  deriving DecidableEq

structure Stopped (α : Type) where
  active : Active α
  switchOff : α
  deriving DecidableEq

structure Band where
  lo : Int
  hi : Int
  ordered : lo ≤ hi

abbrev Band.Contains (band : Band) (value : Int) := band.lo ≤ value ∧ value ≤ band.hi

abbrev FitsActive (box : Active Band) (x : Active Int) :=
  box.t0.Contains x.t0 ∧ box.t1.Contains x.t1 ∧ box.t2.Contains x.t2

abbrev Fits (box : Stopped Band) (x : Stopped Int) :=
  FitsActive box.active x.active ∧ box.switchOff.Contains x.switchOff

def score (row x : Stopped Int) : Int :=
  row.active.t0 * x.active.t0 + row.active.t1 * x.active.t1 +
    row.active.t2 * x.active.t2 + row.switchOff * x.switchOff

def Band.minTerm (band : Band) (weight : Int) : Int :=
  if 0 ≤ weight then weight * band.lo else weight * band.hi

theorem Band.minTerm_le (band : Band) (weight value : Int) (inside : band.Contains value) :
    band.minTerm weight ≤ weight * value := by
  unfold Band.minTerm
  split
  · exact Int.mul_le_mul_of_nonneg_left inside.1 (by assumption)
  · exact Int.mul_le_mul_of_nonpos_left (by omega) inside.2

def targetLower (row : Stopped Int) (box : Stopped Band) : Int :=
  box.active.t0.minTerm row.active.t0 + box.active.t1.minTerm row.active.t1 +
    box.active.t2.minTerm row.active.t2 + box.switchOff.minTerm row.switchOff

theorem targetLower_le (row : Stopped Int) (box : Stopped Band) (x : Stopped Int)
    (inside : Fits box x) : targetLower row box ≤ score row x := by
  obtain ⟨⟨h0, h1, h2⟩, hs⟩ := inside
  have b0 := Band.minTerm_le _ row.active.t0 _ h0
  have b1 := Band.minTerm_le _ row.active.t1 _ h1
  have b2 := Band.minTerm_le _ row.active.t2 _ h2
  have bs := Band.minTerm_le _ row.switchOff _ hs
  unfold targetLower score
  omega

/-- Both bounds are tied to the same row, maps, and admitted domain. The
uniform error proof must cover every admitted command, including unmeasured ones. -/
structure Bounds {P : Type} (admitted : P → Prop) (actual model : P → Stopped Int)
    (row : Stopped Int) where
  modelUpper : Int
  errorUpper : Int
  modelBound : ∀ p, admitted p → score row (model p) ≤ modelUpper
  uniformError : ∀ p, admitted p → score row (actual p) - score row (model p) ≤ errorUpper

variable {P : Type} {admitted : P → Prop} {actual model : P → Stopped Int} {row : Stopped Int}

/-- A false result leaves the target unresolved. The supplied bounds carry
proofs. The checker computes the signed lower bound and the strict comparison. -/
def check (bounds : Bounds admitted actual model row) (box : Stopped Band) : Bool :=
  decide (bounds.modelUpper + bounds.errorUpper < targetLower row box)

theorem check_sound (bounds : Bounds admitted actual model row) (box : Stopped Band)
    (passed : check bounds box = true) : ∀ p, admitted p → ¬ Fits box (actual p) := by
  have gap : bounds.modelUpper + bounds.errorUpper < targetLower row box :=
    of_decide_eq_true passed
  intro p member inside
  have lower := targetLower_le row box (actual p) inside
  have upper := bounds.modelBound p member
  have error := bounds.uniformError p member
  omega

namespace Fixture

def rail : Band := ⟨-32, 32, by decide⟩
abbrev Admitted (p : Active Int) := FitsActive ⟨rail, rail, rail⟩ p

def unit : Band := ⟨-1, 1, by decide⟩
def unitBox : Stopped Band := ⟨⟨unit, unit, unit⟩, unit⟩
def target : Stopped Band := ⟨⟨⟨8, 8, by decide⟩, unit, unit⟩, unit⟩
def weights : Stopped Int := ⟨⟨8, 4, 2⟩, 1⟩

/-- Zero previous input at onset, zero current input at switch-off. -/
def twoTap (direct delayed : Int) (p : Active Int) : Stopped Int :=
  ⟨⟨direct * p.t0, direct * p.t1 + delayed * p.t0,
    direct * p.t2 + delayed * p.t1⟩, delayed * p.t2⟩

def front := twoTap 1 (-2)

theorem model_score_zero (p : Active Int) : score weights (front p) = 0 := by
  simp only [score, weights, front, twoTap]
  omega

/-- A signed synthetic discrepancy. The all-neutral contrast remains zero. -/
def stopError (p : Active Int) : Int := if p.t2 = 0 then 0 else 1

def perturbed (p : Active Int) : Stopped Int :=
  {front p with switchOff := (front p).switchOff + stopError p}

def difference (x y : Stopped Int) : Stopped Int :=
  ⟨⟨x.active.t0 - y.active.t0, x.active.t1 - y.active.t1,
    x.active.t2 - y.active.t2⟩, x.switchOff - y.switchOff⟩

/-- A uniform four-coordinate bound for every integer command, including
both branches of the perturbation. -/
theorem sample_error (p : Active Int) : Fits unitBox (difference (perturbed p) (front p)) := by
  have stopBound : -1 ≤ stopError p ∧ stopError p ≤ 1 := by
    unfold stopError
    split <;> decide
  simp only [Fits, FitsActive, Band.Contains, unitBox, unit, difference, perturbed, Int.sub_self]
  refine ⟨by decide, ?_⟩
  constructor <;> omega

/-- Independent use of the coordinate evidence gives 8+4+2+1 as a row bound. -/
theorem unit_error_to_row (x y : Stopped Int) (bounded : Fits unitBox (difference x y)) :
    score weights x - score weights y ≤ 15 := by
  obtain ⟨⟨⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩⟩, ⟨_, hs⟩⟩ := bounded
  simp only [unitBox, unit, difference] at h0 h1 h2 hs
  simp only [score, weights]
  omega

def ofSampleErrors (observed : Active Int → Stopped Int)
    (allCommands : ∀ p, Admitted p → Fits unitBox (difference (observed p) (front p))) :
    Bounds Admitted observed front weights where
  modelUpper := 0
  errorUpper := 15
  modelBound p _ := Int.le_of_eq (model_score_zero p)
  uniformError p member := unit_error_to_row _ _ (allCommands p member)

def coordinateBounds := ofSampleErrors perturbed (fun p _ => sample_error p)

theorem exact_row_error (p : Active Int) :
    score weights (perturbed p) - score weights (front p) = stopError p := by
  simp only [score, weights, perturbed]
  omega

/-- The directional bound is sharp at every nonzero final input. Larger
honest bounds exercise the checker's strict-margin boundary. -/
def directionalBounds (e : Int) (honest : 1 ≤ e) : Bounds Admitted perturbed front weights where
  modelUpper := 0
  errorUpper := e
  modelBound p _ := Int.le_of_eq (model_score_zero p)
  uniformError p _ := by
    rw [exact_row_error]
    unfold stopError
    split <;> omega

theorem checked_margins :
    targetLower weights target = 57 ∧
    check coordinateBounds target = true ∧
    check (directionalBounds 1 (by decide)) target = true ∧
    check (directionalBounds 57 (by decide)) target = false ∧
    check (directionalBounds 58 (by decide)) target = false := by decide

theorem full_exclusion : ∀ p, Admitted p → ¬ Fits target (perturbed p) :=
  check_sound coordinateBounds target checked_margins.2.1

theorem model_exclusion : ∀ p, Admitted p → ¬ Fits target (front p) := by
  let exactBounds : Bounds Admitted front front weights :=
    ⟨0, 0, fun p _ => Int.le_of_eq (model_score_zero p), fun _ _ => by simp⟩
  exact check_sound exactBounds target (by decide)

/-- The same rail-boundary word passes the incomplete target for both the model
and the perturbed system. Supplying the actual switch-off exposes both misses. -/
theorem truncated_witness :
    let p : Active Int := ⟨8, 16, 32⟩
    Admitted p ∧
    front p = ⟨⟨8, 0, 0⟩, -64⟩ ∧ perturbed p = ⟨⟨8, 0, 0⟩, -63⟩ ∧
    FitsActive target.active (front p).active ∧ FitsActive target.active (perturbed p).active ∧
    ¬ Fits target (front p) ∧ ¬ Fits target (perturbed p) := by decide

-- Omitting the switch-off field fails to elaborate at the full target.
#guard_msgs (drop info) in
#check_failure Fits target (perturbed ⟨8, 16, 32⟩).active

/-- Reversing the taps gives an admitted complete witness at the quiet boundary. -/
theorem favorable_witness :
    let p : Active Int := ⟨4, 2, 1⟩
    Admitted p ∧ twoTap 2 (-1) p = ⟨⟨8, 0, 0⟩, -1⟩ ∧ Fits target (twoTap 2 (-1) p) := by
  decide

theorem target_floor_attained :
    let x : Stopped Int := ⟨⟨8, -1, -1⟩, -1⟩
    Fits target x ∧ score weights x = targetLower weights target := by decide

theorem mixed_sign_floor : targetLower ⟨⟨-1, 0, 0⟩, -2⟩ target = -10 := by decide

theorem neutral_agreement_does_not_give_zero_uniform_error :
    perturbed ⟨0, 0, 0⟩ = front ⟨0, 0, 0⟩ ∧
    ¬ (∀ p, Admitted p → score weights (perturbed p) - score weights (front p) ≤ 0) := by
  refine ⟨by decide, ?_⟩
  intro allCommands
  have alleged := allCommands ⟨8, 16, 32⟩ (by decide)
  rw [exact_row_error] at alleged
  exact (by decide : ¬ (stopError ⟨8, 16, 32⟩ ≤ 0)) alleged

end Fixture
end Helena.AccentExclusion

/-- info: 'Helena.AccentExclusion.Band.minTerm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.AccentExclusion.Band.minTerm_le

/-- info: 'Helena.AccentExclusion.targetLower_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.AccentExclusion.targetLower_le

/-- info: 'Helena.AccentExclusion.check_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.AccentExclusion.check_sound

/-- info: 'Helena.AccentExclusion.Fixture.model_score_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.AccentExclusion.Fixture.model_score_zero

/-- info: 'Helena.AccentExclusion.Fixture.sample_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.AccentExclusion.Fixture.sample_error

/-- info: 'Helena.AccentExclusion.Fixture.unit_error_to_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.AccentExclusion.Fixture.unit_error_to_row

/-- info: 'Helena.AccentExclusion.Fixture.exact_row_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.AccentExclusion.Fixture.exact_row_error

/-- info: 'Helena.AccentExclusion.Fixture.checked_margins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.AccentExclusion.Fixture.checked_margins

/-- info: 'Helena.AccentExclusion.Fixture.full_exclusion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.AccentExclusion.Fixture.full_exclusion

/-- info: 'Helena.AccentExclusion.Fixture.model_exclusion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.AccentExclusion.Fixture.model_exclusion

/-- info: 'Helena.AccentExclusion.Fixture.truncated_witness' does not depend on any axioms -/
#guard_msgs in
#print axioms Helena.AccentExclusion.Fixture.truncated_witness

/-- info: 'Helena.AccentExclusion.Fixture.favorable_witness' does not depend on any axioms -/
#guard_msgs in
#print axioms Helena.AccentExclusion.Fixture.favorable_witness

/-- info: 'Helena.AccentExclusion.Fixture.target_floor_attained' does not depend on any axioms -/
#guard_msgs in
#print axioms Helena.AccentExclusion.Fixture.target_floor_attained

/-- info: 'Helena.AccentExclusion.Fixture.mixed_sign_floor' does not depend on any axioms -/
#guard_msgs in
#print axioms Helena.AccentExclusion.Fixture.mixed_sign_floor

/-- info: 'Helena.AccentExclusion.Fixture.neutral_agreement_does_not_give_zero_uniform_error' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Helena.AccentExclusion.Fixture.neutral_agreement_does_not_give_zero_uniform_error
