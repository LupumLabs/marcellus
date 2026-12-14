import Max.Fracture.CollectiveFractureNativeForest
import Max.Fracture.CollectiveFractureLoadInterval

/-! The native load registration and lift use the existing interpretation of postorder rows. -/

namespace Max.CollectiveFracture.LoadBinding

open Aeneas.Std Result
open MaxCollectiveFractureSource.collective_fracture
open NativeArithmetic NativeTrace

set_option autoImplicit false

private abbrev SpringData := Nat × ℚ × ℚ

private def springData {n : Nat} (spring : Postorder.ParentSpring n) : SpringData :=
  (spring.vertex.val, spring.stiffness, spring.charge)

def rawSpringData (spring : ParentSpring) : SpringData :=
  (spring.vertex.val, rationalValue spring.stiffness, rationalValue spring.charge)

def liftAt (lift : Slice Rational) (i : Nat) : Rational :=
  lift.val[i]?.getD Rational.ZERO

theorem lift_sound {lift : Slice Rational} {i : Usize} {out : Rational}
    (run : lift.index_usize i = ok out) : liftAt lift i.val = out := by
  simp [liftAt, ReplayLogic.read_value run]

def displacement (lift : Slice Rational) {n : Nat} (i : Fin n) : ℚ :=
  rationalValue (liftAt lift i.val)

def RegisteredRow (base observed : Vertex) (t delta : ℚ) : Prop :=
  observed.parent.map rawSpringData = base.parent.map rawSpringData ∧
    observed.anchor.map rationalValue =
      (base.anchor.map rationalValue).map (fun a => a + t * delta)

/-- A decoded forest describes every physical row, including its pin or free status. -/
structure Represents {n : Nat} (vertices : Slice Vertex) (forest : Postorder.Forest n) : Prop where
  length : vertices.length = n
  parent (i : Fin n) :
    (forest.row i).parent.map springData = (vertexAt vertices i.val).parent.map rawSpringData
  anchor (i : Fin n) : (forest.row i).anchor = (vertexAt vertices i.val).anchor.map rationalValue

theorem accepted_represents {vertices : Slice Vertex} {trace : Trace} {bound : Rational}
    (accepted : NativeForest.Accepted vertices trace bound) : Represents vertices accepted.forest where
  length := rfl
  parent i := by
    cases h : (vertexAt vertices i.val).parent with
    | none => rw [accepted.forest_parent_none i h]; rfl
    | some spring => rw [accepted.forest_parent_some i h]; rfl
  anchor := accepted.forest_anchor

def shiftedForest {n : Nat} (forest : Postorder.Forest n) (d : Fin n → ℚ) (t : ℚ) :
    Postorder.Forest n where
  row i := ⟨(forest.row i).anchor.map (fun a => a + t * d i), (forest.row i).parent⟩
  parent_later := forest.parent_later

@[simp] theorem shiftedForest_toInstance {n : Nat} (forest : Postorder.Forest n)
    (d : Fin n → ℚ) (t : ℚ) :
    (shiftedForest forest d t).toInstance = LoadInterval.shifted forest.toInstance d t := rfl

theorem Represents.shifted {n : Nat} {base observed : Slice Vertex} {forest : Postorder.Forest n}
    {lift : Slice Rational} {t : ℚ} (source : Represents base forest) (size : observed.length = n)
    (rows : ∀ i : Fin n, RegisteredRow (vertexAt base i.val) (vertexAt observed i.val)
      t (displacement lift i)) : Represents observed (shiftedForest forest (displacement lift) t) where
  length := size
  parent i := (source.parent i).trans (rows i).1.symm
  anchor i := by
    change (forest.row i).anchor.map _ = _
    rw [source.anchor i, (rows i).2]

private theorem springData_injective {n : Nat} : Function.Injective (@springData n) := by
  intro spring other h
  have vertex : spring.vertex = other.vertex := Fin.ext (congrArg Prod.fst h)
  have stiffness : spring.stiffness = other.stiffness := congrArg (fun s => s.2.1) h
  have charge : spring.charge = other.charge := congrArg (fun s => s.2.2) h
  cases spring
  cases other
  cases vertex
  cases stiffness
  cases charge
  rfl

private theorem Represents.unique {n : Nat} {vertices : Slice Vertex} {f g : Postorder.Forest n}
    (left : Represents vertices f) (right : Represents vertices g) : f = g := by
  have rows : f.row = g.row := by
    funext i
    have anchor := (left.anchor i).trans (right.anchor i).symm
    have parent := Option.map_injective springData_injective ((left.parent i).trans (right.parent i).symm)
    exact Postorder.Vertex.mk.injEq _ _ _ _ |>.mpr ⟨anchor, parent⟩
  cases f
  cases g
  cases rows
  rfl

theorem Represents.lower_bound {n m : Nat} {vertices : Slice Vertex}
    {f : Postorder.Forest n} {g : Postorder.Forest m} {bound : ℝ}
    (left : Represents vertices f) (right : Represents vertices g)
    (holds : g.toInstance.LowerBound Context.root bound) : f.toInstance.LowerBound Context.root bound := by
  have size := left.length.symm.trans right.length
  cases size
  rwa [left.unique right]

noncomputable def vertexEnergy (vertex : Vertex) (lift : Slice Rational) (i : Nat) : ℝ :=
  (vertex.parent.map fun spring =>
    (rationalValue spring.stiffness : ℝ) *
      ((rationalValue (liftAt lift i) : ℝ) - (rationalValue (liftAt lift spring.vertex.val) : ℝ))^2 / 2).getD 0

noncomputable def rowEnergy (vertices : Slice Vertex) (lift : Slice Rational) (i : Nat) : ℝ :=
  vertexEnergy (vertexAt vertices i) lift i

theorem intact_energy {vertices : Slice Vertex} {trace : Trace} {bound : Rational}
    (accepted : NativeForest.Accepted vertices trace bound) (lift : Slice Rational) :
    accepted.forest.toInstance.elastic accepted.forest.toInstance.current
        (fun i => (displacement lift i : ℝ)) =
      ∑ i ∈ Finset.range vertices.length, rowEnergy vertices lift i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Instance.elastic, Postorder.Forest.toInstance, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases parent : (vertexAt vertices i.val).parent with
  | none => simp [accepted.forest_parent_none i parent, rowEnergy, vertexEnergy, parent]
  | some spring =>
    simp [accepted.forest_parent_some i parent, NativeForest.decodeSpring, rowEnergy, vertexEnergy, parent,
      displacement, Instance.drop]

end Max.CollectiveFracture.LoadBinding
