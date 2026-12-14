import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Range
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.NormNum

/-!
# Exact continuation with persistent material

In the observation-signature quotient, a recorded report selects
one unnormalized transition. A policy can inspect the public graph state and reports,
and stopping reads the hit bit accumulated through the entire prefix.
-/

open scoped BigOperators

namespace Navier.PersistentConditioning.Continuation

universe u v w s t

/-- The requests available at a public node and the admitted report alphabet of each
request. The successor is determined by public information. -/
structure RequestGraph (Node : Type u) where
  Request : Node → Type v
  Report : (q : Node) → Request q → Type w
  next : (q : Node) → (request : Request q) → Report q request → Node

variable {Node : Type u} {G : RequestGraph.{u, v, w} Node}

/-- A chronological history from one public node to another. -/
inductive History (G : RequestGraph.{u, v, w} Node) : Node → Node → Type (max u v w)
  | nil (q : Node) : History G q q
  | cons {q endNode : Node} (request : G.Request q) (report : G.Report q request)
      (rest : History G (G.next q request report) endNode) : History G q endNode

/-- A finite adaptive policy. Each child is selected by a recorded report. -/
inductive Policy (G : RequestGraph.{u, v, w} Node) : Node → Type (max u v w)
  | stop (q : Node) : Policy G q
  | ask {q : Node} (request : G.Request q)
      (children : (report : G.Report q request) → Policy G (G.next q request report)) :
      Policy G q

variable {X : Node → Type s} {Z : Node → Type t}
variable [∀ q, AddCommMonoid (X q)] [∀ q, Module ℚ (X q)]
variable [∀ q, AddCommMonoid (Z q)] [∀ q, Module ℚ (Z q)]

/-- A rational linear model for mass, paid hit mass, and report filtering.
An output space may use signed coordinates. -/
structure Model (G : RequestGraph.{u, v, w} Node) (X : Node → Type s)
    [∀ q, AddCommMonoid (X q)] [∀ q, Module ℚ (X q)] where
  mass : (q : Node) → X q →ₗ[ℚ] ℚ
  hit : (q : Node) → X q →ₗ[ℚ] ℚ
  update : (q : Node) → (request : G.Request q) → (report : G.Report q request) →
    X q →ₗ[ℚ] X (G.next q request report)

namespace Model

/-- Apply recorded report filters in chronological order. -/
def advance (M : Model G X) : {q q' : Node} → History G q q' → X q → X q'
  | _, _, .nil _, x => x
  | q, _, .cons request report rest, x =>
      advance M rest (M.update q request report x)

variable [∀ q request, Fintype (G.Report q request)]

/-- Apply the backward-policy recurrence to one unnormalized input. -/
def policyHit (M : Model G X) : {q : Node} → Policy G q → X q → ℚ
  | q, .stop _, x => M.hit q x
  | q, .ask request children, x =>
      ∑ report, policyHit M (children report) (M.update q request report x)

variable (M : Model G X)

/-- A conditional answer exists precisely when the recorded prefix has positive mass. -/
def conditionalHit {q q' : Node} (history : History G q q') (policy : Policy G q')
    (x : X q) : Option ℚ :=
  let reached := M.advance history x
  if 0 < M.mass q' reached then
    some (M.policyHit policy reached / M.mass q' reached)
  else
    none

/-- The possible conditional answers, retaining all dependencies in the input set. -/
def conditionalValues {q q' : Node} (history : History G q q') (policy : Policy G q')
    (K : Set (X q)) : Set ℚ :=
  { value | some value ∈ (M.conditionalHit history policy) '' K }

end Model

/-- The two readouts factor through the encoding, which commutes with every legal
request/report transition. -/
structure Aggregation (fine : Model G X) (quotient : Model G Z) where
  encode : (q : Node) → X q →ₗ[ℚ] Z q
  mass_eq : ∀ q x, quotient.mass q (encode q x) = fine.mass q x
  hit_eq : ∀ q x, quotient.hit q (encode q x) = fine.hit q x
  update_eq : ∀ q request report x,
    encode (G.next q request report) (fine.update q request report x) =
      quotient.update q request report (encode q x)

namespace Aggregation

variable {fine : Model G X} {quotient : Model G Z} (C : Aggregation fine quotient)

theorem advance_eq {q q' : Node} (history : History G q q') (x : X q) :
    C.encode q' (fine.advance history x) = quotient.advance history (C.encode q x) := by
  induction history with
  | nil => rfl
  | cons request report rest ih =>
      rw [Model.advance, Model.advance, ih, C.update_eq]

theorem prefix_readouts_eq {q q' : Node} (history : History G q q') (x : X q) :
    (quotient.mass q' (quotient.advance history (C.encode q x)),
      quotient.hit q' (quotient.advance history (C.encode q x))) =
    (fine.mass q' (fine.advance history x), fine.hit q' (fine.advance history x)) := by
  rw [← C.advance_eq, C.mass_eq, C.hit_eq]

theorem reached_image_eq {q q' : Node} (history : History G q q') (K : Set (X q)) :
    (quotient.advance history) '' ((C.encode q) '' K) =
      (C.encode q') '' ((fine.advance history) '' K) := by
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr' fun x => (C.advance_eq history x).symm

variable [∀ q request, Fintype (G.Report q request)]

/-- The root readout acts on the same state at every report branch. -/
theorem unconditional_hit_eq {q : Node} (policy : Policy G q) (x : X q) :
    quotient.policyHit policy (C.encode q x) = fine.policyHit policy x := by
  induction policy with
  | stop q => exact C.hit_eq q x
  | ask request children ih =>
      rw [Model.policyHit, Model.policyHit]
      refine Finset.sum_congr rfl fun report _ => ?_
      rw [← C.update_eq, ih]

/-- The exact answer and its availability are both preserved. -/
theorem conditional_hit_eq {q q' : Node} (history : History G q q') (policy : Policy G q')
    (x : X q) :
    quotient.conditionalHit history policy (C.encode q x) =
      fine.conditionalHit history policy x := by
  simp only [Model.conditionalHit, ← C.advance_eq, C.mass_eq, C.unconditional_hit_eq]

/-- Equality of attainable values gives the same sharp upper and lower bounds
whenever the bounds are defined. -/
theorem unconditional_values_eq {q : Node} (policy : Policy G q) (K : Set (X q)) :
    (quotient.policyHit policy) '' ((C.encode q) '' K) = (fine.policyHit policy) '' K := by
  rw [Set.image_image]
  exact Set.image_congr' (C.unconditional_hit_eq policy)

theorem conditional_values_eq {q q' : Node} (history : History G q q') (policy : Policy G q')
    (K : Set (X q)) :
    quotient.conditionalValues history policy ((C.encode q) '' K) =
      fine.conditionalValues history policy K := by
  unfold Model.conditionalValues
  rw [Set.image_image, Set.image_congr' (C.conditional_hit_eq history policy)]

end Aggregation

namespace Weights

variable {A B E : Type*}

/-- Evaluate a row on an unnormalized finite column. -/
def readout [Fintype A] (row : A → ℚ) : (A → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ i, row i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ i, row i * (c * x i)) = c * ∑ i, row i * x i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm (row i) c (x i)

@[simp] theorem readout_apply [Fintype A] (row x : A → ℚ) :
    readout row x = ∑ i, row i * x i := rfl

/-- Carry each coordinate to one destination, or discard it. -/
noncomputable def transport [Fintype A] (route : A → Option B) : (A → ℚ) →ₗ[ℚ] (B → ℚ) := by
  classical
  exact LinearMap.pi fun j => readout fun i => if route i = some j then 1 else 0

open Classical in
@[simp] theorem transport_apply [Fintype A] (route : A → Option B) (x : A → ℚ) (j : B) :
    transport route x j = ∑ i, if route i = some j then x i else 0 := by
  change (∑ i, (if route i = some j then 1 else 0) * x i) = _
  exact Finset.sum_congr rfl fun i _ => by split <;> simp_all

theorem readout_transport [Fintype A] [Fintype B] (route : A → Option B) (row : B → ℚ)
    (x : A → ℚ) :
    readout row (transport route x) = readout (fun i => (route i).elim 0 row) x := by
  classical
  simp only [readout_apply, transport_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases route i with
  | none => simp
  | some j =>
      simp only [Option.elim_some]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Ne.symm hkj]
      · simp

theorem transport_id [Fintype A] (x : A → ℚ) :
    transport some x = x := by
  classical
  funext j
  simp

theorem transport_comp [Fintype A] [Fintype B] (first : A → Option B)
    (second : B → Option E) (x : A → ℚ) :
    transport second (transport first x) =
      transport (fun i => (first i).bind second) x := by
  classical
  funext j
  change readout (fun k => if second k = some j then 1 else 0) (transport first x) =
    readout (fun i => if (first i).bind second = some j then 1 else 0) x
  rw [readout_transport]
  apply congrArg (fun row => readout row x)
  funext i
  cases first i <;> simp

theorem transport_nonneg [Fintype A] (route : A → Option B) {x : A → ℚ}
    (nonneg : ∀ i, 0 ≤ x i) (j : B) : 0 ≤ transport route x j := by
  classical
  rw [transport_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  split
  · exact nonneg i
  · exact le_rfl

/-- A unit point mass. -/
def point [DecidableEq A] (a : A) : A → ℚ := fun i => if i = a then 1 else 0

theorem readout_point [Fintype A] [DecidableEq A] (row : A → ℚ) (a : A) :
    readout row (point a) = row a := by
  simp [point, mul_ite]

theorem transport_point [Fintype A] [DecidableEq A] [DecidableEq B]
    (route : A → Option B) (i : A) :
    transport route (point i) = (route i).elim 0 point := by
  classical
  funext j
  rw [transport_apply, Finset.sum_eq_single i]
  · cases route i with
    | none => simp
    | some b => by_cases h : b = j <;> simp [point, h, eq_comm]
  · intro k _ hki
    simp [point, hki]
  · simp

end Weights

/-- The manifest returns one report and one possibly latent detector bit for a
persistent atom at every admissible request. -/
structure Manifest (G : RequestGraph.{u, v, w} Node) (Atom : Type s) where
  observe : (q : Node) → (request : G.Request q) → Atom → G.Report q request
  detect : (q : Node) → G.Request q → Atom → Bool

namespace Manifest

variable {Atom : Type s} (F : Manifest G Atom)

/-- The hit bit is updated by logical OR, and the atom stays fixed. -/
noncomputable def route (q : Node) (request : G.Request q) (report : G.Report q request)
    (state : Atom × Bool) : Option (Atom × Bool) := by
  classical
  exact if F.observe q request state.1 = report then
    some (state.1, state.2 || F.detect q request state.1)
  else none

/-- The arrival state of one atom along a particular report history. -/
noncomputable def follow (F : Manifest G Atom) :
    {q q' : Node} → History G q q' → Atom × Bool → Option (Atom × Bool)
  | _, _, .nil _, state => some state
  | q, _, .cons request report rest, state =>
      (F.route q request report state).bind (follow F rest)

/-- Execute a report-only policy on one atom, including the incoming hit bit. -/
def finalHit (F : Manifest G Atom) : {q : Node} → Policy G q → Atom × Bool → Bool
  | _, .stop _, state => state.2
  | q, .ask request children, state =>
      finalHit F (children (F.observe q request state.1))
        (state.1, state.2 || F.detect q request state.1)

theorem follow_preserves_atom_and_paid_hit {q q' : Node} (history : History G q q')
    {state arrived : Atom × Bool} (h : F.follow history state = some arrived) :
    arrived.1 = state.1 ∧ (state.2 = true → arrived.2 = true) := by
  classical
  induction history generalizing state with
  | nil =>
      simp only [follow, Option.some.injEq] at h
      subst arrived
      exact ⟨rfl, id⟩
  | cons request report rest ih =>
      rw [follow] at h
      by_cases compatible : F.observe _ request state.1 = report
      · rw [route, if_pos compatible] at h
        obtain ⟨same_atom, paid⟩ := ih h
        exact ⟨same_atom, fun prior => paid (by simp [prior])⟩
      · simp [route, compatible] at h

variable [Fintype Atom]

/-- Introduce new material with no accumulated hit. -/
noncomputable def initial (w : Atom → ℚ) : (Atom × Bool) → ℚ :=
  Weights.transport (fun a => some (a, false)) w

/-- The exact persistent-atom model. -/
noncomputable def fine : Model G (fun _ => (Atom × Bool) → ℚ) where
  mass _ := Weights.readout fun _ => 1
  hit _ := Weights.readout fun state => if state.2 then 1 else 0
  update q request report := Weights.transport (F.route q request report)

theorem mass_initial (q : Node) (w : Atom → ℚ) :
    F.fine.mass q (initial w) = ∑ a, w a := by
  simp only [fine, initial, Weights.readout_transport, Option.elim_some]
  simp

theorem hit_initial (q : Node) (w : Atom → ℚ) :
    F.fine.hit q (initial w) = 0 := by
  simp only [fine, initial, Weights.readout_transport, Option.elim_some]
  simp

theorem advance_eq_transport {q q' : Node} (history : History G q q') (x : (Atom × Bool) → ℚ) :
    F.fine.advance history x = Weights.transport (F.follow history) x := by
  induction history generalizing x with
  | nil => exact (Weights.transport_id x).symm
  | cons request report rest ih =>
      rw [Model.advance, ih]
      change Weights.transport (F.follow rest) (Weights.transport (F.route _ request report) x) =
        _
      exact Weights.transport_comp _ _ _

theorem advance_nonneg {q q' : Node} (history : History G q q') {x : (Atom × Bool) → ℚ}
    (nonneg : ∀ state, 0 ≤ x state) (state : Atom × Bool) :
    0 ≤ F.fine.advance history x state := by
  rw [F.advance_eq_transport]
  exact Weights.transport_nonneg _ nonneg state

theorem prefix_mass_eq_weighted_report {q q' : Node} (history : History G q q')
    (x : (Atom × Bool) → ℚ) :
    F.fine.mass q' (F.fine.advance history x) =
      Weights.readout (fun state => if (F.follow history state).isSome then 1 else 0) x := by
  rw [F.advance_eq_transport]
  simp only [fine, Weights.readout_transport]
  apply congrArg (fun row => Weights.readout row x)
  funext state
  cases F.follow history state <;> rfl

theorem prefix_hit_eq_weighted_paid_hit {q q' : Node} (history : History G q q')
    (x : (Atom × Bool) → ℚ) :
    F.fine.hit q' (F.fine.advance history x) =
      Weights.readout
        (fun state => if ((F.follow history state).map Prod.snd).getD false then 1 else 0) x := by
  rw [F.advance_eq_transport]
  simp only [fine, Weights.readout_transport]
  apply congrArg (fun row => Weights.readout row x)
  funext state
  cases F.follow history state <;> rfl

variable [∀ q request, Fintype (G.Report q request)]

theorem sum_report_mass_eq {q : Node} (request : G.Request q) (x : (Atom × Bool) → ℚ) :
    (∑ report, F.fine.mass (G.next q request report) (F.fine.update q request report x)) =
      F.fine.mass q x := by
  classical
  simp only [fine, Weights.readout_transport]
  simp only [Weights.readout_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun state _ => ?_
  rw [Finset.sum_eq_single (F.observe q request state.1)]
  · simp [route]
  · intro report _ hreport
    simp [route, Ne.symm hreport]
  · simp

/-- The fine-model recursion is the weighted final hit indicator of the actual
deterministic execution on each atom. -/
theorem policy_hit_eq_weighted_final_hit {q : Node} (policy : Policy G q)
    (x : (Atom × Bool) → ℚ) :
    F.fine.policyHit policy x =
      Weights.readout (fun state => if F.finalHit policy state then 1 else 0) x := by
  classical
  induction policy generalizing x with
  | stop => rfl
  | ask request children ih =>
      rw [Model.policyHit]
      simp only [ih]
      simp only [fine, Weights.readout_transport]
      simp only [Weights.readout_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun state _ => ?_
      rw [Finset.sum_eq_single (F.observe _ request state.1)]
      · simp [route, finalHit]
      · intro report _ hreport
        simp [route, Ne.symm hreport]
      · simp

end Manifest

/-- For a fixed dictionary every request is available after every report. -/
def RequestGraph.dictionary (Request : Type v) (Report : Request → Type w) :
    RequestGraph Unit where
  Request _ := Request
  Report _ := Report
  next _ _ _ := ()

namespace Manifest

section Dictionary

variable {Request : Type v} {Report : Request → Type w} {Atom : Type s}
variable (F : Manifest (RequestGraph.dictionary Request Report) Atom)

/-- The complete observation signature of an atom. -/
def observationSignature (a : Atom) : (request : Request) → Report request :=
  fun request => F.observe () request a

/-- The observation and detector signatures together. -/
def jointSignature (a : Atom) : ((request : Request) → Report request) × (Request → Bool) :=
  (F.observationSignature a, fun request => F.detect () request a)

/-- Nonempty classes of the observation partition. -/
def ObservationClass : Type (max v w) := Set.range F.observationSignature

/-- Nonempty classes of the common observation and detector partition. -/
def UnhitClass : Type (max v w) := Set.range F.jointSignature

/-- Before the first hit both signatures are used. Afterwards only observations
can affect report filtering. -/
abbrev SignatureClass := F.UnhitClass ⊕ F.ObservationClass

def forgetDetector (joint : F.UnhitClass) : F.ObservationClass :=
  ⟨joint.val.1, by
    obtain ⟨a, ha⟩ := joint.property
    exact ⟨a, congrArg Prod.fst ha⟩⟩

def signatureClassOf (state : Atom × Bool) : F.SignatureClass :=
  if state.2 then .inr ⟨F.observationSignature state.1, ⟨state.1, rfl⟩⟩
  else .inl ⟨F.jointSignature state.1, ⟨state.1, rfl⟩⟩

private def signatureHit : F.SignatureClass → ℚ
  | .inl _ => 0
  | .inr _ => 1

/-- Report compatibility discards a class or moves its whole mass to one class. -/
noncomputable def signatureRoute (request : Request) (report : Report request) :
    F.SignatureClass → Option F.SignatureClass := by
  classical
  exact fun
    | .inl joint =>
      if joint.val.1 request = report then
        if joint.val.2 request then some (.inr (F.forgetDetector joint)) else some (.inl joint)
      else none
    | .inr obs => if obs.val request = report then some (.inr obs) else none

theorem signature_route_eq (request : Request) (report : Report request) (state : Atom × Bool) :
    (F.route () request report state).map F.signatureClassOf =
      F.signatureRoute request report (F.signatureClassOf state) := by
  classical
  obtain ⟨a, hit⟩ := state
  cases hit <;> cases h : F.detect () request a <;>
    by_cases hreport : F.observe () request a = report <;>
    simp [route, signatureClassOf, signatureRoute, observationSignature, jointSignature,
      forgetDetector, h, hreport] <;> assumption

variable [Fintype Atom]

noncomputable instance : Fintype F.UnhitClass :=
  Fintype.ofFinite (Set.range F.jointSignature)

noncomputable instance : Fintype F.ObservationClass :=
  Fintype.ofFinite (Set.range F.observationSignature)

/-- A coordinate for every realized joint signature before hit and every realized
observation signature after hit. -/
theorem signature_class_card :
    Fintype.card F.SignatureClass = Fintype.card F.UnhitClass + Fintype.card F.ObservationClass :=
  Fintype.card_sum

/-- The weighted signature classes with their deterministic report updates. -/
noncomputable def signatureModel :
    Model (RequestGraph.dictionary Request Report) (fun _ => F.SignatureClass → ℚ) where
  mass _ := Weights.readout fun _ => 1
  hit _ := Weights.readout F.signatureHit
  update _ request report := Weights.transport (F.signatureRoute request report)

/-- The signature partition certifies all premises of the exact continuation theorem. -/
noncomputable def signatureAggregation : Aggregation F.fine F.signatureModel where
  encode _ := Weights.transport fun state => some (F.signatureClassOf state)
  mass_eq := by
    intro q x
    simp only [signatureModel, fine, Weights.readout_transport, Option.elim_some]
  hit_eq := by
    intro q x
    simp only [signatureModel, fine, Weights.readout_transport, Option.elim_some]
    apply congrArg (fun row => Weights.readout row x)
    funext state
    obtain ⟨a, hit⟩ := state
    cases hit <;> rfl
  update_eq := by
    intro q request report x
    cases q
    change Weights.transport (fun state => some (F.signatureClassOf state))
      (Weights.transport (F.route () request report) x) =
      Weights.transport (F.signatureRoute request report)
        (Weights.transport (fun state => some (F.signatureClassOf state)) x)
    rw [Weights.transport_comp, Weights.transport_comp]
    apply congrArg (fun route => Weights.transport route x)
    funext state
    have h := F.signature_route_eq request report state
    cases hr : F.route () request report state <;> simpa [hr] using h

end Dictionary

end Manifest

namespace PaidHitExample

def graph : RequestGraph Unit := RequestGraph.dictionary Bool fun _ => Bool

instance : ∀ q request, Fintype (graph.Report q request) :=
  fun _ _ => inferInstanceAs (Fintype Bool)

/-- The first request gives a constant report and hits the first two atoms. The
second request distinguishes atom 1 from the other atoms and detects nothing. -/
def manifest : Manifest graph (Fin 3) where
  observe _ request atom := request && decide (atom = 1)
  detect _ request atom := !request && decide (atom ≠ 2)

def paidPrefix : History graph () () := .cons false false (.nil ())

def reportFalse : History graph () () := .cons true false (.nil ())

/-- Half the material is at a selected hit location and half at the unhit atom 2. -/
def sourceLaw (hitAt : Fin 3) : Fin 3 → ℚ :=
  (1 / 2 : ℚ) • (Weights.point hitAt + Weights.point 2)

theorem sourceLaw_nonneg (hitAt i : Fin 3) : 0 ≤ sourceLaw hitAt i := by
  change 0 ≤ (1 / 2 : ℚ) * (Weights.point hitAt i + Weights.point (2 : Fin 3) i)
  refine mul_nonneg (by norm_num) (add_nonneg ?_ ?_) <;>
    unfold Weights.point <;> split <;> norm_num

theorem sourceLaw_normalized (hitAt : Fin 3) : ∑ i, sourceLaw hitAt i = 1 := by
  have h : Weights.readout (fun _ : Fin 3 => 1) (sourceLaw hitAt) = 1 := by
    simp only [sourceLaw, map_smul, map_add, Weights.readout_point]
    norm_num [smul_eq_mul]
  simpa only [Weights.readout_apply, one_mul] using h

noncomputable def reached (hitAt : Fin 3) : (Fin 3 × Bool) → ℚ :=
  manifest.fine.advance paidPrefix (Manifest.initial (sourceLaw hitAt))

private theorem first_route (a : Fin 3) (b : Bool) :
    manifest.route () false false (a, b) = some (a, b || decide (a ≠ 2)) := by
  simp [Manifest.route, manifest]

private theorem second_route (a : Fin 3) (b : Bool) :
    manifest.route () true false (a, b) = if a = 1 then none else some (a, b) := by
  by_cases h : a = 1 <;> simp [Manifest.route, manifest, h]

private theorem reached_eq (hitAt : Fin 3) (h : hitAt ≠ 2) :
    reached hitAt =
      (1 / 2 : ℚ) • (Weights.point (hitAt, true) + Weights.point ((2 : Fin 3), false)) := by
  simp only [reached, paidPrefix, Model.advance, Manifest.fine, Manifest.initial, sourceLaw,
    map_smul, map_add, Weights.transport_point, Option.elim_some, first_route, Bool.false_or]
  rw [decide_eq_true h, decide_eq_false (not_not_intro (rfl : (2 : Fin 3) = 2))]

/-- Retain each unhit coordinate and keep just the total mass of all hit coordinates. -/
noncomputable def discardHitLocation : ((Fin 3 × Bool) → ℚ) →ₗ[ℚ] ((Fin 3 ⊕ Unit) → ℚ) :=
  Weights.transport fun state => some (if state.2 then .inr () else .inl state.1)

private theorem left_conditional :
    manifest.fine.conditionalHit reportFalse (.stop ()) (reached 0) = some (1 / 2) := by
  rw [reached_eq 0 (by decide)]
  simp only [reportFalse, Model.conditionalHit, Model.advance, Model.policyHit, Manifest.fine,
    map_smul, map_add, Weights.transport_point, second_route]
  rw [if_neg (show (0 : Fin 3) ≠ 1 by decide), if_neg (show (2 : Fin 3) ≠ 1 by decide)]
  simp only [Option.elim_some, Weights.readout_point]
  norm_num [smul_eq_mul]

private theorem right_conditional :
    manifest.fine.conditionalHit reportFalse (.stop ()) (reached 1) = some 0 := by
  rw [reached_eq 1 (by decide)]
  simp only [reportFalse, Model.conditionalHit, Model.advance, Model.policyHit, Manifest.fine,
    map_smul, map_add, Weights.transport_point, second_route]
  rw [if_neg (show (2 : Fin 3) ≠ 1 by decide)]
  simp only [if_true, Option.elim_none, Option.elim_some, Weights.readout_point]
  norm_num [smul_eq_mul]

/-- The same paid prefix and the same collapsed state admit a report with positive
probability under either law, but its conditional hit probabilities differ. -/
theorem same_summary_different_conditional :
    discardHitLocation (reached 0) = discardHitLocation (reached 1) ∧
      manifest.fine.conditionalHit reportFalse (.stop ()) (reached 0) = some (1 / 2) ∧
      manifest.fine.conditionalHit reportFalse (.stop ()) (reached 1) = some 0 := by
  refine ⟨?_, left_conditional, right_conditional⟩
  rw [reached_eq 0 (by decide), reached_eq 1 (by decide)]
  simp only [discardHitLocation, map_smul, map_add, Weights.transport_point, Option.elim_some]
  rfl

/-- Reinitialize only the bit while keeping each atom. -/
noncomputable def resetHit : ((Fin 3 × Bool) → ℚ) →ₗ[ℚ] ((Fin 3 × Bool) → ℚ) :=
  Weights.transport fun state => some (state.1, false)

theorem resetting_hit_changes_stop :
    manifest.fine.conditionalHit (.nil ()) (.stop ()) (reached 0) = some (1 / 2) ∧
      manifest.fine.conditionalHit (.nil ()) (.stop ()) (resetHit (reached 0)) = some 0 := by
  rw [reached_eq 0 (by decide)]
  simp only [resetHit, Model.conditionalHit, Model.advance, Model.policyHit, Manifest.fine,
    map_smul, map_add, Weights.transport_point, Option.elim_some, Weights.readout_point]
  norm_num [smul_eq_mul]

end PaidHitExample

end Navier.PersistentConditioning.Continuation
