import MinervaOrder.PetriHybrid
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Periodic pilot as a hybrid Petri model

This module gives the exact reference model of `docs/periodic-ode-contract.adoc`
as an instance of `MinervaOrder.PetriNet.Hybrid.Model`.

* The field has `N` periodic cells. A delay of duration `τ` applies `exp(τ A)`.
* The packet moves on the circle `ℝ ⧸ Lℤ` at the fixed velocity. Its stock does
  not change during a delay.
* The net has one place with one token. The release transition consumes the token.
* Release puts the stock into two adjacent cells with barycentric weights and
  removes the packet.

All results use exact real arithmetic. They do not refer to floating evaluation,
to RustFFT, or to the generated Rust model. The exponential facts are proved
here again because `Navier.Transport.Flow` is outside the semantic boundary.
-/

namespace Navier.Semantics.HybridModel

open scoped NNReal
open MinervaOrder.PetriNet MinervaOrder.PetriNet.Hybrid

noncomputable section

/-! ## Exact periodic flow -/

abbrev Field (N : ℕ) := Fin N → ℝ

/-- Fixed coefficients: right rate `a`, left rate `b`, and packet velocity `v`. -/
structure Coefficients where
  right : ℝ≥0
  left : ℝ≥0
  velocity : ℝ

/-- The conservative periodic generator: `(A q) i = a q (i − 1) + b q (i + 1) − (a + b) q i`. -/
def generator (N : ℕ) (c : Coefficients) : Field N →L[ℝ] Field N :=
  LinearMap.toContinuousLinearMap {
    toFun q i := (c.right : ℝ) * q ((finRotate N).symm i) + (c.left : ℝ) * q (finRotate N i) -
      ((c.right : ℝ) + c.left) * q i
    map_add' q r := by ext i; dsimp; ring
    map_smul' s q := by ext i; dsimp; ring }

theorem generator_apply (N : ℕ) (c : Coefficients) (q : Field N) (i : Fin N) :
    generator N c q i = (c.right : ℝ) * q ((finRotate N).symm i) +
      (c.left : ℝ) * q (finRotate N i) - ((c.right : ℝ) + c.left) * q i := rfl

/-- The total field amount as a continuous linear functional. -/
def mass (N : ℕ) : Field N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun q := ∑ i, q i
    map_add' q r := by simp [Finset.sum_add_distrib]
    map_smul' s q := by simp [Finset.mul_sum] }

theorem mass_apply (N : ℕ) (q : Field N) : mass N q = ∑ i, q i := rfl

theorem generator_mass (N : ℕ) (c : Coefficients) (q : Field N) :
    mass N (generator N c q) = 0 := by
  simp only [mass_apply, generator_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Equiv.sum_comp]
  ring

theorem exponential_add {N : ℕ} (first second : Field N →L[ℝ] Field N)
    (commute : Commute first second) :
    NormedSpace.exp (first + second) = NormedSpace.exp first * NormedSpace.exp second :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) commute
    ((NormedSpace.expSeries_radius_eq_top ℝ (Field N →L[ℝ] Field N)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (Field N →L[ℝ] Field N)).symm ▸ edist_lt_top _ _)

/-- An entrywise nonnegative operator has an entrywise nonnegative exponential. -/
theorem exponential_nonnegative {N : ℕ} (operator : Field N →L[ℝ] Field N)
    (positive : ∀ q, (∀ i, 0 ≤ q i) → ∀ i, 0 ≤ operator q i)
    (q : Field N) (nonnegative : ∀ i, 0 ≤ q i) :
    ∀ i, 0 ≤ (NormedSpace.exp operator) q i := by
  have powers : ∀ k : ℕ, ∀ i, 0 ≤ (operator ^ k) q i := by
    intro k
    induction k with
    | zero => exact nonnegative
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact positive _ ih
  intro i
  let evaluation := (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.apply ℝ (Field N) q)
  rw [NormedSpace.exp_eq_tsum ℝ]
  change 0 ≤ evaluation (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • operator ^ k)
  rw [evaluation.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) operator)]
  apply tsum_nonneg
  intro k
  change 0 ≤ (k.factorial : ℝ)⁻¹ * (operator ^ k) q i
  exact mul_nonneg (by positivity) (powers k i)

/-- A functional that the operator annihilates is constant under its exponential. -/
theorem exponential_preserves {N : ℕ} (operator : Field N →L[ℝ] Field N)
    (observe : Field N →L[ℝ] ℝ) (q : Field N)
    (annihilates : ∀ r, observe (operator r) = 0) :
    observe ((NormedSpace.exp operator) q) = observe q := by
  let evaluation := observe.comp (ContinuousLinearMap.apply ℝ (Field N) q)
  have powers : ∀ k : ℕ, evaluation (operator ^ (k + 1)) = 0 := by
    intro k
    change observe ((operator ^ (k + 1)) q) = 0
    rw [pow_succ', mul_apply_eq_comp, annihilates]
  rw [NormedSpace.exp_eq_tsum ℝ]
  change evaluation (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • operator ^ k) = observe q
  rw [evaluation.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) operator)]
  rw [tsum_eq_single 0]
  · simp [evaluation]
  · intro k nonzero
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
    rw [map_smul, powers]
    simp

/-- The exact field flow `exp(τ A)`. -/
def flow (N : ℕ) (c : Coefficients) (duration : ℝ≥0) : Field N →L[ℝ] Field N :=
  NormedSpace.exp ((duration : ℝ) • generator N c)

theorem flow_zero (N : ℕ) (c : Coefficients) : flow N c 0 = 1 := by
  simp [flow]

theorem flow_add (N : ℕ) (c : Coefficients) (first second : ℝ≥0) :
    flow N c (first + second) = flow N c second * flow N c first := by
  have commute : Commute ((second : ℝ) • generator N c) ((first : ℝ) • generator N c) :=
    ((Commute.refl (generator N c)).smul_left _).smul_right _
  rw [flow, NNReal.coe_add, add_smul, add_comm, exponential_add _ _ commute]
  rfl

theorem flow_mass (N : ℕ) (c : Coefficients) (duration : ℝ≥0) (q : Field N) :
    ∑ i, flow N c duration q i = ∑ i, q i :=
  exponential_preserves _ (mass N) q fun r => by
    change mass N ((duration : ℝ) • generator N c r) = 0
    rw [map_smul, generator_mass, smul_zero]

/-- The generator has a negative diagonal. The shifted operator `τ A + τ (a + b) I` is
entrywise nonnegative, and the scalar part commutes with it. -/
theorem flow_nonnegative (N : ℕ) (c : Coefficients) (duration : ℝ≥0) (q : Field N)
    (nonnegative : ∀ i, 0 ≤ q i) : ∀ i, 0 ≤ flow N c duration q i := by
  let outgoing : ℝ := duration * ((c.right : ℝ) + c.left)
  let incoming := (duration : ℝ) • generator N c + outgoing • 1
  have positive (r : Field N) (admitted : ∀ i, 0 ≤ r i) : ∀ i, 0 ≤ incoming r i := by
    intro i
    change 0 ≤ (duration : ℝ) * generator N c r i + outgoing * r i
    rw [generator_apply]
    have shifted : (duration : ℝ) * ((c.right : ℝ) * r ((finRotate N).symm i) +
        (c.left : ℝ) * r (finRotate N i) - ((c.right : ℝ) + c.left) * r i) + outgoing * r i =
        (duration : ℝ) * ((c.right : ℝ) * r ((finRotate N).symm i) +
          (c.left : ℝ) * r (finRotate N i)) := by
      dsimp [outgoing]
      ring
    rw [shifted]
    exact mul_nonneg duration.property
      (add_nonneg (mul_nonneg c.right.property (admitted _))
        (mul_nonneg c.left.property (admitted _)))
  have exponent : (duration : ℝ) • generator N c = (-outgoing) • 1 + incoming := by
    dsimp [incoming]
    module
  have commute : Commute ((-outgoing) • (1 : Field N →L[ℝ] Field N)) incoming :=
    (Commute.one_left incoming).smul_left _
  have scalar : NormedSpace.exp ((-outgoing) • (1 : Field N →L[ℝ] Field N)) =
      Real.exp (-outgoing) • (1 : Field N →L[ℝ] Field N) := by
    simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
      (NormedSpace.algebraMap_exp_comm (𝔸 := Field N →L[ℝ] Field N) (-outgoing)).symm
  intro i
  rw [flow, exponent, exponential_add _ _ commute, scalar, smul_mul_assoc, one_mul]
  exact mul_nonneg (Real.exp_pos _).le (exponential_nonnegative incoming positive q nonnegative i)

/-! ## Physical state -/

/-- A neutral packet: a position on the ring of length `L` and a salt stock. -/
structure Packet (L : ℝ) where
  position : AddCircle L
  stock : ℝ

/-- The pilot state: the dissolved field, the optional packet, and the physical time. -/
structure PilotState (N : ℕ) (L : ℝ) where
  field : Field N
  packet : Option (Packet L)
  clock : ℝ≥0

variable {N : ℕ} {L : ℝ}

/-- The packet moves by `v τ` on the circle. The stock does not change. -/
def advect (c : Coefficients) (duration : ℝ≥0) (packet : Packet L) : Packet L where
  position := packet.position + (((duration : ℝ) * c.velocity : ℝ) : AddCircle L)
  stock := packet.stock

/-- The exact delay: `n' = exp(τ A) n`, `x' = x + v τ` modulo `L`, `s' = s`, `t' = t + τ`. -/
def advance (c : Coefficients) (duration : ℝ≥0) (x : PilotState N L) : PilotState N L where
  field := flow N c duration x.field
  packet := x.packet.map (advect c duration)
  clock := x.clock + duration

theorem advect_zero (c : Coefficients) (packet : Packet L) : advect c 0 packet = packet := by
  simp [advect]

theorem advect_add (c : Coefficients) (first second : ℝ≥0) (packet : Packet L) :
    advect c (first + second) packet = advect c second (advect c first packet) := by
  simp only [advect, NNReal.coe_add, add_mul, AddCircle.coe_add, add_assoc]

theorem advance_zero (c : Coefficients) (x : PilotState N L) : advance c 0 x = x := by
  have packet : x.packet.map (advect c 0) = x.packet := by
    cases x.packet <;> simp [advect_zero]
  simp [advance, flow_zero, packet]

theorem advance_add (c : Coefficients) (first second : ℝ≥0) (x : PilotState N L) :
    advance c (first + second) x = advance c second (advance c first x) := by
  have packet : x.packet.map (advect c (first + second)) =
      (x.packet.map (advect c first)).map (advect c second) := by
    cases x.packet <;> simp [advect_add]
  simp only [advance, flow_add, mul_apply_eq_comp, packet, add_assoc]

/-- The packet stock, or zero after release. -/
def stock (x : PilotState N L) : ℝ :=
  match x.packet with
  | some packet => packet.stock
  | none => 0

/-- Total salt: the field amount plus the packet stock. -/
def total (x : PilotState N L) : ℝ := ∑ i, x.field i + stock x

/-- Physical admissibility: a nonnegative field and a nonnegative packet stock. -/
def Valid (x : PilotState N L) : Prop := (∀ i, 0 ≤ x.field i) ∧ 0 ≤ stock x

theorem stock_advance (c : Coefficients) (duration : ℝ≥0) (x : PilotState N L) :
    stock (advance c duration x) = stock x := by
  cases h : x.packet <;> simp [stock, advance, advect, h]

/-! ## Release -/

/-- The packet coordinate in cell units, `z = N r / L`, with the representative `r ∈ [0, L)`. -/
def coordinate (N : ℕ) [Fact (0 < L)] (position : AddCircle L) : ℝ :=
  (N : ℝ) * (AddCircle.equivIco L 0 position : ℝ) / L

/-- Put `(1 − f) s` into cell `ℓ` and `f s` into cell `ℓ + 1` modulo `N`, where
`ℓ = ⌊z⌋` and `f = z − ℓ`. -/
def deposit [NeZero N] [Fact (0 < L)] (field : Field N) (packet : Packet L) : Field N :=
  let z := coordinate N packet.position
  let cell : Fin N := Fin.intCast ⌊z⌋
  field + Pi.single cell ((1 - Int.fract z) * packet.stock) +
    Pi.single (finRotate N cell) (Int.fract z * packet.stock)

/-- The target of the release: the deposited field without the packet, at the same time. -/
def release [NeZero N] [Fact (0 < L)] (x : PilotState N L) (packet : Packet L) :
    PilotState N L where
  field := deposit x.field packet
  packet := none
  clock := x.clock

theorem deposit_mass [NeZero N] [Fact (0 < L)] (field : Field N) (packet : Packet L) :
    ∑ i, deposit field packet i = ∑ i, field i + packet.stock := by
  simp only [deposit, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
    Finset.mem_univ, if_true]
  ring

theorem deposit_nonnegative [NeZero N] [Fact (0 < L)] (field : Field N) (packet : Packet L)
    (nonnegative : ∀ i, 0 ≤ field i) (stock : 0 ≤ packet.stock) :
    ∀ i, 0 ≤ deposit field packet i := by
  intro i
  have lower : 0 ≤ Int.fract (coordinate N packet.position) := Int.fract_nonneg _
  have upper : Int.fract (coordinate N packet.position) < 1 := Int.fract_lt_one _
  have first : 0 ≤ (1 - Int.fract (coordinate N packet.position)) * packet.stock :=
    mul_nonneg (by linarith) stock
  have second : 0 ≤ Int.fract (coordinate N packet.position) * packet.stock :=
    mul_nonneg lower stock
  simp only [deposit, Pi.add_apply, Pi.single_apply]
  refine add_nonneg (add_nonneg (nonnegative i) ?_) ?_ <;> split_ifs
  · exact first
  · exact le_rfl
  · exact second
  · exact le_rfl

/-! ## The hybrid Petri model -/

/-- One place with one token. The release transition consumes the token and produces none. -/
def net : Net (Fin 1) (Fin 1) where
  pre _ _ := 1
  post _ _ := 0
  initial _ := 1

/-- The pilot instance. Flow is always permitted: the pilot has no urgent boundary.
The next slice sets `canFlow` from a dissolution guard. -/
def model (N : ℕ) [NeZero N] (L : ℝ) [Fact (0 < L)] (c : Coefficients) :
    Model (Fin 1) (Fin 1) (PilotState N L) where
  net := net
  valid _ x := Valid x
  guard _ x _ := x.packet.isSome
  reset _ x _ := x.packet.map (release x)
  evolve _ duration x := advance c duration x
  evolve_zero _ x := advance_zero c x
  evolve_add _ first second x := advance_add c first second x
  canFlow _ _ := True

variable [NeZero N] [Fact (0 < L)] (c : Coefficients)

theorem evolve_preserves_total (m : Fin 1 → ℕ) (duration : ℝ≥0) (x : PilotState N L) :
    total ((model N L c).evolve m duration x) = total x := by
  change ∑ i, flow N c duration x.field i + stock (advance c duration x) = total x
  rw [flow_mass, stock_advance]
  rfl

theorem evolve_valid (m : Fin 1 → ℕ) (duration : ℝ≥0) (x : PilotState N L)
    (valid : (model N L c).valid m x) : (model N L c).valid m ((model N L c).evolve m duration x) :=
  ⟨flow_nonnegative N c duration x.field valid.1,
    (stock_advance c duration x).symm ▸ valid.2⟩

theorem reset_preserves_total (m : Fin 1 → ℕ) (a : Fin 1) (x y : PilotState N L)
    (reset : (model N L c).reset m x a = some y) : total y = total x := by
  change x.packet.map (release x) = some y at reset
  cases present : x.packet with
  | none => simp [present] at reset
  | some packet =>
    simp only [present, Option.map_some, Option.some.injEq] at reset
    subst y
    simp only [total, stock, release, present, deposit_mass]
    ring

theorem reset_valid (m : Fin 1 → ℕ) (a : Fin 1) (x y : PilotState N L)
    (valid : (model N L c).valid m x) (reset : (model N L c).reset m x a = some y) :
    (model N L c).valid m y := by
  change x.packet.map (release x) = some y at reset
  obtain ⟨field, packetStock⟩ := valid
  cases present : x.packet with
  | none => simp [present] at reset
  | some packet =>
    simp only [present, Option.map_some, Option.some.injEq] at reset
    subst y
    have nonnegative : 0 ≤ packet.stock := by simpa [stock, present] using packetStock
    exact ⟨deposit_nonnegative x.field packet field nonnegative, by simp [stock, release]⟩

theorem segment_iff (m : Fin 1 → ℕ) (duration : ℝ≥0) (x y : PilotState N L) :
    (model N L c).Segment m duration x y ↔ y = advance c duration x ∧ Valid x := by
  constructor
  · intro segment
    exact ⟨segment.endpoint, segment.source (model N L c)⟩
  · rintro ⟨endpoint, valid⟩
    exact ⟨endpoint, fun time _ => evolve_valid c m time x valid, fun _ _ => trivial⟩

/-- The marking after the release. -/
abbrev spent : Fin 1 → ℕ := fun _ => 0

theorem release_enabled : Enabled net net.initial 0 := fun _ => le_rfl

theorem release_fires : fire net net.initial 0 release_enabled = spent := by
  funext p
  rfl

/-- A valid state with the token and a packet. -/
def loaded (x : PilotState N L) (valid : Valid x) : (model N L c).State :=
  ⟨(net.initial, x), valid⟩

/-- The released state: no token, the deposited field, no packet. -/
def released (x : PilotState N L) (valid : Valid x) (packet : Packet L)
    (present : x.packet = some packet) : (model N L c).State :=
  ⟨(spent, release x packet), reset_valid c net.initial 0 x _ valid (by
    change x.packet.map (release x) = _
    rw [present]
    rfl)⟩

theorem release_action (x : PilotState N L) (valid : Valid x) (packet : Packet L)
    (present : x.packet = some packet) :
    (model N L c).Action (loaded c x valid) 0 (released c x valid packet present) := by
  refine ⟨⟨release_enabled, release_fires.symm⟩, ?_, ?_⟩
  · change x.packet.isSome
    rw [present]
    rfl
  · change x.packet.map (release x) = some (release x packet)
    rw [present]
    rfl

/-- Without the token, no action is possible. The field and packet cannot release again. -/
theorem no_second_release (s t : (model N L c).State) (a : Fin 1) (empty : s.val.1 = spent) :
    ¬(model N L c).Action s a t := by
  rintro ⟨⟨enabled, _⟩, _⟩
  have token : 1 ≤ s.val.1 0 := enabled 0
  rw [empty] at token
  exact Nat.not_succ_le_zero 0 token

theorem released_has_no_action (x : PilotState N L) (valid : Valid x) (packet : Packet L)
    (present : x.packet = some packet) (a : Fin 1) (t : (model N L c).State) :
    ¬(model N L c).Action (released c x valid packet present) a t :=
  no_second_release c _ t a rfl

/-- Two consecutive delays have the same endpoints as one delay of the summed duration. -/
theorem delays_merge_iff (u v : PositiveDuration) (w : List (Label (Fin 1)))
    (s t : (model N L c).State) :
    (model N L c).system.Path (.delay u :: .delay v :: w) s t ↔
      (model N L c).system.Path (.delay ⟨u.val + v.val, add_pos u.property v.property⟩ :: w) s t := by
  constructor
  · intro path
    cases path with
    | cons first rest =>
      cases rest with
      | cons second tail =>
        obtain ⟨firstMarking, firstSegment⟩ := first
        obtain ⟨secondMarking, secondSegment⟩ := second
        refine .cons ⟨secondMarking.trans firstMarking, ?_⟩ tail
        have endpoint := firstSegment.endpoint
        rw [firstMarking] at secondSegment
        rw [endpoint] at secondSegment
        exact ((model N L c).segment_add_iff _ u.val v.val _ _).mpr
          ⟨endpoint ▸ firstSegment, secondSegment⟩
  · intro path
    cases path with
    | @cons _ _ q _ _ step tail =>
      obtain ⟨marking, segment⟩ := step
      obtain ⟨first, second⟩ := ((model N L c).segment_add_iff _ u.val v.val _ _).mp segment
      let middle : (model N L c).State :=
        ⟨(s.val.1, (model N L c).evolve s.val.1 u.val s.val.2), first.target (model N L c)⟩
      exact .cons (q := middle) ⟨rfl, first⟩ (.cons ⟨marking, second⟩ tail)

/-- From a valid packet state, delay `u`, delay `v`, then release. The endpoint equals the
endpoint of one delay `u + v` followed by the release. -/
theorem path_two_delays_then_release (x : PilotState N L) (valid : Valid x) (packet : Packet L)
    (present : x.packet = some packet) (u v : PositiveDuration) :
    ∃ t : (model N L c).State,
      t.val = (spent, release (advance c (u.val + v.val) x) (advect c (u.val + v.val) packet)) ∧
      (model N L c).system.Path [.delay u, .delay v, .action 0] (loaded c x valid) t ∧
      (model N L c).system.Path
        [.delay ⟨u.val + v.val, add_pos u.property v.property⟩, .action 0] (loaded c x valid) t := by
  let y := advance c (u.val + v.val) x
  have validY : Valid y := evolve_valid c net.initial _ x valid
  have presentY : y.packet = some (advect c (u.val + v.val) packet) := by
    simp [y, advance, present]
  let t := released c y validY _ presentY
  have single : (model N L c).system.Path
      [.delay ⟨u.val + v.val, add_pos u.property v.property⟩, .action 0] (loaded c x valid) t :=
    .cons (q := loaded c y validY) ⟨rfl, (segment_iff c _ _ _ _).mpr ⟨rfl, valid⟩⟩
      (.cons (release_action c y validY _ presentY) (.nil _))
  exact ⟨t, rfl, (delays_merge_iff c u v _ _ _).mpr single, single⟩

end

end Navier.Semantics.HybridModel

/-- info: 'Navier.Semantics.HybridModel.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.model
/-- info: 'Navier.Semantics.HybridModel.flow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.flow_add
/-- info: 'Navier.Semantics.HybridModel.flow_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.flow_mass
/-- info: 'Navier.Semantics.HybridModel.flow_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.flow_nonnegative
/-- info: 'Navier.Semantics.HybridModel.evolve_preserves_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.evolve_preserves_total
/-- info: 'Navier.Semantics.HybridModel.evolve_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.evolve_valid
/-- info: 'Navier.Semantics.HybridModel.reset_preserves_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.reset_preserves_total
/-- info: 'Navier.Semantics.HybridModel.reset_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.reset_valid
/-- info: 'Navier.Semantics.HybridModel.segment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.segment_iff
/-- info: 'Navier.Semantics.HybridModel.release_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.release_action
/-- info: 'Navier.Semantics.HybridModel.no_second_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.no_second_release
/-- info: 'Navier.Semantics.HybridModel.released_has_no_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.released_has_no_action
/-- info: 'Navier.Semantics.HybridModel.delays_merge_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.delays_merge_iff
/-- info: 'Navier.Semantics.HybridModel.path_two_delays_then_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.path_two_delays_then_release
/-- info: 'Navier.Semantics.HybridModel.generator_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.generator_mass
/-- info: 'Navier.Semantics.HybridModel.exponential_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.exponential_add
/-- info: 'Navier.Semantics.HybridModel.exponential_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.exponential_nonnegative
/-- info: 'Navier.Semantics.HybridModel.exponential_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.exponential_preserves
/-- info: 'Navier.Semantics.HybridModel.flow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.flow_zero
/-- info: 'Navier.Semantics.HybridModel.advect_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.advect_zero
/-- info: 'Navier.Semantics.HybridModel.advect_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.advect_add
/-- info: 'Navier.Semantics.HybridModel.advance_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.advance_zero
/-- info: 'Navier.Semantics.HybridModel.advance_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.advance_add
/-- info: 'Navier.Semantics.HybridModel.stock_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.stock_advance
/-- info: 'Navier.Semantics.HybridModel.deposit_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.deposit_mass
/-- info: 'Navier.Semantics.HybridModel.deposit_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.deposit_nonnegative
/-- info: 'Navier.Semantics.HybridModel.release_enabled' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.release_enabled
/-- info: 'Navier.Semantics.HybridModel.release_fires' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.HybridModel.release_fires
