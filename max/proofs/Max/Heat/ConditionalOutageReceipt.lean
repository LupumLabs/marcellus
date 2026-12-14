import Max.Heat.OutageReceipt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outage receipts with a shared finite failure environment

The register fixes a rational law for the environment and the part of that draw
visible to the exterior. Private draws on the two sides are independent conditional
on the environment. The exterior's conditional wiring law, including its private
failures, must agree at all environment states with the same visible value.
-/

namespace Max.ConditionalOutageReceipt

open Finset
open scoped BigOperators
set_option autoImplicit false

/-- An exact finite probability distribution. -/
@[ext] structure Law (A : Type*) [Fintype A] where
  mass : A → ℚ
  nonneg : ∀ a, 0 ≤ mass a
  normalized : ∑ a, mass a = 1

namespace Law

variable {A B : Type*} [Fintype A] [Fintype B]

def point [DecidableEq A] (a : A) : Law A where
  mass x := if x = a then 1 else 0
  nonneg x := by split <;> norm_num
  normalized := by simp

def expect (μ : Law A) (f : A → ℚ) : ℚ :=
  ∑ a, μ.mass a * f a

/-- Sample the environment once, then sample its registered conditional law. -/
def mix (ρ : Law A) (μ : A → Law B) : Law B where
  mass b := ∑ a, ρ.mass a * (μ a).mass b
  nonneg b := sum_nonneg fun a _ => mul_nonneg (ρ.nonneg a) ((μ a).nonneg b)
  normalized := by
    rw [sum_comm]
    simp only [← mul_sum, Law.normalized, mul_one]

def product (μ : Law A) (η : Law B) : Law (A × B) where
  mass s := μ.mass s.1 * η.mass s.2
  nonneg s := mul_nonneg (μ.nonneg s.1) (η.nonneg s.2)
  normalized := by
    simp only [Fintype.sum_prod_type, ← mul_sum, η.normalized, mul_one, μ.normalized]

/-- Apply a deterministic state map to a private or shared draw. -/
def map [DecidableEq B] (μ : Law A) (f : A → B) : Law B where
  mass b := ∑ a, if f a = b then μ.mass a else 0
  nonneg b := sum_nonneg fun a _ => by split <;> simp [μ.nonneg]
  normalized := by
    rw [sum_comm]
    simp [μ.normalized]

theorem expect_mix (ρ : Law A) (μ : A → Law B) (f : B → ℚ) :
    (ρ.mix μ).expect f = ρ.expect (fun a => (μ a).expect f) := by
  unfold expect mix
  simp only [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem expect_product (μ : Law A) (η : Law B) (f : A × B → ℚ) :
    (μ.product η).expect f = μ.expect (fun a => η.expect (fun b => f (a, b))) := by
  simp only [expect, product, Fintype.sum_prod_type, mul_sum, mul_assoc]

end Law

variable {Z C P Q : Type*} [Fintype Z] [Fintype C] [Fintype P] [Fintype Q]

/-- The row published by the register for completion `q`, applied to a mass vector.
The vector need not be normalized when it is one visible fiber of a joint law. -/
def response (row : Q → P → ℚ) (mass : P → ℚ) (q : Q) : ℚ :=
  ∑ p, mass p * row q p

/-- First take the independent product *inside* each shared draw. -/
def sharedJoint (ρ : Law Z) (visible : Z → C) (μ : Z → Law P) (κ : C → Law Q) :
    Law (Q × P) :=
  ρ.mix fun z => (κ (visible z)).product (μ z)

def service (row : Q → P → ℚ) (ρ : Law Z) (visible : Z → C) (μ : Z → Law P)
    (κ : C → Law Q) : ℚ :=
  ∑ z, ρ.mass z * ∑ q, (κ (visible z)).mass q * response row (μ z).mass q

omit [Fintype C] in
theorem service_eq_joint (row : Q → P → ℚ) (ρ : Law Z) (visible : Z → C)
    (μ : Z → Law P) (κ : C → Law Q) :
    service row ρ visible μ κ =
      (sharedJoint ρ visible μ κ).expect (fun s => row s.1 s.2) := by
  simp only [sharedJoint, Law.expect_mix, Law.expect_product]
  rfl

variable [DecidableEq C]

/-- Joint mass of a visible value and a patch state, before choosing an exterior. -/
def visibleMass (ρ : Law Z) (visible : Z → C) (μ : Z → Law P) (c : C) (p : P) : ℚ :=
  ∑ z with visible z = c, ρ.mass z * (μ z).mass p

/-- The unnormalized contribution of one visible value to one deterministic query. -/
def visibleResponse (row : Q → P → ℚ) (ρ : Law Z) (visible : Z → C) (μ : Z → Law P)
    (c : C) (q : Q) : ℚ :=
  ∑ z with visible z = c, ρ.mass z * response row (μ z).mass q

omit [Fintype C] [Fintype Q] in
theorem response_visibleMass (row : Q → P → ℚ) (ρ : Law Z) (visible : Z → C)
    (μ : Z → Law P) (c : C) (q : Q) :
    response row (visibleMass ρ visible μ c) q = visibleResponse row ρ visible μ c q := by
  simp only [visibleResponse, response, visibleMass, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem service_eq_visibleResponse (row : Q → P → ℚ) (ρ : Law Z) (visible : Z → C)
    (μ : Z → Law P) (κ : C → Law Q) :
    service row ρ visible μ κ =
      ∑ c, ∑ q, (κ c).mass q * visibleResponse row ρ visible μ c q := by
  unfold service visibleResponse
  symm
  calc
    _ = ∑ c, ∑ z with visible z = c,
          ρ.mass z * ∑ q, (κ c).mass q * response row (μ z).mass q := by
        apply sum_congr rfl
        intro c _
        simp only [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro z _
        apply sum_congr rfl
        intro q _
        ring
    _ = _ := by
      simp only [sum_filter]
      rw [sum_comm]
      simp

omit [Fintype Q] in
private theorem response_neutral (row : Q → P → ℚ) (neutral : Q)
    (h : ∀ p, row neutral p = 1) (μ : Law P) : response row μ.mass neutral = 1 := by
  simp only [response, h, mul_one, μ.normalized]

variable [DecidableEq Q]

/-- The exterior makes one deterministic choice at each visible value. -/
theorem service_deterministic (row : Q → P → ℚ) (ρ : Law Z) (visible : Z → C)
    (μ : Z → Law P) (query : C → Q) :
    service row ρ visible μ (fun c => Law.point (query c)) =
      ∑ c, visibleResponse row ρ visible μ c (query c) := by
  rw [service_eq_visibleResponse]
  simp [Law.point, ite_mul]

/-- A single visible cell can be tested by fully wiring every other cell. -/
theorem service_switch_sub (row : Q → P → ℚ) (ρ : Law Z) (visible : Z → C)
    (μ : Z → Law P) (c : C) (q neutral : Q) :
    service row ρ visible μ (fun c' => Law.point (if c' = c then q else neutral)) -
        service row ρ visible μ (fun _ => Law.point neutral) =
      visibleResponse row ρ visible μ c q - visibleResponse row ρ visible μ c neutral := by
  rw [service_deterministic, service_deterministic, ← sum_sub_distrib, sum_eq_single c]
  · simp
  · intro b _ h
    simp [h]
  · simp

/-- Exact characterization for arbitrary independent private exterior randomization,
including the deterministic choices on individual visible cells. The neutral row
is the all-wired query, whose success probability is one for every patch. -/
theorem service_eq_iff_visibleResponses (row : Q → P → ℚ) (neutral : Q)
    (hneut : ∀ p, row neutral p = 1) (ρ : Law Z) (visible : Z → C)
    (μ ν : Z → Law P) :
    (∀ κ : C → Law Q, service row ρ visible μ κ = service row ρ visible ν κ) ↔
      ∀ c q, visibleResponse row ρ visible μ c q = visibleResponse row ρ visible ν c q := by
  constructor
  · intro equal c q
    have hswitch := service_switch_sub row ρ visible μ c q neutral
    rw [equal, equal, service_switch_sub] at hswitch
    have hbase : visibleResponse row ρ visible μ c neutral =
        visibleResponse row ρ visible ν c neutral := by
      simp only [visibleResponse, response_neutral row neutral hneut]
    linarith
  · intro equal κ
    simp_rw [service_eq_visibleResponse, equal]

/-- If the registered rows distinguish mass vectors, two patches agree on all
visible-dependent completions exactly when their joint patch/visible masses
agree. Hidden refinements of a visible value need no fields. -/
theorem service_eq_iff_visibleMass (row : Q → P → ℚ) (neutral : Q)
    (hneut : ∀ p, row neutral p = 1)
    (separates : Function.Injective (response row)) (ρ : Law Z) (visible : Z → C)
    (μ ν : Z → Law P) :
    (∀ κ : C → Law Q, service row ρ visible μ κ = service row ρ visible ν κ) ↔
      ∀ c, visibleMass ρ visible μ c = visibleMass ρ visible ν c := by
  rw [service_eq_iff_visibleResponses row neutral hneut]
  simp_rw [← response_visibleMass]
  exact ⟨fun h c => separates (funext (h c)),
    fun h c q => congrArg (fun m => response row m q) (h c)⟩

/-- For a fully visible environment only its positive-mass states carry information. -/
theorem service_eq_iff_positiveState (row : Q → P → ℚ) (neutral : Q)
    (hneut : ∀ p, row neutral p = 1)
    (separates : Function.Injective (response row)) [DecidableEq Z]
    (ρ : Law Z) (μ ν : Z → Law P) :
    (∀ κ : Z → Law Q, service row ρ id μ κ = service row ρ id ν κ) ↔
      ∀ z, 0 < ρ.mass z → μ z = ν z := by
  rw [service_eq_iff_visibleMass row neutral hneut separates]
  constructor
  · intro h z hz
    apply Law.ext
    funext p
    have hp := congrFun (h z) p
    simp only [visibleMass, id_eq, sum_filter, sum_ite_eq', mem_univ, if_true] at hp
    exact mul_left_cancel₀ hz.ne' hp
  · intro h z
    funext p
    simp only [visibleMass, id_eq, sum_filter, sum_ite_eq', mem_univ, if_true]
    by_cases hz : ρ.mass z = 0
    · simp [hz]
    · rw [h z (lt_of_le_of_ne (ρ.nonneg z) (Ne.symm hz))]

section Physical

variable {T : Type*} [Fintype (OutageReceipt.Partition T)] [DecidableEq (OutageReceipt.Partition T)]
variable {V W U E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- Form the probability law by summing authenticated retained-edge masks that
induce the same labeled partition. -/
noncomputable def graphLaw (G : OutageReceipt.EdgeRegister T V E) (p : E → ℚ)
    (bounds : ∀ e, 0 ≤ p e ∧ p e ≤ 1) : Law (OutageReceipt.Partition T) where
  mass := OutageReceipt.terminalMass G p
  nonneg := OutageReceipt.terminalMass_nonneg G bounds
  normalized := OutageReceipt.sum_terminalMass G p

omit [Fintype C] [DecidableEq C] [DecidableEq (OutageReceipt.Partition T)] in
open Classical in
/-- The same environment draw indexes both sets of edge retentions. The
exterior supplies its induced terminal law at each visible value. Equality
of those laws within each fiber certifies the mixed receipt against actual
glued reachability with the original state-specific mask weights. -/
theorem graph_service_eq_glued (ρ : Law Z) (visible : Z → C)
    (G : OutageReceipt.EdgeRegister T V E) (H : OutageReceipt.EdgeRegister T W F)
    (p : Z → E → ℚ) (q : Z → F → ℚ) (hp : ∀ z e, 0 ≤ p z e ∧ p z e ≤ 1)
    (hq : ∀ z e, 0 ≤ q z e ∧ q z e ≤ 1) (κ : C → Law (OutageReceipt.Partition T))
    (hκ : ∀ z, graphLaw H (q z) (hq z) = κ (visible z))
    (g : OutageReceipt.BoundaryGluing G.terminal H.terminal U) :
    service OutageReceipt.wiringIndicator ρ visible (fun z => graphLaw G (p z) (hp z)) κ =
      ∑ z, ρ.mass z * ∑ outside : Finset F, ∑ inside : Finset E,
        OutageReceipt.maskWeight (q z) outside * OutageReceipt.maskWeight (p z) inside *
          (if ∀ a b, (g.graph (G.retained inside) (H.retained outside)).Reachable
            (g.left (G.terminal a)) (g.left (G.terminal b)) then 1 else 0) := by
  unfold service
  apply sum_congr rfl
  intro z _
  rw [← hκ z]
  exact congrArg (ρ.mass z * ·) (OutageReceipt.independentResponse_eq_glued G H (p z) (q z) g)

/-- For physical joins on any finite registered boundary, the exact response
table is the ordinary wiring transform of each visible joint mass. -/
theorem wiringService_eq_iff (ρ : Law Z) (visible : Z → C)
    (μ ν : Z → Law (OutageReceipt.Partition T)) :
    (∀ κ : C → Law (OutageReceipt.Partition T),
      service OutageReceipt.wiringIndicator ρ visible μ κ =
        service OutageReceipt.wiringIndicator ρ visible ν κ) ↔
      ∀ c σ, OutageReceipt.lawResponse (visibleMass ρ visible μ c) σ =
        OutageReceipt.lawResponse (visibleMass ρ visible ν c) σ := by
  change _ ↔ ∀ c σ,
    response OutageReceipt.wiringIndicator (visibleMass ρ visible μ c) σ =
      response OutageReceipt.wiringIndicator (visibleMass ρ visible ν c) σ
  simp_rw [response_visibleMass]
  apply service_eq_iff_visibleResponses _ ⊤
  intro π
  simp [OutageReceipt.wiringIndicator, OutageReceipt.wiringSuccess]

end Physical

namespace TwoTerminal

/-- One retained edge on the two registered labels gives either the indiscrete
partition or the discrete partition. -/
@[implicit_reducible] def partition (connected : Bool) : OutageReceipt.Partition Bool :=
  if connected then ⊤ else ⊥

theorem partition_surjective : Function.Surjective partition := by
  intro s
  by_cases connected : s true false
  · refine ⟨true, (Setoid.eq_top_iff.mpr ?_).symm⟩
    intro x y
    cases x <;> cases y
    · exact s.refl' _
    · exact s.symm' connected
    · exact connected
    · exact s.refl' _
  · refine ⟨false, le_antisymm bot_le ?_⟩
    intro x y related
    cases x <;> cases y
    · rfl
    · exact (connected (s.symm' related)).elim
    · exact (connected related).elim
    · rfl

/-- The labeled graph is fixed while all the conditional retentions vary. -/
def edgeRegister : OutageReceipt.EdgeRegister Bool Bool Unit where
  terminal := Function.Embedding.refl Bool
  ends _ := (false, true)

private theorem empty_edge_partition :
    edgeRegister.partition ∅ = (⊥ : Setoid Bool) := by
  apply Setoid.ext
  change ∀ {x y : Bool}, (edgeRegister.retained ∅).Reachable x y ↔ x = y
  decide +kernel

private theorem retained_edge_partition :
    edgeRegister.partition {()} = (⊤ : Setoid Bool) := by
  apply Setoid.eq_top_iff.mpr
  change ∀ x y : Bool, (edgeRegister.retained {()}).Reachable x y
  decide +kernel

/-- A parallel exterior or patch connection suffices on these two labels. -/
def row (q p : Bool) : ℚ := if q || p then 1 else 0

theorem row_eq_wiringIndicator (q p : Bool) :
    row q p = OutageReceipt.wiringIndicator (partition q) (partition p) := by
  have different : (⊥ : Setoid Bool) ≠ ⊤ := by
    intro h
    have impossible : false = true := Setoid.eq_top_iff.mp h false true
    contradiction
  cases q <;> cases p <;>
    simp [row, partition, OutageReceipt.wiringIndicator, OutageReceipt.wiringSuccess, different]

theorem row_separates : Function.Injective (response row) := by
  intro μ ν h
  have bottom := congrFun h false
  have top := congrFun h true
  simp [response, row] at bottom top
  funext b
  cases b <;> linarith

/-- One-edge conditional retention with rational endpoints admitted. -/
def bernoulli (p : ℚ) (lower : 0 ≤ p) (upper : p ≤ 1) : Law Bool where
  mass b := if b then p else 1 - p
  nonneg b := by cases b <;> simp [lower, upper]
  normalized := by simp

open Classical in
/-- The binary law used in the lower bound and controls is the exact physical
terminal law of this fixed graph after decoding its two partition names. -/
theorem bernoulli_eq_graphLaw [Fintype (Setoid Bool)] (p : ℚ) (lo : 0 ≤ p) (hi : p ≤ 1) :
    (bernoulli p lo hi).map partition = graphLaw edgeRegister (fun _ => p) (fun _ => ⟨lo, hi⟩) := by
  apply Law.ext
  funext π
  have allMasks : (Finset.univ : Finset (Finset Unit)) = {∅, {()}} := by decide +kernel
  simp [Law.map, graphLaw, OutageReceipt.terminalMass, Finset.sum_filter, allMasks,
    empty_edge_partition, retained_edge_partition, OutageReceipt.maskWeight, partition, bernoulli,
    add_comm]

/-- Every positive-mass conditional one-edge law can be distinguished by a
physical completion. -/
theorem service_eq_iff [DecidableEq Z] (ρ : Law Z) (μ ν : Z → Law Bool) :
    (∀ κ : Z → Law Bool, service row ρ id μ κ = service row ρ id ν κ) ↔
      ∀ z, 0 < ρ.mass z → μ z = ν z :=
  service_eq_iff_positiveState row true (fun _ => rfl) row_separates ρ μ ν

/-- One rational field per state is sufficient. It is the retention of the
same labeled edge, measured separately in each registered environment. -/
def connectedFields (Z : Type*) : (Z → Bool → ℚ) →ₗ[ℚ] (Z → ℚ) where
  toFun m z := m z true
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem connectedFields_sufficient [DecidableEq Z] (ρ : Law Z) (μ ν : Z → Law Bool)
    (same : connectedFields Z (fun z => (μ z).mass) =
      connectedFields Z (fun z => (ν z).mass)) :
    ∀ κ : Z → Law Bool, service row ρ id μ κ = service row ρ id ν κ := by
  apply (service_eq_iff ρ μ ν).mpr
  intro z _
  have retained : (μ z).mass true = (ν z).mass true := congrFun same z
  have a := (μ z).normalized
  have b := (ν z).normalized
  rw [Fintype.sum_bool] at a b
  apply Law.ext
  funext state
  cases state <;> linarith

/-- A fixed one-edge topology with strictly interior conditional retentions. -/
def oneEdge {Z : Type*} (p : Z → Set.Ioo (0 : ℚ) 1) (z : Z) : Law Bool :=
  bernoulli (p z).val (p z).property.1.le (p z).property.2.le

private def tangent (Z : Type*) : (Z → ℚ) →ₗ[ℚ] (Z → Bool → ℚ) where
  toFun v z b := if b then v z else -v z
  map_add' u v := by funext z b; cases b <;> simp [add_comm]
  map_smul' r u := by funext z b; cases b <;> simp

/-- Sharp linear field lower bound over the *attainable* laws of a fixed
one-edge graph. Every state has positive prior mass. A decoder can be
arbitrary, but its rational linear summary is fixed before the conditional
retentions arrive. Any summary that decides every completion needs at least
as many fields as there are environment states. -/
theorem positiveState_field_lower_bound [DecidableEq Z] (ρ : Law Z)
    (positive : ∀ z, 0 < ρ.mass z) {k : ℕ}
    (L : (Z → Bool → ℚ) →ₗ[ℚ] (Fin k → ℚ))
    (sufficient : ∀ p t : Z → Set.Ioo (0 : ℚ) 1,
      L (fun z => (oneEdge p z).mass) = L (fun z => (oneEdge t z).mass) →
        ∀ κ : Z → Law Bool, service row ρ id (oneEdge p) κ = service row ρ id (oneEdge t) κ) :
    Fintype.card Z ≤ k := by
  let D := L.comp (tangent Z)
  have hinj : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    let R : ℚ := 1 + ∑ z, |v z|
    have hR : 0 < R := by
      dsimp [R]
      positivity
    have bounds (z : Z) : -R < v z ∧ v z < R := by
      apply abs_lt.mp
      have h := single_le_sum (fun i (_ : i ∈ (univ : Finset Z)) => abs_nonneg (v i))
        (mem_univ z)
      dsimp [R]
      linarith
    have denom : 0 < 2 * R := by positivity
    let center : Z → Set.Ioo (0 : ℚ) 1 := fun _ => ⟨1 / 2, by constructor <;> norm_num⟩
    let shifted : Z → Set.Ioo (0 : ℚ) 1 := fun z =>
      ⟨(R + v z) / (2 * R), div_pos (by linarith [(bounds z).1]) denom,
        (div_lt_iff₀ denom).mpr (by linarith [(bounds z).2])⟩
    have shift : (fun z => (oneEdge shifted z).mass) =
        (fun z => (oneEdge center z).mass) + (2 * R)⁻¹ • (tangent Z) v := by
      funext z b
      have value : (R + v z) / (2 * R) = 1 / 2 + (2 * R)⁻¹ * v z := by
        field_simp
      cases b <;> simp [center, shifted, oneEdge, bernoulli, tangent, value]
      ring
    have same : L (fun z => (oneEdge center z).mass) =
        L (fun z => (oneEdge shifted z).mass) := by
      rw [shift, map_add, map_smul]
      change _ = _ + (2 * R)⁻¹ • D v
      rw [hv, smul_zero, add_zero]
    have agrees := (service_eq_iff ρ _ _).mp (sufficient center shifted same)
    funext z
    have p := congrArg (fun μ : Law Bool => μ.mass true) (agrees z (positive z))
    change 1 / 2 = (R + v z) / (2 * R) at p
    have scaled := (eq_div_iff denom.ne').mp p
    change v z = 0
    linarith
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hinj

/-- Join two conditionally independent two-terminal modules in parallel. -/
def parallel (μ η : Law Bool) : Law Bool :=
  (μ.product η).map (fun pair => pair.1 || pair.2)

theorem parallel_false (μ η : Law Bool) :
    (parallel μ η).mass false = μ.mass false * η.mass false := by
  simp [parallel, Law.map, Law.product, Fintype.sum_prod_type]

/-- One environment draw is reused along the entire list of private modules. -/
def parallelSchedule : List (Z → Law Bool) → Z → Law Bool
  | [], _ => Law.point false
  | μ :: rest, z => parallel (μ z) (parallelSchedule rest z)

omit [Fintype Z] in
theorem parallelSchedule_false (schedule : List (Z → Law Bool)) (z : Z) :
    (parallelSchedule schedule z).mass false =
      (schedule.map (fun μ => (μ z).mass false)).prod := by
  induction schedule with
  | nil => simp [parallelSchedule, Law.point]
  | cons μ rest ih => simp [parallelSchedule, parallel_false, ih]

/-- Query a finite schedule of independent private failures in a common
environment by averaging the conditional all-failed products. -/
theorem parallelSchedule_service (ρ : Law Z) (schedule : List (Z → Law Bool)) :
    (ρ.mix (parallelSchedule schedule)).mass true =
      1 - ∑ z, ρ.mass z * (schedule.map (fun μ => (μ z).mass false)).prod := by
  have h := (ρ.mix (parallelSchedule schedule)).normalized
  rw [Fintype.sum_bool] at h
  change _ + (∑ z, ρ.mass z * (parallelSchedule schedule z).mass false) = 1 at h
  simp_rw [parallelSchedule_false] at h
  linarith

end TwoTerminal

end Max.ConditionalOutageReceipt
