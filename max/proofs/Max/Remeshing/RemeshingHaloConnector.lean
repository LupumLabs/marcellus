import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact potential cutoffs on copied edge components

The copy mask determines the components and their interfaces. A separate interface
mean on each component gives one linear correction with the exact signed trace.
Counting the eligible endpoint incidences charges its additional energy to interface
variance. Connector energies may be charged to a wider edge set with bounded overlap.
-/

namespace Max.RemeshingHaloConnector

set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical

/-- Original oriented edge coordinates and the actual copy mask. -/
structure Geometry (V E : Type*) where
  src : E → V
  dst : E → V
  copied : Finset E

namespace Geometry

variable {V E : Type*} (G : Geometry V E)

/-- Vertices identified by a single copied edge in its registered orientation. -/
def copiedStep (v w : V) : Prop :=
  ∃ e ∈ G.copied, G.src e = v ∧ G.dst e = w

/-- The quotient takes the equivalence closure, allowing traversal in either direction.
Vertices outside the copied graph give singleton classes and never enter the cutoff. -/
def Component := Quot G.copiedStep

def component (v : V) : G.Component := Quot.mk _ v

theorem component_eq_iff (v w : V) :
    G.component v = G.component w ↔ Relation.EqvGen G.copiedStep v w :=
  ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

theorem component_ends {e : E} (he : e ∈ G.copied) :
    G.component (G.src e) = G.component (G.dst e) :=
  Quot.sound ⟨e, he, rfl, rfl⟩

instance [Fintype V] : Fintype G.Component :=
  Fintype.ofFinite (Quot G.copiedStep)

def incident (e : E) (v : V) : Prop := G.src e = v ∨ G.dst e = v

def active (v : V) : Prop := ∃ e ∈ G.copied, G.incident e v

/-- The interface consists of copied vertices also incident with an eligible edge. -/
def interface [Fintype V] : Finset V :=
  Finset.univ.filter fun v => G.active v ∧ ∃ e, e ∉ G.copied ∧ G.incident e v

@[simp] theorem mem_interface [Fintype V] {v : V} :
    v ∈ G.interface ↔ G.active v ∧ ∃ e, e ∉ G.copied ∧ G.incident e v := by
  simp [interface]

def componentInterface [Fintype V] (j : G.Component) : Finset V :=
  G.interface.filter fun v => G.component v = j

/-- Eligible incidence count. A loop contributes once at each end. -/
def eligibleDegree [Fintype E] (v : V) : ℕ :=
  (G.copiedᶜ.filter fun e => G.src e = v).card + (G.copiedᶜ.filter fun e => G.dst e = v).card

variable (K : Type*) [Field K]

/-- Original oriented vertex-to-edge incidence. -/
def gradient : (V → K) →ₗ[K] (E → K) where
  toFun u e := u (G.dst e) - u (G.src e)
  map_add' u w := funext fun e => by simp only [Pi.add_apply]; ring
  map_smul' c u := funext fun e => by simp [Pi.smul_apply, mul_sub]

@[simp] theorem gradient_apply (u : V → K) (e : E) :
    G.gradient K u e = u (G.dst e) - u (G.src e) := rfl

/-- Pointwise exactness of all projected details supplies one linear potential map. -/
theorem exists_potential_factor {W : Type*} [AddCommGroup W] [Module K W]
    (Q : W →ₗ[K] (E → K)) (exact : ∀ w, Q w ∈ LinearMap.range (G.gradient K)) :
    ∃ U : W →ₗ[K] (V → K), (G.gradient K).comp U = Q := by
  obtain ⟨U, eq⟩ := Module.projective_lifting_property (G.gradient K).rangeRestrict
    (Q.codRestrict _ exact) (G.gradient K).surjective_rangeRestrict
  exact ⟨U, LinearMap.ext fun w => congrArg Subtype.val (LinearMap.congr_fun eq w)⟩

/-- Literal restriction to the original copied edge coordinates. -/
def copyRows : (E → K) →ₗ[K] ({e // e ∈ G.copied} → K) :=
  LinearMap.pi fun e => LinearMap.proj e.val

variable [Fintype V]

/-- Interface mean over a characteristic-zero field. An empty interface has mean zero. -/
def mean [CharZero K] (j : G.Component) : (V → K) →ₗ[K] K :=
  ((G.componentInterface j).card : K)⁻¹ • ∑ v ∈ G.componentInterface j, LinearMap.proj v

variable [CharZero K]

theorem mean_apply (j : G.Component) (u : V → K) :
    G.mean K j u = ((G.componentInterface j).card : K)⁻¹ * ∑ v ∈ G.componentInterface j, u v := by
  simp [mean, LinearMap.sum_apply]

/-- Potential of the removed part, equal to the centered potential on copied vertices
and zero on every other vertex. -/
def centered : (V → K) →ₗ[K] (V → K) :=
  LinearMap.pi fun v =>
    if G.active v then LinearMap.proj v - G.mean K (G.component v) else 0

theorem centered_apply (u : V → K) (v : V) :
    G.centered K u v = if G.active v then u v - G.mean K (G.component v) u else 0 := by
  by_cases hv : G.active v <;> simp [centered, hv]

/-- Potential of the writable gradient, constant on each copied component. -/
def cutoff : (V → K) →ₗ[K] (V → K) := LinearMap.id - G.centered K

theorem cutoff_apply (u : V → K) (v : V) :
    G.cutoff K u v = if G.active v then G.mean K (G.component v) u else u v := by
  change u v - G.centered K u v = _
  rw [centered_apply]
  split <;> simp

/-- Signed correction to the projected gradient, a gradient for every input. -/
def lift : (V → K) →ₗ[K] (E → K) := -((G.gradient K).comp (G.centered K))

theorem gradient_cutoff : (G.gradient K).comp (G.cutoff K) = G.gradient K + G.lift K := by
  rw [cutoff, lift, LinearMap.comp_sub, LinearMap.comp_id, sub_eq_add_neg]

theorem lift_on_copied (u : V → K) {e : E} (he : e ∈ G.copied) :
    G.lift K u e = -(G.gradient K u e) := by
  have hs : G.active (G.src e) := ⟨e, he, Or.inl rfl⟩
  have ht : G.active (G.dst e) := ⟨e, he, Or.inr rfl⟩
  change -(G.centered K u (G.dst e) - G.centered K u (G.src e)) = -(_ - _)
  rw [centered_apply, centered_apply, if_pos hs, if_pos ht, G.component_ends he]
  ring

/-- Exact simultaneous signed row equations for the linear correction. -/
theorem copies_lift : (G.copyRows K).comp (G.lift K) = -((G.copyRows K).comp (G.gradient K)) := by
  apply LinearMap.ext
  intro u
  funext e
  exact G.lift_on_copied K u e.property

theorem closed_lift {B : Type*} [AddCommGroup B] [Module K B]
    (curl : (E → K) →ₗ[K] B) (closed : curl.comp (G.gradient K) = 0) :
    curl.comp (G.lift K) = 0 := by
  rw [lift, LinearMap.comp_neg, ← LinearMap.comp_assoc, closed]
  simp

theorem lift_empty (hempty : G.copied = ∅) : G.lift K = 0 := by
  have hcenter : G.centered K = 0 := by
    apply LinearMap.ext
    intro u
    funext v
    simp [centered_apply, active, hempty]
  simp [lift, hcenter]

/-- Sum of squared deviations about each component's own interface mean. -/
def variance (u : V → K) (j : G.Component) : K :=
  ∑ v ∈ G.componentInterface j, (u v - G.mean K j u) ^ 2

private def interfaceWeight (u : V → K) (v : V) : K :=
  if v ∈ G.interface then (u v - G.mean K (G.component v) u) ^ 2 else 0

private theorem sum_interfaceWeight (u : V → K) :
    ∑ v, G.interfaceWeight K u v = ∑ j, G.variance K u j := by
  calc
    _ = ∑ v ∈ G.interface, (u v - G.mean K (G.component v) u) ^ 2 := by
      simp [interfaceWeight, ← Finset.sum_filter, interface]
    _ = ∑ j, ∑ v ∈ G.componentInterface j, (u v - G.mean K (G.component v) u) ^ 2 :=
      (Finset.sum_fiberwise G.interface G.component _).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v hv => ?_
      rw [(Finset.mem_filter.mp hv).2]

private theorem centered_sq_at_eligible_end (u : V → K) {v : V}
    (he : ∃ e, e ∉ G.copied ∧ G.incident e v) :
    (G.centered K u v) ^ 2 = G.interfaceWeight K u v := by
  by_cases hv : G.active v <;> simp [centered_apply, interfaceWeight, hv, he]

omit [CharZero K] in
private theorem sum_endpoint (s : Finset E) (endpoint : E → V) (w : V → K) :
    ∑ e ∈ s, w (endpoint e) = ∑ v, ((s.filter fun e => endpoint e = v).card : K) * w v := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using (Finset.sum_fiberwise' s endpoint w).symm

variable [Fintype E] [LinearOrder K] [IsStrictOrderedRing K]

omit [Fintype E] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem mean_component_constant (c : G.Component → K) (j : G.Component)
    (inh : (G.componentInterface j).Nonempty) :
    G.mean K j (fun v => c (G.component v)) = c j := by
  rw [mean_apply]
  have same : (∑ v ∈ G.componentInterface j, c (G.component v)) =
      ∑ _v ∈ G.componentInterface j, c j :=
    Finset.sum_congr rfl fun _ hv => congrArg c (Finset.mem_filter.mp hv).2
  rw [same, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr inh.card_ne_zero), one_mul]

omit [Fintype E] [LinearOrder K] [IsStrictOrderedRing K] in
/-- Changing the input by an independent constant on each copied component leaves
the signed correction identical, including components with empty interfaces. -/
theorem lift_add_component_constants (u : V → K) (c : G.Component → K) :
    G.lift K (u + fun v => c (G.component v)) = G.lift K u := by
  rw [map_add]
  suffices vanish : G.lift K (fun v => c (G.component v)) = 0 by rw [vanish, add_zero]
  funext e
  by_cases he : e ∈ G.copied
  · rw [G.lift_on_copied K _ he]
    simp [G.component_ends he]
  · have endpoint (v : V) (hv : G.incident e v) :
        G.centered K (fun t => c (G.component t)) v = 0 := by
      rw [centered_apply]
      split
      · rename_i ha
        have mem : v ∈ G.interface := G.mem_interface.mpr ⟨ha, e, he, hv⟩
        rw [G.mean_component_constant K c _ ⟨v, Finset.mem_filter.mpr ⟨mem, rfl⟩⟩, sub_self]
      · rfl
    change -(G.centered K _ (G.dst e) - G.centered K _ (G.src e)) = 0
    rw [endpoint _ (Or.inr rfl), endpoint _ (Or.inl rfl), sub_zero, neg_zero]

omit [Fintype E] in
/-- The signed extension depends only on its input's copied differences. -/
theorem lift_eq_of_copied (u w : V → K)
    (agree : ∀ e ∈ G.copied, G.gradient K u e = G.gradient K w e) :
    G.lift K u = G.lift K w := by
  have same {v z : V} (step : G.copiedStep v z) : u v - w v = u z - w z := by
    obtain ⟨e, he, rfl, rfl⟩ := step
    have h := agree e he
    rw [gradient_apply, gradient_apply] at h
    linarith only [h]
  let c : G.Component → K := Quot.lift (fun v => u v - w v) (fun _ _ step => same step)
  have decompose : u = w + fun v => c (G.component v) := by
    funext v
    change u v = w v + (u v - w v)
    ring
  rw [decompose, G.lift_add_component_constants]

/-- Eligible edges cost at most twice the degree bound times the interface variance.
The copied contribution is its exact gradient energy. -/
theorem lift_energy_interface {Δ : ℕ} (degree : ∀ v, G.eligibleDegree v ≤ Δ) (u : V → K) :
    ∑ e, (G.lift K u e) ^ 2 ≤ (∑ e ∈ G.copied, (G.gradient K u e) ^ 2) +
      2 * (Δ : K) * ∑ j, G.variance K u j := by
  let w := G.interfaceWeight K u
  have w_nonneg (v : V) : 0 ≤ w v := by
    unfold w interfaceWeight
    split <;> positivity
  have eligible (e : E) (he : e ∈ G.copiedᶜ) :
      (G.lift K u e) ^ 2 ≤ 2 * (w (G.src e) + w (G.dst e)) := by
    have free := Finset.mem_compl.mp he
    dsimp only [w]
    rw [← G.centered_sq_at_eligible_end K u ⟨e, free, Or.inl rfl⟩,
      ← G.centered_sq_at_eligible_end K u ⟨e, free, Or.inr rfl⟩]
    change (-(G.centered K u (G.dst e) - G.centered K u (G.src e))) ^ 2 ≤ _
    nlinarith only [sq_nonneg (G.centered K u (G.src e) + G.centered K u (G.dst e))]
  have endpoint_count : ∑ e ∈ G.copiedᶜ, (w (G.src e) + w (G.dst e)) =
      ∑ v, (G.eligibleDegree v : K) * w v := by
    rw [Finset.sum_add_distrib, sum_endpoint K _ G.src, sum_endpoint K _ G.dst, ← Finset.sum_add_distrib]
    simp [eligibleDegree, add_mul]
  rw [← Finset.sum_add_sum_compl G.copied (fun e => (G.lift K u e) ^ 2)]
  have copied_energy : ∑ e ∈ G.copied, (G.lift K u e) ^ 2 =
      ∑ e ∈ G.copied, (G.gradient K u e) ^ 2 := by
    exact Finset.sum_congr rfl fun e he => by rw [G.lift_on_copied K u he, neg_sq]
  rw [copied_energy]
  apply add_le_add_right
  calc
    _ ≤ ∑ e ∈ G.copiedᶜ, 2 * (w (G.src e) + w (G.dst e)) := Finset.sum_le_sum eligible
    _ = 2 * ∑ v, (G.eligibleDegree v : K) * w v := by rw [← Finset.mul_sum, endpoint_count]
    _ ≤ 2 * ∑ v, (Δ : K) * w v := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast degree v) (w_nonneg v)
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, ← G.sum_interfaceWeight K u]

/-- A finite quadratic comparison on the vertex potentials for each connector.
A rational positive semidefinite comparison or a path estimate may supply it. -/
def ConnectorBound (edges : G.Component → Finset E) (P₂ : K) : Prop :=
  ∀ u j, G.variance K u j ≤ P₂ * ∑ e ∈ edges j, (G.gradient K u e) ^ 2

/-- How many component connectors charge a given edge in the wider tail. -/
def multiplicity (edges : G.Component → Finset E) (e : E) : ℕ :=
  (Finset.univ.filter fun j => e ∈ edges j).card

omit [Fintype E] in
private theorem sum_connector_energy (edges : G.Component → Finset E) (tail : Finset E)
    {μ : ℕ} (inside : ∀ j, edges j ⊆ tail)
    (overlap : ∀ e ∈ tail, G.multiplicity edges e ≤ μ) (q : E → K) :
    (∑ j, ∑ e ∈ edges j, (q e) ^ 2) ≤ (μ : K) * ∑ e ∈ tail, (q e) ^ 2 := by
  have expand (j : G.Component) : ∑ e ∈ edges j, (q e) ^ 2 =
      ∑ e ∈ tail, if e ∈ edges j then (q e) ^ 2 else 0 := by
    rw [← Finset.sum_filter]
    have h : tail.filter (fun e => e ∈ edges j) = edges j := by
      ext e
      exact Finset.mem_filter.trans ⟨And.right, fun he => ⟨inside j he, he⟩⟩
    rw [h]
  calc
    _ = ∑ j, ∑ e ∈ tail, if e ∈ edges j then (q e) ^ 2 else 0 :=
      Finset.sum_congr rfl fun j _ => expand j
    _ = ∑ e ∈ tail, ∑ j, if e ∈ edges j then (q e) ^ 2 else 0 := Finset.sum_comm
    _ = ∑ e ∈ tail, (G.multiplicity edges e : K) * (q e) ^ 2 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp [multiplicity]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right
        (by exact_mod_cast overlap e he) (sq_nonneg _)

/-- Buffered connectors may use any edge of the specified tail. Their overlap is
counted on that tail, while the exact copied gradient is charged on the original mask. -/
theorem lift_energy_buffered {Δ μ : ℕ} {P₂ : K} (degree : ∀ v, G.eligibleDegree v ≤ Δ)
    (edges : G.Component → Finset E) (tail : Finset E) (P_nonneg : 0 ≤ P₂)
    (localBound : G.ConnectorBound K edges P₂) (inside : ∀ j, edges j ⊆ tail)
    (overlap : ∀ e ∈ tail, G.multiplicity edges e ≤ μ) (u : V → K) :
    ∑ e, (G.lift K u e) ^ 2 ≤ (∑ e ∈ G.copied, (G.gradient K u e) ^ 2) +
      2 * (Δ : K) * P₂ * (μ : K) * ∑ e ∈ tail, (G.gradient K u e) ^ 2 := by
  have variance_le : ∑ j, G.variance K u j ≤
      P₂ * ((μ : K) * ∑ e ∈ tail, (G.gradient K u e) ^ 2) := calc
    _ ≤ ∑ j, P₂ * ∑ e ∈ edges j, (G.gradient K u e) ^ 2 :=
      Finset.sum_le_sum fun j _ => localBound u j
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (G.sum_connector_energy K edges tail inside overlap _) P_nonneg
  apply (G.lift_energy_interface K degree u).trans
  apply add_le_add_right
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left variance_le
    (show (0 : K) ≤ 2 * (Δ : K) by positivity)

/-- Exactness of the generated columns and finite buffered connector data produce a
single linear correction for all details. Its trace is the required negative discrepancy. -/
theorem exists_buffered_lift {W B : Type*} [AddCommGroup W] [Module K W] [AddCommGroup B] [Module K B]
    (Q : W →ₗ[K] (E → K)) (exact : ∀ w, Q w ∈ LinearMap.range (G.gradient K))
    (curl : (E → K) →ₗ[K] B) (closed : curl.comp (G.gradient K) = 0)
    {Δ μ : ℕ} {P₂ : K} (degree : ∀ v, G.eligibleDegree v ≤ Δ)
    (edges : G.Component → Finset E) (tail : Finset E) (P_nonneg : 0 ≤ P₂)
    (localBound : G.ConnectorBound K edges P₂) (inside : ∀ j, edges j ⊆ tail)
    (overlap : ∀ e ∈ tail, G.multiplicity edges e ≤ μ) :
    ∃ L : W →ₗ[K] (E → K), curl.comp L = 0 ∧
      (G.copyRows K).comp L = -((G.copyRows K).comp Q) ∧
      ∀ w, ∑ e, (L w e) ^ 2 ≤ (∑ e ∈ G.copied, (Q w e) ^ 2) +
        2 * (Δ : K) * P₂ * (μ : K) * ∑ e ∈ tail, (Q w e) ^ 2 := by
  obtain ⟨U, eq⟩ := G.exists_potential_factor K Q exact
  refine ⟨(G.lift K).comp U, ?_, ?_, ?_⟩
  · rw [← LinearMap.comp_assoc, G.closed_lift K curl closed, LinearMap.zero_comp]
  · rw [← LinearMap.comp_assoc, G.copies_lift K, LinearMap.neg_comp, LinearMap.comp_assoc, eq]
  · intro w
    have hu : G.gradient K (U w) = Q w := LinearMap.congr_fun eq w
    simpa only [LinearMap.comp_apply, hu] using
      G.lift_energy_buffered K degree edges tail P_nonneg localBound inside overlap (U w)

/-- If the copied rows are also in the wider tail, one tail energy suffices. -/
theorem lift_energy_tail {Δ μ : ℕ} {P₂ : K} (degree : ∀ v, G.eligibleDegree v ≤ Δ)
    (edges : G.Component → Finset E) (tail : Finset E) (P_nonneg : 0 ≤ P₂)
    (localBound : G.ConnectorBound K edges P₂) (inside : ∀ j, edges j ⊆ tail)
    (overlap : ∀ e ∈ tail, G.multiplicity edges e ≤ μ) (copied : G.copied ⊆ tail) (u : V → K) :
    ∑ e, (G.lift K u e) ^ 2 ≤
      (1 + 2 * (Δ : K) * P₂ * (μ : K)) * ∑ e ∈ tail, (G.gradient K u e) ^ 2 := by
  apply (G.lift_energy_buffered K degree edges tail P_nonneg localBound inside overlap u).trans
  rw [add_mul, one_mul]
  exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg copied fun _ _ _ => sq_nonneg _) _

/-- Copied edges in the indicated component. Every copied edge has a unique such label. -/
def componentEdges (j : G.Component) : Finset E :=
  G.copied.filter fun e => G.component (G.src e) = j

/-- Within-component copied connectors are disjoint. This gives the report's
coefficient bound with its single factor of the copied tail energy. -/
theorem lift_energy_copied {Δ : ℕ} {P₂ : K} (degree : ∀ v, G.eligibleDegree v ≤ Δ)
    (edges : G.Component → Finset E) (P_nonneg : 0 ≤ P₂)
    (localBound : G.ConnectorBound K edges P₂) (inside : ∀ j, edges j ⊆ G.componentEdges j)
    (u : V → K) :
    ∑ e, (G.lift K u e) ^ 2 ≤
      (1 + 2 * (Δ : K) * P₂) * ∑ e ∈ G.copied, (G.gradient K u e) ^ 2 := by
  have subset (j : G.Component) : edges j ⊆ G.copied :=
    fun _ he => (Finset.mem_filter.mp (inside j he)).1
  have overlap (e : E) (_ : e ∈ G.copied) : G.multiplicity edges e ≤ 1 := by
    have h : (Finset.univ.filter fun j => e ∈ edges j) ⊆ {G.component (G.src e)} := by
      intro j hj
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp (inside j (Finset.mem_filter.mp hj).2)).2.symm
    simpa [multiplicity] using Finset.card_le_card h
  simpa only [Nat.cast_one, mul_one, add_mul, one_mul] using
    G.lift_energy_buffered K degree edges G.copied P_nonneg localBound subset overlap u

/-- Signed difference of two nodal coordinate rows. -/
def differenceRow (v w z : V) : K :=
  (if z = v then 1 else 0) - (if z = w then 1 else 0)

/-- A unit flow between two interface vertices, checked by its signed boundary at
every vertex and its coefficient energy on a finite connector. Registering the signs
of a simple path gives a flow whose coefficient energy equals its number of edges. -/
structure UnitFlow (edges : Finset E) (v w : V) (length : ℕ) where
  weight : E → K
  boundary : ∀ z, ∑ e ∈ edges, weight e * differenceRow K (G.dst e) (G.src e) z =
    differenceRow K v w z
  cost : ∑ e ∈ edges, (weight e) ^ 2 ≤ (length : K)

omit [Fintype E] [IsStrictOrderedRing K] [CharZero K] in
theorem UnitFlow.difference {edges : Finset E} {v w : V} {length : ℕ}
    (p : G.UnitFlow K edges v w length) (u : V → K) :
    u v - u w = ∑ e ∈ edges, p.weight e * G.gradient K u e := by
  have eval (a b : V) : ∑ z, differenceRow K a b z * u z = u a - u b := by
    simp [differenceRow, sub_mul, Finset.sum_sub_distrib, ite_mul]
  calc
    _ = ∑ z, differenceRow K v w z * u z := (eval v w).symm
    _ = ∑ z, ∑ e ∈ edges, (p.weight e * differenceRow K (G.dst e) (G.src e) z) * u z := by
      simp_rw [← p.boundary, Finset.sum_mul]
    _ = ∑ e ∈ edges, ∑ z, (p.weight e * differenceRow K (G.dst e) (G.src e) z) * u z :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      simp_rw [mul_assoc, ← Finset.mul_sum, eval, gradient_apply]

omit [Fintype E] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem variance_pairs (u : V → K) (j : G.Component) :
    (2 * ((G.componentInterface j).card : K)) * G.variance K u j =
      ∑ v ∈ G.componentInterface j, ∑ w ∈ G.componentInterface j, (u v - u w) ^ 2 := by
  let s := G.componentInterface j
  let a := fun v => u v - G.mean K j u
  have zero : ∑ v ∈ s, a v = 0 := by
    by_cases hs : s.Nonempty
    · change (∑ v ∈ s, (u v - G.mean K j u)) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mean_apply]
      change (∑ v ∈ s, u v) - (s.card : K) * ((s.card : K)⁻¹ * ∑ v ∈ s, u v) = 0
      rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hs.card_ne_zero), one_mul, sub_self]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  have inner (v : V) : (∑ w ∈ s, (a v - a w) ^ 2) =
      (s.card : K) * (a v) ^ 2 + ∑ w ∈ s, (a w) ^ 2 := by
    have diff (w : V) : (a v - a w) ^ 2 = (a v) ^ 2 - (2 * a v) * a w + (a w) ^ 2 := by ring
    simp_rw [diff]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, zero, mul_zero, sub_zero]
  calc
    _ = ∑ v ∈ s, ((s.card : K) * (a v) ^ 2 + ∑ w ∈ s, (a w) ^ 2) := by
      change 2 * (s.card : K) * (∑ v ∈ s, (a v) ^ 2) = _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    _ = ∑ v ∈ s, ∑ w ∈ s, (a v - a w) ^ 2 := Finset.sum_congr rfl fun v _ => (inner v).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      dsimp only [a]
      ring

omit [Fintype E] in
/-- A signed connector flow for every ordered pair of interface vertices gives the
diameter estimate of the report. Only finite coordinate equations and a squared
coefficient count are required of a proposed path. -/
theorem connectorBound_of_unitFlows (edges : G.Component → Finset E) (length : G.Component → ℕ) {P₂ : K}
    (paths : ∀ j, ∀ v ∈ G.componentInterface j, ∀ w ∈ G.componentInterface j,
      Nonempty (G.UnitFlow K (edges j) v w (length j)))
    (size : ∀ j, ((G.componentInterface j).card : K) * (length j : K) / 2 ≤ P₂) :
    G.ConnectorBound K edges P₂ := by
  intro u j
  let s := G.componentInterface j
  let energy := ∑ e ∈ edges j, (G.gradient K u e) ^ 2
  have nonneg : 0 ≤ energy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hs : s.Nonempty
  · have positive : (0 : K) < (s.card : K) := by exact_mod_cast Finset.card_pos.mpr hs
    have pair (v : V) (hv : v ∈ s) (w : V) (hw : w ∈ s) : (u v - u w) ^ 2 ≤ (length j : K) * energy := by
      obtain ⟨p⟩ := paths j v hv w hw
      rw [UnitFlow.difference G K p u]
      exact (Finset.sum_mul_sq_le_sq_mul_sq (edges j) p.weight (G.gradient K u)).trans
        (mul_le_mul_of_nonneg_right p.cost nonneg)
    apply le_trans _ (mul_le_mul_of_nonneg_right (size j) nonneg)
    apply le_of_mul_le_mul_left (a := 2 * (s.card : K)) _ (mul_pos (by norm_num) positive)
    calc
      _ = ∑ v ∈ s, ∑ w ∈ s, (u v - u w) ^ 2 := G.variance_pairs K u j
      _ ≤ ∑ _v ∈ s, ∑ _w ∈ s, (length j : K) * energy :=
        Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => pair v hv w hw
      _ = _ := by
        change _ = 2 * (s.card : K) * (((s.card : K) * (length j : K) / 2) * energy)
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
  · have empty : G.componentInterface j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have p_nonneg : 0 ≤ P₂ := by simpa [empty] using size j
    simpa [variance, empty, energy] using mul_nonneg p_nonneg nonneg

end Geometry

end

end Max.RemeshingHaloConnector

/-- info: 'Max.RemeshingHaloConnector.Geometry.exists_buffered_lift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloConnector.Geometry.exists_buffered_lift

/-- info: 'Max.RemeshingHaloConnector.Geometry.lift_energy_copied' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloConnector.Geometry.lift_energy_copied

/-- info: 'Max.RemeshingHaloConnector.Geometry.connectorBound_of_unitFlows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloConnector.Geometry.connectorBound_of_unitFlows

/-- info: 'Max.RemeshingHaloConnector.Geometry.lift_add_component_constants' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloConnector.Geometry.lift_add_component_constants
