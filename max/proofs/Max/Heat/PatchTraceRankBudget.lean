import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The attainable trace is the preimage of the sum of the private row images.
A supported common residual consumes one dimension of the mixed rows for each
of its independent directions. -/

namespace Max.PatchTraceRankBudget

set_option autoImplicit false

open Module LinearMap

section Rank

variable {𝕜 U V W Z : Type*} [Field 𝕜]
  [AddCommGroup U] [Module 𝕜 U] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [AddCommGroup Z] [Module 𝕜 Z]

abbrev privateRows (L : U →ₗ[𝕜] W) (R : V →ₗ[𝕜] W) := range L ⊔ range R

abbrev commonRows (L : U →ₗ[𝕜] W) (R : V →ₗ[𝕜] W) := range L ⊓ range R

def attainableTrace (L : U →ₗ[𝕜] W) (R : V →ₗ[𝕜] W) (B : Z →ₗ[𝕜] W) : Submodule 𝕜 Z :=
  (privateRows L R).comap B

/-- Membership is actual extendibility to a zero of the assembled rows. -/
theorem mem_attainableTrace_iff (L : U →ₗ[𝕜] W) (R : V →ₗ[𝕜] W) (B : Z →ₗ[𝕜] W) (z : Z) :
    z ∈ attainableTrace L R B ↔ ∃ u v, L u + R v + B z = 0 := by
  change B z ∈ privateRows L R ↔ _
  rw [← Submodule.neg_mem_iff, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, h⟩
    exact ⟨u, v, eq_neg_iff_add_eq_zero.mp h⟩
  · rintro ⟨u, v, h⟩
    exact ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, eq_neg_iff_add_eq_zero.mpr h⟩

/-- Restrict each private-row annihilator to the mixed rows. The result
annihilates all common residuals represented in mixed coordinates. -/
def restrictRowAnnihilator (L : U →ₗ[𝕜] W) (R : V →ₗ[𝕜] W) (H : Submodule 𝕜 W) :
    (privateRows L R).dualAnnihilator →ₗ[𝕜] ((commonRows L R).comap H.subtype).dualAnnihilator :=
  (H.subtype.dualMap.comp (privateRows L R).dualAnnihilator.subtype).codRestrict _ (by
    intro a
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro h hh
    exact (Submodule.mem_dualAnnihilator _).mp a.property h
      (Submodule.mem_sup_left (show h.val ∈ commonRows L R from hh).1))

theorem restrictRowAnnihilator_injective (L : U →ₗ[𝕜] W) (R : V →ₗ[𝕜] W) (H : Submodule 𝕜 W)
    (span : H ⊔ privateRows L R = ⊤) : Function.Injective (restrictRowAnnihilator L R H) := by
  intro a b eq
  apply Subtype.ext
  ext w
  have mem : w ∈ H ⊔ privateRows L R := span ▸ Submodule.mem_top
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp mem
  have ex : a.val x = b.val x :=
    congrArg (fun k : ((commonRows L R).comap H.subtype).dualAnnihilator => k.val ⟨x,hx⟩) eq
  rw [map_add, map_add, ex, (Submodule.mem_dualAnnihilator _).mp a.property y hy,
    (Submodule.mem_dualAnnihilator _).mp b.property y hy]

variable [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z]

/-- With full assembled row span, each private-row annihilator removes
exactly one trace degree of freedom. -/
theorem attainableTrace_rank_identity (L : U →ₗ[𝕜] W) (R : V →ₗ[𝕜] W) (B : Z →ₗ[𝕜] W)
    (full : privateRows L R ⊔ range B = ⊤) :
    finrank 𝕜 (attainableTrace L R B) + finrank 𝕜 (privateRows L R).dualAnnihilator =
      finrank 𝕜 Z := by
  let P := privateRows L R
  have onto : range (P.mkQ.comp B) = ⊤ := by
    rw [range_comp, Submodule.map_mkQ_eq_top]
    exact full
  have rn := (P.mkQ.comp B).finrank_range_add_finrank_ker
  rw [onto, finrank_top, ker_comp, Submodule.ker_mkQ] at rn
  have hq := P.finrank_quotient_add_finrank
  have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq P
  change finrank 𝕜 (P.comap B) + finrank 𝕜 P.dualAnnihilator = _
  omega

/-- An additive form avoids natural-number truncation when there are few trace edges. -/
theorem trace_rank_budget (L : U →ₗ[𝕜] W) (R : V →ₗ[𝕜] W) (B : Z →ₗ[𝕜] W)
    (H : Submodule 𝕜 W) (support : commonRows L R ≤ H) (span : H ⊔ privateRows L R = ⊤) :
    finrank 𝕜 Z + finrank 𝕜 (commonRows L R) ≤ finrank 𝕜 (attainableTrace L R B) + finrank 𝕜 H := by
  let P := privateRows L R
  have incl : commonRows L R ≤ H ⊓ P := le_inf support (inf_le_left.trans le_sup_left)
  have bound := Submodule.finrank_mono incl
  have sum := H.finrank_sup_add_finrank_inf_eq P
  rw [show H ⊔ P = ⊤ from span, finrank_top] at sum
  have rn := (P.mkQ.comp B).finrank_range_add_finrank_ker
  rw [ker_comp, Submodule.ker_mkQ] at rn
  have dim := Submodule.finrank_le (range (P.mkQ.comp B))
  have hq := P.finrank_quotient_add_finrank
  change _ ≤ finrank 𝕜 (P.comap B) + _
  omega

/-- At a small attainable trace rank the edge surplus bounds the entire common residual. -/
theorem commonRows_rank_le (L : U →ₗ[𝕜] W) (R : V →ₗ[𝕜] W) (B : Z →ₗ[𝕜] W)
    (H : Submodule 𝕜 W) (support : commonRows L R ≤ H) (span : H ⊔ privateRows L R = ⊤)
    {gap rank : ℕ} (edges : finrank 𝕜 H + gap ≤ finrank 𝕜 Z)
    (trace : finrank 𝕜 (attainableTrace L R B) ≤ rank) :
    finrank 𝕜 (commonRows L R) ≤ rank - gap := by
  have := trace_rank_budget L R B H support span
  omega

theorem disjoint_privateRanges_of_low_trace_rank (L : U →ₗ[𝕜] W) (R : V →ₗ[𝕜] W)
    (B : Z →ₗ[𝕜] W) (H : Submodule 𝕜 W) (support : commonRows L R ≤ H)
    (span : H ⊔ privateRows L R = ⊤) {gap : ℕ} (edges : finrank 𝕜 H + gap ≤ finrank 𝕜 Z)
    (trace : finrank 𝕜 (attainableTrace L R B) ≤ gap) : Disjoint (range L) (range R) := by
  have bound := commonRows_rank_le L R B H support span edges trace
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega : finrank 𝕜 (commonRows L R) = 0))

end Rank

section Mass

variable {U V W Z : Type*}
  [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]

private theorem span_of_mass_test {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Module.Dual ℝ W →ₗ[ℝ] E) (mass : E → E → ℝ) (row : E → W)
    (inj : Function.Injective G) (positive : ∀ e, e ≠ 0 → 0 < mass e e)
    (assembly : ∀ a e, a (row e) = mass (G a) e) (S : Submodule ℝ W)
    (inside : ∀ a ∈ S.dualAnnihilator, row (G a) ∈ S) : S = ⊤ := by
  by_contra h
  obtain ⟨a, ha, hk⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  have zero : a (row (G a)) = 0 := hk (inside a ((S.mem_dualAnnihilator a).mpr fun _ hw => hk hw))
  rw [assembly] at zero
  exact (positive (G a) (fun hGa => ha (inj (hGa.trans G.map_zero.symm)))).ne' zero

/-- Positive mass and an injective gradient give full assembled row span. -/
theorem assembledRows_eq_top_of_mass
    (L : U →ₗ[ℝ] W) (R : V →ₗ[ℝ] W) (B : Z →ₗ[ℝ] W)
    (G : Module.Dual ℝ W →ₗ[ℝ] ((U × V) × Z)) (mass : ((U × V) × Z) → ((U × V) × Z) → ℝ)
    (inj : Function.Injective G) (positive : ∀ e, e ≠ 0 → 0 < mass e e)
    (assembly : ∀ a (e : (U × V) × Z), a (L e.1.1 + R e.1.2 + B e.2) = mass (G a) e) :
    privateRows L R ⊔ range B = ⊤ := by
  apply span_of_mass_test G mass (fun e => L e.1.1 + R e.1.2 + B e.2) inj positive assembly
  intro a _
  exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨_,rfl⟩ ⟨_,rfl⟩) ⟨_,rfl⟩

/-- A nodal functional killing the mixed row space has no shared gradient.
Testing against its own gradient then forces a functional that also kills
the private row images to vanish. The assembly identity expresses GᵀM. -/
theorem mixed_sup_privateRows_of_mass
    (L : U →ₗ[ℝ] W) (R : V →ₗ[ℝ] W) (B : Z →ₗ[ℝ] W) (H : Submodule ℝ W)
    (G : Module.Dual ℝ W →ₗ[ℝ] ((U × V) × Z)) (mass : ((U × V) × Z) → ((U × V) × Z) → ℝ)
    (inj : Function.Injective G) (positive : ∀ e, e ≠ 0 → 0 < mass e e)
    (assembly : ∀ a (e : (U × V) × Z), a (L e.1.1 + R e.1.2 + B e.2) = mass (G a) e)
    (shared : ∀ a ∈ H.dualAnnihilator, (G a).2 = 0) :
    H ⊔ privateRows L R = ⊤ := by
  apply span_of_mass_test G mass (fun e => L e.1.1 + R e.1.2 + B e.2) inj positive assembly
  intro a ha
  have hz := shared a ((H.mem_dualAnnihilator a).mpr fun w hw =>
    (Submodule.mem_dualAnnihilator _).mp ha w (Submodule.mem_sup_left hw))
  rw [hz, map_zero, add_zero]
  exact Submodule.mem_sup_right (Submodule.add_mem_sup ⟨_,rfl⟩ ⟨_,rfl⟩)

end Mass

section Graph

open Finset SimpleGraph

variable {X : Type*} [DecidableEq X] [Fintype X]

/-- Deleting one vertex's incident edges costs another vertex at most one neighbor. -/
private theorem degree_loss (G : SimpleGraph X) [DecidableRel G.Adj] {x y : X} (hy : y ≠ x) :
    G.degree y ≤ (G.deleteIncidenceSet x).degree y + 1 := by
  have sub : G.neighborFinset y ⊆ insert x ((G.deleteIncidenceSet x).neighborFinset y) := by
    intro z hz
    by_cases h : z = x
    · simp [h]
    · exact mem_insert_of_mem (((G.deleteIncidenceSet x).mem_neighborFinset y z).mpr
        (deleteIncidenceSet_adj.mpr ⟨(G.mem_neighborFinset y z).mp hz, hy, h⟩))
  exact (card_le_card sub).trans (card_insert_le _ _)

private def degreeFloor : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, d => d + degreeFloor n (d-1)

private theorem degreeFloor_le_edges (S : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj]
    (d : ℕ) (deg : ∀ x ∈ S, d ≤ G.degree x) : degreeFloor S.card d ≤ G.edgeFinset.card := by
  induction S using Finset.induction_on generalizing G d with
  | empty => simp [degreeFloor]
  | @insert x S hx ih =>
    have next := ih (G.deleteIncidenceSet x) (d-1) (by
      intro y hy
      have h := degree_loss G (show y ≠ x from fun he => hx (he ▸ hy))
      have hd := deg y (mem_insert_of_mem hy)
      omega)
    rw [G.card_edgeFinset_deleteIncidenceSet] at next
    have hd := deg x (mem_insert_self x S)
    have he := G.degree_le_card_edgeFinset x
    rw [card_insert_of_notMem hx, degreeFloor]
    omega

/-- A nonempty set of mixed vertices of shared-edge degree at least three
forces a surplus of two edges. Except at one or four mixed vertices it forces three.
Other endpoints may be arbitrary grounded vertices. -/
theorem edge_surplus_of_mixed_degree (G : SimpleGraph X) [DecidableRel G.Adj] (S : Finset X)
    (nonempty : S.Nonempty) (degree : ∀ x ∈ S, 3 ≤ G.degree x) :
    S.card + (if S.card = 1 ∨ S.card = 4 then 2 else 3) ≤ G.edgeFinset.card := by
  have small := degreeFloor_le_edges S G 3 degree
  have hand : 3 * S.card ≤ 2 * G.edgeFinset.card := calc
    _ = ∑ _x ∈ S, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ S, G.degree x := sum_le_sum degree
    _ ≤ ∑ x, G.degree x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ = _ := G.sum_degrees_eq_twice_card_edges
  have pos := Finset.card_pos.mpr nonempty
  by_cases h1 : S.card = 1
  · simp [h1, degreeFloor] at small ⊢
    exact small
  by_cases h2 : S.card = 2
  · simp [h2, degreeFloor] at small ⊢
    exact small
  by_cases h3 : S.card = 3
  · simp [h3, degreeFloor] at small ⊢
    exact small
  split <;> omega

variable {𝕜 U V W Z : Type*} [Field 𝕜]
    [AddCommGroup U] [Module 𝕜 U] [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [AddCommGroup Z] [Module 𝕜 Z]
    [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z]

/-- Combines the graph count with the algebraic budget, including the empty mixed set.
At trace rank two the common residual vanishes. At rank three it has dimension at most one,
and can survive only at one or four mixed vertices. -/
theorem commonRows_rank_of_mixed_degree
    (L : U →ₗ[𝕜] W) (R : V →ₗ[𝕜] W) (B : Z →ₗ[𝕜] W)
    (H : Submodule 𝕜 W) (support : commonRows L R ≤ H) (span : H ⊔ privateRows L R = ⊤)
    (G : SimpleGraph X) [DecidableRel G.Adj] (S : Finset X) (degree : ∀ x ∈ S, 3 ≤ G.degree x)
    (mixedDim : finrank 𝕜 H = S.card) (traceDim : finrank 𝕜 Z = G.edgeFinset.card) :
    finrank 𝕜 (commonRows L R) ≤
      finrank 𝕜 (attainableTrace L R B) - (if S.card = 1 ∨ S.card = 4 then 2 else 3) := by
  by_cases h : S.Nonempty
  · apply commonRows_rank_le L R B H support span _ le_rfl
    rw [mixedDim, traceDim]
    exact edge_surplus_of_mixed_degree G S h degree
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty] at mixedDim
    have bound := Submodule.finrank_mono support
    omega

/-- A trace of dimension at most two cannot conceal a private coupling under the
degree-three mixed-link hypothesis. -/
theorem disjoint_privateRanges_of_trace_rank_two
    (L : U →ₗ[𝕜] W) (R : V →ₗ[𝕜] W) (B : Z →ₗ[𝕜] W)
    (H : Submodule 𝕜 W) (support : commonRows L R ≤ H) (span : H ⊔ privateRows L R = ⊤)
    (G : SimpleGraph X) [DecidableRel G.Adj] (S : Finset X) (degree : ∀ x ∈ S, 3 ≤ G.degree x)
    (mixedDim : finrank 𝕜 H = S.card) (traceDim : finrank 𝕜 Z = G.edgeFinset.card)
    (rankTwo : finrank 𝕜 (attainableTrace L R B) ≤ 2) : Disjoint (range L) (range R) := by
  have bound := commonRows_rank_of_mixed_degree L R B H support span G S degree mixedDim traceDim
  apply disjoint_iff.mpr
  apply Submodule.finrank_eq_zero.mp
  change finrank 𝕜 (commonRows L R) = 0
  split at bound <;> omega

end Graph

end Max.PatchTraceRankBudget

/-- info: 'Max.PatchTraceRankBudget.disjoint_privateRanges_of_trace_rank_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchTraceRankBudget.disjoint_privateRanges_of_trace_rank_two

/-- info: 'Max.PatchTraceRankBudget.mixed_sup_privateRows_of_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchTraceRankBudget.mixed_sup_privateRows_of_mass
