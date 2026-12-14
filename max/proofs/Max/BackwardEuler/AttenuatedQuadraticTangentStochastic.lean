import Max.BackwardEuler.AttenuatedQuadraticTangent
import Mathlib.Analysis.Convex.Combination
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # A stochastic lower bound for the total quadratic count

Selecting one rotation successor at each minimum phase produces periodic phases
with incoming rotation edges from the same set. Their active rows form a finite
cloud whose convex hull is invariant. Assigning zero to all other stored occurrences
pads the column-stochastic realization to precisely the total stored count.
-/

namespace Max.AttenuatedQuadraticTangent

noncomputable section
set_option autoImplicit false

open Max.NeutralQuadraticEnvelope
open AttenuatedRotationReset (rowAdvance)
open scoped Classical Matrix BigOperators

private theorem periodic_nonempty {α : Type*} [Finite α] [Nonempty α] (f : α → α) :
    (Function.periodicPts f).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨m, n, heq, hne⟩ : ∃ m n : ℕ, f^[m] x = f^[n] x ∧ m ≠ n := by
    simpa [Function.Injective] using not_injective_infinite_finite (f^[·] x)
  have period {m n : ℕ} (h : m < n) (eq : f^[m] x = f^[n] x) :
      f^[m] x ∈ Function.periodicPts f := by
    apply Function.mk_mem_periodicPts (by omega : 0 < n - m)
    change f^[n - m] (f^[m] x) = f^[m] x
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, eq_comm]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_, period h heq⟩
  · exact ⟨_, period h heq.symm⟩

private theorem weights_of_mem_hull {ι : Type*} [Fintype ι] (row : ι → ℂ) (x : ℂ)
    (h : x ∈ convexHull ℝ (Set.range row)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • row i = x := by
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s, w, hn, hs, hm⟩ := h
  refine ⟨fun i => if i ∈ s then w i else 0, fun i => by dsimp only; split <;> simp_all, ?_, ?_⟩
  · simpa [Finset.sum_ite_mem]
  · rw [Finset.affineCombination_eq_linear_combination s row w hs] at hm
    simpa [ite_smul, Finset.sum_ite_mem]

namespace Certificate

variable {V : Type*} [Fintype V] [Nonempty V] {I : V → Type*}
  [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)] {ρ Γ : ℝ}

private theorem recurrent_minima (C : Certificate I ρ Γ) :
    ∃ S : Set V, S.Nonempty ∧ (∀ v ∈ S, C.Minimum v) ∧
      ∀ v ∈ S, ∃ u ∈ S, C.edge u .rotation v := by
  let U := {v : V // C.Minimum v}
  haveI : Nonempty U := by
    obtain ⟨v, hv⟩ := C.exists_minimum
    exact ⟨⟨v, hv⟩⟩
  let next (v : U) : V := Classical.choose (C.covers v .rotation)
  have edge (v : U) : C.edge v.val .rotation (next v) := Classical.choose_spec (C.covers v .rotation)
  let f (v : U) : U := ⟨next v, C.minimum_of_edge (edge v) v.property⟩
  let S := Subtype.val '' Function.periodicPts f
  refine ⟨S, (periodic_nonempty f).image _, ?_, ?_⟩
  · rintro _ ⟨v, _, rfl⟩
    exact v.property
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, heq⟩ := (Function.bijOn_periodicPts f).surjOn hv
    exact ⟨u.val, ⟨u, hu, rfl⟩, heq ▸ edge u⟩

/-- For every comparison constant, a nonzero complex row vector intertwines the
damped transpose rotation with a column-stochastic matrix. Its index type is the
disjoint union of every phase's stored pieces, including inactive occurrences. -/
theorem stochastic_realization (C : Certificate I ρ Γ) :
    ∃ (Q : Matrix (Σ v, I v) (Σ v, I v) ℝ) (z : (Σ v, I v) → ℂ),
      Q ∈ Matrix.colStochastic ℝ _ ∧ z ≠ 0 ∧
      z ᵥ* Q.map Complex.ofRealHom = ((ρ : ℂ) * star (generator : ℂ)) • z := by
  obtain ⟨S, nonempty, minS, pred⟩ := C.recurrent_minima
  let z (a : Σ v, I v) : ℂ :=
    if a.1 ∈ S ∧ C.pieces a.1 a.2 axis = C.value a.1 axis then
      (C.value a.1 axis)⁻¹ • crossRow (C.pieces a.1 a.2) else 0
  have rowEq {v : V} (hv : v ∈ S) (i : C.Active v) : z ⟨v, i.val⟩ = C.row v i := by
    simp only [z, hv, i.property, and_self, if_true, row]
  have subset {v : V} (hv : v ∈ S) : C.tangent v ⊆ convexHull ℝ (Set.range z) := by
    apply convexHull_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨v, i.val⟩, rowEq hv i⟩
  have nonzero : z ≠ 0 := by
    obtain ⟨v, hv⟩ := nonempty
    have anchor := subset hv (C.anchor_mem (minS v hv))
    intro hz
    rw [hz] at anchor
    change (1 / 4 : ℂ) ∈ convexHull ℝ (Set.range (fun _ : Σ v, I v => (0 : ℂ))) at anchor
    have impossible : (1 / 4 : ℂ) ∈ ({0} : Set ℂ) :=
      convexHull_min Set.range_const_subset (convex_singleton _) anchor
    norm_num at impossible
  have closed (a : Σ v, I v) : rowAdvance ρ (z a) ∈ convexHull ℝ (Set.range z) := by
    rcases a with ⟨v, i⟩
    by_cases hi : v ∈ S ∧ C.pieces v i axis = C.value v axis
    · let j : C.Active v := ⟨i, hi.2⟩
      change rowAdvance ρ (z ⟨v, j.val⟩) ∈ _
      rw [rowEq hi.1 j]
      obtain ⟨u, hu, e⟩ := pred v hi.1
      exact subset hu (C.pull_active_mem (minS u hu) e j)
    · have zero : z ⟨v, i⟩ = 0 := if_neg hi
      rw [zero, rowAdvance, mul_zero]
      exact subset_convexHull _ _ ⟨⟨v, i⟩, zero⟩
  choose w wn wsum wmix using fun j => weights_of_mem_hull z _ (closed j)
  let Q : Matrix (Σ v, I v) (Σ v, I v) ℝ := fun i j => w j i
  refine ⟨Q, z, Matrix.mem_colStochastic_iff_sum.mpr ⟨fun i j => wn j i, wsum⟩, nonzero, ?_⟩
  funext j
  change ∑ i, z i * (Q i j : ℂ) = (ρ : ℂ) * star (generator : ℂ) * z j
  simpa only [Q, Complex.real_smul, rowAdvance, mul_comm (z _) _] using wmix j

/-- The complexified stochastic operator acting on row vectors has the required
nonreal eigenvalue for positive damping, on exactly the total occurrence budget. -/
theorem stochastic_eigenvalue (C : Certificate I ρ Γ) :
    ∃ Q : Matrix (Σ v, I v) (Σ v, I v) ℝ, Q ∈ Matrix.colStochastic ℝ _ ∧
      Module.End.HasEigenvalue (Q.map Complex.ofRealHom).vecMulLinear ((ρ : ℂ) * star (generator : ℂ)) := by
  obtain ⟨Q, z, hQ, hz, hmix⟩ := C.stochastic_realization
  exact ⟨Q, hQ, Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hmix, hz⟩)⟩

end Certificate
end
end Max.AttenuatedQuadraticTangent

/-- info: 'Max.AttenuatedQuadraticTangent.Certificate.stochastic_realization' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.Certificate.stochastic_realization

/-- info: 'Max.AttenuatedQuadraticTangent.Certificate.stochastic_eigenvalue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.Certificate.stochastic_eigenvalue
