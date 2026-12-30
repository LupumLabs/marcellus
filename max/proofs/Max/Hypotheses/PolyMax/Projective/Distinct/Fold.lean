import Max.Hypotheses.PolyMax.Projective.Count.Power

/-! # Choosing one representative per conjugacy class of ordered solutions -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Index
open scoped Classical

variable {n b : ℕ} {d c c' : Fin n → ℝ} {r r' : Fin b → ℝ}
  {S T : Finset (Fin b → ℂ)} {s : Finset (Fin b)} {y : Fin b → ℂ}

variable {v : Fin b → ℂ} {σ : Finset (Fin n) → ℝ}

/-- Fold each slot into the closed upper half-plane. -/
def fold (z : ℂ) := if 0 ≤ z.im then z else conj z

theorem fold_nonneg (z : ℂ) : 0 ≤ (fold z).im := by
  unfold fold
  split
  · assumption
  · simp [le_of_not_ge ‹¬0 ≤ z.im›]

@[simp] theorem fold_conj (z : ℂ) : fold (conj z) = fold z := by
  rcases lt_trichotomy z.im 0 with h|h|h
  · simp [fold,h.not_ge,h.le]
  · rw [Complex.conj_eq_iff_im.mpr h]
  simp [fold,h.not_ge,h.le]

def orbit (y : Fin b → ℂ) :=
  Fintype.piFinset fun i => ({y i,conj (y i)} : Finset ℂ)

theorem mem_orbit : v ∈ orbit y ↔ ∀ i, v i = y i ∨ v i = conj (y i) := by
  simp [orbit,Fintype.mem_piFinset]

theorem fold_mem (y : Fin b → ℂ) : fold ∘ y ∈ orbit y := by
  simp only [mem_orbit,Function.comp_apply,fold]
  intro i
  split <;> simp

theorem mem_fold (y : Fin b → ℂ) : y ∈ orbit (fold ∘ y) := by
  simp only [mem_orbit,Function.comp_apply,fold]
  intro i
  split <;> simp

theorem fold_eq_of_mem (hy : ∀ i, 0 ≤ (y i).im) (hv : v ∈ orbit y) : fold ∘ v = y := by
  funext i
  have h : fold (y i) = y i := if_pos (hy i)
  rcases mem_orbit.mp hv i with eq|eq
  · exact (congrArg fold eq).trans h
  rw [Function.comp_apply,eq,fold_conj,h]

theorem weights_orbit (d c : Fin n → ℝ) (r : Fin b → ℝ) (hv : v ∈ orbit y) :
    weights d c r v = weights d c r y := by
  funext j
  refine congrArg (c j * ·) (prod_congr rfl fun i _ => ?_)
  rcases mem_orbit.mp hv i with h|h
  · rw [h]
  rw [h,factor_eq,factor_eq,← conj_form,Complex.norm_conj]

theorem Fiber.orbit_subset (h : Fiber d c r S) (hy : y ∈ S) : orbit y ⊆ S := by
  intro v hv
  obtain ⟨hn,eq⟩ := (h.mem y).mp hy
  refine (h.mem v).mpr ⟨?_,?_⟩
  · intro i j
    rcases mem_orbit.mp hv i with e|e
    · rw [e]
      exact hn i j
    rw [e]
    exact hn.conj_right i j
  funext i
  have hz : row d (weights d c r y) (y i) = 0 := congrFun eq i
  rw [system,weights_orbit d c r hv,Pi.zero_apply]
  rcases mem_orbit.mp hv i with e|e
  · rwa [e]
  rw [e,← conj_row,hz,map_zero]

/-- At a real crossing keep only roots with nonzero price. -/
def chosen (d c : Fin n → ℝ) (r : Fin b → ℝ) (σ : Finset (Fin n) → ℝ)
    (S : Finset (Fin b → ℂ)) :=
  S.filter fun y => ∀ i, 0 ≤ (y i).im ∧ price d (weights d c r y) σ (y i) ≠ 0

theorem mem_chosen :
    y ∈ chosen d c r σ S ↔ y ∈ S ∧ ∀ i, 0 ≤ (y i).im ∧
      price d (weights d c r y) σ (y i) ≠ 0 :=
  mem_filter

theorem Fiber.fold_mem_chosen (h : Fiber d c r S) (hy : y ∈ S)
    (nz : mass d c r σ y ≠ 0) : fold ∘ y ∈ chosen d c r σ S := by
  refine mem_chosen.mpr ⟨h.orbit_subset hy (fold_mem y), fun i => ⟨fold_nonneg _,?_⟩⟩
  have hi := prod_ne_zero_iff.mp nz i (mem_univ _)
  rw [weights_orbit _ _ _ (fold_mem y),Function.comp_apply,fold]
  split
  · exact hi
  rwa [price_conj]

end
end Max.Hypotheses.PolyMax.Projective
