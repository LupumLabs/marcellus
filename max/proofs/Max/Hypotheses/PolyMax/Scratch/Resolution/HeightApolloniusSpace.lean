import Max.Hypotheses.PolyMax.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # A space of sampled monomials with squarefree radii

The sample and the chosen representative sites stay fixed throughout.
A word is a spatial monomial times a product of distinct distances.
The size index bounds each spatial exponent plus the number of distances.
A function has cost d if multiplication by it raises this index by at
most d. The matrix bound below applies to arbitrary columns, including
ones chosen with unrelated coefficients.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSpace

open Finset Module Submodule

set_option autoImplicit false
noncomputable section

variable {I J : Type*} {p : I → Space} {x : J → Space}
  {d e : ℕ} {f g : J → ℝ}

def word (p : I → Space) (x : J → Space) (a : Fin 3 → ℕ) (U : Finset I) (z : J) :=
  (∏ j, x z j ^ a j) * ∏ i ∈ U, dist (x z) (p i)

def stage (p : I → Space) (x : J → Space) (d : ℕ) : Submodule ℝ (J → ℝ) :=
  span ℝ {h | ∃ a U, (∀ j, a j + U.card ≤ d) ∧ h = word p x a U}

def Cost (p : I → Space) (x : J → Space) (d : ℕ) (f : J → ℝ) :=
  ∀ e : ℕ, ∀ g ∈ stage p x e, f * g ∈ stage p x (d+e)

theorem basis (p : I → Space) (x : J → Space) (a : Fin 3 → ℕ) (U : Finset I)
    (fit : ∀ j, a j + U.card ≤ d) : word p x a U ∈ stage p x d :=
  subset_span ⟨a,U,fit,rfl⟩

theorem mono (p : I → Space) (x : J → Space) (le : d ≤ e) :
    stage p x d ≤ stage p x e := by
  apply span_mono
  rintro _ ⟨a,U,h,rfl⟩
  exact ⟨a,U,fun j => (h j).trans le,rfl⟩

theorem member (h : Cost p x d f) : f ∈ stage p x d := by
  have one : (1 : J → ℝ) ∈ stage p x 0 := by
    convert basis p x (fun _ => 0) ∅ (d := 0) (by simp) using 1
    ext
    simp [word]
  simpa using h 0 1 one

theorem test (h : ∀ (e : ℕ) (a : Fin 3 → ℕ) (U : Finset I),
    (∀ j, a j + U.card ≤ e) → f * word p x a U ∈ stage p x (d+e)) : Cost p x d f := by
  intro e g hg
  induction hg using Submodule.span_induction with
  | mem _ hs =>
    obtain ⟨a,U,fit,rfl⟩ := hs
    exact h e a U fit
  | zero => simp
  | add _ _ _ _ l r => rw [mul_add]; exact add_mem l r
  | smul t _ _ ih => rw [mul_smul_comm]; exact smul_mem _ _ ih

theorem rank [Fintype I] [Fintype J] {M : Matrix J J ℝ}
    (low : ∀ j, Cost p x d (M.col j)) : M.rank ≤ 2^Fintype.card I * (d+1)^3 := by
  classical
  let B (t : Finset I × (Fin 3 → Fin (d+1))) :=
    word p x (fun j => (t.2 j).val) t.1
  have sub : stage p x d ≤ span ℝ (Set.range B) := by
    apply span_mono
    rintro _ ⟨a,U,fit,rfl⟩
    exact ⟨(U,fun j => ⟨a j,by have := fit j; omega⟩),rfl⟩
  have left : span ℝ (Set.range M.col) ≤ stage p x d := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact member (low j)
  rw [Matrix.rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono (left.trans sub)).trans ((finrank_range_le_card B).trans ?_)
  simp

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSpace
