import Max.Hypotheses.PolyMax.Projective.Finite
import Max.Hypotheses.PolyMax.Projective.Signs
import Max.Hypotheses.PolyMax.LocalDegree

/-! # Regular solution sets and their mixed restrictions -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Index
open scoped Classical

variable {n b : ℕ} {d c c' : Fin n → ℝ} {r r' : Fin b → ℝ}
  {S T : Finset (Fin b → ℂ)} {s : Finset (Fin b)} {y : Fin b → ℂ}

/-- All pole-free ordered solutions, with nonvanishing frozen row slopes. -/
structure Fiber (d c : Fin n → ℝ) (r : Fin b → ℝ) (S : Finset (Fin b → ℂ)) : Prop where
  mem : ∀ y, y ∈ S ↔ NoPole d y ∧ system d c r y = 0
  simple : ∀ y ∈ S, ∀ i, slope d (weights d c r y) y i ≠ 0

@[simp] theorem project_empty (y : Fin b → ℂ) : project ∅ y = y :=
  project_eq.mpr (by simp)

@[simp] theorem mixed_empty (d c : Fin n → ℝ) (r : Fin b → ℝ) : mixed d c r ∅ = system d c r := by
  funext y
  simp [mixed]

theorem system_regular_iff (pos : ∀ i, 0 ≤ r i) (hn : NoPole d y)
    (eq : system d c r y = 0) :
    Function.Bijective (fderiv ℝ (system d c r) y) ↔
      ∀ i, slope d (weights d c r y) y i ≠ 0 := by
  simpa only [mixed_empty] using mixed_regular_iff pos hn
    (show mixed d c r ∅ y = 0 by rwa [mixed_empty])

theorem exists_fiber [NeZero n] (hd : Function.Injective d) (zero : d 0 = 0)
    (nz : ∀ j, c j ≠ 0) (pos : ∀ i, 0 ≤ r i)
    (reg : ∀ y, NoPole d y → system d c r y = 0 → ∀ i, slope d (weights d c r y) y i ≠ 0) :
    ∃ S, Fiber d c r S := by
  have fin := finite_solutions hd zero nz pos
  refine ⟨fin.toFinset, fun y => fin.mem_toFinset, fun y hy => ?_⟩
  have h := fin.mem_toFinset.mp hy
  exact reg y h.1 h.2

theorem ae_fiber [NeZero n] (hd : Function.Injective d) (zero : d 0 = 0)
    (pos : ∀ i, 0 ≤ r i) : ∀ᵐ c : Fin n → ℝ, ∃ S, Fiber d c r S := by
  filter_upwards [ae_regular hd r] with c h
  exact exists_fiber hd zero h.1 pos fun y hn eq i => (h.2 y hn eq i).1

/-- Only fixed points of the projection can solve the mixed system. -/
def restricted (d : Fin n → ℝ) (S : Finset (Fin b → ℂ)) (s : Finset (Fin b))
    (a : Fin b → Finset (Fin n)) : Finset (Fin b → ℂ) :=
  S.filter fun y => project s y = y ∧ labels d s y = a

theorem Fiber.restricted_iff (h : Fiber d c r S) (s : Finset (Fin b))
    (a : Fin b → Finset (Fin n)) (y : Fin b → ℂ) :
    y ∈ restricted d S s a ↔
    (NoPole d (project s y) ∧ labels d s y = a) ∧ mixed d c r s y = 0 := by
  rw [restricted,mem_filter,h.mem,mixed_zero]
  constructor
  · rintro ⟨⟨hn,hz⟩,eq,ha⟩
    exact ⟨⟨by rwa [eq],ha⟩,eq,hz⟩
  rintro ⟨⟨hn,ha⟩,eq,hz⟩
  exact ⟨⟨by rwa [eq] at hn,hz⟩,eq,ha⟩

theorem Fiber.restricted_regular (h : Fiber d c r S) (pos : ∀ i, 0 ≤ r i)
    (s : Finset (Fin b)) (a : Fin b → Finset (Fin n)) :
    ∀ y ∈ restricted d S s a, Function.Bijective (fderiv ℝ (mixed d c r s) y) := by
  intro y hy
  have mem := (mem_filter.mp hy).1
  exact (mixed_regular_iff pos ((h.mem y).mp mem).1
    ((h.restricted_iff s a y).mp hy).2).mpr (h.simple y mem)

end
end Max.Hypotheses.PolyMax.Projective
