import Max.Hypotheses.PolyMax.Projective.Distinct.Merge

/-! # The falling-factorial bound on injective upper-half-plane solutions -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Index
open scoped Classical

variable {n b : ℕ} {d c c' : Fin n → ℝ} {r r' : Fin b → ℝ}
  {S T : Finset (Fin b → ℂ)} {s : Finset (Fin b)} {y : Fin b → ℂ}

def Upper (y : Fin b → ℂ) := ∀ i, 0 < (y i).im

theorem Upper.noPole (h : Upper y) (d : Fin n → ℝ) : NoPole d y := by
  intro i j h0
  have hi := congrArg Complex.im h0
  simp [form,(h i).ne'] at hi
  simp [form,hi] at h0

theorem Fiber.chosen_of_upper (h : Fiber d c r S) (σ : Finset (Fin n) → ℝ)
    (upper : Upper y) (sol : system d c r y = 0) : y ∈ chosen d c r σ S := by
  refine mem_chosen.mpr ⟨(h.mem y).mpr ⟨upper.noPole _,sol⟩,fun i => ⟨(upper i).le,?_⟩⟩
  simp [price,(upper i).ne']

/-- Every injective upper tuple contributes one. Real representatives are allowed
in the larger family whose cardinality is exactly the descending factorial. -/
theorem upper_count {d c : Fin (n+1) → ℝ} (hd : StrictMono d) (zero : d 0 = 0)
    (nz : ∀ j, c j ≠ 0) (pos : ∀ i, 0 ≤ r i) (all : RegularMerges d c r)
    (A : Finset (Fin b → ℂ))
    (ok : ∀ y ∈ A, Upper y ∧ Function.Injective y ∧ system d c r y = 0) :
    A.card ≤ (budget c).descFactorial b := by
  obtain ⟨σ,cal⟩ := calibration hd zero nz
  obtain ⟨S,h⟩ := all.fiber
  rw [← cal.distinct pos all h]
  refine card_le_card fun y hy => ?_
  obtain ⟨upper,inj,sol⟩ := ok y hy
  exact mem_filter.mpr ⟨h.chosen_of_upper σ upper sol,inj⟩

end
end Max.Hypotheses.PolyMax.Projective
