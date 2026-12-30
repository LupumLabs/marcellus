import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Eliminate
import Max.Hypotheses.PolyMax.ComplexDegree.Limit

/-! # Nonzero limiting lifts at contact positions -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Cut

variable {n : ℕ} {p : Fin n → Space} {s : Finset (Fin n)}
  {j : Fin n} {x : V} {u : Fin n → ℂ}

abbrev model (p : Fin n → Space) (j : Fin n) (s : Finset (Fin n)) :=
  (Chart.cut s).frame p j 0 0

@[simp] theorem rate (p : Fin n → Space) (j : Fin n) (s : Finset (Fin n)) (i) :
    (model p j s).rate i = 1 := rfl

@[simp] theorem delta (p : Fin n → Space) (j : Fin n) (s : Finset (Fin n)) (x : V) (i) :
    (model p j s).delta x i = arm p x i := by
  simp [Frame.delta, model, Chart.frame, arm]

@[simp] theorem arm_sq (p : Fin n → Space) (x : V) (i) :
    square (arm p x i) = quad x (p i) := (quad_eq x (p i)).symm

def ratio (j : Fin n) (u : Fin n → ℂ) (i : Fin n) := u i ^ 3 / u j ^ 3

theorem ratio_mul (nz : u j ≠ 0) (i : Fin n) :
    u j ^ 3 * ratio j u i = u i ^ 3 := mul_div_cancel₀ _ (pow_ne_zero _ nz)

structure Solution (p : Fin n → Space) (j : Fin n) (s : Finset (Fin n))
    (x : V) (u : Fin n → ℂ) : Prop where
  contact : Contact p j s x (ratio j u)
  outside : ∀ i, i ∉ s → u i ^ 2 * quad x (p i) = 1
  nz : ∀ i, u i ≠ 0

theorem root_iff (weak : j ∉ s) {z : Lift.Point n} :
    (model p j s).system z = 0 ∧ (∀ i, invDist z i ≠ 0) ↔
      Solution p j s (pos z) (invDist z) := by
  have no : j ∉ (Chart.cut s).support := weak
  rw [Frame.root_iff, Chart.force_zero no]
  simp only [Chart.support, delta, arm_sq]
  have scale (nz : invDist z j ≠ 0) :
      (invDist z j ^ 3) •
          (arm p (pos z) j + ∑ i ∈ s, ratio j (invDist z) i • arm p (pos z) i) =
        (invDist z j ^ 3) • arm p (pos z) j +
          ∑ i ∈ s, (invDist z i ^ 3) • arm p (pos z) i := by
    simp only [smul_add, Finset.smul_sum, ← mul_smul, ratio_mul nz]
  have target (i) : (model p j s).target i = if i ∈ s then 0 else 1 := by
    simp [model, Chart.frame]
  constructor
  · rintro ⟨⟨bal, aux⟩, nz⟩
    refine ⟨⟨fun i hi => ?_, ?_⟩, fun i hi => ?_, nz⟩
    · have e := aux i
      rw [target, if_pos hi] at e
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (nz i))
    · rw [← scale (nz j)] at bal
      exact (smul_eq_zero.mp bal).resolve_left (pow_ne_zero _ (nz j))
    · rw [aux, target, if_neg hi]
  intro h
  refine ⟨⟨?_, fun i => ?_⟩,h.nz⟩
  · rw [← scale (h.nz j), h.contact.balance, smul_zero]
  · rw [target]
    split
    · next hi => rw [h.contact.null i hi, mul_zero]
    · next hi => exact h.outside i hi

end Cut

end
end Max.Hypotheses.PolyMax.ComplexDegree
