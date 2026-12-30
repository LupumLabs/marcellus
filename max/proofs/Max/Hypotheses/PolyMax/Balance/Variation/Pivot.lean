import Max.Hypotheses.PolyMax.Balance.Transverse.Marked

/-! # An arbitrary pivot for weighted Rolle

The pivot may coincide with a sampled slope, fall between two slopes,
or lie beyond all of them. The coefficients are nontrivial after
combining repeated slopes exactly when they detect some function
of the slope.
-/

namespace Max.Hypotheses.PolyMax.PowerKernel

open Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {a c : ι → ℝ} {β b x : ℝ}

/-- Nonzero as a linear functional on functions of the slope.
This permits exact cancellations in some, but not all, fibers. -/
def Detects (a c : ι → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ∑ i, c i * f (a i) ≠ 0

/-- An arbitrary pivot can be inserted as a zero-coefficient term. -/
theorem pivot_derivative (c : ι → ℝ) (β : ℝ) (pos : ∀ i, 0 < 1 + a i * x)
    (pb : 0 < 1 + b * x) :
    HasDerivAt (fun t => (1 + b * t) ^ β * ∑ i, c i * value β (a i) t)
      (β * (1 + b * x) ^ (β - 1) *
        ∑ i, c i * (b - a i) * value (β + 1) (a i) x) x := by
  classical
  let I := (univ : Finset ι).map Function.Embedding.some
  let A (i : Option ι) := i.elim b a
  let C (i : Option ι) := i.elim 0 c
  have hn : none ∉ I := by simp [I]
  have hp : ∀ i ∈ insert none I, 0 < 1 + A i * x := by
    rintro (_ | i) _
    · exact pb
    exact pos i
  have h := weighted_derivative C β hn hp
  rw [show A none = b from rfl] at h
  simpa [sum_insert hn, C, I, A] using h

/-- At a marked zero, the new power sum vanishes too. -/
theorem pivot_zero (b : ℝ) (pos : ∀ i, 0 < 1 + a i * x)
    (root : ∑ i, c i * value β (a i) x = 0)
    (mark : ∑ i, c i * tangent β (a i) x = 0) :
    ∑ i, c i * (b - a i) * value (β + 1) (a i) x = 0 := by
  calc
    _ = b * (∑ i, c i * value β (a i) x) - (1 + b*x) * (∑ i, c i * tangent β (a i) x) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold tangent value
      rw [show -(β + 1) = -β - 1 by ring, Real.rpow_sub_one (pos i).ne']
      have := pos i
      field_simp
      ring
    _ = 0 := by rw [root, mark, mul_zero, mul_zero, sub_zero]

/-- The pivot operation preserves nontriviality when there is at least
one root. Otherwise the original functional is supported at the pivot. -/
theorem Detects.pivot (h : Detects a c) (pb : 0 < 1 + b * x)
    (root : ∑ i, c i * value β (a i) x = 0) :
    Detects a (fun i => c i * (b - a i)) := by
  by_contra bad
  unfold Detects at bad
  push Not at bad
  have concentrate (f : ℝ → ℝ) : ∑ i, c i * f (a i) = (∑ i, c i) * f b := by
    rw [← sub_eq_zero, sum_mul, ← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl (g := fun i => c i * (b - a i) *
      ((f (a i) - f b) / (b - a i))) ?_) (bad (fun y => (f y - f b) / (b - y)))
    intro i _
    by_cases e : b = a i
    · simp [e]
    have := sub_ne_zero.mpr e
    field_simp
  rw [concentrate (fun y => value β y x)] at root
  have zero := (mul_eq_zero.mp root).resolve_right (Real.rpow_pos_of_pos pb (-β)).ne'
  obtain ⟨f, ne⟩ := h
  exact ne (by rw [concentrate, zero, zero_mul])

end
end Max.Hypotheses.PolyMax.PowerKernel
