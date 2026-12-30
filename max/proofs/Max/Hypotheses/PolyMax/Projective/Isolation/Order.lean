import Max.Hypotheses.PolyMax.Projective.Isolation.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-! # Finite order of a frozen row -/

namespace Max.Hypotheses.PolyMax.Projective

open Finset
open scoped Classical ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {d w : Fin n → ℝ} {u : ℂ} {l : ℕ}

theorem Order.conjugate (h : Order d w u l) : Order d w (conj u) l := by
  refine ⟨fun m hm => ?_,?_⟩
  · rw [← conj_moment,h.1 m hm,map_zero]
  rw [← conj_moment]
  exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr h.2

/-- The fractional-linear change of nodes preserves distinctness, so
the first n moment rows cannot all annihilate a nonzero weight vector. -/
theorem exists_order (hd : Function.Injective d) (nw : ∃ j, w j ≠ 0)
    (off : ∀ j, form (d j) u ≠ 0) (zero : row d w u = 0) :
    ∃ l, 0 < l ∧ l < n ∧ Order d w u l := by
  have inj : Function.Injective (fun j => (d j : ℂ) / form (d j) u) := by
    intro i j eq
    have e := (div_eq_div_iff (off i) (off j)).mp eq
    apply hd
    apply Complex.ofReal_injective
    simp only [form] at e
    linear_combination e
  have nonempty : ∃ m, m < n ∧ moment d w u m ≠ 0 := by
    by_contra! h
    have eq := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (v := fun j => (w j : ℂ) / form (d j) u) inj (fun m => h m m.isLt)
    obtain ⟨j,hj⟩ := nw
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr hj) (off j) (congrFun eq j)
  obtain ⟨lt,ne⟩ := Nat.find_spec nonempty
  refine ⟨Nat.find nonempty,Nat.pos_of_ne_zero ?_,lt,fun m hm => ?_,ne⟩
  · intro eq
    rw [eq,moment_zero,zero] at ne
    contradiction
  exact by_contra fun bad => Nat.find_min nonempty hm ⟨hm.trans lt,bad⟩

end
end Max.Hypotheses.PolyMax.Projective
