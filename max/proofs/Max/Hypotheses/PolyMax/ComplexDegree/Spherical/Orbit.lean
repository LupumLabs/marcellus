import Max.Hypotheses.PolyMax.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Order.Chebyshev

/-! # A finite circle average retains the constant coefficient -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {n : ℕ} {ζ : ℂ}

private theorem powers (prim : IsPrimitiveRoot ζ n) {k : ℕ} (pos : 0 < k) (lt : k < n) :
    ∑ j : Fin n, (ζ ^ j.val) ^ k = 0 := by
  have nz := sub_ne_zero.mpr (mt (prim.pow_eq_one_iff_dvd k).mp
    (Nat.not_dvd_of_pos_of_lt pos lt))
  simp_rw [← pow_mul,Nat.mul_comm _ k,pow_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => (ζ^k)^j)]
  apply (mul_eq_zero.mp _).resolve_right nz
  rw [geom_sum_mul,← pow_mul,Nat.mul_comm k n,pow_mul,prim.pow_eq_one,one_pow,sub_self]

private theorem retain (s : Finset ι) (A B : ι → ℂ)
    (prim : IsPrimitiveRoot ζ n) (size : s.card < n) :
    (∑ j : Fin n, ∏ i ∈ s, (ζ ^ j.val * B i + A i)) = n * ∏ i ∈ s, A i := by
  classical
  simp_rw [prod_add,prod_mul_distrib,prod_const]
  rw [sum_comm,sum_eq_single ∅]
  · simp
  · intro t ht ne
    rw [← sum_mul,← sum_mul,powers prim (card_pos.mpr (nonempty_iff_ne_empty.mpr ne))
      ((card_le_card (mem_powerset.mp ht)).trans_lt size),zero_mul,zero_mul]
  · simp

/-- A polynomial of degree below the orbit size cannot hide its
constant coefficient in cancellation around the orbit. -/
theorem orbit_lower (s : Finset ι) (A B : ι → ℂ)
    (prim : IsPrimitiveRoot ζ n) (size : s.card < n) :
    (n:ℝ) * ‖∏ i ∈ s, A i‖^2 ≤
      ∑ j : Fin n, ‖∏ i ∈ s, (ζ ^ j.val * B i + A i)‖^2 := by
  let f (j : Fin n) := ∏ i ∈ s, (ζ ^ j.val * B i + A i)
  have pos : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt size
  have le := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (univ : Finset (Fin n)) f) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => ‖f j‖))
  have id : ∑ j, f j = n * ∏ i ∈ s, A i := retain s A B prim size
  rw [id,norm_mul,Complex.norm_natCast,card_univ,Fintype.card_fin,mul_pow,
    sq (n:ℝ),mul_assoc] at le
  exact (mul_le_mul_iff_right₀ pos).mp le

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
