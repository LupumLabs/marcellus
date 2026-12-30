import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Monomial
import Mathlib.LinearAlgebra.Matrix.Permanent

/-! # A permanent from a single Coulomb fiber -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset

variable {n D : ℕ} {p : Fin n → Space} {a : Fin n → ℂ}
  {h : Bounded (Lift.system p) D}

/-- Each row mixes the signed distances before division by its own distance. -/
def mix (A : Matrix (Fin n) (Fin n) ℂ) (r : Fin n → ℂ) :=
  ∏ i, (∑ j, A i j * r j) / r i

private theorem expand (A : Matrix (Fin n) (Fin n) ℂ) (r : Fin n → ℂ) :
    mix A r = ∑ u : Fin n → Fin n, (∏ i, A i (u i)) * monomial u r := by
  simp only [mix,Finset.sum_div]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro u _
  rw [monomial,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => mul_div_assoc ..

/-- The identity holds for arbitrary complex entries, independently of
the strengths and without any normalization of the matrix. -/
theorem permanent (gp : General p) (ha : a ∈ locus h) (A : Matrix (Fin n) (Fin n) ℂ) :
    (∑ z ∈ h.fiber a, mix A (Lift.radii z)) = degree n * A.permanent := by
  classical
  simp_rw [expand]
  rw [sum_comm,← A.permanent_transpose,Matrix.permanent,mul_sum]
  symm
  refine sum_of_injOn (fun e : Equiv.Perm (Fin n) => ⇑e) Equiv.coe_fn_injective.injOn
    (fun _ _ => mem_univ _) ?_ ?_
  · intro u _ miss
    have bad : ¬ Function.Surjective u := by
      intro surj
      exact miss ⟨Equiv.ofBijective u ⟨Finite.injective_iff_surjective.mpr surj,surj⟩,mem_univ _,rfl⟩
    obtain ⟨j,hj⟩ := not_forall.mp bad
    rw [← mul_sum,missing gp ha (not_exists.mp hj),mul_zero]
  intro e _
  rw [← mul_sum,permutation gp ha e,mul_comm]
  rfl

/-- Equal entries give the power-mean test. -/
theorem sum_power (gp : General p) (ha : a ∈ locus h) :
    ∑ z ∈ h.fiber a, (∑ i, Lift.radii z i)^n / (∏ i, Lift.radii z i) =
      degree n * (n.factorial : ℂ) := by
  have eq := permanent gp ha (Matrix.of fun _ _ => (1:ℂ))
  simpa only [mix,Matrix.of_apply,one_mul,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    Matrix.permanent,one_pow,sum_const,nsmul_eq_mul,mul_one,Fintype.card_perm] using eq

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
