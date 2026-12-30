import Max.Hypotheses.PolyMax.Lone.Hidden.Line

/-! # Marked sites in a larger space

Sites lie in a real inner product space. Mark a set of sites and let
every charge outside it be nonnegative. By the identity
`Hidden.excess`, the potential at a point that is not a site is at
least its value at an equilibrium, plus the sum over the marked sites
of the charge times `Lone.gap` of the two distances to the site, minus
half the sum of the weights at the equilibrium times the squared
distance between the two points (`Hidden.support`). No sign of a
marked charge is assumed.

Let the weights at the equilibrium have nonpositive sum. Among the
points that are not sites and are at its distance from every marked
site, the potential is least at the equilibrium (`Hidden.marked_min`).
If the charges outside the marked set are positive, a point of that
kind with the same potential is at the distance of the equilibrium
from every site (`Hidden.marked_eq`).

At a point z that is not a site, take three times the sum of the
charges times the squared inner products of the displacements of z
from the sites with a vector u, over the fifth powers of the distances,
minus the sum of the weights times the squared norm of u. If the
weights have nonpositive sum, this is nonnegative for every u
orthogonal to the displacements from all marked sites
(`Hidden.transverse`). If moreover the charges outside the marked set
are positive, it is positive for every such u but zero, provided the
weights have negative sum or the displacement from some site is not
orthogonal to u (`Hidden.transverse_pos`). For a unit vector u this
quantity is twice the value at zero stated for the function κ of
`Hidden.line`. For sites of space, `Offplane.hessian_self` equates the
Hessian of the potential on a repeated direction with this quantity.
-/

namespace Max.Hypotheses.PolyMax.Lone.Hidden

open Electrostatics Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} {a : Fin n → V} {q : Fin n → ℝ} {y z u : V} {S : Finset (Fin n)}

/-- With every charge outside the marked set S nonnegative, let z be an equilibrium and y a
point that is not a site. The potential at y is at least the potential at z, plus the sum
over the marked sites of the charge times `Lone.gap` of the distances of z and of y to the
site, minus half the sum of the weights at z times the squared distance from z to y. -/
theorem support (pos : ∀ j ∉ S, 0 ≤ q j) (hz : Equilibrium a q z) (hy : ∀ j, y ≠ a j) :
    Kelvin.potential a q z + ∑ k ∈ S, q k * gap (dist z (a k)) (dist y (a k)) -
      (∑ j, weight a q z j) / 2 * dist y z ^ 2 ≤ Kelvin.potential a q y := by
  have rest : 0 ≤ ∑ j ∈ univ \ S, q j * gap (dist z (a j)) (dist y (a j)) :=
    sum_nonneg fun j hj => mul_nonneg (pos j (mem_sdiff.mp hj).2)
      (gap_nonneg (dist_pos.mpr (hz.1 j)) (dist_pos.mpr (hy j)))
  have split := sum_sdiff (f := fun j => q j * gap (dist z (a j)) (dist y (a j)))
    (subset_univ S)
  linarith [excess hz y]

/-- With every charge outside the marked set S nonnegative, an equilibrium whose weights have
nonpositive sum minimizes the potential among the points that are not sites and are at its
distance from every marked site. -/
theorem marked_min (pos : ∀ j ∉ S, 0 ≤ q j) (hz : Equilibrium a q z)
    (mass : ∑ j, weight a q z j ≤ 0) (hy : ∀ j, y ≠ a j)
    (same : ∀ k ∈ S, dist y (a k) = dist z (a k)) :
    Kelvin.potential a q z ≤ Kelvin.potential a q y := by
  have h := support pos hz hy
  rw [sum_eq_zero fun k hk => by rw [same k hk,gap_self,mul_zero],add_zero] at h
  have m : (∑ j, weight a q z j) / 2 * dist y z ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- With every charge outside the marked set S positive, let z be an equilibrium whose
weights have nonpositive sum. A point that is not a site, at the distance of z from every
marked site and with the potential of z, is at the distance of z from every site. -/
theorem marked_eq (pos : ∀ j ∉ S, 0 < q j) (hz : Equilibrium a q z)
    (mass : ∑ j, weight a q z j ≤ 0) (hy : ∀ j, y ≠ a j)
    (same : ∀ k ∈ S, dist y (a k) = dist z (a k))
    (eq : Kelvin.potential a q y = Kelvin.potential a q z) (j : Fin n) :
    dist y (a j) = dist z (a j) := by
  by_cases hj : j ∈ S
  · exact same j hj
  have term (i : Fin n) (_ : i ∈ univ) : 0 ≤ q i * gap (dist z (a i)) (dist y (a i)) := by
    by_cases hi : i ∈ S
    · rw [same i hi,gap_self,mul_zero]
    · exact mul_nonneg (pos i hi).le (gap_nonneg (dist_pos.mpr (hz.1 i)) (dist_pos.mpr (hy i)))
  have m : (∑ j, weight a q z j) / 2 * dist y z ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have zero : ∑ i, q i * gap (dist z (a i)) (dist y (a i)) = 0 :=
    le_antisymm (by linarith [excess hz y]) (sum_nonneg term)
  have h := (sum_eq_zero_iff_of_nonneg term).mp zero j (mem_univ j)
  by_contra ne
  exact (mul_pos (pos j hj)
    (gap_pos (dist_pos.mpr (hz.1 j)) (dist_pos.mpr (hy j)) (Ne.symm ne))).ne' h

/-- With every charge outside the marked set S nonnegative, let z be a point that is not a
site and whose weights have nonpositive sum, and let u be orthogonal to the displacements of z
from all marked sites. Three times the sum of the charges times the squared inner products
of the displacements with u, over the fifth powers of the distances, is at least the sum of
the weights times the squared norm of u. -/
theorem transverse (pos : ∀ j ∉ S, 0 ≤ q j) (hz : ∀ j, z ≠ a j)
    (mass : ∑ j, weight a q z j ≤ 0) (hu : ∀ k ∈ S, ⟪z - a k, u⟫ = 0) :
    0 ≤ 3 * ∑ j, q j * ⟪z - a j, u⟫ ^ 2 / dist z (a j) ^ 5 -
      (∑ j, weight a q z j) * ‖u‖ ^ 2 := by
  have term (j : Fin n) (_ : j ∈ univ) : 0 ≤ q j * ⟪z - a j, u⟫ ^ 2 / dist z (a j) ^ 5 := by
    by_cases h : j ∈ S
    · rw [hu j h,zero_pow two_ne_zero,mul_zero,zero_div]
    · exact div_nonneg (mul_nonneg (pos j h) (sq_nonneg _))
        (pow_pos (dist_pos.mpr (hz j)) 5).le
  have m := mul_nonpos_of_nonpos_of_nonneg mass (sq_nonneg ‖u‖)
  linarith [sum_nonneg term]

/-- With every charge outside the marked set S positive, let z be a point that is not a site
and whose weights have nonpositive sum, and let u be nonzero and orthogonal to the
displacements of z from all marked sites. Suppose the weights have negative sum or the
displacement of z from some site is not orthogonal to u. Three times the sum of the charges
times the squared inner products of the displacements with u, over the fifth powers of the
distances, exceeds the sum of the weights times the squared norm of u. -/
theorem transverse_pos (pos : ∀ j ∉ S, 0 < q j) (hz : ∀ j, z ≠ a j)
    (mass : ∑ j, weight a q z j ≤ 0) (ne : u ≠ 0) (hu : ∀ k ∈ S, ⟪z - a k, u⟫ = 0)
    (off : ∑ j, weight a q z j < 0 ∨ ∃ i, ⟪z - a i, u⟫ ≠ 0) :
    0 < 3 * ∑ j, q j * ⟪z - a j, u⟫ ^ 2 / dist z (a j) ^ 5 -
      (∑ j, weight a q z j) * ‖u‖ ^ 2 := by
  have term (j : Fin n) (_ : j ∈ univ) : 0 ≤ q j * ⟪z - a j, u⟫ ^ 2 / dist z (a j) ^ 5 := by
    by_cases h : j ∈ S
    · rw [hu j h,zero_pow two_ne_zero,mul_zero,zero_div]
    · exact div_nonneg (mul_nonneg (pos j h).le (sq_nonneg _))
        (pow_pos (dist_pos.mpr (hz j)) 5).le
  have nz : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr ne) 2
  rcases off with neg | ⟨i,hi⟩
  · have m := mul_neg_of_neg_of_pos neg nz
    linarith [sum_nonneg term]
  · have m := mul_nonpos_of_nonpos_of_nonneg mass nz.le
    have some : 0 < ∑ j, q j * ⟪z - a j, u⟫ ^ 2 / dist z (a j) ^ 5 :=
      sum_pos' term ⟨i,mem_univ i,div_pos (mul_pos (pos i fun h => hi (hu i h))
        (by positivity)) (pow_pos (dist_pos.mpr (hz i)) 5)⟩
    linarith

end

end Max.Hypotheses.PolyMax.Lone.Hidden
