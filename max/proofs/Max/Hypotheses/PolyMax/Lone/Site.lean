import Max.Hypotheses.PolyMax.Lone.Identity

/-! # Distances between the sites at an equilibrium

Paired with the weights at a point that is not a site, the squared
distances from the point to the sites give the potential
(`Lone.square`). At an equilibrium, `Lone.shift` at a site therefore
pairs the weights with the squared distances from that site to all
sites: the result is the potential plus the sum of the weights times
the squared distance from the equilibrium to that site (`Lone.site`).
Summing over the sites with the weights, the products of two weights
times the squared distance between their sites sum to twice the
potential times the sum of the weights (`Lone.lagrange`). No condition
is put on the signs of the charges or on the positions of the sites.

With every charge but one positive, `Lone.site` at the site of that
charge has a positive left side as soon as a second site is elsewhere
(`Lone.site_pos`). So at every equilibrium the potential exceeds minus
the sum of the weights times the squared distance to that site.
-/

namespace Max.Hypotheses.PolyMax.Lone

open Electrostatics Finset Challenge

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {k : Fin n}

/-- At a point that is not a site, the weights paired with the squared distances to the
sites give the potential. -/
theorem square (hx : ∀ j, x ≠ p j) :
    ∑ j, weight p q x j * dist x (p j) ^ 2 = potential q p x := by
  simp only [potential,Kelvin.potential,weight]
  refine sum_congr rfl fun j _ => ?_
  have r := (dist_pos.mpr (hx j)).ne'
  field_simp

/-- At an equilibrium, the weights paired with the squared distances from one site to all
sites give the potential plus the sum of the weights times the squared distance from the
equilibrium to that site. -/
theorem site (hx : x ∈ equilibria q p) (i : Fin n) :
    ∑ j, weight p q x j * dist (p i) (p j) ^ 2 =
      potential q p x + (∑ j, weight p q x j) * dist x (p i) ^ 2 := by
  rw [shift hx (p i),square (mem_iff.mp hx).1,dist_comm (p i) x]

/-- At an equilibrium, the products of two weights times the squared distance between their
sites, summed over all ordered pairs of sites, give twice the potential times the sum of
the weights. -/
theorem lagrange (hx : x ∈ equilibria q p) :
    ∑ i, ∑ j, weight p q x i * weight p q x j * dist (p i) (p j) ^ 2 =
      2 * (potential q p x * ∑ j, weight p q x j) := by
  have row (i : Fin n) : ∑ j, weight p q x i * weight p q x j * dist (p i) (p j) ^ 2 =
      potential q p x * weight p q x i +
        (∑ j, weight p q x j) * (weight p q x i * dist x (p i) ^ 2) := by
    simp only [mul_assoc]
    rw [← mul_sum,site hx i]
    ring
  rw [sum_congr rfl fun i _ => row i,sum_add_distrib,← mul_sum,← mul_sum,
    square (mem_iff.mp hx).1]
  ring

/-- With every charge but that of site k positive and some site not at site k, the potential
at an equilibrium plus the sum of its weights times its squared distance from site k is
positive. -/
theorem site_pos (pos : ∀ j, j ≠ k → 0 < q j) (hx : x ∈ equilibria q p) {i : Fin n}
    (hi : p i ≠ p k) : 0 < potential q p x + (∑ j, weight p q x j) * dist x (p k) ^ 2 := by
  have away := (mem_iff.mp hx).1
  have ne : i ≠ k := fun e => hi (e ▸ rfl)
  have w (j : Fin n) (hj : j ≠ k) : 0 < weight p q x j :=
    div_pos (pos j hj) (pow_pos (dist_pos.mpr (away j)) 3)
  rw [← site hx k]
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ i,mul_pos (w i ne)
    (pow_pos (dist_pos.mpr hi.symm) 2)⟩
  rcases eq_or_ne j k with rfl | hj
  · rw [dist_self]
    simp
  · exact mul_nonneg (w j hj).le (sq_nonneg _)

end

end Max.Hypotheses.PolyMax.Lone
