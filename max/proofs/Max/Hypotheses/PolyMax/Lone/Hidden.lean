import Max.Hypotheses.PolyMax.Lone.Exterior
import Max.Hypotheses.PolyMax.Lone.Site

/-! # Equilibria of the sites in a larger space

The weights, the field and the potential of sites in a real inner
product space are defined at every point of that space. At an
equilibrium there, `Hidden.shift`, `Hidden.excess` and `Hidden.site`
are the identities `Lone.shift`, `Lone.excess` and `Lone.site`, with no
condition on the signs of the charges, on the positions of the sites or
on the dimension.

Now let the sites lie in space and embed space isometrically and
linearly in a larger space. An equilibrium of the embedded sites that is
not in the embedded space has weights of zero sum (`Hidden.mass_zero`).

Let every charge but one be positive and some site be elsewhere than
the marked site. At an equilibrium of the embedded sites whose weights
have nonpositive sum, the potential is positive (`Hidden.light_pos`). It
is least on the sphere through the equilibrium about the marked site,
among the points that are not sites (`Hidden.sphere_min`). Restricted to
the embedded space this is a lower bound on a sphere in space, so
`Lone.floor_le` applies: the potential at the equilibrium times its
distance from the marked site is at most the sum of the charges
(`Hidden.light_le`). So if the charges have nonpositive sum, every
equilibrium of the embedded sites has weights of positive sum
(`Hidden.mass_pos`) and lies in the embedded space (`Hidden.mem_range`).
The sites need not be off one line.
-/

namespace Max.Hypotheses.PolyMax.Lone.Hidden

open Electrostatics Finset Challenge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} {a : Fin n → V} {p : Fin n → Space} {q : Fin n → ℝ} {y z : V} {k : Fin n}

/-- Paired with the weights at an equilibrium, the squared distances from any point to the
sites exceed those from the equilibrium by the sum of the weights times the squared distance
between the two points. -/
theorem shift (hz : Equilibrium a q z) (y : V) :
    ∑ j, weight a q z j * dist y (a j) ^ 2 =
      ∑ j, weight a q z j * dist z (a j) ^ 2 + (∑ j, weight a q z j) * dist y z ^ 2 := by
  have zero : ∑ j, weight a q z j * ⟪y - z, z - a j⟫ = 0 := by
    have h := congrArg (fun u => ⟪y - z, u⟫) hz.2
    simpa only [field,inner_sum,real_inner_smul_right,inner_zero_right] using h
  have each (j : Fin n) : weight a q z j * dist y (a j) ^ 2 =
      weight a q z j * dist z (a j) ^ 2 + weight a q z j * dist y z ^ 2 +
        2 * (weight a q z j * ⟪y - z, z - a j⟫) := by
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← sub_add_sub_cancel y z (a j),
      norm_add_sq_real]
    ring
  rw [sum_congr rfl fun j _ => each j,sum_add_distrib,sum_add_distrib,← mul_sum,zero,
    ← sum_mul]
  ring

omit [InnerProductSpace ℝ V] in
/-- At a point that is not a site, the weights paired with the squared distances to the
sites give the potential. -/
theorem square (hz : ∀ j, z ≠ a j) :
    ∑ j, weight a q z j * dist z (a j) ^ 2 = Kelvin.potential a q z := by
  simp only [Kelvin.potential,weight]
  refine sum_congr rfl fun j _ => ?_
  have r := (dist_pos.mpr (hz j)).ne'
  field_simp

/-- From an equilibrium to any point the potential changes by the sum over the sites of the
charge times the height of the inverse square root above its tangent line at the squared
distance from the equilibrium, taken at the squared distance from the point, minus half the
sum of the weights at the equilibrium times the squared distance between the two points. -/
theorem excess (hz : Equilibrium a q z) (y : V) :
    Kelvin.potential a q y - Kelvin.potential a q z =
      ∑ j, q j * gap (dist z (a j)) (dist y (a j)) -
        (∑ j, weight a q z j) / 2 * dist y z ^ 2 := by
  calc Kelvin.potential a q y - Kelvin.potential a q z
      = ∑ j, q j * gap (dist z (a j)) (dist y (a j)) -
          1 / 2 * (∑ j, weight a q z j * dist y (a j) ^ 2 -
            ∑ j, weight a q z j * dist z (a j) ^ 2) := by
        simp only [Kelvin.potential,gap,weight,mul_sum,← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
    _ = _ := by
        rw [shift hz y]
        ring

/-- At an equilibrium, the weights paired with the squared distances from one site to all
sites give the potential plus the sum of the weights times the squared distance from the
equilibrium to that site. -/
theorem site (hz : Equilibrium a q z) (i : Fin n) :
    ∑ j, weight a q z j * dist (a i) (a j) ^ 2 =
      Kelvin.potential a q z + (∑ j, weight a q z j) * dist z (a i) ^ 2 := by
  rw [shift hz (a i),square hz.1,dist_comm (a i) z]

/-- With every charge but that of site k positive and some site not at site k, the potential
at an equilibrium plus the sum of its weights times its squared distance from site k is
positive. -/
theorem site_pos (pos : ∀ j, j ≠ k → 0 < q j) (hz : Equilibrium a q z) {i : Fin n}
    (hi : a i ≠ a k) :
    0 < Kelvin.potential a q z + (∑ j, weight a q z j) * dist z (a k) ^ 2 := by
  have ne : i ≠ k := fun e => hi (e ▸ rfl)
  have w (j : Fin n) (hj : j ≠ k) : 0 < weight a q z j :=
    div_pos (pos j hj) (pow_pos (dist_pos.mpr (hz.1 j)) 3)
  rw [← site hz k]
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ i,mul_pos (w i ne)
    (pow_pos (dist_pos.mpr hi.symm) 2)⟩
  rcases eq_or_ne j k with rfl | hj
  · rw [dist_self]
    simp
  · exact mul_nonneg (w j hj).le (sq_nonneg _)

/-- With every charge but that of site k positive, an equilibrium whose weights have
nonpositive sum minimizes the potential among the points at its distance from site k that
are not sites. -/
theorem sphere_min (pos : ∀ j, j ≠ k → 0 < q j) (hz : Equilibrium a q z)
    (mass : ∑ j, weight a q z j ≤ 0) (hy : ∀ j, y ≠ a j)
    (same : dist y (a k) = dist z (a k)) :
    Kelvin.potential a q z ≤ Kelvin.potential a q y := by
  have rest : 0 ≤ ∑ j ∈ univ.erase k, q j * gap (dist z (a j)) (dist y (a j)) :=
    sum_nonneg fun j hj => mul_nonneg (pos j (ne_of_mem_erase hj)).le
      (gap_nonneg (dist_pos.mpr (hz.1 j)) (dist_pos.mpr (hy j)))
  have split : q k * gap (dist z (a k)) (dist y (a k)) +
      ∑ j ∈ univ.erase k, q j * gap (dist z (a j)) (dist y (a j)) =
      ∑ j, q j * gap (dist z (a j)) (dist y (a j)) :=
    add_sum_erase univ (fun j => q j * gap (dist z (a j)) (dist y (a j))) (mem_univ k)
  rw [same,gap_self,mul_zero,zero_add] at split
  have h := excess hz y
  have m : (∑ j, weight a q z j) / 2 * dist y z ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- The potential of the embedded sites at an embedded point is the potential in space. -/
theorem potential_map (e : Space →ₗᵢ[ℝ] V) (x : Space) :
    Kelvin.potential (e ∘ p) q (e x) = potential q p x := by
  simp only [potential,Kelvin.potential,Function.comp_apply,e.dist_map]

/-- An equilibrium of the embedded sites that is not in the embedded space has weights of
zero sum. -/
theorem mass_zero (e : Space →ₗᵢ[ℝ] V) (hz : Equilibrium (e ∘ p) q z)
    (off : z ∉ Set.range e) : ∑ j, weight (e ∘ p) q z j = 0 := by
  by_contra ne
  have h := hz.2
  rw [field_eq,sub_eq_zero] at h
  refine off ⟨(∑ j, weight (e ∘ p) q z j)⁻¹ • ∑ j, weight (e ∘ p) q z j • p j,?_⟩
  have image : ∑ j, weight (e ∘ p) q z j • e (p j) = (∑ j, weight (e ∘ p) q z j) • z :=
    h.symm
  rw [map_smul,map_sum]
  simp only [map_smul]
  rw [image,inv_smul_smul₀ ne]

/-- With every charge but that of site k positive and some site not at site k, the potential
is positive at an equilibrium of the embedded sites whose weights have nonpositive sum. -/
theorem light_pos (e : Space →ₗᵢ[ℝ] V) (pos : ∀ j, j ≠ k → 0 < q j) {i : Fin n}
    (hi : p i ≠ p k) (hz : Equilibrium (e ∘ p) q z)
    (mass : ∑ j, weight (e ∘ p) q z j ≤ 0) : 0 < Kelvin.potential (e ∘ p) q z := by
  have h := site_pos pos hz (i := i) (e.injective.ne hi)
  have m : (∑ j, weight (e ∘ p) q z j) * dist z ((e ∘ p) k) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg mass (sq_nonneg _)
  linarith

/-- With every charge but that of site k positive and some site not at site k, the potential
at an equilibrium of the embedded sites whose weights have nonpositive sum, times its
distance from site k, is at most the sum of the charges. -/
theorem light_le (e : Space →ₗᵢ[ℝ] V) (pos : ∀ j, j ≠ k → 0 < q j) {i : Fin n}
    (hi : p i ≠ p k) (hz : Equilibrium (e ∘ p) q z)
    (mass : ∑ j, weight (e ∘ p) q z j ≤ 0) :
    Kelvin.potential (e ∘ p) q z * dist z (e (p k)) ≤ ∑ j, q j :=
  floor_le pos (dist_pos.mpr (hz.1 k)) (light_pos e pos hi hz mass) fun x hx same =>
    (sphere_min pos hz mass (fun j => e.injective.ne (hx j))
      ((e.dist_map x (p k)).trans same)).trans (potential_map e x).le

/-- With every charge but one positive, some site not at the site of that charge and the
charges of nonpositive sum, every equilibrium of the embedded sites has weights of positive
sum. -/
theorem mass_pos (e : Space →ₗᵢ[ℝ] V) (pos : ∀ j, j ≠ k → 0 < q j) {i : Fin n}
    (hi : p i ≠ p k) (total : ∑ j, q j ≤ 0) (hz : Equilibrium (e ∘ p) q z) :
    0 < ∑ j, weight (e ∘ p) q z j := by
  by_contra le
  rw [not_lt] at le
  have h := (light_le e pos hi hz le).trans total
  exact (mul_pos (light_pos e pos hi hz le) (dist_pos.mpr (hz.1 k))).not_ge h

/-- With every charge but one positive, some site not at the site of that charge and the
charges of nonpositive sum, every equilibrium of the embedded sites is in the embedded
space. -/
theorem mem_range (e : Space →ₗᵢ[ℝ] V) (pos : ∀ j, j ≠ k → 0 < q j) {i : Fin n}
    (hi : p i ≠ p k) (total : ∑ j, q j ≤ 0) (hz : Equilibrium (e ∘ p) q z) :
    z ∈ Set.range e := by
  by_contra off
  exact (mass_pos e pos hi total hz).ne' (mass_zero e hz off)

end

end Max.Hypotheses.PolyMax.Lone.Hidden
