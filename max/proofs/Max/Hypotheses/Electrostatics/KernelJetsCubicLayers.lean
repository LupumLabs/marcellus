import Max.Hypotheses.Electrostatics.KernelJetsCubic
import Max.Hypotheses.Electrostatics.KernelLatitudeLayers

/-! # Spherical harmonic layers separator

The half-radius and all-radius separators use mixed monomials of degrees
four through six. Compute their spherical Laplacians by the rotation
product rule and remove the lower terms to obtain eigenfunctions.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Cubic

set_option autoImplicit false
noncomputable section

open Module JetControl Rotation
open scoped RealInnerProductSpace

private theorem dim : finrank ℝ Ambient = 3 := by simp [Ambient]

private def axis (j : Fin 3) : UnitNode Ambient :=
  ⟨EuclideanSpace.single j 1, by simp⟩

private theorem projection (j : Fin 3) :
    ⇑(innerₗ Ambient (axis j).val) = coord j := by
  ext u
  simp [axis, coord, EuclideanSpace.inner_single_left]

theorem one : Band.Layer 0 (coord 2) := by
  rw [← projection]
  exact Latitude.one dim _

theorem two : Band.Layer 1 (fun u : Ambient => 3 * u 2 ^ 2 - 1) := by
  simpa [axis, EuclideanSpace.inner_single_left] using Latitude.two dim (axis 2)

theorem three : Band.Layer 2 (fun u : Ambient => 5 * u 2 ^ 3 - 3 * u 2) := by
  simpa [axis, EuclideanSpace.inner_single_left] using Latitude.three dim (axis 2)

private theorem lap_power (j : Fin 3) (k : ℕ) (u : Ambient) (hu : ‖u‖ = 1) :
    laplacian dim (coord j ^ (k + 2)) u =
      ((k : ℝ) + 2) * (k + 1) * u j ^ k - ((k : ℝ) + 2) * (k + 3) * u j ^ (k + 2) := by
  have h := Latitude.laplacian_pow dim (axis j) k u hu
  dsimp only at h
  rw [projection] at h
  exact h

private theorem lap_const (d : ℝ) (u : Ambient) : laplacian dim (fun _ => d) u = 0 := by
  simp [laplacian_apply, Rotation.constant]

private theorem lap_sq (j : Fin 3) (u : Ambient) (hu : ‖u‖ = 1) :
    laplacian dim (coord j ^ 2) u = 2 - 6 * u j ^ 2 := by
  rw [lap_power j 0 u hu]
  norm_num

private theorem lap_cube (u : Ambient) (hu : ‖u‖ = 1) :
    laplacian dim (coord 2 ^ 3) u = 6 * u 2 - 12 * u 2 ^ 3 := by
  rw [lap_power 2 1 u hu]
  norm_num

private theorem lap_z (u : Ambient) (hu : ‖u‖ = 1) :
    laplacian dim (coord 2) u = -2 * u 2 := by
  rw [laplacian_apply, eigen dim (n := 1) one u hu]
  norm_num [coord]

private def cross (a b : Ambient → ℝ) (u : Ambient) : ℝ :=
  ∑ i, X dim i a u * X dim i b u

private theorem cross_coord {j k : Fin 3} (hne : j ≠ k) (u : Ambient) :
    cross (coord j) (coord k) u = -(u j * u k) := by
  have repr (v : Ambient) (q : Fin 3) := congrArg (fun a : Ambient => a q)
    ((basis dim).sum_repr v)
  have ortho := repr (EuclideanSpace.single k 1) j
  have hj := repr u j
  have hk := repr u k
  simp only [Fin.sum_univ_three, (basis dim).repr_apply_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul] at hj hk ortho
  simp [EuclideanSpace.inner_single_right, hne] at ortho
  rw [← hj, ← hk]
  simp only [cross, Rotation.apply dim _ (coord_mem _), d_coord, Fin.sum_univ_three,
    velocity_apply, show (0 : Fin 3)+1 = 1 from rfl, show (1 : Fin 3)+1 = 2 from rfl,
    show (2 : Fin 3)+1 = 0 from rfl, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (⟪basis dim 0,u⟫^2 + ⟪basis dim 1,u⟫^2 + ⟪basis dim 2,u⟫^2) * ortho

variable {a b c : Ambient → ℝ} {m n : ℕ}

private theorem cross_mul (ha : a ∈ space Ambient m) (hb : b ∈ space Ambient n)
    (u : Ambient) : cross (a * b) c u = cross a c u * b u + a u * cross b c u := by
  simp only [cross, Rotation.mul dim _ ha hb, Pi.add_apply, Pi.mul_apply, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem cross_sq (j : Fin 3) (b : Ambient → ℝ) (u : Ambient) :
    cross (coord j ^ 2) b u = 2 * u j * cross (coord j) b u := by
  rw [sq, cross_mul (coord_mem _) (coord_mem _)]
  unfold coord
  ring

private theorem lap_mul (ha : a ∈ space Ambient m) (hb : b ∈ space Ambient n)
    (u : Ambient) : laplacian dim (a * b) u =
      laplacian dim a u * b u + a u * laplacian dim b u + 2 * cross a b u := by
  simp only [laplacian_apply, cross, Rotation.mul dim _ ha hb, map_add,
    Rotation.mul dim _ (mem dim _ ha) hb, Rotation.mul dim _ ha (mem dim _ hb),
    Pi.add_apply, Pi.mul_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private def mixed := coord 0 ^ 2 * coord 1 ^ 2

private theorem mixed_mem : mixed ∈ space Ambient 4 :=
  mul_mem (pow_mem (coord_mem 0) 2) (pow_mem (coord_mem 1) 2)

private theorem mixed_apply (u : Ambient) : mixed u = u 0 ^ 2 * u 1 ^ 2 := rfl

private theorem lap_mixed (u : Ambient) (hu : ‖u‖ = 1) :
    laplacian dim mixed u = 2 * (1 - u 2 ^ 2) - 20 * mixed u := by
  have comm : cross (coord 0) (coord 1 ^ 2) u = cross (coord 1 ^ 2) (coord 0) u := by
    simp only [cross, mul_comm]
  rw [mixed_apply, mixed, lap_mul (pow_mem (coord_mem 0) 2) (pow_mem (coord_mem 1) 2),
    lap_sq 0 u hu, lap_sq 1 u hu, cross_sq, comm, cross_sq, cross_coord (by decide)]
  simp only [Pi.pow_apply, coord]
  linear_combination 2 * sphere_eq ⟨u, hu⟩

private theorem cross_mixed_z (u : Ambient) :
    cross mixed (coord 2) u = -4 * mixed u * u 2 := by
  rw [mixed,
    cross_mul (pow_mem (coord_mem 0) 2) (pow_mem (coord_mem 1) 2), cross_sq, cross_sq,
    cross_coord (show (0 : Fin 3) ≠ 2 by decide), cross_coord (show (1 : Fin 3) ≠ 2 by decide)]
  simp only [Pi.mul_apply, Pi.pow_apply, coord]
  ring

private theorem lap_mixed_z (u : Ambient) (hu : ‖u‖ = 1) :
    laplacian dim (mixed * coord 2) u = 2 * (1 - u 2 ^ 2) * u 2 - 30 * mixed u * u 2 := by
  rw [lap_mul mixed_mem (coord_mem 2), lap_mixed u hu, lap_z u hu, cross_mixed_z]
  unfold coord
  ring

def quartic : Ambient → ℝ :=
  mixed + (1 / 7 : ℝ) • (coord 2 ^ 2) - fun _ => 4 / 35

def quintic : Ambient → ℝ :=
  mixed * coord 2 + (1 / 9 : ℝ) • (coord 2 ^ 3) - (2 / 21 : ℝ) • coord 2

theorem quartic_apply (u : Ambient) :
    quartic u = u 0 ^ 2 * u 1 ^ 2 + 1 / 7 * u 2 ^ 2 - 4 / 35 := rfl

theorem quintic_apply (u : Ambient) :
    quintic u = u 0 ^ 2 * u 1 ^ 2 * u 2 + 1 / 9 * u 2 ^ 3 - 2 / 21 * u 2 := rfl

theorem four : Band.Layer 3 quartic := by
  have hm : quartic ∈ space Ambient 4 :=
    Submodule.sub_mem _ (Submodule.add_mem _ mixed_mem
      (Submodule.smul_mem _ _ (mono (by decide) (pow_mem (coord_mem 2) 2)))) (const_mem _)
  refine layer_of_eigen dim hm fun u hu => ?_
  simp only [quartic, map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, lap_const, lap_mixed u hu, lap_sq 2 u hu, Pi.pow_apply]
  norm_num [coord]
  ring

theorem five : Band.Layer 4 quintic := by
  have hm : quintic ∈ space Ambient 5 :=
    Submodule.sub_mem _ (Submodule.add_mem _ (mul_mem mixed_mem (coord_mem 2))
      (Submodule.smul_mem _ _ (mono (by decide) (pow_mem (coord_mem 2) 3))))
        (Submodule.smul_mem _ _ (mono (by decide) (coord_mem 2)))
  refine layer_of_eigen dim hm fun u hu => ?_
  simp only [quintic, map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, lap_mixed_z u hu, lap_cube u hu, lap_z u hu, Pi.pow_apply, Pi.mul_apply]
  norm_num [coord]
  ring

/-! ## Even layers for a separator at arbitrary radius -/

def P₄ (z : ℝ) : ℝ := (35 * z ^ 4 - 30 * z ^ 2 + 3) / 8

def P₆ (z : ℝ) : ℝ := (231 * z ^ 6 - 315 * z ^ 4 + 105 * z ^ 2 - 5) / 16

def R (u : Ambient) : ℝ := (1 - u 2 ^ 2) ^ 2 - 8 * u 0 ^ 2 * u 1 ^ 2

def H₄ (u : Ambient) : ℝ := 3 * P₄ (u 2) + R u

def H₆ (u : Ambient) : ℝ := -2 * P₆ (u 2) + 2 * (11 * u 2 ^ 2 - 1) * R u

theorem R_apply (u : Ambient) :
    R u = (1 - u 2 ^ 2) ^ 2 - 8 * u 0 ^ 2 * u 1 ^ 2 := rfl

theorem H₄_apply (u : Ambient) : H₄ u = 3 * P₄ (u 2) + R u := rfl

theorem H₆_apply (u : Ambient) :
    H₆ u = -2 * P₆ (u 2) + 2 * (11 * u 2 ^ 2 - 1) * R u := rfl

private theorem lap_mixed_sq (u : Ambient) (hu : ‖u‖ = 1) :
    laplacian dim (mixed * coord 2 ^ 2) u =
      2 * (1 - u 2 ^ 2) * u 2 ^ 2 + 2 * mixed u - 42 * mixed u * u 2 ^ 2 := by
  have comm (b : Ambient → ℝ) : cross mixed b u = cross b mixed u := by
    simp only [cross, mul_comm]
  rw [lap_mul mixed_mem (pow_mem (coord_mem 2) 2), lap_mixed u hu, lap_sq 2 u hu,
    comm, cross_sq, ← comm, cross_mixed_z, Pi.pow_apply]
  unfold coord
  ring

theorem H₄_layer : Band.Layer 3 H₄ := by
  have eq : H₄ = (113 / 8 : ℝ) • (coord 2 ^ 4) - (106 / 8 : ℝ) • (coord 2 ^ 2) +
      (fun _ => 17 / 8) - (8 : ℝ) • mixed := by
    funext u
    simp only [H₄, P₄, R, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply,
      smul_eq_mul, coord, mixed_apply]
    ring
  rw [eq]
  refine layer_of_eigen dim ?_ fun u hu => ?_
  · exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (pow_mem (coord_mem 2) 4))
      (Submodule.smul_mem _ _ (mono (by decide) (pow_mem (coord_mem 2) 2))))
      (const_mem _)) (Submodule.smul_mem _ _ mixed_mem)
  simp only [map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, lap_mixed u hu, lap_sq 2 u hu, lap_const, Pi.pow_apply]
  rw [lap_power 2 2 u hu]
  norm_num [coord]
  ring

theorem H₆_layer : Band.Layer 5 H₆ := by
  have eq : H₆ = (-55 / 8 : ℝ) • (coord 2 ^ 6) - (53 / 8 : ℝ) • (coord 2 ^ 4) +
      (103 / 8 : ℝ) • (coord 2 ^ 2) - (fun _ => 11 / 8) +
      (16 : ℝ) • mixed - (176 : ℝ) • (mixed * coord 2 ^ 2) := by
    funext u
    simp only [H₆, P₆, R, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply,
      Pi.mul_apply, smul_eq_mul, coord, mixed_apply]
    ring
  rw [eq]
  refine layer_of_eigen dim ?_ fun u hu => ?_
  · have power (k : ℕ) (hk : k ≤ 6) (d : ℝ) : d • (coord 2 ^ k) ∈ space Ambient 6 :=
      Submodule.smul_mem _ _ (mono (by simpa using hk) (pow_mem (coord_mem 2) k))
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.add_mem _ (Submodule.sub_mem _ (power 6 le_rfl _) (power 4 (by decide) _))
        (power 2 (by decide) _)) (const_mem _))
      (Submodule.smul_mem _ _ (mono (by decide) mixed_mem)))
      (Submodule.smul_mem _ _ (mul_mem (m := 4) (n := 2) mixed_mem (pow_mem (coord_mem 2) 2)))
  simp only [map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, lap_mixed u hu, lap_mixed_sq u hu, lap_sq 2 u hu, lap_const,
    Pi.pow_apply, Pi.mul_apply]
  rw [lap_power 2 2 u hu, lap_power 2 4 u hu]
  norm_num [coord]
  ring

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Cubic
