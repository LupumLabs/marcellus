import Max.Hypotheses.Electrostatics.KernelJetsSymmetry
import Max.Hypotheses.Electrostatics.KernelJetsReproduceOctic

/-! # Quadratic and octic symmetry reduction

The quadratic orbit sum depends only on squared height. For the octic,
horizontal harmonics of orders four and eight also survive.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic Cubic.Orbit
open scoped RealInnerProductSpace

def symEight (E F G t r : ℝ) :=
  E * P₈ t + F * (65 * t ^ 2 - 26 * t + 1) * r + G * (2 * r ^ 2 - (1 - t) ^ 4)

private def Q₂ (x y z : ℝ) := 4 * (3 * (x + y + z) - 1)

private theorem signed_two (x y z : ℝ) :
    signedSum (fun t => P₂ (t ^ 2)) x y z = Q₂ (x ^ 2) (y ^ 2) (z ^ 2) := by
  simp [signedSum, Signs, Fintype.sum_prod_type, Orbit.sign, P₂, Q₂]
  ring

private theorem two (x y t u v s : ℝ) (a : x + y + t = 1) (b : u + v + s = 1) :
    Q₂ (x * u) (y * v) (t * s) + Q₂ (y * u) (x * v) (t * s) = 16 * P₂ t * P₂ s := by
  rw [show y = 1 - t - x by linarith, show v = 1 - s - u by linarith]
  unfold Q₂ P₂
  ring

/-- The same coefficient works on all quadratic orbits, including the poles. -/
theorem orbit_two {k : Ambient → ℝ} (hk : Band.Layer 1 k) :
    ∃ E : ℝ, ∀ a : UnitNode Ambient, ∑ i, k (node a i).val = E * P₂ (a.val 2 ^ 2) := by
  let Z (z : Ambient) := P₂ (z 2 ^ 2)
  have hZ : Band.Layer 1 Z := by
    let pole : UnitNode Ambient := ⟨EuclideanSpace.single 2 1, by simp⟩
    simpa [pole, Z, EuclideanSpace.inner_single_left] using P₂_layer pole
  refine ⟨80 * Band.pair Z k, fun a => ?_⟩
  have kernel : ∑ i, restrict (P₂_layer (node a i)).1 =
      (16 * P₂ (a.val 2 ^ 2)) • restrict hZ.1 := by
    apply Subtype.ext
    funext z
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul]
    change ∑ i, P₂ (⟪(node a i).val, z.val⟫ ^ 2) = 16 * P₂ (a.val 2 ^ 2) * P₂ (z.val 2 ^ 2)
    rw [orbit_sum (fun t => P₂ (t ^ 2)) Q₂ signed_two]
    exact two _ _ _ _ _ _ (sphere_eq a) (sphere_eq z)
  rw [orbit_pairing (P := fun t => P₂ (t ^ 2)) hk P₂_layer (by norm_num : (5:ℝ) ≠ 0)
    (fun u => reproduce_two u hk) a, kernel, map_smul, LinearMap.smul_apply, smul_eq_mul]
  change 16 * P₂ (a.val 2 ^ 2) * Band.pair Z k * 5 = _
  ring

/- Eighth moment of the signed sum in the squared coordinates. -/
private def m₈ (x y z : ℝ) :=
  let p := x * y + x * z + y * z
  m₂ x y z ^ 4 + 24 * m₂ x y z ^ 2 * p + 16 * p ^ 2 + 256 * m₂ x y z * x * y * z

private def Q₈ (x y z : ℝ) :=
  (6435 * m₈ x y z - 12012 * m₆ x y z + 6930 * m₄ x y z - 1260 * m₂ x y z + 35) / 16

private theorem signed_eight (x y z : ℝ) :
    signedSum (fun t => P₈ (t ^ 2)) x y z = Q₈ (x ^ 2) (y ^ 2) (z ^ 2) := by
  simp [signedSum, Signs, Fintype.sum_prod_type, Orbit.sign, P₈, Q₈, m₈, m₆, m₄, m₂]
  ring

private theorem eight (x y t u v s : ℝ)
    (a : x + y + t = 1) (b : u + v + s = 1) :
    Q₈ (x * u) (y * v) (t * s) + Q₈ (y * u) (x * v) (t * s) =
      16 * P₈ t * P₈ s +
      693 / 256 * ((65 * t ^ 2 - 26 * t + 1) * ((1 - t) ^ 2 - 8 * x * y)) *
        ((65 * s ^ 2 - 26 * s + 1) * ((1 - s) ^ 2 - 8 * u * v)) +
      6435 / 1024 * (2 * ((1 - t) ^ 2 - 8 * x * y) ^ 2 - (1 - t) ^ 4) *
        (2 * ((1 - s) ^ 2 - 8 * u * v) ^ 2 - (1 - s) ^ 4) := by
  rw [show y = 1 - t - x by linarith, show v = 1 - s - u by linarith]
  unfold Q₈ m₈ m₆ m₄ m₂ P₈
  ring

/-- The octic orbit sum is a linear combination of the three invariant harmonics. -/
theorem orbit_eight {k : Ambient → ℝ} (hk : Band.Layer 7 k) :
    ∃ E F G : ℝ, ∀ a : UnitNode Ambient,
      ∑ i, k (node a i).val = symEight E F G (a.val 2 ^ 2) (R a.val) := by
  refine ⟨16 * 17 * Band.pair octicZonal k, 693 / 256 * 17 * Band.pair octicFour k,
    6435 / 1024 * 17 * Band.pair octicEight k, fun a => ?_⟩
  have kernel : ∑ i, restrict (P₈_layer (node a i)).1 =
      (16 * octicZonal a.val) • restrict octicZonal_layer.1 +
      (693 / 256 * octicFour a.val) • restrict octicFour_layer.1 +
      (6435 / 1024 * octicEight a.val) • restrict octicEight_layer.1 := by
    apply Subtype.ext
    funext z
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Submodule.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change ∑ i, P₈ (⟪(node a i).val, z.val⟫ ^ 2) = _
    rw [orbit_sum (fun t => P₈ (t ^ 2)) Q₈ signed_eight]
    exact eight _ _ _ _ _ _ (sphere_eq a) (sphere_eq z)
  rw [orbit_pairing (P := fun t => P₈ (t ^ 2)) hk P₈_layer (by norm_num : (17:ℝ) ≠ 0)
    (fun u => reproduce_eight u hk) a, kernel]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  change (16 * octicZonal a.val * Band.pair octicZonal k +
    693 / 256 * octicFour a.val * Band.pair octicFour k +
    6435 / 1024 * octicEight a.val * Band.pair octicEight k) * 17 = _
  unfold symEight octicZonal octicFour octicEight
  ring

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
