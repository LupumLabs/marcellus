import Max.Hypotheses.Electrostatics.KernelJetsReproduceLayers

/-! # Three octic harmonics invariant under the symmetries of a square

Pair zonal harmonics along the two horizontal axes. Rotating the pair
through π/4 reverses the order-four term and fixes the order-eight term.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open Module JetControl Cubic Rotation
open scoped RealInnerProductSpace

/-- Legendre polynomial of degree eight evaluated at a height whose square is t. -/
def P₈ (t : ℝ) : ℝ := (6435*t^4 - 12012*t^3 + 6930*t^2 - 1260*t + 35)/128

def octicZonal (u : Ambient) : ℝ := P₈ (u 2 ^ 2)

def octicFour (u : Ambient) : ℝ := (65*(u 2 ^ 2)^2 - 26*u 2 ^ 2 + 1)*R u

def octicEight (u : Ambient) : ℝ := 2*(R u)^2 - (1-u 2 ^ 2)^4

private theorem dim : finrank ℝ Ambient = 3 := by simp [Ambient]

theorem P₈_layer (a : UnitNode Ambient) :
    Band.Layer 7 (fun u => P₈ (⟪a.val,u⟫ ^ 2)) := by
  let l := innerₗ Ambient a.val
  let q := (6435 : ℝ) • (⇑l ^ 8) - (12012 : ℝ) • (⇑l ^ 6) + (6930 : ℝ) • (⇑l ^ 4) -
    (1260 : ℝ) • (⇑l ^ 2) + fun _ => (35 : ℝ)
  have eq : (fun u => P₈ (⟪a.val,u⟫ ^ 2)) = (1/128 : ℝ) • q := by
    funext u
    simp only [P₈, q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply,
      l, innerₗ_apply_apply]
    ring
  rw [eq]
  have power (k : ℕ) (hk : k ≤ 8) (d : ℝ) : d • (⇑l ^ k) ∈ space Ambient 8 :=
    Submodule.smul_mem _ _ (mono (by simpa using hk) (pow_mem (Latitude.one dim a).1 k))
  have hq : q ∈ space Ambient 8 :=
    Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.sub_mem _ (power 8 le_rfl _) (power 6 (by decide) _))
      (power 4 (by decide) _)) (power 2 (by decide) _)) (const_mem _)
  refine Band.Layer.smul (layer_of_eigen dim hq ?_) _
  intro u hu
  have const : laplacian dim (fun _ => 35) u = 0 := by
    simp [laplacian_apply, Rotation.constant]
  simp only [q, map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Pi.pow_apply, smul_eq_mul, const, l]
  rw [Latitude.laplacian_pow dim a 6 u hu, Latitude.laplacian_pow dim a 4 u hu,
    Latitude.laplacian_pow dim a 2 u hu, Latitude.laplacian_pow dim a 0 u hu]
  norm_num
  ring

private theorem axis (i : Fin 3) : Band.Layer 7 (fun u : Ambient => P₈ (u i ^ 2)) := by
  let a : UnitNode Ambient := ⟨EuclideanSpace.single i 1, by simp⟩
  simpa [a, EuclideanSpace.inner_single_left] using P₈_layer a

theorem octicZonal_layer : Band.Layer 7 octicZonal := axis 2

private theorem diagonal (s : ℝ) (hs : s^2 = 1) :
    Band.Layer 7 (fun u : Ambient => P₈ ((u 0 + s * u 1)^2 / 2)) := by
  let v : Ambient := WithLp.toLp 2 ![1 / Real.sqrt 2, s / Real.sqrt 2, 0]
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, v, Matrix.cons_val_two,
      div_pow, Real.sq_sqrt, hs]
  have eq : (fun u : Ambient => P₈ ((u 0 + s * u 1)^2 / 2)) =
      fun u => P₈ (⟪v,u⟫ ^ 2) := by
    funext u
    congr 1
    have h : ⟪v,u⟫ = (u 0 + s * u 1) / Real.sqrt 2 := by
      simp [v, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_two]
      ring
    rw [h, div_pow, Real.sq_sqrt (by norm_num)]
  rw [eq]
  exact P₈_layer ⟨v, hv⟩

private def axes (u : Ambient) : ℝ := 128 * (P₈ (u 0 ^ 2) + P₈ (u 1 ^ 2))

private def diagonals (u : Ambient) : ℝ :=
  128 * (P₈ ((u 0 + u 1)^2 / 2) + P₈ ((u 0 - u 1)^2 / 2))

private theorem axes_layer : Band.Layer 7 axes := ((axis 0).add (axis 1)).smul 128

private theorem diagonals_layer : Band.Layer 7 diagonals := by
  change Band.Layer 7 ((128 : ℝ) • ((fun u : Ambient => P₈ ((u 0 + u 1)^2 / 2)) +
    fun u => P₈ ((u 0 - u 1)^2 / 2)))
  simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using
    ((diagonal 1 (by norm_num)).add (diagonal (-1) (by norm_num))).smul 128

/-- The angular dependence of a horizontal pair factors through its quartic r. -/
private theorem pair_eq (a b t r : ℝ) (ht : a+b+t = 1) (hr : (1-t)^2 - 8*a*b = r) :
    128 * (P₈ a + P₈ b) = 70*P₈ t + 693/16*((65*t^2 - 26*t + 1)*r) +
      6435/64*(2*r^2 - (1-t)^4) := by
  rw [← hr, show t = 1-a-b by linarith]
  unfold P₈
  ring

private theorem axes_eq (u : UnitNode Ambient) :
    axes u.val = 70*octicZonal u.val + 693/16*octicFour u.val + 6435/64*octicEight u.val :=
  pair_eq _ _ _ _ (sphere_eq u) rfl

private theorem diagonals_eq (u : UnitNode Ambient) :
    diagonals u.val = 70*octicZonal u.val - 693/16*octicFour u.val + 6435/64*octicEight u.val := by
  let a := (u.val 0 + u.val 1)^2 / 2
  let b := (u.val 0 - u.val 1)^2 / 2
  have ht : a+b+u.val 2^2 = 1 := by
    unfold a b
    linear_combination sphere_eq u
  have hr : (1-u.val 2^2)^2 - 8*a*b = -R u.val := by
    rw [R_apply, show 1 - u.val 2^2 = u.val 0^2 + u.val 1^2 by linarith [sphere_eq u]]
    unfold a b
    ring
  change 128 * (P₈ a + P₈ b) = _
  rw [pair_eq _ _ _ _ ht hr]
  unfold octicZonal octicFour octicEight
  ring

private theorem transfer {f g : Ambient → ℝ} (hf : f ∈ space Ambient 8)
    (hg : Band.Layer 7 g) (eq : ∀ u : UnitNode Ambient, f u.val = g u.val) :
    Band.Layer 7 f := by
  have h : restrict hf = restrict hg.1 := Subtype.ext (funext eq)
  refine ⟨hf, fun p hp => ?_⟩
  change Band.pairing (restrict hf) (restrict hp) = 0
  rw [h]
  exact hg.2 p hp

private theorem horizontal_mem : ((fun _ => (1 : ℝ)) - coord 2 ^ 2) ∈ space Ambient 2 :=
  Submodule.sub_mem _ (const_mem _) (pow_mem (coord_mem 2) 2)

private theorem R_mem : R ∈ space Ambient 4 := by
  change ((fun _ => (1 : ℝ)) - coord 2 ^ 2)^2 - ((8 : ℝ) • (coord 0 ^ 2)) * coord 1 ^ 2 ∈ _
  exact Submodule.sub_mem _ (pow_mem horizontal_mem 2)
    (mul_mem (Submodule.smul_mem _ _ (pow_mem (coord_mem 0) 2)) (pow_mem (coord_mem 1) 2))

theorem octicFour_layer : Band.Layer 7 octicFour := by
  have hz : coord 2 ^ 2 ∈ space Ambient 2 := pow_mem (coord_mem 2) 2
  have hp : (65 : ℝ) • ((coord 2 ^ 2)^2) - (26 : ℝ) • (coord 2 ^ 2) +
      (fun _ => (1 : ℝ)) ∈ space Ambient 4 :=
    Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (pow_mem hz 2))
      (Submodule.smul_mem _ _ (mono (by decide) hz))) (const_mem _)
  refine transfer (mul_mem hp R_mem)
    ((axes_layer.add (diagonals_layer.smul (-1))).smul (8/693)) fun u => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, axes_eq, diagonals_eq]
  ring

theorem octicEight_layer : Band.Layer 7 octicEight := by
  have hm : (2 : ℝ) • (R ^ 2) - ((fun _ => (1 : ℝ)) - coord 2 ^ 2)^4 ∈ space Ambient 8 :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (pow_mem R_mem 2)) (pow_mem horizontal_mem 4)
  refine transfer hm (((axes_layer.add diagonals_layer).add
    (octicZonal_layer.smul (-140))).smul (32/6435)) fun u => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, axes_eq, diagonals_eq]
  ring

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
