import Max.Hypotheses.PolyMax.Scratch.Resolution.LiftProject

/-! # Integer system for compact projected determinants

Affine integer projections of w-bit coefficients and radial normalization
increase the degree bound by one, without introducing a new variable.
The exponent in the coefficient estimate increases by w + 3.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightProject

open Height MvPolynomial Lift LiftInteger HeightData HeightBasic LiftProject

set_option autoImplicit false
noncomputable section

variable {n h w : ℕ} (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ) (c : Fin 3 → ℕ)

def envelope (n : ℕ) : Poly (Slot n) := 1 + ∑ j, X (some (.inl j)) ^ 2

def weighting (n : ℕ) (c : Fin 3 → ℕ) : Poly (Slot n) :=
  1 + ∑ j, C (c j : ℤ) * X (some (.inl j))

def project (o : Option (Slot n)) : Poly (Slot n) :=
  o.elim (system a q none * weighting n c)
    fun i => i.elim (X none * (scale q * envelope n) - 1) (residual a q)

theorem equations (z : Slot n → ℝ) (i : Slot n) :
    value (project a q c (some i)) z = Floor.augmented (realSystem (sites a) (charges q))
      (fun y => mass (charges q) y * compact y) z i := by
  rcases i with _ | (j | i) <;>
    simp [project, Floor.augmented, Floor.adjoin, scale, invDist, mass, charges, envelope,
      compact, LiftInteger.residual, realSystem, delta, sites, latticeSite, value_eq_aeval]

open Electrostatics in
theorem observable {x : Space} (off : ∀ i, x ≠ sites a i) :
    value (project a q c none) (atRoot (sites a) (charges q) x) =
      base (sites a) (charges q) x * FloorProject.affine c (coordinates x) := by
  have matrix : value (spatial a q).det (atRoot (sites a) (charges q) x) =
      (fderiv ℝ (field (sites a) (charges q)) x).det := by
    rw [← LiftInteger.matrix a q off, Quadratic.value_det, Quadratic.value_det]
    apply congrArg Matrix.det
    ext j k
    simp only [Matrix.of_apply, spatial, value_sum, value_mul, value_sub, value_pow,
      invDist, delta, value_X, atRoot, center, Floor.adjoin, Option.elim_some]
    by_cases e : j = k <;> simp only [e, if_true, if_false, value_one, value_zero, value_C]
  rw [project, Option.elim_none, value_mul, system, Option.elim_none, value_mul, matrix,
    value_pow, value_X]
  apply congrArg₂ (· * ·)
  · simp only [atRoot, Floor.adjoin, Option.elim_none, base, relative, mul_inv, mul_pow]
    ring
  simp [weighting, atRoot, Floor.adjoin, FloorProject.affine, coordinates, graph, value_eq_aeval]

variable {a q c}

theorem one_plus {ι : Type} {p : Poly ι} {d b : ℕ} (hp : Budget p d b) :
    Budget (1 + p) d (b + 1) := by
  refine ⟨(totalDegree_add ..).trans (by simpa using hp.degree), (weight_add_le ..).trans ?_⟩
  rw [pow_succ, mul_two]
  exact Nat.add_le_add (by simpa using (Nat.one_le_pow b 2 (by decide))) hp.bits

theorem den_cost (n : ℕ) : Budget (envelope n) 2 3 :=
  one_plus (HeightBasic.sum (by decide : 3 ≤ 2 ^ 2) fun j =>
    (variable_cost (some (.inl j) : Slot n)).pow 2)

theorem affine_cost (n : ℕ) (size : ∀ j, c j ≤ 2 ^ w) :
    Budget (weighting n c) 1 (w + 3) := by
  have term (j) := (constant (ι := Slot n)
    (show (c j : ℤ).natAbs ≤ 2 ^ w by simpa using size j)).mul
    (variable_cost (some (.inl j)))
  exact (one_plus (HeightBasic.sum (by decide : 3 ≤ 2 ^ 2) term)).weaken le_rfl (by omega)

theorem bound (H : Data a q h) (size : ∀ j, c j ≤ 2 ^ w) (o : Option (Slot n)) :
    Budget (project a q c o) 25 (128 * h + w + 3) := by
  have pos := H.positive
  rcases o with _ | j
  · exact ((cost H none).mul (affine_cost n size)).weaken le_rfl (by omega)
  rcases j with _ | j
  · exact (((variable_cost none).mul ((scale_cost H).mul (den_cost n))).sub unit_cost).weaken
      (by decide) (by omega)
  exact (residual_cost H j).weaken (by decide) (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightProject
