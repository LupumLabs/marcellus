import Navier.FreeSurfaceResponseCurl.Projection.Gram

/-! Orthogonality of waves, phases and longitudinal/transverse directions in the kinetic metric. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceResponseDetail (Sector)
open Stretching Transport
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private theorem horizontal_dot (x y q h a b c d : ℝ) (hh : h ≠ 0) (hq : q ≠ 0)
    (square : x ^ 2 + y ^ 2 = q) :
    (x / (q * h) * a + -y * b) * (x / (q * h) * c + -y * d) +
      (y / (q * h) * a + x * b) * (y / (q * h) * c + x * d) =
      a * c / (q * h ^ 2) + q * b * d := by
  calc
    _ = (x ^ 2 + y ^ 2) * (a / (q * h) * (c / (q * h)) + b * d) := by ring
    _ = _ := by rw [square]; field_simp

private theorem mode_dot (h k₀ : ℚ) (h₀ : (h : ℝ) ≠ 0) (m : Fin 3) (r : ℝ)
    (q₀ : (squareQ k₀ m : ℝ) ≠ 0) (w b v d : RatModes) :
    (∑ i, ∑ ph, evalQ r (velocityPolynomials h k₀ w b m i ph) *
      evalQ r (velocityPolynomials h k₀ v d m i ph)) =
      ∑ ph, (evalQ r (w m ph) * evalQ r (v m ph) +
        ((squareQ k₀ m : ℝ) * (h : ℝ) ^ 2)⁻¹ * evalQ r (w m ph).derivative *
          evalQ r (v m ph).derivative + (squareQ k₀ m : ℝ) * evalQ r (b m ph) * evalQ r (d m ph)) := by
  have plane (ph : Fin 2) :
      evalQ r (velocityPolynomials h k₀ w b m 0 ph) * evalQ r (velocityPolynomials h k₀ v d m 0 ph) +
        evalQ r (velocityPolynomials h k₀ w b m 1 ph) * evalQ r (velocityPolynomials h k₀ v d m 1 ph) =
      evalQ r (quarterTurn (fun s => (w m s).derivative) ph) *
        evalQ r (quarterTurn (fun s => (v m s).derivative) ph) / ((squareQ k₀ m : ℝ) * (h : ℝ)^2) +
        (squareQ k₀ m : ℝ) * evalQ r (b m ph) * evalQ r (d m ph) := by
    change evalQ r (scaledVelocityEntry _ _ _ _ _ ((0 : Fin 2).castSucc) ph) *
        evalQ r (scaledVelocityEntry _ _ _ _ _ ((0 : Fin 2).castSucc) ph) +
        evalQ r (scaledVelocityEntry _ _ _ _ _ ((1 : Fin 2).castSucc) ph) *
        evalQ r (scaledVelocityEntry _ _ _ _ _ ((1 : Fin 2).castSucc) ph) = _
    simp only [scaledVelocityEntry, Fin.lastCases_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_mul, map_neg, evalQ_C, Rat.cast_div, Rat.cast_mul]
    apply horizontal_dot _ _ _ _ _ _ _ _ h₀ q₀
    simp [squareQ]
  rw [Fin.sum_univ_three, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have last (wp bp : RatModes) (ph : Fin 2) : velocityPolynomials h k₀ wp bp m 2 ph = wp m ph := rfl
  simp only [plane, last]
  simp [Fin.sum_univ_two, quarterTurn, div_eq_mul_inv]
  ring

private def profilePairPolynomial (h k₀ : ℚ) (w b v d : RatModes) : Polynomial ℚ :=
  ∑ m : Fin 3, ∑ ph : Fin 2, (w m ph * v m ph +
    C ((squareQ k₀ m * h ^ 2)⁻¹) * (w m ph).derivative * (v m ph).derivative +
    C (squareQ k₀ m) * b m ph * d m ph)

theorem kineticPair_profiles (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (w b v d : RatModes) :
    kineticPair p (physicalVelocity p (realProfiles w) (realProfiles b))
      (physicalVelocity p (realProfiles v) (realProfiles d)) =
    (moment (profilePairPolynomial h k₀ w b v d) : ℝ) := by
  have expand (f g : RatModes) : physicalVelocity p (realProfiles f) (realProfiles g) =
      fun z x i => physicalHeight p (fun m => evaluateModal (velocityPolynomials h k₀ f g)
        (depthCoordinate p z) m i) x := by
    funext z x i
    exact physicalVelocity_polynomials p h k₀ hh hk f g z x i
  rw [expand w b, expand v d, physical_modal_pair_moment, modalPairMoment, ← FreeSurfacePolynomial.integral_eval,
    ← FreeSurfacePolynomial.integral_eval]
  congr 1
  funext r
  simp only [Polynomial.eval_map]
  change evalQ r (∑ i, ∑ m, ∑ ph,
    velocityPolynomials h k₀ w b m i ph * velocityPolynomials h k₀ v d m i ph) =
    evalQ r (profilePairPolynomial h k₀ w b v d)
  simp only [profilePairPolynomial, map_sum, map_add, map_mul, evalQ_C, Rat.cast_inv, Rat.cast_mul, Rat.cast_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => mode_dot h k₀ (hh ▸ p.physical.2.depth.ne') m r ?_ w b v d
  rw [squareQ_cast p k₀ hk]
  exact (mul_pos (sq_pos_of_pos p.fundamental_pos) (FreeSurfaceModeFamily.waveSquare_pos _)).ne'

private theorem moment_scale (c : ℚ) (p : Polynomial ℚ) : moment (C c * p) = c * moment p := by
  rw [← smul_eq_C_mul]
  change (c • p).sum (fun n a => a / (n + 1 : ℚ)) = c * p.sum (fun n a => a / (n + 1 : ℚ))
  rw [Polynomial.sum_smul_index p c _ (by simp), ← smul_eq_mul, Polynomial.smul_sum]
  exact congrArg (Polynomial.sum p) (by funext i a; simp [div_eq_mul_inv, mul_assoc])

private def entryPolynomial (h k₀ : ℚ) (s : Sector) (m : Fin 3) (i j : Fin 8) : Polynomial ℚ :=
  match s with
  | .poloidal => shapeQ s i * shapeQ s j +
      C ((squareQ k₀ m * h ^ 2)⁻¹) * (shapeQ s i).derivative * (shapeQ s j).derivative
  | .transverse => C (squareQ k₀ m) * shapeQ s i * shapeQ s j

private theorem moment_entryPolynomial (h k₀ : ℚ) (s : Sector) (m : Fin 3) (i j : Fin 8) :
    moment (entryPolynomial h k₀ s m i j) = gramEntry h k₀ s m i j := by
  cases s with
  | poloidal =>
      simp only [entryPolynomial, gramEntry, FreeSurfacePolynomial.moment_add, mul_assoc,
        moment_scale, div_eq_mul_inv]
      ring
  | transverse =>
      simp only [entryPolynomial, gramEntry, mul_assoc, moment_scale]

private theorem profilePair_basis (h k₀ : ℚ) (s t : Sector) (m n : Fin 3) (ph ps : Fin 2)
    (i j : Fin 8) :
    profilePairPolynomial h k₀ (basisProfile s .poloidal m ph i) (basisProfile s .transverse m ph i)
      (basisProfile t .poloidal n ps j) (basisProfile t .transverse n ps j) =
    if s = t ∧ m = n ∧ ph = ps then entryPolynomial h k₀ s m i j else 0 := by
  classical
  by_cases same : s = t ∧ m = n ∧ ph = ps
  · obtain ⟨rfl, rfl, rfl⟩ := same
    rw [if_pos ⟨rfl, rfl, rfl⟩, profilePairPolynomial, Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single ph]
      · cases s <;> simp [basisProfile, entryPolynomial]
      · intro q _ diff
        simp [basisProfile, diff]
      · simp
    · intro q _ diff
      simp [basisProfile, diff]
    · simp
  · rw [if_neg same, profilePairPolynomial]
    refine Finset.sum_eq_zero (fun l _ => Finset.sum_eq_zero fun pf _ => ?_)
    by_cases coordinates : m = n ∧ ph = ps
    · have sectorDifferent : s ≠ t := fun eq => same ⟨eq, coordinates⟩
      cases s <;> cases t <;> simp_all [basisProfile]
    · by_cases left : l = m ∧ pf = ph
      · obtain ⟨rfl, rfl⟩ := left
        cases s <;> cases t <;> simp [basisProfile, coordinates]
      · cases s <;> cases t <;> simp [basisProfile, left]

/-- Independent velocity modes and phases have block diagonal mass. This
turns the exact native sector equations into the physical weak equations. -/
theorem kineticPair_basis (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (s t : Sector) (m n : Fin 3) (ph ps : Fin 2) (i j : Fin 8) :
    kineticPair p (basisVelocity p s m ph i) (basisVelocity p t n ps j) =
      if s = t ∧ m = n ∧ ph = ps then (gramEntry h k₀ s m i j : ℝ) else 0 := by
  rw [basisVelocity, basisVelocity, kineticPair_profiles p h k₀ hh hk, profilePair_basis]
  split_ifs <;> simp [moment_entryPolynomial, FreeSurfacePolynomial.moment]

end
end Navier.FreeSurfaceResponseCurl.Projection
