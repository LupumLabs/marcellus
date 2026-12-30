import Max.Hypotheses.PolyMax.Height.Radius.Family
import Max.Hypotheses.PolyMax.Height.Radius.Minimum
import Max.Hypotheses.PolyMax.Height.Radius.Upper

/-! # A computable search radius for an arbitrary real zero

Minimize the squared norm among zeros in a large ball. To detect the
value algebraically even at singular points, perturb the squared polynomial
by a small positive multiple of the squared norm and a still smaller
linear term. The gradient then runs through all directions after rescaling.
-/

namespace Max.Hypotheses.PolyMax.Height

open Filter Topology MvPolynomial Radius

set_option autoImplicit false

variable {σ : Type} [Fintype σ] {P : Poly σ} {d b : ℕ}

/-- Evaluate the rescaled relation when the gradient obeys the perturbed
critical-point equations. The parameter may vanish. -/
private theorem on_ray {Q : Poly (Outputs σ)}
    (rel : ∀ x, value Q (fun j => value (family P j) x) = 0)
    (a : Option σ → ℝ) (t : ℝ) (x : σ → ℝ)
    (crit : ∀ i, value (pderiv i (P^2)) x + (t*a none)^2 * value (pderiv i (energy σ)) x =
      (t*a none)^2 * (t * a (some i))) :
    value (scaled Q) (Peak.ray a t (value (energy σ) x)) = 0 := by
  let w (j : Option σ) := j.elim (t * a none) x
  rw [value_scaled]
  refine Eq.trans ?_ (rel w)
  apply congrArg (value Q)
  funext i
  have eq : w ∘ some = x := rfl
  rcases i with _ | (_ | i)
  · exact (value_rename some (energy σ) w).symm
  · exact (value_X none w).symm
  · simp only [family, Option.elim_some, value_add, value_mul, value_pow,
      value_rename, value_X, eq]
    exact (crit i).symm

/-- The relation bounds the squared norm directly. -/
theorem bounded_energy (deg : P.totalDegree ≤ d) (size : weight P ≤ 2^b)
    (zero : ∃ z, value P z = 0) :
    ∃ x, value P x = 0 ∧ value (energy σ) x ≤ (zeroRadius (Fintype.card σ) d b : ℝ) := by
  classical
  have zero' : ∃ z, value (P^2) z = 0 := by
    obtain ⟨z, hz⟩ := zero
    exact ⟨z, by simp [hz]⟩
  obtain ⟨x, hx, branch⟩ := minimum (differentiable_value (P^2))
    (differentiable_value (energy σ)) (fun z => by rw [value_pow]; exact sq_nonneg _)
    energy_pos grow zero'
  have hit : value P x = 0 := sq_eq_zero_iff.mp (by rwa [value_pow] at hx)
  obtain ⟨Q, nz, bound, rel⟩ := relation deg size
  refine ⟨x, hit, (le_abs_self _).trans ((upper (scaled_ne nz) ?_).trans
    (Nat.cast_le.mpr ((scaled_weight Q).trans bound)))⟩
  intro a
  by_cases h : a none = 0
  · -- With zero parameter, the squared polynomial has zero gradient at x.
    refine ⟨fun _ => value (energy σ) x, tendsto_const_nhds, Eventually.of_forall fun t =>
      on_ray rel a t x ?_⟩
    intro i
    simp [h, sq, hit]
  · obtain ⟨y, lim, crit⟩ := branch (a ∘ some) (a none) h
    refine ⟨_, lim, ?_⟩
    filter_upwards [crit] with t ht
    refine on_ray rel a t (y t) fun i => ?_
    rw [← fderiv_value_single, ← fderiv_value_single]
    exact ht i

/-- If an integer polynomial has a real zero, it has one in the closed
cube with this explicit radius. There is no regularity or isolation hypothesis. -/
theorem bounded_zero (deg : P.totalDegree ≤ d) (size : weight P ≤ 2^b)
    (zero : ∃ x, value P x = 0) :
    ∃ x, value P x = 0 ∧ ∀ i, |x i| ≤ (zeroRadius (Fintype.card σ) d b : ℝ) := by
  obtain ⟨x, hit, bound⟩ := bounded_energy deg size zero
  refine ⟨x, hit, fun i => ?_⟩
  have big : (1 : ℝ) ≤ zeroRadius (Fintype.card σ) d b := by
    exact_mod_cast (show 1 ≤ zeroRadius (Fintype.card σ) d b from zeroRadius_pos _ _ _)
  have small := (square_le_energy x i).trans bound
  apply abs_le.mpr
  constructor <;> nlinarith

end Max.Hypotheses.PolyMax.Height
