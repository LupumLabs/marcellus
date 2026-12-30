import Max.Hypotheses.PolyMax.Spatial.Exterior.Layer
import Max.Hypotheses.Electrostatics.KernelLegendrePoisson
import Max.Hypotheses.Electrostatics.KernelLatitudeCrossingLayers

/-! # Polynomial continuation of the Poisson transport identity

The height moments of a rule at radius r are polynomials in r.
A first-order identity for the Poisson integral inside the unit sphere
therefore holds also for signed rules with exterior targets.
-/

namespace Max.Hypotheses.PolyMax.Spatial.Exterior

open Electrostatics SpherePolynomial Finset Polynomial
open RepresentedKernel.Latitude Circle.Legendre
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {d : ℕ} {a : Space} {r m : ℝ} {F : ℝ[X] →ₗ[ℝ] ℝ}

structure Axial (a : Space) (d : ℕ) (r m : ℝ) (F : ℝ[X] →ₗ[ℝ] ℝ) : Prop where
  one : F 1 = 2 * m
  exact_layer : ∀ k < d, ∀ p : ℝ[X], Band.Layer k (fun x => p.eval ⟪a,x⟫) →
    F p = 2 * m * r ^ (k+1) * p.eval 1

private theorem interior (ha : ‖a‖ = 1) {t : ℝ} (h : 0 < t) (l : t < 1) :
    Axial a d t 1 (moment h l) := by
  refine ⟨by rw [moment_one, mul_one], fun k _ p hp => ?_⟩
  rw [moment_eigen h l _ p (eigen_of_layer dimension ⟨a, ha⟩ k p hp), mul_one]

private theorem lift (ha : ‖a‖ = 1) (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    ∃ P : ℝ[X], ∀ (r m : ℝ) (F : ℝ[X] →ₗ[ℝ] ℝ), Axial a d r m F → F p = m * P.eval r := by
  induction d generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)]
    refine ⟨C (2 * p.coeff 0), fun r m F h => ?_⟩
    rw [← mul_one (C (p.coeff 0)), ← smul_eq_C_mul, map_smul, h.one, eval_C, smul_eq_mul]
    ring
  | succ d ih =>
    obtain ⟨q, dq, lead, layer, _⟩ := exists_monic_layer dimension ⟨a,ha⟩ d
    let b := p.coeff (d+1)
    have low : (p - C b * q).natDegree ≤ d := by
      have part := (natDegree_sub_le p (C b * q)).trans (max_le hp ((natDegree_C_mul_le _ _).trans dq))
      exact natDegree_le_pred part (by rw [coeff_sub, coeff_C_mul, lead, mul_one]; exact sub_self _)
    obtain ⟨P, eq⟩ := ih _ low
    refine ⟨P + C (2*b*q.eval 1) * X ^ (d+1), fun r m F h => ?_⟩
    have hl := eq r m F ⟨h.one, fun k hk => h.exact_layer k (by omega)⟩
    rw [map_sub, ← smul_eq_C_mul, map_smul, smul_eq_mul, h.exact_layer d (by omega) q layer] at hl
    rw [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination hl

private theorem expand_transport (t : ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) :
    L (transport t p) =
      (1 + t ^ 2) * L (derivative p) - 2 * t * L (X * derivative p) + t * L p := by
  rw [transport, sub_mul, mul_assoc (C (2*t)), ← smul_eq_C_mul, ← smul_eq_C_mul,
    ← smul_eq_C_mul, map_add, map_sub, map_smul, map_smul, map_smul]
  rfl

theorem Axial.transport (ha : ‖a‖ = 1) (h : Axial a d r m F)
    (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    F (Circle.Legendre.transport r p) = m * ((1+r)*p.eval 1 - (1-r)*p.eval (-1)) := by
  have de := natDegree_derivative_le p
  have dh : (X * derivative p).natDegree ≤ d := by
    by_cases hz : derivative p = 0
    · simp [hz]
    rw [natDegree_X_mul hz]
    have ne : p.natDegree ≠ 0 := fun e => hz (by rw [eq_C_of_natDegree_eq_zero e, derivative_C])
    omega
  obtain ⟨P, ep⟩ := lift ha p hp
  obtain ⟨Q, eq⟩ := lift ha (derivative p) (by omega : (derivative p).natDegree ≤ d)
  obtain ⟨T, et⟩ := lift ha (X * derivative p) dh
  have id : (1 + X ^ 2) * Q - C 2 * X * T + X * P =
      (1 + X) * C (p.eval 1) - (1 - X) * C (p.eval (-1)) := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).mono
    intro t ht
    have hi := interior (d := d) ha ht.1 ht.2
    have e := moment_transport ht.1 ht.2 p
    rw [expand_transport, ep _ _ _ hi, eq _ _ _ hi, et _ _ _ hi] at e
    simpa only [Set.mem_setOf_eq, eval_add, eval_sub, eval_mul, eval_one, eval_X, eval_pow,
      eval_C, one_mul] using e
  have value := congrArg (eval r) id
  simp only [eval_add, eval_sub, eval_mul, eval_one, eval_X, eval_pow, eval_C] at value
  rw [expand_transport, ep _ _ _ h, eq _ _ _ h, et _ _ _ h]
  linear_combination m * value

variable {ι : Type*} [Fintype ι] {p : ι → Space} {w : ι → ℝ}

def height (p : ι → Space) (w : ι → ℝ) (a : Space) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun q := 2 * ∑ i, w i * q.eval ⟪a,p i⟫
  map_add' := by intros; simp [mul_add, sum_add_distrib]
  map_smul' := by
    intro b q
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
    rw [mul_left_comm b, mul_sum _ _ b]
    exact congrArg (2 * ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem axial (unit : ∀ i, ‖p i‖ = 1) (ha : ‖a‖ = 1) (h : Rule p w (r • a) d) :
    Axial a d r (∑ i, w i) (height p w a) := by
  refine ⟨by simp [height], fun k hk q hq => ?_⟩
  have e := layer unit ha h hk hq
  rw [real_inner_self_eq_norm_sq, ha, one_pow] at e
  change 2 * (∑ i, w i * q.eval ⟪a,p i⟫) = _
  rw [e]
  ring

end
end Max.Hypotheses.PolyMax.Spatial.Exterior
